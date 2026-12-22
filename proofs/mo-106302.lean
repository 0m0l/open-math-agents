import OMAStatements.S_mo_106302

namespace OMA_mo_106302_Proof

open OMA.S_mo_106302

universe u

-- ============================================================================
-- Section 1: Basic Isomorphism, Adjunction, and Reflective Subcategory Helpers
-- ============================================================================

private def isoRefl (C : Cat.{u}) (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def isoSymm {C : Cat.{u}} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : Cat.{u}} {X Y Z : C.Obj} (e1 : Iso C X Y) (e2 : Iso C Y Z) :
    Iso C X Z where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  hom_inv := by
    rw [← C.comp_assoc, C.comp_assoc e1.hom e1.inv e2.inv, e1.hom_inv, C.id_comp, e2.hom_inv]
  inv_hom := by
    rw [← C.comp_assoc, C.comp_assoc e2.inv e2.hom e1.hom, e2.inv_hom, C.id_comp, e1.inv_hom]

private def mapIso {C D : Cat.{u}} (F : Functor C D) {X Y : C.Obj} (e : Iso C X Y) :
    Iso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private def adjUnit {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) (X : D.Obj) : D.Hom X (R.obj (L.obj X)) :=
  adj.homEquiv X (L.obj X) (C.id (L.obj X))

private def adjCounit {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) (Y : C.Obj) : C.Hom (L.obj (R.obj Y)) Y :=
  (adj.homEquiv (R.obj Y) Y).symm (D.id (R.obj Y))

private theorem adj_homEquiv_eq {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) {X : D.Obj} {Y : C.Obj} (g : C.Hom (L.obj X) Y) :
    adj.homEquiv X Y g = D.comp (R.map g) (adjUnit adj X) := by
  have h := adj.naturality_right g (C.id (L.obj X))
  rw [C.comp_id] at h
  exact h

private theorem adj_homEquiv_symm_eq {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) {X : D.Obj} {Y : C.Obj} (f : D.Hom X (R.obj Y)) :
    (adj.homEquiv X Y).symm f = C.comp (adjCounit adj Y) (L.map f) := by
  apply (adj.homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, adj.naturality_left, adjCounit, Equiv.apply_symm_apply, D.id_comp]

private theorem adj_unit_nat {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) {X X' : D.Obj} (f : D.Hom X' X) :
    D.comp (R.map (L.map f)) (adjUnit adj X') = D.comp (adjUnit adj X) f := by
  have h1 := adj.naturality_left f (C.id (L.obj X))
  rw [C.id_comp] at h1
  rw [← adj_homEquiv_eq, h1]; rfl

private theorem adj_counit_nat {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) {Y Y' : C.Obj} (h : C.Hom Y Y') :
    C.comp h (adjCounit adj Y) = C.comp (adjCounit adj Y') (L.map (R.map h)) := by
  apply (adj.homEquiv (R.obj Y) Y').injective
  rw [adj.naturality_right, adj.naturality_left]
  simp only [adjCounit, Equiv.apply_symm_apply, D.comp_id, D.id_comp]

private theorem adj_triangle1 {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) (X : D.Obj) :
    C.comp (adjCounit adj (L.obj X)) (L.map (adjUnit adj X)) = C.id (L.obj X) := by
  rw [← adj_homEquiv_symm_eq, adjUnit, Equiv.symm_apply_apply]

private theorem adj_triangle2 {C D : Cat.{u}} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) (Y : C.Obj) :
    D.comp (R.map (adjCounit adj Y)) (adjUnit adj (R.obj Y)) = D.id (R.obj Y) := by
  rw [← adj_homEquiv_eq, adjCounit, Equiv.apply_symm_apply]

private theorem refl_hom_eq_of_comp_unit {E D : Cat.{u}} (R : ReflectiveSubcat E D)
    {X : D.Obj} {Y : E.Obj} (u v : D.Hom (R.incl.obj (R.refl.obj X)) (R.incl.obj Y))
    (h : D.comp u (adjUnit R.adj X) = D.comp v (adjUnit R.adj X)) : u = v := by
  rcases R.ff.2 u with ⟨u', hu'⟩
  rcases R.ff.2 v with ⟨v', hv'⟩
  rw [← hu', ← hv'] at h ⊢
  have h1 : R.adj.homEquiv X Y u' = R.adj.homEquiv X Y v' := by
    rw [adj_homEquiv_eq, adj_homEquiv_eq]; exact h
  exact congrArg R.incl.map ((R.adj.homEquiv X Y).injective h1)

private noncomputable def reflCounitIso {E D : Cat.{u}} (R : ReflectiveSubcat E D) (Y : E.Obj) :
    Iso E (R.refl.obj (R.incl.obj Y)) Y := by
  have hex := R.ff.2 (adjUnit R.adj (R.incl.obj Y))
  let inv : E.Hom Y (R.refl.obj (R.incl.obj Y)) := Classical.choose hex
  have hinv : R.incl.map inv = adjUnit R.adj (R.incl.obj Y) := Classical.choose_spec hex
  refine
    { hom := adjCounit R.adj Y
      inv := inv
      hom_inv := ?_
      inv_hom := ?_ }
  · apply R.ff.1
    rw [R.incl.map_comp, R.incl.map_id, hinv, adj_triangle2]
  · apply R.ff.1
    rw [R.incl.map_comp, R.incl.map_id, hinv]
    apply refl_hom_eq_of_comp_unit R
    rw [← D.comp_assoc, adj_triangle2, D.comp_id, D.id_comp]

private theorem refl_unit_eq_map_counitInv {E D : Cat.{u}} (R : ReflectiveSubcat E D) (Y : E.Obj) :
    R.incl.map (reflCounitIso R Y).inv = adjUnit R.adj (R.incl.obj Y) :=
  Classical.choose_spec (R.ff.2 (adjUnit R.adj (R.incl.obj Y)))

private theorem refl_inEssentialImage_iff_unitIso {E D : Cat.{u}} (R : ReflectiveSubcat E D)
    (X : D.Obj) :
    InEssentialImage R.incl X ↔
      ∃ inv : D.Hom (R.incl.obj (R.refl.obj X)) X,
        D.comp (adjUnit R.adj X) inv = D.id (R.incl.obj (R.refl.obj X)) ∧
        D.comp inv (adjUnit R.adj X) = D.id X := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    let cY := reflCounitIso R Y
    let f : E.Hom (R.refl.obj X) Y := E.comp cY.hom (R.refl.map e.inv)
    refine ⟨D.comp e.hom (R.incl.map f), ?_, ?_⟩
    · have h1 : D.comp (adjUnit R.adj X) (D.comp e.hom (R.incl.map f)) =
          D.comp (R.incl.map (R.refl.map e.hom)) (D.comp (adjUnit R.adj (R.incl.obj Y)) (R.incl.map f)) := by
        rw [D.comp_assoc, ← adj_unit_nat R.adj e.hom, ← D.comp_assoc]
      rw [h1]
      have h2 : D.comp (adjUnit R.adj (R.incl.obj Y)) (R.incl.map f) =
          R.incl.map (R.refl.map e.inv) := by
        rw [← refl_unit_eq_map_counitInv R Y, ← R.incl.map_comp]
        congr 1
        dsimp [f]
        rw [E.comp_assoc, cY.inv_hom, E.id_comp]
      rw [h2, ← R.incl.map_comp, ← R.refl.map_comp, e.hom_inv, R.refl.map_id, R.incl.map_id]
    · dsimp [f]
      rw [R.incl.map_comp, ← D.comp_assoc, ← D.comp_assoc, adj_unit_nat R.adj e.inv]
      rw [D.comp_assoc (R.incl.map cY.hom)]; dsimp [cY, reflCounitIso]; rw [adj_triangle2, D.id_comp, e.hom_inv]
  · rintro ⟨inv, h1, h2⟩
    exact ⟨R.refl.obj X, ⟨⟨inv, adjUnit R.adj X, h2, h1⟩⟩⟩

-- ============================================================================
-- Section 2: General Finite Product Helpers in a Category
-- ============================================================================

private def prodMap {C : Cat.{u}} (fp : HasFiniteProducts C) {X X' Y Y' : C.Obj}
    (f : C.Hom X X') (g : C.Hom Y Y') :
    C.Hom (fp.prod X Y).obj (fp.prod X' Y').obj :=
  (fp.prod X' Y').lift (C.comp f (fp.prod X Y).fst) (C.comp g (fp.prod X Y).snd)

private theorem prodMap_comp {C : Cat.{u}} (fp : HasFiniteProducts C)
    {X X' X'' Y Y' Y'' : C.Obj}
    (f' : C.Hom X' X'') (g' : C.Hom Y' Y'') (f : C.Hom X X') (g : C.Hom Y Y') :
    C.comp (prodMap fp f' g') (prodMap fp f g) = prodMap fp (C.comp f' f) (C.comp g' g) := by
  apply (fp.prod X'' Y'').uniq
  · dsimp [prodMap]
    rw [C.comp_assoc, (fp.prod X'' Y'').fst_lift, (fp.prod X'' Y'').fst_lift,
        ← C.comp_assoc, (fp.prod X' Y').fst_lift, C.comp_assoc]
  · dsimp [prodMap]
    rw [C.comp_assoc, (fp.prod X'' Y'').snd_lift, (fp.prod X'' Y'').snd_lift,
        ← C.comp_assoc, (fp.prod X' Y').snd_lift, C.comp_assoc]

private theorem prodMap_id {C : Cat.{u}} (fp : HasFiniteProducts C) (X Y : C.Obj) :
    prodMap fp (C.id X) (C.id Y) = C.id (fp.prod X Y).obj := by
  apply (fp.prod X Y).uniq
  · dsimp [prodMap]; rw [(fp.prod X Y).fst_lift, C.id_comp, C.comp_id]
  · dsimp [prodMap]; rw [(fp.prod X Y).snd_lift, C.id_comp, C.comp_id]

private def prodSwap {C : Cat.{u}} (fp : HasFiniteProducts C) (X Y : C.Obj) :
    Iso C (fp.prod X Y).obj (fp.prod Y X).obj where
  hom := (fp.prod Y X).lift (fp.prod X Y).snd (fp.prod X Y).fst
  inv := (fp.prod X Y).lift (fp.prod Y X).snd (fp.prod Y X).fst
  hom_inv := by
    apply (fp.prod Y X).uniq
    · rw [C.comp_assoc, (fp.prod Y X).fst_lift, (fp.prod X Y).snd_lift, C.comp_id]
    · rw [C.comp_assoc, (fp.prod Y X).snd_lift, (fp.prod X Y).fst_lift, C.comp_id]
  inv_hom := by
    apply (fp.prod X Y).uniq
    · rw [C.comp_assoc, (fp.prod X Y).fst_lift, (fp.prod Y X).snd_lift, C.comp_id]
    · rw [C.comp_assoc, (fp.prod X Y).snd_lift, (fp.prod Y X).fst_lift, C.comp_id]

private def uncurry {C : Cat.{u}} (cc : CartesianClosed C) {Z X Y : C.Obj}
    (g : C.Hom Z (cc.exp X Y).obj) : C.Hom (cc.prod Z X).obj Y :=
  C.comp (cc.exp X Y).eval (prodMap cc.toHasFiniteProducts g (C.id X))

private theorem uncurry_curry {C : Cat.{u}} (cc : CartesianClosed C) {Z X Y : C.Obj}
    (f : C.Hom (cc.prod Z X).obj Y) : uncurry cc ((cc.exp X Y).curry f) = f := by
  unfold uncurry prodMap
  rw [C.id_comp]
  exact (cc.exp X Y).beta f

private theorem curry_uncurry {C : Cat.{u}} (cc : CartesianClosed C) {Z X Y : C.Obj}
    (g : C.Hom Z (cc.exp X Y).obj) : (cc.exp X Y).curry (uncurry cc g) = g := by
  unfold uncurry prodMap
  rw [C.id_comp]
  exact (cc.exp X Y).eta g

private theorem uncurry_comp {C : Cat.{u}} (cc : CartesianClosed C) {W Z X Y : C.Obj}
    (g : C.Hom Z (cc.exp X Y).obj) (h : C.Hom W Z) :
    uncurry cc (C.comp g h) = C.comp (uncurry cc g) (prodMap cc.toHasFiniteProducts h (C.id X)) := by
  unfold uncurry
  rw [← C.comp_assoc, prodMap_comp, C.id_comp]

private theorem curry_comp {C : Cat.{u}} (cc : CartesianClosed C) {W Z X Y : C.Obj}
    (f : C.Hom (cc.prod Z X).obj Y) (h : C.Hom W Z) :
    C.comp ((cc.exp X Y).curry f) h =
    (cc.exp X Y).curry (C.comp f (prodMap cc.toHasFiniteProducts h (C.id X))) := by
  have hu := uncurry_comp cc ((cc.exp X Y).curry f) h
  rw [uncurry_curry] at hu
  rw [← hu, curry_uncurry]

-- Every reflective subcategory preserves terminal objects automatically.
private theorem refl_preservesTerminal {E D : Cat.{u}} (R : ReflectiveSubcat E D)
    (tD : Terminal D) : PreservesTerminal R.refl tD := by
  have hunit : D.comp (adjUnit R.adj tD.obj) (tD.toTerm (R.incl.obj (R.refl.obj tD.obj))) =
      D.id (R.incl.obj (R.refl.obj tD.obj)) := by
    apply refl_hom_eq_of_comp_unit R
    rw [← D.comp_assoc, tD.uniq (D.comp (tD.toTerm _) (adjUnit R.adj tD.obj)) (D.id tD.obj),
        D.comp_id, D.id_comp]
  intro Z
  let f0 : D.Hom (R.incl.obj Z) (R.incl.obj (R.refl.obj tD.obj)) :=
    D.comp (adjUnit R.adj tD.obj) (tD.toTerm (R.incl.obj Z))
  rcases R.ff.2 f0 with ⟨t, ht⟩
  refine ⟨t, fun g => ?_⟩
  apply R.ff.1
  rw [ht]
  have hq : D.comp (tD.toTerm (R.incl.obj (R.refl.obj tD.obj))) (R.incl.map g) =
      tD.toTerm (R.incl.obj Z) := tD.uniq _ _
  calc R.incl.map g
      = D.comp (D.id (R.incl.obj (R.refl.obj tD.obj))) (R.incl.map g) := (D.id_comp _).symm
    _ = D.comp (D.comp (adjUnit R.adj tD.obj) (tD.toTerm _)) (R.incl.map g) := by rw [hunit]
    _ = D.comp (adjUnit R.adj tD.obj) (D.comp (tD.toTerm _) (R.incl.map g)) := (D.comp_assoc _ _ _).symm
    _ = f0 := by rw [hq]

-- For any reflective subcategory E ↪ D, `iA × iB` is always in the essential image of `i`,
-- with `unit : iA × iB ≅ i(L(iA × iB))`.
private theorem refl_prod_incl_unitIso {E D : Cat.{u}} (R : ReflectiveSubcat E D)
    (fpD : HasFiniteProducts D) (A B : E.Obj) :
    ∃ inv : D.Hom (R.incl.obj (R.refl.obj (fpD.prod (R.incl.obj A) (R.incl.obj B)).obj))
                  (fpD.prod (R.incl.obj A) (R.incl.obj B)).obj,
      D.comp (adjUnit R.adj _) inv = D.id _ ∧ D.comp inv (adjUnit R.adj _) = D.id _ := by
  let P := fpD.prod (R.incl.obj A) (R.incl.obj B)
  let p1 : E.Hom (R.refl.obj P.obj) A := (R.adj.homEquiv P.obj A).symm P.fst
  let p2 : E.Hom (R.refl.obj P.obj) B := (R.adj.homEquiv P.obj B).symm P.snd
  let inv : D.Hom (R.incl.obj (R.refl.obj P.obj)) P.obj :=
    P.lift (R.incl.map p1) (R.incl.map p2)
  have hinv_u : D.comp inv (adjUnit R.adj P.obj) = D.id P.obj := by
    apply P.uniq
    · rw [D.comp_assoc, P.fst_lift, ← adj_homEquiv_eq, Equiv.apply_symm_apply, D.comp_id]
    · rw [D.comp_assoc, P.snd_lift, ← adj_homEquiv_eq, Equiv.apply_symm_apply, D.comp_id]
  have hu_inv : D.comp (adjUnit R.adj P.obj) inv = D.id (R.incl.obj (R.refl.obj P.obj)) := by
    apply refl_hom_eq_of_comp_unit R
    rw [← D.comp_assoc, hinv_u, D.comp_id, D.id_comp]
  exact ⟨inv, hu_inv, hinv_u⟩

-- ============================================================================
-- Section 3: Part 1 — Day's Reflection Theorem
-- ============================================================================

private theorem day_reflection_theorem (D E : Cat.{u}) (ccD : CartesianClosed D)
    (R : ReflectiveSubcat E D) :
    PreservesFiniteProducts R.refl ccD.toHasFiniteProducts ↔ IsExponentialIdeal R ccD := by
  constructor
  · intro ⟨_, hbp⟩ X Y
    rw [refl_inEssentialImage_iff_unitIso R]
    let EX := (ccD.exp X (R.incl.obj Y)).obj
    let uEX := adjUnit R.adj EX
    let P1 := ccD.prod EX X
    let P2 := ccD.prod (R.incl.obj (R.refl.obj EX)) X
    -- L(uEX) : L(EX) → L(i(L(EX))) has inverse counit_{L(EX)}
    let cLEX := adjCounit R.adj (R.refl.obj EX)
    have htri : E.comp cLEX (R.refl.map uEX) = E.id (R.refl.obj EX) := adj_triangle1 R.adj EX
    -- Using PreservesBinProd for L(P1), lift (cLEX ∘ L(P2.fst), L(P2.snd)) to φ : L(P2) → L(P1)
    rcases hbp EX X (R.refl.obj P2.obj)
        (E.comp cLEX (R.refl.map P2.fst)) (R.refl.map P2.snd) with ⟨φ, ⟨hφ1, hφ2⟩, hφ_uniq⟩
    -- Check φ ∘ L(uEX × id_X) = id_{L(P1)}
    let m : D.Hom P1.obj P2.obj := prodMap ccD.toHasFiniteProducts uEX (D.id X)
    have hφm : E.comp φ (R.refl.map m) = E.id (R.refl.obj P1.obj) := by
      rcases hbp EX X (R.refl.obj P1.obj) (R.refl.map P1.fst) (R.refl.map P1.snd) with
        ⟨id1, ⟨hid1, hid2⟩, hid_uniq⟩
      have heq1 : E.comp φ (R.refl.map m) = id1 := by
        apply hid_uniq
        · rw [E.comp_assoc, hφ1, ← E.comp_assoc, ← R.refl.map_comp]
          have hm1 : D.comp P2.fst m = D.comp uEX P1.fst := P2.fst_lift _ _
          rw [hm1, R.refl.map_comp, E.comp_assoc, htri, E.id_comp]
        · rw [E.comp_assoc, hφ2, ← R.refl.map_comp]
          have hm2 : D.comp P2.snd m = P1.snd :=
            (P2.snd_lift (D.comp uEX P1.fst) (D.comp (D.id X) P1.snd)).trans (D.id_comp P1.snd)
          rw [hm2]
      have heq2 : E.id (R.refl.obj P1.obj) = id1 := by
        apply hid_uniq <;> rw [E.comp_id]
      rw [heq1, heq2]
    -- Build inv'' : L(P2) → Y as counit_Y ∘ L(eval) ∘ φ
    let inv'' : E.Hom (R.refl.obj P2.obj) Y :=
      E.comp (adjCounit R.adj Y) (E.comp (R.refl.map (ccD.exp X (R.incl.obj Y)).eval) φ)
    let inv' : D.Hom P2.obj (R.incl.obj Y) := R.adj.homEquiv P2.obj Y inv''
    let inv : D.Hom (R.incl.obj (R.refl.obj EX)) EX := (ccD.exp X (R.incl.obj Y)).curry inv'
    refine ⟨inv, ?_, ?_⟩
    · apply refl_hom_eq_of_comp_unit R
      have hiu : D.comp inv uEX = D.id EX := by
        rw [← curry_uncurry ccD (D.id EX), ← curry_uncurry ccD (D.comp inv uEX)]
        congr 1
        rw [uncurry_comp, uncurry_curry]
        change D.comp inv' m = D.comp (ccD.exp X (R.incl.obj Y)).eval (prodMap ccD.toHasFiniteProducts (D.id EX) (D.id X))
        rw [prodMap_id, D.comp_id]
        dsimp [inv']
        rw [← R.adj.naturality_left]
        dsimp [inv'']
        rw [← E.comp_assoc (adjCounit R.adj Y), ← E.comp_assoc (R.refl.map _), hφm, E.comp_id]
        rw [← adj_homEquiv_symm_eq, Equiv.apply_symm_apply]
      rw [← D.comp_assoc, hiu, D.comp_id, D.id_comp]
    · rw [← curry_uncurry ccD (D.id EX), ← curry_uncurry ccD (D.comp inv uEX)]
      congr 1
      rw [uncurry_comp, uncurry_curry]
      change D.comp inv' m = D.comp (ccD.exp X (R.incl.obj Y)).eval (prodMap ccD.toHasFiniteProducts (D.id EX) (D.id X))
      rw [prodMap_id, D.comp_id]
      dsimp [inv']
      rw [← R.adj.naturality_left]
      dsimp [inv'']
      rw [← E.comp_assoc (adjCounit R.adj Y), ← E.comp_assoc (R.refl.map _), hφm, E.comp_id]
      rw [← adj_homEquiv_symm_eq, Equiv.apply_symm_apply]
  · intro hideal
    refine ⟨refl_preservesTerminal R ccD.term, ?_⟩
    intro X Y
    -- Key helper: precomposition with `unit_A × id_B : A × B → i(L A) × B` into `i Z` is bijective!
    have hpre_left : ∀ (A B : D.Obj) (Z : E.Obj),
        ∃ invFun : D.Hom (ccD.prod A B).obj (R.incl.obj Z) →
                   D.Hom (ccD.prod (R.incl.obj (R.refl.obj A)) B).obj (R.incl.obj Z),
          (∀ f, D.comp (invFun f) (prodMap ccD.toHasFiniteProducts (adjUnit R.adj A) (D.id B)) = f) ∧
          (∀ g, invFun (D.comp g (prodMap ccD.toHasFiniteProducts (adjUnit R.adj A) (D.id B))) = g) := by
      intro A B Z
      rcases (refl_inEssentialImage_iff_unitIso R (ccD.exp B (R.incl.obj Z)).obj).mp (hideal B Z) with
        ⟨uInv, hu1, hu2⟩
      let E0 := R.refl.obj (ccD.exp B (R.incl.obj Z)).obj
      let uE := adjUnit R.adj (ccD.exp B (R.incl.obj Z)).obj
      let invFun : D.Hom (ccD.prod A B).obj (R.incl.obj Z) →
                   D.Hom (ccD.prod (R.incl.obj (R.refl.obj A)) B).obj (R.incl.obj Z) :=
        fun f =>
          let f1 : D.Hom A (R.incl.obj E0) := D.comp uE ((ccD.exp B (R.incl.obj Z)).curry f)
          let f2 : E.Hom (R.refl.obj A) E0 := (R.adj.homEquiv A E0).symm f1
          let f3 : D.Hom (R.incl.obj (R.refl.obj A)) (ccD.exp B (R.incl.obj Z)).obj :=
            D.comp uInv (R.incl.map f2)
          uncurry ccD f3
      refine ⟨invFun, ?_, ?_⟩
      · intro f
        dsimp [invFun]
        rw [← uncurry_comp]
        have hcomp : D.comp (D.comp uInv (R.incl.map ((R.adj.homEquiv A E0).symm
            (D.comp uE ((ccD.exp B (R.incl.obj Z)).curry f))))) (adjUnit R.adj A) =
            (ccD.exp B (R.incl.obj Z)).curry f := by
          rw [← D.comp_assoc, ← adj_homEquiv_eq, Equiv.apply_symm_apply, D.comp_assoc, hu2, D.id_comp]
        rw [hcomp, uncurry_curry]
      · intro g
        dsimp [invFun]
        have hcomp : D.comp uInv (R.incl.map ((R.adj.homEquiv A E0).symm
            (D.comp uE ((ccD.exp B (R.incl.obj Z)).curry
              (D.comp g (prodMap ccD.toHasFiniteProducts (adjUnit R.adj A) (D.id B))))))) =
            (ccD.exp B (R.incl.obj Z)).curry g := by
          rw [← curry_comp]
          have h1 : D.comp (R.incl.map ((R.adj.homEquiv A E0).symm
              (D.comp uE (D.comp ((ccD.exp B (R.incl.obj Z)).curry g) (adjUnit R.adj A)))))
              (adjUnit R.adj A) =
              D.comp (D.comp uE ((ccD.exp B (R.incl.obj Z)).curry g)) (adjUnit R.adj A) := by
            rw [← adj_homEquiv_eq, Equiv.apply_symm_apply, D.comp_assoc]
          have h2 : R.incl.map ((R.adj.homEquiv A E0).symm
              (D.comp uE (D.comp ((ccD.exp B (R.incl.obj Z)).curry g) (adjUnit R.adj A)))) =
              D.comp uE ((ccD.exp B (R.incl.obj Z)).curry g) :=
            refl_hom_eq_of_comp_unit R _ _ h1
          rw [h2, D.comp_assoc, hu2, D.id_comp]
        rw [hcomp, uncurry_curry]
    -- Symmetrically, precomposition with `id_A × unit_B : A × B → A × i(L B)` into `i Z` is bijective!
    have hpre_right : ∀ (A B : D.Obj) (Z : E.Obj),
        ∃ invFun : D.Hom (ccD.prod A B).obj (R.incl.obj Z) →
                   D.Hom (ccD.prod A (R.incl.obj (R.refl.obj B))).obj (R.incl.obj Z),
          (∀ f, D.comp (invFun f) (prodMap ccD.toHasFiniteProducts (D.id A) (adjUnit R.adj B)) = f) ∧
          (∀ g, invFun (D.comp g (prodMap ccD.toHasFiniteProducts (D.id A) (adjUnit R.adj B))) = g) := by
      intro A B Z
      rcases hpre_left B A Z with ⟨invL, hL1, hL2⟩
      let sw1 := prodSwap ccD.toHasFiniteProducts A B
      let sw2 := prodSwap ccD.toHasFiniteProducts A (R.incl.obj (R.refl.obj B))
      have hsw_nat : D.comp sw2.hom (prodMap ccD.toHasFiniteProducts (D.id A) (adjUnit R.adj B)) =
          D.comp (prodMap ccD.toHasFiniteProducts (adjUnit R.adj B) (D.id A)) sw1.hom := by
        apply (ccD.prod (R.incl.obj (R.refl.obj B)) A).uniq
        · dsimp [sw1, sw2, prodSwap, prodMap]
          rw [D.comp_assoc, D.comp_assoc, (ccD.prod _ A).fst_lift, (ccD.prod _ A).fst_lift,
              (ccD.prod A _).snd_lift, ← D.comp_assoc, (ccD.prod B A).fst_lift]
        · dsimp [sw1, sw2, prodSwap, prodMap]
          rw [D.comp_assoc, D.comp_assoc, (ccD.prod _ A).snd_lift, (ccD.prod _ A).snd_lift,
              (ccD.prod A _).fst_lift, D.id_comp, D.id_comp, (ccD.prod B A).snd_lift]
      refine ⟨fun f => D.comp (invL (D.comp f sw1.inv)) sw2.hom, ?_, ?_⟩
      · intro f
        rw [← D.comp_assoc, hsw_nat, D.comp_assoc, hL1, ← D.comp_assoc, sw1.inv_hom, D.comp_id]
      · intro g
        have h1 : D.comp (D.comp g (prodMap ccD.toHasFiniteProducts (D.id A) (adjUnit R.adj B))) sw1.inv =
            D.comp (D.comp g sw2.inv) (prodMap ccD.toHasFiniteProducts (adjUnit R.adj B) (D.id A)) := by
          rw [← D.comp_assoc g, ← D.comp_assoc g]
          congr 1
          rw [← D.id_comp (D.comp (prodMap _ _ _) sw1.inv), ← sw2.inv_hom, ← D.comp_assoc sw2.inv,
              D.comp_assoc sw2.hom, hsw_nat, ← D.comp_assoc (prodMap _ _ _), sw1.hom_inv, D.comp_id]
        dsimp only
        rw [h1, hL2, ← D.comp_assoc, sw2.inv_hom, D.comp_id]
    -- Combine hpre_left and hpre_right to get an iso `L(unit_X × unit_Y) : L(X × Y) ≅ L(iLX × iLY)`!
    let Q := ccD.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))
    let P := ccD.prod X Y
    let uXY : D.Hom P.obj Q.obj := prodMap ccD.toHasFiniteProducts (adjUnit R.adj X) (adjUnit R.adj Y)
    have huXY_fact : uXY =
        D.comp (prodMap ccD.toHasFiniteProducts (adjUnit R.adj X) (D.id (R.incl.obj (R.refl.obj Y))))
               (prodMap ccD.toHasFiniteProducts (D.id X) (adjUnit R.adj Y)) := by
      rw [prodMap_comp, D.comp_id, D.id_comp]
    rcases hpre_left X (R.incl.obj (R.refl.obj Y)) (R.refl.obj P.obj) with ⟨invL, hL1, hL2⟩
    rcases hpre_right X Y (R.refl.obj P.obj) with ⟨invR, hR1, hR2⟩
    let kD : D.Hom Q.obj (R.incl.obj (R.refl.obj P.obj)) := invL (invR (adjUnit R.adj P.obj))
    let kE : E.Hom (R.refl.obj Q.obj) (R.refl.obj P.obj) := (R.adj.homEquiv Q.obj (R.refl.obj P.obj)).symm kD
    have hk_u : E.comp kE (R.refl.map uXY) = E.id (R.refl.obj P.obj) := by
      apply (R.adj.homEquiv P.obj (R.refl.obj P.obj)).injective
      rw [R.adj.naturality_left, Equiv.apply_symm_apply, huXY_fact, D.comp_assoc, hL1, hR1]
      rfl
    -- Now prove L(P) is a binary product of L(X) and L(Y) in E!
    intro Z f g
    rcases refl_prod_incl_unitIso R ccD.toHasFiniteProducts (R.refl.obj X) (R.refl.obj Y) with
      ⟨qInv, hq1, hq2⟩
    let fgD : D.Hom (R.incl.obj Z) (R.incl.obj (R.refl.obj Q.obj)) :=
      D.comp (adjUnit R.adj Q.obj) (Q.lift (R.incl.map f) (R.incl.map g))
    rcases R.ff.2 fgD with ⟨fgE, hfgE⟩
    let h : E.Hom Z (R.refl.obj P.obj) := E.comp kE fgE
    have hq_fst : E.comp (R.refl.map P.fst) kE = (R.adj.homEquiv Q.obj (R.refl.obj X)).symm Q.fst := by
      apply (R.adj.homEquiv Q.obj (R.refl.obj X)).injective
      rw [Equiv.apply_symm_apply]
      rcases hpre_left X (R.incl.obj (R.refl.obj Y)) (R.refl.obj X) with ⟨iL, hiL1, hiL2⟩
      rcases hpre_right X Y (R.refl.obj X) with ⟨iR, hiR1, hiR2⟩
      have h_eq : D.comp (R.adj.homEquiv Q.obj (R.refl.obj X) (E.comp (R.refl.map P.fst) kE)) uXY =
          D.comp Q.fst uXY := by
        rw [← R.adj.naturality_left, ← E.comp_assoc, hk_u, E.comp_id]
        rw [adj_homEquiv_eq, adj_unit_nat R.adj P.fst]
        exact (Q.fst_lift _ _).symm
      rw [huXY_fact, D.comp_assoc, D.comp_assoc] at h_eq
      have h_eq1 := congrArg iR h_eq
      rw [hiR2, hiR2] at h_eq1
      have h_eq2 := congrArg iL h_eq1
      rw [hiL2, hiL2] at h_eq2
      exact h_eq2
    have hq_snd : E.comp (R.refl.map P.snd) kE = (R.adj.homEquiv Q.obj (R.refl.obj Y)).symm Q.snd := by
      apply (R.adj.homEquiv Q.obj (R.refl.obj Y)).injective
      rw [Equiv.apply_symm_apply]
      rcases hpre_left X (R.incl.obj (R.refl.obj Y)) (R.refl.obj Y) with ⟨iL, hiL1, hiL2⟩
      rcases hpre_right X Y (R.refl.obj Y) with ⟨iR, hiR1, hiR2⟩
      have h_eq : D.comp (R.adj.homEquiv Q.obj (R.refl.obj Y) (E.comp (R.refl.map P.snd) kE)) uXY =
          D.comp Q.snd uXY := by
        rw [← R.adj.naturality_left, ← E.comp_assoc, hk_u, E.comp_id]
        rw [adj_homEquiv_eq, adj_unit_nat R.adj P.snd]
        exact (Q.snd_lift _ _).symm
      rw [huXY_fact, D.comp_assoc, D.comp_assoc] at h_eq
      have h_eq1 := congrArg iR h_eq
      rw [hiR2, hiR2] at h_eq1
      have h_eq2 := congrArg iL h_eq1
      rw [hiL2, hiL2] at h_eq2
      exact h_eq2
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · apply R.ff.1
      dsimp [h]
      rw [E.comp_assoc, hq_fst, R.incl.map_comp, hfgE, D.comp_assoc, ← adj_homEquiv_eq,
          Equiv.apply_symm_apply, Q.fst_lift]
    · apply R.ff.1
      dsimp [h]
      rw [E.comp_assoc, hq_snd, R.incl.map_comp, hfgE, D.comp_assoc, ← adj_homEquiv_eq,
          Equiv.apply_symm_apply, Q.snd_lift]
    · intro h' hh1 hh2
      -- First show `R.refl.map uXY ∘ h' = fgE`
      have hstep : E.comp (R.refl.map uXY) h' = fgE := by
        apply R.ff.1
        rw [hfgE, R.incl.map_comp]
        -- Show `qInv ∘ i(L(uXY) ∘ h') = Q.lift (i f) (i g)`
        have hq_comp : D.comp qInv (D.comp (R.incl.map (R.refl.map uXY)) (R.incl.map h')) =
            Q.lift (R.incl.map f) (R.incl.map g) := by
          apply Q.uniq
          · have h1 : D.comp Q.fst qInv = R.incl.map ((R.adj.homEquiv Q.obj (R.refl.obj X)).symm Q.fst) := by
              apply refl_hom_eq_of_comp_unit R
              rw [← D.comp_assoc, hq2, D.comp_id, ← adj_homEquiv_eq, Equiv.apply_symm_apply]
            rw [D.comp_assoc, h1, Q.fst_lift, D.comp_assoc, ← R.incl.map_comp, ← R.incl.map_comp]
            congr 1
            have h2 : E.comp ((R.adj.homEquiv Q.obj (R.refl.obj X)).symm Q.fst) (R.refl.map uXY) =
                R.refl.map P.fst := by
              apply (R.adj.homEquiv P.obj (R.refl.obj X)).injective
              rw [R.adj.naturality_left, Equiv.apply_symm_apply]
              dsimp [uXY, prodMap]
              rw [Q.fst_lift, ← adj_unit_nat R.adj P.fst, ← adj_homEquiv_eq]
            rw [h2, hh1]
          · have h1 : D.comp Q.snd qInv = R.incl.map ((R.adj.homEquiv Q.obj (R.refl.obj Y)).symm Q.snd) := by
              apply refl_hom_eq_of_comp_unit R
              rw [← D.comp_assoc, hq2, D.comp_id, ← adj_homEquiv_eq, Equiv.apply_symm_apply]
            rw [D.comp_assoc, h1, Q.snd_lift, D.comp_assoc, ← R.incl.map_comp, ← R.incl.map_comp]
            congr 1
            have h2 : E.comp ((R.adj.homEquiv Q.obj (R.refl.obj Y)).symm Q.snd) (R.refl.map uXY) =
                R.refl.map P.snd := by
              apply (R.adj.homEquiv P.obj (R.refl.obj Y)).injective
              rw [R.adj.naturality_left, Equiv.apply_symm_apply]
              dsimp [uXY, prodMap]
              rw [Q.snd_lift, ← adj_unit_nat R.adj P.snd, ← adj_homEquiv_eq]
            rw [h2, hh2]
        calc D.comp (R.incl.map (R.refl.map uXY)) (R.incl.map h')
            = D.comp (D.id _) (D.comp (R.incl.map (R.refl.map uXY)) (R.incl.map h')) := (D.id_comp _).symm
          _ = D.comp (D.comp (adjUnit R.adj Q.obj) qInv) _ := by rw [hq1]
          _ = D.comp (adjUnit R.adj Q.obj) (D.comp qInv _) := (D.comp_assoc _ _ _).symm
          _ = D.comp (adjUnit R.adj Q.obj) (Q.lift (R.incl.map f) (R.incl.map g)) := by rw [hq_comp]
      calc h' = E.comp (E.id _) h' := (E.id_comp _).symm
        _ = E.comp (E.comp kE (R.refl.map uXY)) h' := by rw [hk_u]
        _ = E.comp kE (E.comp (R.refl.map uXY) h') := (E.comp_assoc _ _ _).symm
        _ = E.comp kE fgE := by rw [hstep]

-- ============================================================================
-- Section 4: Presheaf Limits and Colimits (for Part 2, forward direction)
-- ============================================================================

private def pshLimitCone (C : SmallCat.{u}) {J : SmallCat.{u}} (D : Diagram J (PshCat C)) :
    LimitCone D := by
  let apexObj : PshObj C :=
    { obj := fun c => { s : ∀ j, (D.obj j).obj c //
        ∀ {a b} (f : J.Hom a b), (D.map f).app c (s a) = s b }
      map := fun {c' c} g s =>
        ⟨fun j => (D.obj j).map g (s.1 j),
         fun {a b} f => ((D.map f).nat g (s.1 a)).trans (congrArg ((D.obj b).map g) (s.2 f))⟩
      map_id := fun s => Subtype.ext (funext fun j => (D.obj j).map_id (s.1 j))
      map_comp := fun g f s => Subtype.ext (funext fun j => (D.obj j).map_comp g f (s.1 j)) }
  refine
    { apex := apexObj
      proj := fun j => ⟨fun _ s => s.1 j, fun _ _ => rfl⟩
      comm := fun f => natTrans_ext (fun c s => s.2 f)
      lift := fun Z π hπ =>
        ⟨fun c z => ⟨fun j => (π j).app c z, fun {a b} f =>
            congrFun (congrFun (congrArg NatTrans.app (hπ f)) c) z⟩,
         fun g z => Subtype.ext (funext fun j => (π j).nat g z)⟩
      proj_lift := fun _ _ _ _ => natTrans_ext (fun _ _ => rfl)
      uniq := fun Z u v huv => natTrans_ext (fun c z => Subtype.ext (funext fun j =>
        congrFun (congrFun (congrArg NatTrans.app (huv j)) c) z)) }

private inductive ColimRel {C J : SmallCat.{u}} (D : Diagram J (PshCat C)) (c : C.Obj) :
    (Σ j : J.Obj, (D.obj j).obj c) → (Σ j : J.Obj, (D.obj j).obj c) → Prop
  | step {a b : J.Obj} (f : J.Hom a b) (x : (D.obj a).obj c) :
      ColimRel D c ⟨a, x⟩ ⟨b, (D.map f).app c x⟩

private def pshColimitCocone (C : SmallCat.{u}) {J : SmallCat.{u}} (D : Diagram J (PshCat C)) :
    ColimitCocone D := by
  let apexObj : PshObj C :=
    { obj := fun c => Quot (ColimRel D c)
      map := fun {c' c} g => Quot.lift
        (fun jx => Quot.mk (ColimRel D c') ⟨jx.1, (D.obj jx.1).map g jx.2⟩)
        (fun p q hr => by
          cases hr with
          | step f x =>
            dsimp
            rw [← (D.map f).nat g x]
            exact Quot.sound (ColimRel.step f ((D.obj _).map g x)))
      map_id := fun q => Quot.inductionOn q (fun jx => by
        cases jx with
        | mk j x => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq ((D.obj j).map_id x))))
      map_comp := fun g f q => Quot.inductionOn q (fun jx => by
        cases jx with
        | mk j x => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq ((D.obj j).map_comp g f x)))) }
  refine
    { apex := apexObj
      inj := fun j =>
        ⟨fun c x => Quot.mk (ColimRel D c) ⟨j, x⟩, fun _ _ => rfl⟩
      comm := fun f => natTrans_ext (fun c x => (Quot.sound (ColimRel.step f x)).symm)
      desc := fun Z ι hι =>
        ⟨fun c => Quot.lift (fun jx => (ι jx.1).app c jx.2) (fun p q hr => by
          cases hr with
          | step f x =>
            exact (congrFun (congrFun (congrArg NatTrans.app (hι f)) c) x).symm),
         fun g q => Quot.inductionOn q (fun jx => (ι jx.1).nat g jx.2)⟩
      desc_inj := fun _ _ _ _ => natTrans_ext (fun _ _ => rfl)
      uniq := fun Z u v huv => natTrans_ext (fun c q => Quot.inductionOn q (fun jx =>
        congrFun (congrFun (congrArg NatTrans.app (huv jx.1)) c) jx.2)) }

private def compDiagram {J : SmallCat.{u}} {C D : Cat.{u}} (F : Functor C D) (diag : Diagram J C) :
    Diagram J D where
  obj := fun j => F.obj (diag.obj j)
  map := fun f => F.map (diag.map f)
  map_id := fun j => by rw [diag.map_id, F.map_id]
  map_comp := fun g f => by rw [diag.map_comp, F.map_comp]

private noncomputable def reflHasSmallLimits {E : Cat.{u}} {C : SmallCat.{u}}
    (R : ReflectiveSubcat E (PshCat C)) : HasSmallLimits E := fun J D => by
  let limP := pshLimitCone C (compDiagram R.incl D)
  let apex := R.refl.obj limP.apex
  let proj : ∀ j, E.Hom apex (D.obj j) := fun j =>
    (R.adj.homEquiv limP.apex (D.obj j)).symm (limP.proj j)
  have hcomm : ∀ {a b} (f : J.Hom a b), E.comp (D.map f) (proj a) = proj b := by
    intro a b f
    apply (R.adj.homEquiv limP.apex (D.obj b)).injective
    exact (R.adj.naturality_right (D.map f) (proj a)).trans
      ((congrArg ((PshCat C).comp (R.incl.map (D.map f)))
        (Equiv.apply_symm_apply (R.adj.homEquiv limP.apex (D.obj a)) (limP.proj a))).trans
        ((limP.comm f).trans
          (Equiv.apply_symm_apply (R.adj.homEquiv limP.apex (D.obj b)) (limP.proj b)).symm))
  refine
    { apex := apex
      proj := proj
      comm := hcomm
      lift := fun Z π hπ =>
        let π' : ∀ j, (PshCat C).Hom (R.incl.obj Z) (R.incl.obj (D.obj j)) :=
          fun j => R.incl.map (π j)
        have hπ' : ∀ {a b} (f : J.Hom a b), (PshCat C).comp (R.incl.map (D.map f)) (π' a) = π' b := by
          intro a b f; rw [← R.incl.map_comp, hπ f]
        let u := limP.lift (R.incl.obj Z) π' hπ'
        E.comp (R.refl.map u) (reflCounitIso R Z).inv
      proj_lift := fun Z π hπ j => by
        dsimp
        apply R.ff.1
        rw [R.incl.map_comp, R.incl.map_comp, refl_unit_eq_map_counitInv,
            adj_unit_nat R.adj, (PshCat C).comp_assoc]
        exact (congrArg (fun k => (PshCat C).comp k _)
          ((adj_homEquiv_eq R.adj (proj j)).symm.trans
            (Equiv.apply_symm_apply (R.adj.homEquiv limP.apex (D.obj j)) (limP.proj j)))).trans
          (limP.proj_lift (R.incl.obj Z) _ _ j)
      uniq := fun Z u v huv => by
        apply R.ff.1
        let linv := limP.lift (R.incl.obj apex) (fun j => R.incl.map (proj j))
          (fun {a b} f => (R.incl.map_comp (D.map f) (proj a)).symm.trans (congrArg R.incl.map (hcomm f)))
        have hli : (PshCat C).comp linv (adjUnit R.adj limP.apex) = (PshCat C).id limP.apex := by
          apply limP.uniq
          intro j
          exact ((PshCat C).comp_assoc _ _ _).trans
            ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj limP.apex))
              (limP.proj_lift (R.incl.obj apex) _ _ j)).trans
              (((adj_homEquiv_eq R.adj (proj j)).symm.trans
                (Equiv.apply_symm_apply (R.adj.homEquiv limP.apex (D.obj j)) (limP.proj j))).trans
                ((PshCat C).comp_id (limP.proj j)).symm))
        have hu : (PshCat C).comp (adjUnit R.adj limP.apex) linv = (PshCat C).id (R.incl.obj apex) := by
          apply refl_hom_eq_of_comp_unit R
          rw [← (PshCat C).comp_assoc, hli, (PshCat C).comp_id, (PshCat C).id_comp]
        have heq : (PshCat C).comp linv (R.incl.map u) = (PshCat C).comp linv (R.incl.map v) := by
          apply limP.uniq
          intro j
          have hlp : (PshCat C).comp (limP.proj j) linv = R.incl.map (proj j) :=
            limP.proj_lift (R.incl.obj apex) _ _ j
          exact ((PshCat C).comp_assoc _ _ _).trans
            ((congrArg (fun k => (PshCat C).comp k (R.incl.map u)) hlp).trans
              (((R.incl.map_comp (proj j) u).symm.trans
                ((congrArg R.incl.map (huv j)).trans (R.incl.map_comp (proj j) v))).trans
                ((congrArg (fun k => (PshCat C).comp k (R.incl.map v)) hlp.symm).trans
                  ((PshCat C).comp_assoc _ _ _).symm)))
        exact ((PshCat C).id_comp (R.incl.map u)).symm.trans
          ((congrArg (fun k => (PshCat C).comp k (R.incl.map u)) hu.symm).trans
            (((PshCat C).comp_assoc _ _ _).symm.trans
              ((congrArg ((PshCat C).comp (adjUnit R.adj limP.apex)) heq).trans
                (((PshCat C).comp_assoc _ _ _).trans
                  ((congrArg (fun k => (PshCat C).comp k (R.incl.map v)) hu).trans
                    ((PshCat C).id_comp (R.incl.map v))))))) }

private noncomputable def reflHasSmallColimits {E : Cat.{u}} {C : SmallCat.{u}}
    (R : ReflectiveSubcat E (PshCat C)) : HasSmallColimits E := fun J D => by
  let colP := pshColimitCocone C (compDiagram R.incl D)
  let apex := R.refl.obj colP.apex
  let inj : ∀ j, E.Hom (D.obj j) apex := fun j =>
    E.comp (R.refl.map (colP.inj j)) (reflCounitIso R (D.obj j)).inv
  have hcomm : ∀ {a b} (f : J.Hom a b), E.comp (inj b) (D.map f) = inj a := by
    intro a b f
    dsimp [inj]
    have hnat : E.comp (reflCounitIso R (D.obj b)).inv (D.map f) =
        E.comp (R.refl.map (R.incl.map (D.map f))) (reflCounitIso R (D.obj a)).inv := by
      apply R.ff.1
      rw [R.incl.map_comp, R.incl.map_comp, refl_unit_eq_map_counitInv, refl_unit_eq_map_counitInv]
      exact (adj_unit_nat R.adj (R.incl.map (D.map f))).symm
    exact (E.comp_assoc _ _ _).symm.trans
      ((congrArg (E.comp _) hnat).trans
        ((E.comp_assoc _ _ _).trans
          (congrArg (fun k => E.comp k _)
            ((R.refl.map_comp _ _).symm.trans (congrArg R.refl.map (colP.comm f))))))
  refine
    { apex := apex
      inj := inj
      comm := hcomm
      desc := fun Z ι hι =>
        let ι' : ∀ j, (PshCat C).Hom (R.incl.obj (D.obj j)) (R.incl.obj Z) :=
          fun j => R.incl.map (ι j)
        have hι' : ∀ {a b} (f : J.Hom a b), (PshCat C).comp (ι' b) (R.incl.map (D.map f)) = ι' a := by
          intro a b f; rw [← R.incl.map_comp, hι f]
        (R.adj.homEquiv colP.apex Z).symm (colP.desc (R.incl.obj Z) ι' hι')
      desc_inj := fun Z ι hι j => by
        apply R.ff.1
        let ι' : ∀ k, (PshCat C).Hom (R.incl.obj (D.obj k)) (R.incl.obj Z) := fun k => R.incl.map (ι k)
        have hι' : ∀ {a b} (f : J.Hom a b), (PshCat C).comp (ι' b) (R.incl.map (D.map f)) = ι' a := by
          intro a b f; rw [← R.incl.map_comp, hι f]
        let d : E.Hom apex Z := (R.adj.homEquiv colP.apex Z).symm (colP.desc (R.incl.obj Z) ι' hι')
        have h1 : R.incl.map (inj j) = (PshCat C).comp (adjUnit R.adj colP.apex) (colP.inj j) :=
          (R.incl.map_comp (R.refl.map (colP.inj j)) (reflCounitIso R (D.obj j)).inv).trans
            ((congrArg ((PshCat C).comp (R.incl.map (R.refl.map (colP.inj j))))
              (refl_unit_eq_map_counitInv R (D.obj j))).trans
              (adj_unit_nat R.adj (colP.inj j)))
        exact (R.incl.map_comp d (inj j)).trans
          ((congrArg ((PshCat C).comp (R.incl.map d)) h1).trans
            (((PshCat C).comp_assoc (R.incl.map d) (adjUnit R.adj colP.apex) (colP.inj j)).trans
              ((congrArg (fun k => (PshCat C).comp k (colP.inj j))
                ((adj_homEquiv_eq R.adj d).symm.trans
                  (Equiv.apply_symm_apply (R.adj.homEquiv colP.apex Z) (colP.desc (R.incl.obj Z) ι' hι')))).trans
                (colP.desc_inj (R.incl.obj Z) ι' hι' j))))
      uniq := fun Z u v huv => by
        apply (R.adj.homEquiv colP.apex Z).injective
        apply colP.uniq
        intro j
        rw [← R.adj.naturality_left, ← R.adj.naturality_left]
        have h1 : E.comp u (R.refl.map (colP.inj j)) = E.comp v (R.refl.map (colP.inj j)) := by
          have h2 := congrArg (fun k => E.comp k (reflCounitIso R (D.obj j)).hom) (huv j)
          dsimp [inj] at h2
          have hkill : ∀ (w : E.Hom (R.refl.obj colP.apex) Z),
              E.comp (E.comp w (E.comp (R.refl.map (colP.inj j)) (reflCounitIso R (D.obj j)).inv))
                (reflCounitIso R (D.obj j)).hom = E.comp w (R.refl.map (colP.inj j)) := fun w =>
            (E.comp_assoc w _ _).symm.trans
              (congrArg (E.comp w)
                ((E.comp_assoc (R.refl.map (colP.inj j)) _ _).symm.trans
                  ((congrArg (E.comp (R.refl.map (colP.inj j))) (reflCounitIso R (D.obj j)).inv_hom).trans
                    (E.comp_id _))))
          exact (hkill u).symm.trans (h2.trans (hkill v))
        rw [h1] }

private noncomputable def reflCartesianClosed {E : Cat.{u}} {C : SmallCat.{u}}
    (R : ReflectiveSubcat E (PshCat C))
    (hfp : PreservesFiniteProducts R.refl (PshCC C).toHasFiniteProducts) :
    CartesianClosed E := by
  have hideal : IsExponentialIdeal R (PshCC C) :=
    (day_reflection_theorem (PshCat C) E (PshCC C) R).mp hfp
  let tObj := R.refl.obj (PshTerm C).obj
  let termE : Terminal E :=
    { obj := tObj
      toTerm := fun Z => Classical.choose (hfp.1 Z)
      uniq := fun {Z} f g => by
        rw [Classical.choose_spec (hfp.1 Z) f, Classical.choose_spec (hfp.1 Z) g] }
  let prodE : ∀ A B : E.Obj, BinProd E A B := fun A B => by
    let P := PshBinProd C (R.incl.obj A) (R.incl.obj B)
    let obj := R.refl.obj P.obj
    let fst : E.Hom obj A := (R.adj.homEquiv P.obj A).symm P.fst
    let snd : E.Hom obj B := (R.adj.homEquiv P.obj B).symm P.snd
    have hex := refl_prod_incl_unitIso R (PshCC C).toHasFiniteProducts A B
    let pInv := Classical.choose hex
    have hp1 : (PshCat C).comp (adjUnit R.adj P.obj) pInv = (PshCat C).id (R.incl.obj obj) :=
      (Classical.choose_spec hex).1
    have hp2 : (PshCat C).comp pInv (adjUnit R.adj P.obj) = (PshCat C).id P.obj :=
      (Classical.choose_spec hex).2
    refine
      { obj := obj
        fst := fst
        snd := snd
        lift := fun {Z} f g =>
          E.comp (R.refl.map (P.lift (R.incl.map f) (R.incl.map g))) (reflCounitIso R Z).inv
        fst_lift := fun {Z} f g => by
          apply R.ff.1
          rw [R.incl.map_comp, R.incl.map_comp, refl_unit_eq_map_counitInv,
              adj_unit_nat R.adj, (PshCat C).comp_assoc,
              ← adj_homEquiv_eq, Equiv.apply_symm_apply, P.fst_lift]
        snd_lift := fun {Z} f g => by
          apply R.ff.1
          rw [R.incl.map_comp, R.incl.map_comp, refl_unit_eq_map_counitInv,
              adj_unit_nat R.adj, (PshCat C).comp_assoc,
              ← adj_homEquiv_eq, Equiv.apply_symm_apply, P.snd_lift]
        uniq := fun {Z} h₁ h₂ e1 e2 => by
          apply R.ff.1
          have hpf : (PshCat C).comp P.fst pInv = R.incl.map fst :=
            refl_hom_eq_of_comp_unit R _ _
              (((PshCat C).comp_assoc _ _ _).symm.trans
                ((congrArg ((PshCat C).comp P.fst) hp2).trans
                  (((PshCat C).comp_id P.fst).trans
                    ((Equiv.apply_symm_apply (R.adj.homEquiv P.obj A) P.fst).symm.trans
                      (adj_homEquiv_eq R.adj fst)))))
          have hps : (PshCat C).comp P.snd pInv = R.incl.map snd :=
            refl_hom_eq_of_comp_unit R _ _
              (((PshCat C).comp_assoc _ _ _).symm.trans
                ((congrArg ((PshCat C).comp P.snd) hp2).trans
                  (((PshCat C).comp_id P.snd).trans
                    ((Equiv.apply_symm_apply (R.adj.homEquiv P.obj B) P.snd).symm.trans
                      (adj_homEquiv_eq R.adj snd)))))
          have heq : (PshCat C).comp pInv (R.incl.map h₁) = (PshCat C).comp pInv (R.incl.map h₂) :=
            P.uniq _ _
              (((PshCat C).comp_assoc _ _ _).trans
                ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₁)) hpf).trans
                  (((R.incl.map_comp fst h₁).symm.trans
                    ((congrArg R.incl.map e1).trans (R.incl.map_comp fst h₂))).trans
                    ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₂)) hpf.symm).trans
                      ((PshCat C).comp_assoc _ _ _).symm))))
              (((PshCat C).comp_assoc _ _ _).trans
                ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₁)) hps).trans
                  (((R.incl.map_comp snd h₁).symm.trans
                    ((congrArg R.incl.map e2).trans (R.incl.map_comp snd h₂))).trans
                    ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₂)) hps.symm).trans
                      ((PshCat C).comp_assoc _ _ _).symm))))
          exact ((PshCat C).id_comp (R.incl.map h₁)).symm.trans
            ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₁)) hp1.symm).trans
              (((PshCat C).comp_assoc _ _ _).symm.trans
                ((congrArg ((PshCat C).comp (adjUnit R.adj P.obj)) heq).trans
                  (((PshCat C).comp_assoc _ _ _).trans
                    ((congrArg (fun k => (PshCat C).comp k (R.incl.map h₂)) hp1).trans
                      ((PshCat C).id_comp (R.incl.map h₂))))))) }
  let fpE : HasFiniteProducts E := ⟨termE, prodE⟩
  -- Exponentials in E via `IsExponentialIdeal`!
  let expE : ∀ A B : E.Obj, Exponential E fpE A B := fun A B => by
    let expP := (PshCC C).exp (R.incl.obj A) (R.incl.obj B)
    let EAB := R.refl.obj expP.obj
    have hex := (refl_inEssentialImage_iff_unitIso R expP.obj).mp (hideal (R.incl.obj A) B)
    let uInv := Classical.choose hex
    have hu1 : (PshCat C).comp (adjUnit R.adj expP.obj) uInv = (PshCat C).id (R.incl.obj EAB) :=
      (Classical.choose_spec hex).1
    have hu2 : (PshCat C).comp uInv (adjUnit R.adj expP.obj) = (PshCat C).id expP.obj :=
      (Classical.choose_spec hex).2
    let PE := PshBinProd C (R.incl.obj EAB) (R.incl.obj A)
    let evalD : (PshCat C).Hom PE.obj (R.incl.obj B) :=
      (PshCat C).comp expP.eval (prodMap (PshCC C).toHasFiniteProducts uInv ((PshCat C).id (R.incl.obj A)))
    let evalE : E.Hom (prodE EAB A).obj B := (R.adj.homEquiv PE.obj B).symm evalD
    -- Helper: for any Z, `R.incl.map (prodE Z A).fst` and `.snd` give canonical iso `i(Z × A) ≅ iZ × iA`
    let curryE : ∀ {Z : E.Obj}, E.Hom (prodE Z A).obj B → E.Hom Z EAB := fun {Z} f =>
      let fP : (PshCat C).Hom (PshBinProd C (R.incl.obj Z) (R.incl.obj A)).obj (R.incl.obj B) :=
        R.adj.homEquiv _ B f
      let cP : (PshCat C).Hom (R.incl.obj Z) expP.obj := expP.curry fP
      E.comp (R.refl.map cP) (reflCounitIso R Z).inv
    refine
      { obj := EAB
        eval := evalE
        curry := curryE
        beta := fun {Z} f => by
          let PZ := PshBinProd C (R.incl.obj Z) (R.incl.obj A)
          apply (R.adj.homEquiv PZ.obj B).injective
          have hmap_lift : (PshCat C).comp (R.incl.map ((prodE EAB A).lift
              (E.comp (curryE f) (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj) =
              (PshCat C).comp (adjUnit R.adj PE.obj)
                (prodMap (PshCC C).toHasFiniteProducts (R.incl.map (curryE f)) ((PshCat C).id (R.incl.obj A))) := by
            have hexE := refl_prod_incl_unitIso R (PshCC C).toHasFiniteProducts EAB A
            let qInv := Classical.choose hexE
            have hq1 := (Classical.choose_spec hexE).1
            have hq2 := (Classical.choose_spec hexE).2
            have hqf : (PshCat C).comp PE.fst qInv = R.incl.map (prodE EAB A).fst :=
              refl_hom_eq_of_comp_unit R _ _
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp PE.fst) hq2).trans
                    (((PshCat C).comp_id PE.fst).trans
                      ((Equiv.apply_symm_apply (R.adj.homEquiv PE.obj EAB) PE.fst).symm.trans
                        (adj_homEquiv_eq R.adj (prodE EAB A).fst)))))
            have hqs : (PshCat C).comp PE.snd qInv = R.incl.map (prodE EAB A).snd :=
              refl_hom_eq_of_comp_unit R _ _
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp PE.snd) hq2).trans
                    (((PshCat C).comp_id PE.snd).trans
                      ((Equiv.apply_symm_apply (R.adj.homEquiv PE.obj A) PE.snd).symm.trans
                        (adj_homEquiv_eq R.adj (prodE EAB A).snd)))))
            have hcmp : (PshCat C).comp qInv
                ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                  (E.comp (curryE f) (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj)) =
                prodMap (PshCC C).toHasFiniteProducts (R.incl.map (curryE f)) ((PshCat C).id (R.incl.obj A)) := by
              have hfst : (PshCat C).comp PE.fst
                  ((PshCat C).comp qInv
                    ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                      (E.comp (curryE f) (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj))) =
                  (PshCat C).comp PE.fst
                    (prodMap (PshCC C).toHasFiniteProducts (R.incl.map (curryE f)) ((PshCat C).id (R.incl.obj A))) :=
                ((PshCat C).comp_assoc _ _ _).trans
                  ((congrArg (fun k => (PshCat C).comp k _) hqf).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj))
                        ((R.incl.map_comp _ _).symm.trans
                          ((congrArg R.incl.map ((prodE EAB A).fst_lift _ _)).trans
                            (R.incl.map_comp _ _)))).trans
                        (((PshCat C).comp_assoc _ _ _).symm.trans
                          ((congrArg ((PshCat C).comp (R.incl.map (curryE f)))
                            ((adj_homEquiv_eq R.adj (prodE Z A).fst).symm.trans
                              (Equiv.apply_symm_apply (R.adj.homEquiv PZ.obj Z) PZ.fst))).trans
                            (PE.fst_lift _ _).symm)))))
              have hsnd : (PshCat C).comp PE.snd
                  ((PshCat C).comp qInv
                    ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                      (E.comp (curryE f) (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj))) =
                  (PshCat C).comp PE.snd
                    (prodMap (PshCC C).toHasFiniteProducts (R.incl.map (curryE f)) ((PshCat C).id (R.incl.obj A))) :=
                ((PshCat C).comp_assoc _ _ _).trans
                  ((congrArg (fun k => (PshCat C).comp k _) hqs).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj))
                        ((R.incl.map_comp _ _).symm.trans
                          (congrArg R.incl.map ((prodE EAB A).snd_lift _ _)))).trans
                        (((adj_homEquiv_eq R.adj (prodE Z A).snd).symm.trans
                          (Equiv.apply_symm_apply (R.adj.homEquiv PZ.obj A) PZ.snd)).trans
                          (((PshCat C).id_comp PZ.snd).symm.trans (PE.snd_lift _ _).symm)))))
              exact PE.uniq _ _ hfst hsnd
            exact ((PshCat C).id_comp _).symm.trans
              ((congrArg (fun k => (PshCat C).comp k _) hq1.symm).trans
                (((PshCat C).comp_assoc _ _ _).symm.trans (congrArg ((PshCat C).comp (adjUnit R.adj PE.obj)) hcmp)))
          have heval : R.adj.homEquiv PZ.obj B
              (E.comp evalE ((prodE EAB A).lift (E.comp (curryE f) (prodE Z A).fst) (prodE Z A).snd)) =
              (PshCat C).comp expP.eval (prodMap (PshCC C).toHasFiniteProducts
                ((PshCat C).comp uInv (R.incl.map (curryE f))) ((PshCat C).id (R.incl.obj A))) :=
            (adj_homEquiv_eq R.adj _).trans
              ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj)) (R.incl.map_comp _ _)).trans
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp (R.incl.map evalE)) hmap_lift).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k _)
                        ((adj_homEquiv_eq R.adj evalE).symm.trans
                          (Equiv.apply_symm_apply (R.adj.homEquiv PE.obj B) evalD))).trans
                        (((PshCat C).comp_assoc _ _ _).symm.trans
                          (congrArg ((PshCat C).comp expP.eval)
                            ((prodMap_comp (PshCC C).toHasFiniteProducts _ _ _ _).trans
                              (congrArg (prodMap (PshCC C).toHasFiniteProducts _) ((PshCat C).id_comp _))))))))))
          rw [heval]
          have huc : (PshCat C).comp uInv (R.incl.map (curryE f)) = expP.curry (R.adj.homEquiv PZ.obj B f) := by
            dsimp [curryE]
            rw [R.incl.map_comp, refl_unit_eq_map_counitInv, adj_unit_nat R.adj,
                (PshCat C).comp_assoc, hu2, (PshCat C).id_comp]
          rw [huc]
          have hbeta := expP.beta (R.adj.homEquiv PZ.obj B f)
          dsimp [prodMap]
          rw [(PshCat C).id_comp]
          exact hbeta
        eta := fun {Z} g => by
          let PZ := PshBinProd C (R.incl.obj Z) (R.incl.obj A)
          apply R.ff.1
          dsimp [curryE]
          rw [R.incl.map_comp, refl_unit_eq_map_counitInv, adj_unit_nat R.adj]
          have hmap_lift : (PshCat C).comp (R.incl.map ((prodE EAB A).lift
              (E.comp g (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj) =
              (PshCat C).comp (adjUnit R.adj PE.obj)
                (prodMap (PshCC C).toHasFiniteProducts (R.incl.map g) ((PshCat C).id (R.incl.obj A))) := by
            have hexE := refl_prod_incl_unitIso R (PshCC C).toHasFiniteProducts EAB A
            let qInv := Classical.choose hexE
            have hq1 := (Classical.choose_spec hexE).1
            have hq2 := (Classical.choose_spec hexE).2
            have hqf : (PshCat C).comp PE.fst qInv = R.incl.map (prodE EAB A).fst :=
              refl_hom_eq_of_comp_unit R _ _
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp PE.fst) hq2).trans
                    (((PshCat C).comp_id PE.fst).trans
                      ((Equiv.apply_symm_apply (R.adj.homEquiv PE.obj EAB) PE.fst).symm.trans
                        (adj_homEquiv_eq R.adj (prodE EAB A).fst)))))
            have hqs : (PshCat C).comp PE.snd qInv = R.incl.map (prodE EAB A).snd :=
              refl_hom_eq_of_comp_unit R _ _
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp PE.snd) hq2).trans
                    (((PshCat C).comp_id PE.snd).trans
                      ((Equiv.apply_symm_apply (R.adj.homEquiv PE.obj A) PE.snd).symm.trans
                        (adj_homEquiv_eq R.adj (prodE EAB A).snd)))))
            have hcmp : (PshCat C).comp qInv
                ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                  (E.comp g (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj)) =
                prodMap (PshCC C).toHasFiniteProducts (R.incl.map g) ((PshCat C).id (R.incl.obj A)) := by
              have hfst : (PshCat C).comp PE.fst
                  ((PshCat C).comp qInv
                    ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                      (E.comp g (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj))) =
                  (PshCat C).comp PE.fst
                    (prodMap (PshCC C).toHasFiniteProducts (R.incl.map g) ((PshCat C).id (R.incl.obj A))) :=
                ((PshCat C).comp_assoc _ _ _).trans
                  ((congrArg (fun k => (PshCat C).comp k _) hqf).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj))
                        ((R.incl.map_comp _ _).symm.trans
                          ((congrArg R.incl.map ((prodE EAB A).fst_lift _ _)).trans
                            (R.incl.map_comp _ _)))).trans
                        (((PshCat C).comp_assoc _ _ _).symm.trans
                          ((congrArg ((PshCat C).comp (R.incl.map g))
                            ((adj_homEquiv_eq R.adj (prodE Z A).fst).symm.trans
                              (Equiv.apply_symm_apply (R.adj.homEquiv PZ.obj Z) PZ.fst))).trans
                            (PE.fst_lift _ _).symm)))))
              have hsnd : (PshCat C).comp PE.snd
                  ((PshCat C).comp qInv
                    ((PshCat C).comp (R.incl.map ((prodE EAB A).lift
                      (E.comp g (prodE Z A).fst) (prodE Z A).snd)) (adjUnit R.adj PZ.obj))) =
                  (PshCat C).comp PE.snd
                    (prodMap (PshCC C).toHasFiniteProducts (R.incl.map g) ((PshCat C).id (R.incl.obj A))) :=
                ((PshCat C).comp_assoc _ _ _).trans
                  ((congrArg (fun k => (PshCat C).comp k _) hqs).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj))
                        ((R.incl.map_comp _ _).symm.trans
                          (congrArg R.incl.map ((prodE EAB A).snd_lift _ _)))).trans
                        (((adj_homEquiv_eq R.adj (prodE Z A).snd).symm.trans
                          (Equiv.apply_symm_apply (R.adj.homEquiv PZ.obj A) PZ.snd)).trans
                          (((PshCat C).id_comp PZ.snd).symm.trans (PE.snd_lift _ _).symm)))))
              exact PE.uniq _ _ hfst hsnd
            exact ((PshCat C).id_comp _).symm.trans
              ((congrArg (fun k => (PshCat C).comp k _) hq1.symm).trans
                (((PshCat C).comp_assoc _ _ _).symm.trans (congrArg ((PshCat C).comp (adjUnit R.adj PE.obj)) hcmp)))
          have heval : R.adj.homEquiv PZ.obj B
              (E.comp evalE ((prodE EAB A).lift (E.comp g (prodE Z A).fst) (prodE Z A).snd)) =
              (PshCat C).comp expP.eval (prodMap (PshCC C).toHasFiniteProducts
                ((PshCat C).comp uInv (R.incl.map g)) ((PshCat C).id (R.incl.obj A))) :=
            (adj_homEquiv_eq R.adj _).trans
              ((congrArg (fun k => (PshCat C).comp k (adjUnit R.adj PZ.obj)) (R.incl.map_comp _ _)).trans
                (((PshCat C).comp_assoc _ _ _).symm.trans
                  ((congrArg ((PshCat C).comp (R.incl.map evalE)) hmap_lift).trans
                    (((PshCat C).comp_assoc _ _ _).trans
                      ((congrArg (fun k => (PshCat C).comp k _)
                        ((adj_homEquiv_eq R.adj evalE).symm.trans
                          (Equiv.apply_symm_apply (R.adj.homEquiv PE.obj B) evalD))).trans
                        (((PshCat C).comp_assoc _ _ _).symm.trans
                          (congrArg ((PshCat C).comp expP.eval)
                            ((prodMap_comp (PshCC C).toHasFiniteProducts _ _ _ _).trans
                              (congrArg (prodMap (PshCC C).toHasFiniteProducts _) ((PshCat C).id_comp _))))))))))
          rw [heval]
          have heta := expP.eta ((PshCat C).comp uInv (R.incl.map g))
          dsimp [prodMap]
          rw [(PshCat C).id_comp]
          rw [heta, (PshCat C).comp_assoc, hu1, (PshCat C).id_comp] }
  exact { term := termE, prod := prodE, exp := expE }

private def yonedaMap (C : SmallCat.{u}) {a b : C.Obj} (f : C.Hom a b) :
    NatTrans (YonedaObj C a) (YonedaObj C b) where
  app := fun _ g => C.comp f g
  nat := fun h g => C.comp_assoc f g h

private def reflSmallDenseSubcat {E : Cat.{u}} {C : SmallCat.{u}}
    (R : ReflectiveSubcat E (PshCat C)) : SmallDenseSubcat E where
  G := C.Obj
  incl := fun c => R.refl.obj (YonedaObj C c)
  dense := by
    -- Yoneda evaluation: Hom_E(L(y c), X) ≃ Nat(y c, i X) ≃ (i X)(c)
    let toPsh : ∀ {X : E.Obj} (c : C.Obj),
        E.Hom (R.refl.obj (YonedaObj C c)) X → (R.incl.obj X).obj c :=
      fun {X} c h => (R.adj.homEquiv (YonedaObj C c) X h).app c (C.id c)
    let ofPsh : ∀ {X : E.Obj} (c : C.Obj),
        (R.incl.obj X).obj c → E.Hom (R.refl.obj (YonedaObj C c)) X :=
      fun {X} c x => (R.adj.homEquiv (YonedaObj C c) X).symm
        ⟨fun d g => (R.incl.obj X).map g x, fun f g => (R.incl.obj X).map_comp g f x⟩
    have hto_of : ∀ {X : E.Obj} (c : C.Obj) (x : (R.incl.obj X).obj c),
        toPsh c (ofPsh c x) = x := fun {X} c x =>
      (congrFun (congrFun (congrArg NatTrans.app
        (Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C c) X) _)) c) (C.id c)).trans
        ((R.incl.obj X).map_id x)
    have hof_to : ∀ {X : E.Obj} (c : C.Obj) (h : E.Hom (R.refl.obj (YonedaObj C c)) X),
        ofPsh c (toPsh c h) = h := fun {X} c h =>
      (R.adj.homEquiv (YonedaObj C c) X).injective
        ((Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C c) X) _).trans
          (natTrans_ext (fun d g =>
            ((R.adj.homEquiv (YonedaObj C c) X h).nat g (C.id c)).symm.trans
              (congrArg ((R.adj.homEquiv (YonedaObj C c) X h).app d) (C.id_comp g)))))
    have hto_comp : ∀ {X Y : E.Obj} (u : E.Hom X Y) (c : C.Obj)
        (h : E.Hom (R.refl.obj (YonedaObj C c)) X),
        toPsh c (E.comp u h) = (R.incl.map u).app c (toPsh c h) :=
      fun u c h => congrFun (congrFun (congrArg NatTrans.app (R.adj.naturality_right u h)) c) (C.id c)
    constructor
    · intro X Y f g hfg
      apply R.ff.1
      apply natTrans_ext
      intro c x
      have h1 := congrFun (congrFun (congrArg NatTrans.app hfg) c) (ofPsh c x)
      have h2 := congrArg (toPsh c) h1
      dsimp [NerveFunctor] at h2
      rw [hto_comp, hto_comp, hto_of] at h2
      exact h2
    · intro X Y α
      -- Build a NatTrans β : i X → i Y from α
      let β : NatTrans (R.incl.obj X) (R.incl.obj Y) :=
        { app := fun c x => toPsh c (α.app c (ofPsh c x))
          nat := fun {a b} f x => by
            let ym := R.refl.map (yonedaMap C f)
            have hof_nat : E.comp (ofPsh b x) ym = ofPsh a ((R.incl.obj X).map f x) := by
              apply (R.adj.homEquiv (YonedaObj C a) X).injective
              have h1 := R.adj.naturality_left (yonedaMap C f) (ofPsh b x)
              have h2 : R.adj.homEquiv (YonedaObj C b) X (ofPsh b x) =
                  ⟨fun d g => (R.incl.obj X).map g x, fun f' g' => (R.incl.obj X).map_comp g' f' x⟩ :=
                Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C b) X) _
              have h3 : R.adj.homEquiv (YonedaObj C a) X (ofPsh a ((R.incl.obj X).map f x)) =
                  ⟨fun d g => (R.incl.obj X).map g ((R.incl.obj X).map f x),
                   fun f' g' => (R.incl.obj X).map_comp g' f' ((R.incl.obj X).map f x)⟩ :=
                Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C a) X) _
              exact h1.trans
                ((congrArg (fun τ => (PshCat C).comp τ (yonedaMap C f)) h2).trans
                  ((natTrans_ext (fun d g => (R.incl.obj X).map_comp f g x)).trans h3.symm))
            have hnat := α.nat ym (ofPsh b x)
            dsimp [NerveFunctor, FullSubcat] at hnat
            rw [hof_nat] at hnat
            have hnl := congrFun (congrFun (congrArg NatTrans.app
              (R.adj.naturality_left (yonedaMap C f) (α.app b (ofPsh b x)))) a) (C.id a)
            have hn := (R.adj.homEquiv (YonedaObj C b) Y (α.app b (ofPsh b x))).nat f (C.id b)
            exact (congrArg (toPsh a) hnat).trans
              (hnl.trans
                ((congrArg ((R.adj.homEquiv (YonedaObj C b) Y (α.app b (ofPsh b x))).app a)
                  ((C.comp_id f).trans (C.id_comp f).symm)).trans hn)) }
      rcases R.ff.2 β with ⟨u, hu⟩
      refine ⟨u, natTrans_ext (fun c h => ?_)⟩
      have hmid : toPsh c (E.comp u h) = toPsh c (α.app c h) :=
        (hto_comp u c h).trans
          ((congrFun (congrFun (congrArg NatTrans.app hu) c) (toPsh c h)).trans
            (congrArg (fun k => toPsh c (α.app c k)) (hof_to c h)))
      exact (hof_to c (E.comp u h)).symm.trans ((congrArg (ofPsh c) hmid).trans (hof_to c (α.app c h)))

-- ============================================================================
-- Section 5: Part 2 Backward Direction (Complete + Cocomplete + CCC + Dense → Reflective Exp Ideal)
-- ============================================================================

private def interp {E : Cat.{u}} (fp : HasFiniteProducts E) {G : Type u} (incl : G → E.Obj) :
    List G → E.Obj
  | [] => fp.term.obj
  | g :: gs => (fp.prod (incl g) (interp fp incl gs)).obj

private def prodTermLeftIso {E : Cat.{u}} (fp : HasFiniteProducts E) (X : E.Obj) :
    Iso E (fp.prod fp.term.obj X).obj X where
  hom := (fp.prod fp.term.obj X).snd
  inv := (fp.prod fp.term.obj X).lift (fp.term.toTerm X) (E.id X)
  hom_inv := (fp.prod fp.term.obj X).snd_lift _ _
  inv_hom := by
    apply (fp.prod fp.term.obj X).uniq
    · rw [E.comp_assoc, (fp.prod fp.term.obj X).fst_lift, E.comp_id]; exact fp.term.uniq _ _
    · rw [E.comp_assoc, (fp.prod fp.term.obj X).snd_lift, E.id_comp, E.comp_id]

private def prodTermRightIso {E : Cat.{u}} (fp : HasFiniteProducts E) (X : E.Obj) :
    Iso E (fp.prod X fp.term.obj).obj X where
  hom := (fp.prod X fp.term.obj).fst
  inv := (fp.prod X fp.term.obj).lift (E.id X) (fp.term.toTerm X)
  hom_inv := (fp.prod X fp.term.obj).fst_lift _ _
  inv_hom := by
    apply (fp.prod X fp.term.obj).uniq
    · rw [E.comp_assoc, (fp.prod X fp.term.obj).fst_lift, E.id_comp, E.comp_id]
    · rw [E.comp_assoc, (fp.prod X fp.term.obj).snd_lift, E.comp_id]; exact fp.term.uniq _ _

private def prodAssocIso {E : Cat.{u}} (fp : HasFiniteProducts E) (X Y Z : E.Obj) :
    Iso E (fp.prod X (fp.prod Y Z).obj).obj (fp.prod (fp.prod X Y).obj Z).obj where
  hom := (fp.prod (fp.prod X Y).obj Z).lift
    ((fp.prod X Y).lift (fp.prod X _).fst (E.comp (fp.prod Y Z).fst (fp.prod X _).snd))
    (E.comp (fp.prod Y Z).snd (fp.prod X _).snd)
  inv := (fp.prod X (fp.prod Y Z).obj).lift
    (E.comp (fp.prod X Y).fst (fp.prod _ Z).fst)
    ((fp.prod Y Z).lift (E.comp (fp.prod X Y).snd (fp.prod _ Z).fst) (fp.prod _ Z).snd)
  hom_inv := by
    apply (fp.prod (fp.prod X Y).obj Z).uniq
    · apply (fp.prod X Y).uniq
      · rw [E.comp_assoc (fp.prod _ Z).fst, (fp.prod _ Z).fst_lift,
            E.comp_assoc (fp.prod X Y).fst, (fp.prod X Y).fst_lift,
            (fp.prod X _).fst_lift, E.comp_id]
      · rw [E.comp_assoc (fp.prod _ Z).fst, (fp.prod _ Z).fst_lift,
            E.comp_assoc (fp.prod X Y).snd, (fp.prod X Y).snd_lift,
            ← E.comp_assoc (fp.prod Y Z).fst, (fp.prod X _).snd_lift,
            (fp.prod Y Z).fst_lift, E.comp_id]
    · rw [E.comp_assoc, (fp.prod _ Z).snd_lift, ← E.comp_assoc (fp.prod Y Z).snd,
          (fp.prod X _).snd_lift, (fp.prod Y Z).snd_lift, E.comp_id]
  inv_hom := by
    apply (fp.prod X (fp.prod Y Z).obj).uniq
    · rw [E.comp_assoc, (fp.prod X _).fst_lift, ← E.comp_assoc (fp.prod X Y).fst,
          (fp.prod _ Z).fst_lift, (fp.prod X Y).fst_lift, E.comp_id]
    · apply (fp.prod Y Z).uniq
      · rw [E.comp_assoc (fp.prod X _).snd, (fp.prod X _).snd_lift,
            E.comp_assoc (fp.prod Y Z).fst, (fp.prod Y Z).fst_lift,
            ← E.comp_assoc (fp.prod X Y).snd, (fp.prod _ Z).fst_lift,
            (fp.prod X Y).snd_lift, E.comp_id]
      · rw [E.comp_assoc (fp.prod X _).snd, (fp.prod X _).snd_lift,
            E.comp_assoc (fp.prod Y Z).snd, (fp.prod Y Z).snd_lift,
            (fp.prod _ Z).snd_lift, E.comp_id]

private def prodIsoCongr {E : Cat.{u}} (fp : HasFiniteProducts E) {X X' Y Y' : E.Obj}
    (e1 : Iso E X X') (e2 : Iso E Y Y') : Iso E (fp.prod X Y).obj (fp.prod X' Y').obj where
  hom := prodMap fp e1.hom e2.hom
  inv := prodMap fp e1.inv e2.inv
  hom_inv := by rw [prodMap_comp, e1.hom_inv, e2.hom_inv, prodMap_id]
  inv_hom := by rw [prodMap_comp, e1.inv_hom, e2.inv_hom, prodMap_id]

private def interpAppendIso {E : Cat.{u}} (fp : HasFiniteProducts E) {G : Type u}
    (incl : G → E.Obj) : ∀ (ys xs : List G),
    Iso E (interp fp incl (ys ++ xs)) (fp.prod (interp fp incl ys) (interp fp incl xs)).obj
  | [], xs => isoSymm (prodTermLeftIso fp (interp fp incl xs))
  | g :: gs, xs =>
    isoTrans
      (prodIsoCongr fp (isoRefl E (incl g)) (interpAppendIso fp incl gs xs))
      (prodAssocIso fp (incl g) (interp fp incl gs) (interp fp incl xs))

private theorem interp_dense {E : Cat.{u}} (fp : HasFiniteProducts E) (D : SmallDenseSubcat E) :
    IsFullyFaithful (NerveFunctor E (interp fp D.incl)) := by
  let incl' := interp fp D.incl
  let C' := FullSubcat E incl'
  let sgIso : ∀ g : D.G, Iso E (incl' [g]) (D.incl g) :=
    fun g => prodTermRightIso fp (D.incl g)
  constructor
  · intro X Y f g hfg
    apply D.dense.1
    apply natTrans_ext
    intro a u
    have h1 := congrFun (congrFun (congrArg NatTrans.app hfg) [a]) (E.comp u (sgIso a).hom)
    dsimp [NerveFunctor] at h1
    have h2 := congrArg (fun k => E.comp k (sgIso a).inv) h1
    have hkill : ∀ (k : E.Hom X Y), E.comp (E.comp k (E.comp u (sgIso a).hom)) (sgIso a).inv = E.comp k u := fun k =>
      (E.comp_assoc k (E.comp u (sgIso a).hom) (sgIso a).inv).symm.trans
        (congrArg (E.comp k)
          ((E.comp_assoc u (sgIso a).hom (sgIso a).inv).symm.trans
            ((congrArg (E.comp u) (sgIso a).hom_inv).trans (E.comp_id u))))
    exact (hkill f).symm.trans (h2.trans (hkill g))
  · intro X Y α
    -- Restrict α to singletons to get a NatTrans on NerveFunctor E D.incl
    let α0 : NatTrans ((NerveFunctor E D.incl).obj X) ((NerveFunctor E D.incl).obj Y) :=
      { app := fun a u => E.comp (α.app [a] (E.comp u (sgIso a).hom)) (sgIso a).inv
        nat := fun {a b} f u => by
          let f' : C'.Hom [a] [b] := E.comp (sgIso b).inv (E.comp f (sgIso a).hom)
          have hnat := α.nat f' (E.comp u (sgIso b).hom)
          have h1 : E.comp (E.comp u (sgIso b).hom) f' = E.comp (E.comp u f) (sgIso a).hom :=
            (E.comp_assoc (E.comp u (sgIso b).hom) (sgIso b).inv (E.comp f (sgIso a).hom)).trans
              ((congrArg (fun k => E.comp k (E.comp f (sgIso a).hom))
                ((E.comp_assoc u (sgIso b).hom (sgIso b).inv).symm.trans
                  ((congrArg (E.comp u) (sgIso b).hom_inv).trans (E.comp_id u)))).trans
                (E.comp_assoc u f (sgIso a).hom))
          have h2 : E.comp f' (sgIso a).inv = E.comp (sgIso b).inv f :=
            (E.comp_assoc (sgIso b).inv (E.comp f (sgIso a).hom) (sgIso a).inv).symm.trans
              (congrArg (E.comp (sgIso b).inv)
                ((E.comp_assoc f (sgIso a).hom (sgIso a).inv).symm.trans
                  ((congrArg (E.comp f) (sgIso a).hom_inv).trans (E.comp_id f))))
          exact (congrArg (fun k => E.comp (α.app [a] k) (sgIso a).inv) h1.symm).trans
            ((congrArg (fun k => E.comp k (sgIso a).inv) hnat).trans
              ((E.comp_assoc _ _ _).symm.trans
                ((congrArg (E.comp _) h2).trans (E.comp_assoc _ _ _)))) }
    rcases D.dense.2 α0 with ⟨v, hv⟩
    refine ⟨v, natTrans_ext (fun xs u => ?_)⟩
    dsimp [NerveFunctor]
    -- Show `E.comp v u = α.app xs u` using faithfulness of `NerveFunctor E D.incl`
    apply D.dense.1
    apply natTrans_ext
    intro a w
    dsimp [NerveFunctor]
    let w' : C'.Hom [a] xs := E.comp w (sgIso a).hom
    have hnat := α.nat w' u
    dsimp [NerveFunctor, FullSubcat] at hnat
    have hv_a := congrFun (congrFun (congrArg NatTrans.app hv) a) (E.comp u w)
    dsimp [NerveFunctor, α0] at hv_a
    have h2 : E.comp u w' = E.comp (E.comp u w) (sgIso a).hom := E.comp_assoc u w (sgIso a).hom
    have h3 : E.comp w' (sgIso a).inv = w :=
      (E.comp_assoc w (sgIso a).hom (sgIso a).inv).symm.trans
        ((congrArg (E.comp w) (sgIso a).hom_inv).trans (E.comp_id w))
    exact (E.comp_assoc v u w).symm.trans
      (hv_a.trans
        ((congrArg (fun k => E.comp (α.app [a] k) (sgIso a).inv) h2.symm).trans
          ((congrArg (fun k => E.comp k (sgIso a).inv) hnat).trans
            ((E.comp_assoc _ _ _).symm.trans (congrArg (E.comp _) h3)))))

-- Category of elements `∫ P` for a presheaf `P : PshObj C`
private def elCat {C : SmallCat.{u}} (P : PshObj C) : SmallCat.{u} where
  Obj := Σ c : C.Obj, P.obj c
  Hom := fun p q => { f : C.Hom p.1 q.1 // P.map f q.2 = p.2 }
  id := fun p => ⟨C.id p.1, P.map_id p.2⟩
  comp := fun g f => ⟨C.comp g.1 f.1, by rw [P.map_comp, g.2, f.2]⟩
  id_comp := fun f => Subtype.ext (C.id_comp f.1)
  comp_id := fun f => Subtype.ext (C.comp_id f.1)
  comp_assoc := fun h g f => Subtype.ext (C.comp_assoc h.1 g.1 f.1)

private def opSmallCat (J : SmallCat.{u}) : SmallCat.{u} where
  Obj := J.Obj
  Hom := fun a b => J.Hom b a
  id := J.id
  comp := fun g f => J.comp f g
  id_comp := fun f => J.comp_id f
  comp_id := fun f => J.id_comp f
  comp_assoc := fun h g f => (J.comp_assoc f g h).symm

private def elDiag {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (P : PshObj (FullSubcat E incl)) : Diagram (elCat P) E where
  obj := fun p => incl p.1
  map := fun f => f.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem nerveLeftAdjointMap_comm {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (colimE : HasSmallColimits E) {P Q : PshObj (FullSubcat E incl)} (α : NatTrans P Q)
    {a b : (elCat P).Obj} (f : (elCat P).Hom a b) :
    E.comp ((colimE (elCat Q) (elDiag incl Q)).inj ⟨b.1, α.app b.1 b.2⟩) ((elDiag incl P).map f) =
      (colimE (elCat Q) (elDiag incl Q)).inj ⟨a.1, α.app a.1 a.2⟩ := by
  have hf : Q.map f.1 (α.app b.1 b.2) = α.app a.1 a.2 := by
    rw [← α.nat f.1 b.2, f.2]
  exact (colimE (elCat Q) (elDiag incl Q)).comm
    (⟨f.1, hf⟩ : (elCat Q).Hom ⟨a.1, α.app a.1 a.2⟩ ⟨b.1, α.app b.1 b.2⟩)

private def nerveLeftAdjointMap {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (colimE : HasSmallColimits E) {P Q : PshObj (FullSubcat E incl)} (α : NatTrans P Q) :
    E.Hom (colimE (elCat P) (elDiag incl P)).apex (colimE (elCat Q) (elDiag incl Q)).apex :=
  (colimE (elCat P) (elDiag incl P)).desc (colimE (elCat Q) (elDiag incl Q)).apex
    (fun p => (colimE (elCat Q) (elDiag incl Q)).inj ⟨p.1, α.app p.1 p.2⟩)
    (nerveLeftAdjointMap_comm incl colimE α)

private theorem nerveLeftAdjointMap_inj {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (colimE : HasSmallColimits E) {P Q : PshObj (FullSubcat E incl)} (α : NatTrans P Q)
    (p : (elCat P).Obj) :
    E.comp (nerveLeftAdjointMap incl colimE α) ((colimE (elCat P) (elDiag incl P)).inj p) =
      (colimE (elCat Q) (elDiag incl Q)).inj ⟨p.1, α.app p.1 p.2⟩ :=
  (colimE (elCat P) (elDiag incl P)).desc_inj (colimE (elCat Q) (elDiag incl Q)).apex
    (fun p => (colimE (elCat Q) (elDiag incl Q)).inj ⟨p.1, α.app p.1 p.2⟩)
    (nerveLeftAdjointMap_comm incl colimE α) p

private def nerveLeftAdjoint {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (colimE : HasSmallColimits E) : Functor (PshCat (FullSubcat E incl)) E where
  obj := fun P => (colimE (elCat P) (elDiag incl P)).apex
  map := fun α => nerveLeftAdjointMap incl colimE α
  map_id := fun P => by
    let colP := colimE (elCat P) (elDiag incl P)
    apply colP.uniq
    intro p
    exact (nerveLeftAdjointMap_inj incl colimE ((PshCat (FullSubcat E incl)).id P) p).trans (E.id_comp _).symm
  map_comp := fun {P Q R} β α => by
    let colP := colimE (elCat P) (elDiag incl P)
    apply colP.uniq
    intro p
    exact (nerveLeftAdjointMap_inj incl colimE ((PshCat (FullSubcat E incl)).comp β α) p).trans
      ((nerveLeftAdjointMap_inj incl colimE β ⟨p.1, α.app p.1 p.2⟩).symm.trans
        ((congrArg (E.comp (nerveLeftAdjointMap incl colimE β))
          (nerveLeftAdjointMap_inj incl colimE α p).symm).trans (E.comp_assoc _ _ _)))

private def nerveAdjunction {E : Cat.{u}} {G : Type u} (incl : G → E.Obj)
    (colimE : HasSmallColimits E) :
    Adjunction (nerveLeftAdjoint incl colimE) (NerveFunctor E incl) := by
  let C := FullSubcat E incl
  let L := nerveLeftAdjoint incl colimE
  let R := NerveFunctor E incl
  refine
    { homEquiv := fun P Y =>
        let colP := colimE (elCat P) (elDiag incl P)
        { toFun := fun g =>
            { app := fun c x => E.comp g (colP.inj ⟨c, x⟩)
              nat := fun {a b} f x => by
                exact (congrArg (E.comp g)
                  (colP.comm (⟨f, rfl⟩ : (elCat P).Hom ⟨a, P.map f x⟩ ⟨b, x⟩)).symm).trans
                  (E.comp_assoc g (colP.inj ⟨b, x⟩) f) }
          invFun := fun α =>
            colP.desc Y (fun p => α.app p.1 p.2) (fun {a b} f => by
              have hn := α.nat f.1 b.2
              dsimp [R, NerveFunctor] at hn
              rw [f.2] at hn
              exact hn.symm)
          left_inv := fun g => by
            apply colP.uniq
            intro p; exact colP.desc_inj _ _ _ p
          right_inv := fun α => natTrans_ext (fun c x => colP.desc_inj _ _ _ ⟨c, x⟩) }
      naturality_left := fun {P P' Y} f g => natTrans_ext (fun c x =>
        (E.comp_assoc g (nerveLeftAdjointMap incl colimE f) ((colimE (elCat P') (elDiag incl P')).inj ⟨c, x⟩)).symm.trans
          (congrArg (E.comp g) (nerveLeftAdjointMap_inj incl colimE f ⟨c, x⟩)))
      naturality_right := fun {P Y Y'} h g => natTrans_ext (fun c x =>
        (E.comp_assoc h g ((colimE (elCat P) (elDiag incl P)).inj ⟨c, x⟩)).symm) }

-- Backward direction of Part 2: prove `IsExponentialIdeal` for `nerveAdjunction` on `interp`!
private theorem complete_cocomplete_ccc_dense_to_reflective_exp_ideal (E : Cat.{u})
    (limE : HasSmallLimits E) (colimE : HasSmallColimits E)
    (ccE : CartesianClosed E) (denseE : SmallDenseSubcat E) :
    ∃ (C : SmallCat.{u}) (R : ReflectiveSubcat E (PshCat C)),
      PreservesFiniteProducts R.refl (PshCC C).toHasFiniteProducts := by
  let incl' := interp ccE.toHasFiniteProducts denseE.incl
  let C := FullSubcat E incl'
  let reflSub : ReflectiveSubcat E (PshCat C) :=
    { incl := NerveFunctor E incl'
      refl := nerveLeftAdjoint incl' colimE
      adj := nerveAdjunction incl' colimE
      ff := interp_dense ccE.toHasFiniteProducts denseE }
  refine ⟨C, reflSub, (day_reflection_theorem (PshCat C) E (PshCC C) reflSub).mpr ?_⟩
  intro (P : PshObj C) Y
  -- Diagram `D_exp : (elCat P)^op → E` sending `⟨xs, a⟩ ↦ Y^(incl' xs)`
  let D_exp : Diagram (opSmallCat (elCat P)) E :=
    { obj := fun p => (ccE.exp (incl' p.1) Y).obj
      map := fun {q p} f =>
        (ccE.exp (incl' p.1) Y).curry
          (E.comp (ccE.exp (incl' q.1) Y).eval
            (prodMap ccE.toHasFiniteProducts (E.id (ccE.exp (incl' q.1) Y).obj) f.1))
      map_id := fun p => curry_uncurry ccE (E.id (ccE.exp (incl' p.1) Y).obj)
      map_comp := fun {r q p} g f => by
        dsimp [opSmallCat, elCat]
        rw [curry_comp]
        congr 1
        have hbeta : E.comp (ccE.exp (incl' q.1) Y).eval
            (prodMap ccE.toHasFiniteProducts
              ((ccE.exp (incl' q.1) Y).curry
                (E.comp (ccE.exp (incl' r.1) Y).eval
                  (prodMap ccE.toHasFiniteProducts (E.id _) f.1)))
              (E.id (incl' q.1))) =
            E.comp (ccE.exp (incl' r.1) Y).eval
              (prodMap ccE.toHasFiniteProducts (E.id _) f.1) := uncurry_curry ccE _
        have hstep : E.comp (ccE.exp (incl' q.1) Y).eval
            (E.comp (prodMap ccE.toHasFiniteProducts (E.id _) g.1)
              (prodMap ccE.toHasFiniteProducts
                ((ccE.exp (incl' q.1) Y).curry
                  (E.comp (ccE.exp (incl' r.1) Y).eval
                    (prodMap ccE.toHasFiniteProducts (E.id _) f.1)))
                (E.id (incl' p.1)))) =
            E.comp (ccE.exp (incl' r.1) Y).eval
              (prodMap ccE.toHasFiniteProducts (E.id _) (E.comp f.1 g.1)) := by
          let c := (ccE.exp (incl' q.1) Y).curry
            (E.comp (ccE.exp (incl' r.1) Y).eval
              (prodMap ccE.toHasFiniteProducts (E.id _) f.1))
          have h1 : E.comp (prodMap ccE.toHasFiniteProducts (E.id _) g.1)
              (prodMap ccE.toHasFiniteProducts c (E.id (incl' p.1))) =
              prodMap ccE.toHasFiniteProducts c g.1 :=
            (prodMap_comp ccE.toHasFiniteProducts (E.id _) g.1 c (E.id (incl' p.1))).trans
              (congr (congrArg (prodMap ccE.toHasFiniteProducts) (E.id_comp c)) (E.comp_id g.1))
          have h2 : prodMap ccE.toHasFiniteProducts c g.1 =
              E.comp (prodMap ccE.toHasFiniteProducts c (E.id (incl' q.1)))
                (prodMap ccE.toHasFiniteProducts (E.id _) g.1) :=
            ((prodMap_comp ccE.toHasFiniteProducts c (E.id (incl' q.1)) (E.id _) g.1).trans
              (congr (congrArg (prodMap ccE.toHasFiniteProducts) (E.comp_id c)) (E.id_comp g.1))).symm
          have h3 : E.comp (ccE.exp (incl' q.1) Y).eval
              (E.comp (prodMap ccE.toHasFiniteProducts c (E.id (incl' q.1)))
                (prodMap ccE.toHasFiniteProducts (E.id _) g.1)) =
              E.comp (E.comp (ccE.exp (incl' r.1) Y).eval
                (prodMap ccE.toHasFiniteProducts (E.id _) f.1))
                (prodMap ccE.toHasFiniteProducts (E.id _) g.1) :=
            (E.comp_assoc _ _ _).trans (congrArg (fun k => E.comp k _) hbeta)
          have h4 : E.comp (E.comp (ccE.exp (incl' r.1) Y).eval
                (prodMap ccE.toHasFiniteProducts (E.id _) f.1))
                (prodMap ccE.toHasFiniteProducts (E.id _) g.1) =
              E.comp (ccE.exp (incl' r.1) Y).eval
                (prodMap ccE.toHasFiniteProducts (E.id _) (E.comp f.1 g.1)) :=
            (E.comp_assoc _ _ _).symm.trans (congrArg (E.comp _)
              ((prodMap_comp _ _ _ _ _).trans (congrArg (fun k => prodMap _ k _) (E.id_comp _))))
          exact (congrArg (E.comp _) (h1.trans h2)).trans (h3.trans h4)
        exact hstep.symm.trans (E.comp_assoc _ _ _) }
  let limQ := limE (opSmallCat (elCat P)) D_exp
  let Q := limQ.apex
  let app : C.Obj → C.Obj → C.Obj := @List.append denseE.G
  refine ⟨Q, ⟨?_⟩⟩
  -- Build Iso in PshCat C between `reflSub.incl.obj Q` and `PshExpObj C P (reflSub.incl.obj Y)`
  let toExp : NatTrans (reflSub.incl.obj Q) (PshExpObj C P (reflSub.incl.obj Y)) :=
    { app := fun ys u =>
        { app := fun zs gb =>
            let up : E.Hom (ccE.prod (incl' ys) (incl' zs)).obj Y :=
              uncurry ccE (E.comp (limQ.proj ⟨zs, gb.2⟩) u)
            E.comp up ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs)))
          nat := fun {ws zs} h gb => by
            dsimp [PshProdObj, YonedaObj, reflSub, NerveFunctor]
            have hcone : E.comp (D_exp.map (⟨h, rfl⟩ : (opSmallCat (elCat P)).Hom ⟨zs, gb.2⟩ ⟨ws, P.map h gb.2⟩))
                (limQ.proj ⟨zs, gb.2⟩) = limQ.proj ⟨ws, P.map h gb.2⟩ :=
              limQ.comm (a := ⟨zs, gb.2⟩) (b := ⟨ws, P.map h gb.2⟩) ⟨h, rfl⟩
            have hstep1 : E.comp (limQ.proj ⟨ws, P.map h gb.2⟩) u =
                E.comp (D_exp.map (⟨h, rfl⟩ : (opSmallCat (elCat P)).Hom ⟨zs, gb.2⟩ ⟨ws, P.map h gb.2⟩))
                  (E.comp (limQ.proj ⟨zs, gb.2⟩) u) :=
              (congrArg (fun k => E.comp k u) hcone.symm).trans (E.comp_assoc _ _ _).symm
            have hstep2 : uncurry ccE (E.comp (limQ.proj ⟨ws, P.map h gb.2⟩) u) =
                E.comp (ccE.exp (incl' zs) Y).eval
                  (prodMap ccE.toHasFiniteProducts (E.comp (limQ.proj ⟨zs, gb.2⟩) u) h) :=
              (congrArg (uncurry ccE) hstep1).trans
                ((uncurry_comp ccE _ _).trans
                  ((congrArg (fun k => E.comp k _) (uncurry_curry ccE _)).trans
                    ((E.comp_assoc _ _ _).symm.trans
                      (congrArg (E.comp (ccE.exp (incl' zs) Y).eval)
                        ((prodMap_comp ccE.toHasFiniteProducts _ _ _ _).trans
                          (congr (congrArg (prodMap ccE.toHasFiniteProducts) (E.id_comp _)) (E.comp_id h)))))))
            have h1 : E.comp (prodMap ccE.toHasFiniteProducts (E.comp (limQ.proj ⟨zs, gb.2⟩) u) h)
                ((ccE.prod (incl' ys) (incl' ws)).lift (C.comp gb.1 h) (E.id (incl' ws))) =
                E.comp (prodMap ccE.toHasFiniteProducts (E.comp (limQ.proj ⟨zs, gb.2⟩) u) (E.id (incl' zs)))
                  (E.comp ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs))) h) := by
              let P0 := ccE.prod (D_exp.obj ⟨zs, gb.2⟩) (incl' zs)
              let Pw := ccE.prod (incl' ys) (incl' ws)
              let Pz := ccE.prod (incl' ys) (incl' zs)
              let q_u := E.comp (limQ.proj ⟨zs, gb.2⟩) u
              have hfstL : E.comp P0.fst (E.comp (prodMap ccE.toHasFiniteProducts q_u h) (Pw.lift (C.comp gb.1 h) (E.id (incl' ws)))) =
                  E.comp q_u (E.comp gb.1 h) :=
                (E.comp_assoc _ _ _).trans
                  ((congrArg (fun k => E.comp k _) (P0.fst_lift _ _)).trans
                    ((E.comp_assoc _ _ _).symm.trans
                      (congrArg (E.comp q_u) (Pw.fst_lift _ _))))
              have hfstR : E.comp P0.fst (E.comp (prodMap ccE.toHasFiniteProducts q_u (E.id (incl' zs))) (E.comp (Pz.lift gb.1 (E.id (incl' zs))) h)) =
                  E.comp q_u (E.comp gb.1 h) :=
                (E.comp_assoc _ _ _).trans
                  ((congrArg (fun k => E.comp k _) (P0.fst_lift _ _)).trans
                    ((E.comp_assoc _ _ _).symm.trans
                      (congrArg (E.comp q_u)
                        ((E.comp_assoc _ _ _).trans
                          (congrArg (fun k => E.comp k h) (Pz.fst_lift _ _))))))
              have hsndL : E.comp P0.snd (E.comp (prodMap ccE.toHasFiniteProducts q_u h) (Pw.lift (C.comp gb.1 h) (E.id (incl' ws)))) = h :=
                (E.comp_assoc _ _ _).trans
                  ((congrArg (fun k => E.comp k _) (P0.snd_lift _ _)).trans
                    ((E.comp_assoc _ _ _).symm.trans
                      ((congrArg (E.comp h) (Pw.snd_lift _ _)).trans (E.comp_id h))))
              have hsndR : E.comp P0.snd (E.comp (prodMap ccE.toHasFiniteProducts q_u (E.id (incl' zs))) (E.comp (Pz.lift gb.1 (E.id (incl' zs))) h)) = h :=
                (E.comp_assoc _ _ _).trans
                  ((congrArg (fun k => E.comp k _) (P0.snd_lift _ _)).trans
                    ((congrArg (fun k => E.comp k _) (E.id_comp _)).trans
                      ((E.comp_assoc _ _ _).trans
                        ((congrArg (fun k => E.comp k h) (Pz.snd_lift _ _)).trans (E.id_comp h)))))
              exact P0.uniq _ _ (hfstL.trans hfstR.symm) (hsndL.trans hsndR.symm)
            exact (congrArg (fun k => E.comp k _) hstep2).trans
              ((E.comp_assoc _ _ _).symm.trans
                ((congrArg (E.comp _) h1).trans
                  ((E.comp_assoc _ _ _).trans (E.comp_assoc _ _ _)))) }
      nat := fun {ys' ys} f u => natTrans_ext (fun zs gb => by
        have hstep : E.comp (uncurry ccE (E.comp (limQ.proj ⟨zs, gb.2⟩) (E.comp u f)))
            ((ccE.prod (incl' ys') (incl' zs)).lift gb.1 (E.id (incl' zs))) =
            E.comp (uncurry ccE (E.comp (limQ.proj ⟨zs, gb.2⟩) u))
              (E.comp (prodMap ccE.toHasFiniteProducts f (E.id (incl' zs)))
                ((ccE.prod (incl' ys') (incl' zs)).lift gb.1 (E.id (incl' zs)))) :=
          (congrArg (fun k => E.comp k ((ccE.prod (incl' ys') (incl' zs)).lift gb.1 (E.id (incl' zs))))
            ((congrArg (uncurry ccE) (E.comp_assoc (limQ.proj ⟨zs, gb.2⟩) u f)).trans
              (uncurry_comp ccE (E.comp (limQ.proj ⟨zs, gb.2⟩) u) f))).trans
            (E.comp_assoc _ _ _).symm
        have hlift : E.comp (prodMap ccE.toHasFiniteProducts f (E.id (incl' zs)))
            ((ccE.prod (incl' ys') (incl' zs)).lift gb.1 (E.id (incl' zs))) =
            (ccE.prod (incl' ys) (incl' zs)).lift (C.comp f gb.1) (E.id (incl' zs)) := by
          apply (ccE.prod (incl' ys) (incl' zs)).uniq
          · dsimp [prodMap]
            exact (E.comp_assoc _ _ _).trans
              ((congrArg (fun k => E.comp k _) ((ccE.prod _ _).fst_lift _ _)).trans
                ((E.comp_assoc _ _ _).symm.trans
                  ((congrArg (E.comp f) ((ccE.prod _ _).fst_lift _ _)).trans
                    ((ccE.prod _ _).fst_lift _ _).symm)))
          · dsimp [prodMap]
            exact (E.comp_assoc _ _ _).trans
              ((congrArg (fun k => E.comp k _) ((ccE.prod _ _).snd_lift _ _)).trans
                ((E.comp_assoc _ _ _).symm.trans
                  ((congrArg (E.comp _) ((ccE.prod _ _).snd_lift _ _)).trans
                    ((E.id_comp _).trans ((ccE.prod _ _).snd_lift _ _).symm))))
        exact hstep.trans (congrArg (E.comp _) hlift)) }
  let ofExpApp : ∀ (ys : C.Obj), (PshExpObj C P (reflSub.incl.obj Y)).obj ys → (reflSub.incl.obj Q).obj ys :=
    fun ys τ =>
        limQ.lift (incl' ys)
          (fun p =>
            let e := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys p.1
            let p1 : C.Hom (app ys p.1) ys := E.comp (ccE.prod (incl' ys) (incl' p.1)).fst e.hom
            let p2 : C.Hom (app ys p.1) p.1 := E.comp (ccE.prod (incl' ys) (incl' p.1)).snd e.hom
            (ccE.exp (incl' p.1) Y).curry (E.comp (τ.app (app ys p.1) (p1, P.map p2 p.2)) e.inv))
          (fun {q p} f => by
            dsimp [D_exp, opSmallCat, C, FullSubcat] at ys q p f ⊢
            let eq := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys q.1
            let ep := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys p.1
            let p1q : C.Hom (app ys q.1) ys := E.comp (ccE.prod (incl' ys) (incl' q.1)).fst eq.hom
            let p2q : C.Hom (app ys q.1) q.1 := E.comp (ccE.prod (incl' ys) (incl' q.1)).snd eq.hom
            let p1p : C.Hom (app ys p.1) ys := E.comp (ccE.prod (incl' ys) (incl' p.1)).fst ep.hom
            let p2p : C.Hom (app ys p.1) p.1 := E.comp (ccE.prod (incl' ys) (incl' p.1)).snd ep.hom
            let k : C.Hom (app ys p.1) (app ys q.1) :=
              E.comp eq.inv (E.comp (prodMap ccE.toHasFiniteProducts (E.id (incl' ys)) f.1) ep.hom)
            have hk1 : E.comp p1q k = p1p := by
              dsimp [p1q, p1p, k]
              rw [E.comp_assoc, E.comp_assoc,
                  ← E.comp_assoc (ccE.prod (incl' ys) (incl' q.1)).fst eq.hom eq.inv,
                  eq.hom_inv, E.comp_id]
              dsimp [prodMap]
              rw [(ccE.prod (incl' ys) (incl' q.1)).fst_lift, E.id_comp]
            have hk2 : E.comp p2q k = E.comp f.1 p2p := by
              dsimp [p2q, p2p, k]
              rw [E.comp_assoc, E.comp_assoc,
                  ← E.comp_assoc (ccE.prod (incl' ys) (incl' q.1)).snd eq.hom eq.inv,
                  eq.hom_inv, E.comp_id]
              dsimp [prodMap]
              rw [(ccE.prod (incl' ys) (incl' q.1)).snd_lift, ← E.comp_assoc]
            rw [curry_comp]
            congr 1
            rw [← E.comp_assoc, prodMap_comp, E.id_comp, E.comp_id]
            have hfact : prodMap ccE.toHasFiniteProducts
                ((ccE.exp (incl' q.1) Y).curry (E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) eq.inv)) f.1 =
                E.comp (prodMap ccE.toHasFiniteProducts
                  ((ccE.exp (incl' q.1) Y).curry (E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) eq.inv))
                  (E.id (incl' q.1)))
                  (prodMap ccE.toHasFiniteProducts (E.id (incl' ys)) f.1) := by
              rw [prodMap_comp, E.comp_id, E.id_comp]
            change E.comp (ccE.exp (incl' q.1) Y).eval
              (prodMap ccE.toHasFiniteProducts
                ((ccE.exp (incl' q.1) Y).curry (E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) eq.inv)) f.1) =
              E.comp (τ.app (app ys p.1) (p1p, P.map p2p p.2)) ep.inv
            rw [hfact, E.comp_assoc]
            have huc : E.comp (ccE.exp (incl' q.1) Y).eval
                (prodMap ccE.toHasFiniteProducts
                  ((ccE.exp (incl' q.1) Y).curry (E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) eq.inv))
                  (E.id (incl' q.1))) =
                E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) eq.inv := uncurry_curry ccE _
            rw [huc]
            have hnat := τ.nat k (p1q, P.map p2q q.2)
            have harg : ((C.comp p1q k, P.map k (P.map p2q q.2)) :
                (PshProdObj (YonedaObj C ys) P).obj (app ys p.1)) = (p1p, P.map p2p p.2) :=
              Prod.ext hk1 ((P.map_comp p2q k q.2).symm.trans
                ((congrArg (fun m => P.map m q.2) hk2).trans
                  ((P.map_comp f.1 p2p q.2).trans (congrArg (P.map p2p) f.2))))
            have hnat' : τ.app (app ys p.1) (p1p, P.map p2p p.2) =
                E.comp (τ.app (app ys q.1) (p1q, P.map p2q q.2)) k :=
              (congrArg (τ.app (app ys p.1)) harg.symm).trans hnat
            have hke : E.comp eq.inv (prodMap ccE.toHasFiniteProducts (E.id (incl' ys)) f.1) =
                E.comp k ep.inv := by
              dsimp [k]
              rw [← E.comp_assoc, ← E.comp_assoc, ep.hom_inv, E.comp_id]
            exact (E.comp_assoc _ _ _).symm.trans
              ((congrArg (E.comp _) hke).trans
                ((E.comp_assoc _ _ _).trans (congrArg (fun u => E.comp u ep.inv) hnat'.symm))))
  let ofExp : NatTrans (PshExpObj C P (reflSub.incl.obj Y)) (reflSub.incl.obj Q) :=
    { app := ofExpApp
      nat := fun {ys' ys} f τ => by
        apply limQ.uniq
        intro p
        let e := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys p.1
        let e' := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys' p.1
        let p1 : C.Hom (app ys p.1) ys := E.comp (ccE.prod (incl' ys) (incl' p.1)).fst e.hom
        let p2 : C.Hom (app ys p.1) p.1 := E.comp (ccE.prod (incl' ys) (incl' p.1)).snd e.hom
        let p1' : C.Hom (app ys' p.1) ys' := E.comp (ccE.prod (incl' ys') (incl' p.1)).fst e'.hom
        let p2' : C.Hom (app ys' p.1) p.1 := E.comp (ccE.prod (incl' ys') (incl' p.1)).snd e'.hom
        have hL : E.comp (limQ.proj p) (ofExpApp ys' ((PshExpObj C P (reflSub.incl.obj Y)).map f τ)) =
            (ccE.exp (incl' p.1) Y).curry (E.comp (τ.app (app ys' p.1) (C.comp f p1', P.map p2' p.2)) e'.inv) :=
          limQ.proj_lift (incl' ys') _ _ p
        have hR : E.comp (limQ.proj p) (E.comp (ofExpApp ys τ) f) =
            (ccE.exp (incl' p.1) Y).curry
              (E.comp (E.comp (τ.app (app ys p.1) (p1, P.map p2 p.2)) e.inv)
                (prodMap ccE.toHasFiniteProducts f (E.id (incl' p.1)))) :=
          (E.comp_assoc (limQ.proj p) _ f).trans
            ((congrArg (fun u => E.comp u f) (limQ.proj_lift (incl' ys) _ _ p)).trans (curry_comp ccE _ f))
        refine hL.trans (Eq.trans (congrArg (ccE.exp (incl' p.1) Y).curry ?_) hR.symm)
        let k : C.Hom (app ys' p.1) (app ys p.1) :=
          E.comp e.inv (E.comp (prodMap ccE.toHasFiniteProducts f (E.id (incl' p.1))) e'.hom)
        have hk1 : E.comp p1 k = E.comp f p1' := by
          dsimp [p1, p1', k]
          rw [E.comp_assoc, E.comp_assoc,
              ← E.comp_assoc (ccE.prod (incl' ys) (incl' p.1)).fst e.hom e.inv,
              e.hom_inv, E.comp_id]
          dsimp [prodMap]
          rw [(ccE.prod (incl' ys) (incl' p.1)).fst_lift]
          exact (E.comp_assoc _ _ _).symm
        have hk2 : E.comp p2 k = p2' := by
          dsimp [p2, p2', k]
          rw [E.comp_assoc, E.comp_assoc,
              ← E.comp_assoc (ccE.prod (incl' ys) (incl' p.1)).snd e.hom e.inv,
              e.hom_inv, E.comp_id]
          dsimp [prodMap]
          rw [(ccE.prod (incl' ys) (incl' p.1)).snd_lift, E.id_comp]
        have hnat := τ.nat k (p1, P.map p2 p.2)
        have harg : ((C.comp p1 k, P.map k (P.map p2 p.2)) :
            (PshProdObj (YonedaObj C ys) P).obj (app ys' p.1)) = (C.comp f p1', P.map p2' p.2) :=
          Prod.ext hk1 ((P.map_comp p2 k p.2).symm.trans (congrArg (fun m => P.map m p.2) hk2))
        have hnat' : τ.app (app ys' p.1) (C.comp f p1', P.map p2' p.2) =
            E.comp (τ.app (app ys p.1) (p1, P.map p2 p.2)) k :=
          (congrArg (τ.app (app ys' p.1)) harg.symm).trans hnat
        have hke : E.comp e.inv (prodMap ccE.toHasFiniteProducts f (E.id (incl' p.1))) =
            E.comp k e'.inv := by
          dsimp [k]
          rw [← E.comp_assoc, ← E.comp_assoc, e'.hom_inv, E.comp_id]
        exact ((E.comp_assoc _ _ _).symm.trans
          ((congrArg (E.comp _) hke).trans
            ((E.comp_assoc _ _ _).trans (congrArg (fun u => E.comp u e'.inv) hnat'.symm)))).symm }
  refine
    { hom := toExp
      inv := ofExp
      hom_inv := natTrans_ext (fun ys τ => natTrans_ext (fun zs gb => by
        let e := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys zs
        let p1 : C.Hom (app ys zs) ys := E.comp (ccE.prod (incl' ys) (incl' zs)).fst e.hom
        let p2 : C.Hom (app ys zs) zs := E.comp (ccE.prod (incl' ys) (incl' zs)).snd e.hom
        let m : C.Hom zs (app ys zs) :=
          E.comp e.inv ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs)))
        have hproj : E.comp (limQ.proj ⟨zs, gb.2⟩) (ofExp.app ys τ) =
            (ccE.exp (incl' zs) Y).curry (E.comp (τ.app (app ys zs) (p1, P.map p2 gb.2)) e.inv) :=
          limQ.proj_lift (incl' ys) _ _ ⟨zs, gb.2⟩
        have hstep1 : (((PshCat C).comp toExp ofExp).app ys τ).app zs gb =
            E.comp (E.comp (τ.app (app ys zs) (p1, P.map p2 gb.2)) e.inv)
              ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs))) := by
          change E.comp (uncurry ccE (E.comp (limQ.proj ⟨zs, gb.2⟩) (ofExp.app ys τ)))
            ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs))) = _
          exact congrArg (fun u => E.comp u ((ccE.prod (incl' ys) (incl' zs)).lift gb.1 (E.id (incl' zs))))
            ((congrArg (uncurry ccE) hproj).trans (uncurry_curry ccE _))
        have hm1 : E.comp p1 m = gb.1 := by
          dsimp [p1, m]
          rw [E.comp_assoc, ← E.comp_assoc (ccE.prod (incl' ys) (incl' zs)).fst e.hom e.inv,
              e.hom_inv, E.comp_id]
          exact (ccE.prod (incl' ys) (incl' zs)).fst_lift gb.1 (E.id (incl' zs))
        have hm2 : E.comp p2 m = E.id (incl' zs) := by
          dsimp [p2, m]
          rw [E.comp_assoc, ← E.comp_assoc (ccE.prod (incl' ys) (incl' zs)).snd e.hom e.inv,
              e.hom_inv, E.comp_id]
          exact (ccE.prod (incl' ys) (incl' zs)).snd_lift gb.1 (E.id (incl' zs))
        have hnat := τ.nat m (p1, P.map p2 gb.2)
        have harg : ((C.comp p1 m, P.map m (P.map p2 gb.2)) :
            (PshProdObj (YonedaObj C ys) P).obj zs) = gb :=
          Prod.ext hm1 ((P.map_comp p2 m gb.2).symm.trans
            ((congrArg (fun k => P.map k gb.2) hm2).trans (P.map_id gb.2)))
        have hnat' : τ.app zs gb = E.comp (τ.app (app ys zs) (p1, P.map p2 gb.2)) m :=
          (congrArg (τ.app zs) harg.symm).trans hnat
        exact hstep1.trans ((E.comp_assoc _ _ _).symm.trans hnat'.symm)))
      inv_hom := natTrans_ext (fun ys u => by
        apply limQ.uniq
        intro p
        let e := interpAppendIso ccE.toHasFiniteProducts denseE.incl ys p.1
        let p1 : C.Hom (app ys p.1) ys := E.comp (ccE.prod (incl' ys) (incl' p.1)).fst e.hom
        let p2 : C.Hom (app ys p.1) p.1 := E.comp (ccE.prod (incl' ys) (incl' p.1)).snd e.hom
        let P0 := ccE.prod (ccE.exp (incl' p.1) Y).obj (incl' p.1)
        let Pa := ccE.prod (incl' ys) (incl' (app ys p.1))
        let Pp := ccE.prod (incl' ys) (incl' p.1)
        let qu := E.comp (limQ.proj p) u
        have hproj : E.comp (limQ.proj p) (ofExpApp ys (toExp.app ys u)) =
            (ccE.exp (incl' p.1) Y).curry
              (E.comp (E.comp (uncurry ccE (E.comp (limQ.proj ⟨app ys p.1, P.map p2 p.2⟩) u))
                (Pa.lift p1 (E.id (incl' (app ys p.1))))) e.inv) :=
          limQ.proj_lift (incl' ys) _ _ p
        have hcone : E.comp (D_exp.map (⟨p2, rfl⟩ : (opSmallCat (elCat P)).Hom p ⟨app ys p.1, P.map p2 p.2⟩))
            (limQ.proj p) = limQ.proj ⟨app ys p.1, P.map p2 p.2⟩ :=
          limQ.comm (a := p) (b := ⟨app ys p.1, P.map p2 p.2⟩) ⟨p2, rfl⟩
        have hstep1 : E.comp (limQ.proj ⟨app ys p.1, P.map p2 p.2⟩) u =
            E.comp (D_exp.map (⟨p2, rfl⟩ : (opSmallCat (elCat P)).Hom p ⟨app ys p.1, P.map p2 p.2⟩)) qu :=
          (congrArg (fun k => E.comp k u) hcone.symm).trans (E.comp_assoc _ _ _).symm
        have hstep2 : uncurry ccE (E.comp (limQ.proj ⟨app ys p.1, P.map p2 p.2⟩) u) =
            E.comp (ccE.exp (incl' p.1) Y).eval (prodMap ccE.toHasFiniteProducts qu p2) :=
          (congrArg (uncurry ccE) hstep1).trans
            ((uncurry_comp ccE _ _).trans
              ((congrArg (fun k => E.comp k _) (uncurry_curry ccE _)).trans
                ((E.comp_assoc _ _ _).symm.trans
                  (congrArg (E.comp (ccE.exp (incl' p.1) Y).eval)
                    ((prodMap_comp ccE.toHasFiniteProducts _ _ _ _).trans
                      (congr (congrArg (prodMap ccE.toHasFiniteProducts) (E.id_comp _)) (E.comp_id p2)))))))
        have hfstL : E.comp P0.fst
            (E.comp (prodMap ccE.toHasFiniteProducts qu p2) (E.comp (Pa.lift p1 (E.id (incl' (app ys p.1)))) e.inv)) =
            E.comp qu Pp.fst :=
          (E.comp_assoc _ _ _).trans
            ((congrArg (fun k => E.comp k _) (P0.fst_lift _ _)).trans
              ((E.comp_assoc _ _ _).symm.trans
                (congrArg (E.comp qu)
                  ((E.comp_assoc _ _ _).trans
                    ((congrArg (fun k => E.comp k e.inv) (Pa.fst_lift _ _)).trans
                      ((E.comp_assoc Pp.fst e.hom e.inv).symm.trans
                        ((congrArg (E.comp Pp.fst) e.hom_inv).trans (E.comp_id Pp.fst))))))))
        have hfstR : E.comp P0.fst (prodMap ccE.toHasFiniteProducts qu (E.id (incl' p.1))) =
            E.comp qu Pp.fst := P0.fst_lift _ _
        have hsndL : E.comp P0.snd
            (E.comp (prodMap ccE.toHasFiniteProducts qu p2) (E.comp (Pa.lift p1 (E.id (incl' (app ys p.1)))) e.inv)) =
            Pp.snd :=
          (E.comp_assoc _ _ _).trans
            ((congrArg (fun k => E.comp k _) (P0.snd_lift _ _)).trans
              ((E.comp_assoc _ _ _).symm.trans
                ((congrArg (E.comp p2)
                  ((E.comp_assoc _ _ _).trans
                    ((congrArg (fun k => E.comp k e.inv) (Pa.snd_lift _ _)).trans (E.id_comp e.inv)))).trans
                  ((E.comp_assoc Pp.snd e.hom e.inv).symm.trans
                    ((congrArg (E.comp Pp.snd) e.hom_inv).trans (E.comp_id Pp.snd))))))
        have hsndR : E.comp P0.snd (prodMap ccE.toHasFiniteProducts qu (E.id (incl' p.1))) =
            Pp.snd := (P0.snd_lift _ _).trans (E.id_comp Pp.snd)
        have h1 : E.comp (prodMap ccE.toHasFiniteProducts qu p2)
            (E.comp (Pa.lift p1 (E.id (incl' (app ys p.1)))) e.inv) =
            prodMap ccE.toHasFiniteProducts qu (E.id (incl' p.1)) :=
          P0.uniq _ _ (hfstL.trans hfstR.symm) (hsndL.trans hsndR.symm)
        have hinner : E.comp (E.comp (uncurry ccE (E.comp (limQ.proj ⟨app ys p.1, P.map p2 p.2⟩) u))
            (Pa.lift p1 (E.id (incl' (app ys p.1))))) e.inv = uncurry ccE qu :=
          (E.comp_assoc _ _ _).symm.trans
            ((congrArg (fun k => E.comp k _) hstep2).trans
              ((E.comp_assoc _ _ _).symm.trans (congrArg (E.comp (ccE.exp (incl' p.1) Y).eval) h1)))
        exact hproj.trans ((congrArg (ccE.exp (incl' p.1) Y).curry hinner).trans (curry_uncurry ccE qu))) }

-- ============================================================================
-- Section 6: Parts 3 & 4 — Non-degenerate Positive & Negative Witnesses
-- ============================================================================

private theorem part3_positive_witness :
    ∃ R : ReflectiveSubcat SetCat.{0} (PshCat ArrowSmallCat),
      PreservesFiniteProducts R.refl (PshCC ArrowSmallCat).toHasFiniteProducts ∧
      IsExponentialIdeal R (PshCC ArrowSmallCat) := by
  let incl : Functor SetCat.{0} (PshCat ArrowSmallCat) :=
    { obj := fun X => ⟨fun _ => X, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
      map := fun f => ⟨fun _ x => f x, fun _ _ => rfl⟩
      map_id := fun _ => natTrans_ext (fun _ _ => rfl)
      map_comp := fun _ _ => natTrans_ext (fun _ _ => rfl) }
  let refl : Functor (PshCat ArrowSmallCat) SetCat.{0} :=
    { obj := fun P => P.obj false
      map := fun α => α.app false
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let arr01 : ArrowSmallCat.Hom false true := ⟨Or.inl rfl⟩
  let adj : Adjunction refl incl :=
    { homEquiv := fun P X =>
        { toFun := fun u =>
            { app := fun b => match b with
                | false => u
                | true => fun x => u (P.map arr01 x)
              nat := fun {a b} f x => by
                cases a <;> cases b
                · exact congrArg u (P.map_id x)
                · rfl
                · exact False.elim (by simpa [ArrowSmallCat] using f.down)
                · exact congrArg (fun z => u (P.map arr01 z)) (P.map_id x) }
          invFun := fun α => α.app false
          left_inv := fun _ => rfl
          right_inv := fun α => natTrans_ext (fun b x => by
            cases b
            · rfl
            · exact α.nat arr01 x) }
      naturality_left := fun {P P' X} f g => natTrans_ext (fun b x => by
        cases b
        · rfl
        · exact congrArg g (f.nat arr01 x))
      naturality_right := fun _ _ => natTrans_ext (fun b x => by
        cases b <;> rfl) }
  let ff : IsFullyFaithful incl :=
    ⟨fun f g h => funext (fun x => congrFun (congrFun (congrArg NatTrans.app h) false) x),
     fun α => ⟨α.app false, natTrans_ext (fun b x => by
       cases b
       · rfl
       · exact α.nat arr01 x)⟩⟩
  let R : ReflectiveSubcat SetCat.{0} (PshCat ArrowSmallCat) := ⟨incl, refl, adj, ff⟩
  have hfp : PreservesFiniteProducts R.refl (PshCC ArrowSmallCat).toHasFiniteProducts := by
    refine ⟨fun Z => ⟨fun _ => PUnit.unit, fun f => funext fun _ => rfl⟩, ?_⟩
    intro P Q Z f g
    refine ⟨fun z => (f z, g z), ⟨rfl, rfl⟩, fun h' h1 h2 => funext fun z => ?_⟩
    exact Prod.ext (congrFun h1 z) (congrFun h2 z)
  exact ⟨R, hfp, (day_reflection_theorem (PshCat ArrowSmallCat) SetCat.{0} (PshCC ArrowSmallCat) R).mp hfp⟩

private def z2Rel (P : PshObj Z2SmallCat) (x y : P.obj PUnit.unit) : Prop :=
  P.map (a := PUnit.unit) (b := PUnit.unit) true x = y

private theorem part4_negative_witness :
    ∃ R : ReflectiveSubcat SetCat.{0} (PshCat Z2SmallCat),
      ¬ PreservesFiniteProducts R.refl (PshCC Z2SmallCat).toHasFiniteProducts ∧
      ¬ IsExponentialIdeal R (PshCC Z2SmallCat) := by
  let incl : Functor SetCat.{0} (PshCat Z2SmallCat) :=
    { obj := fun X => ⟨fun _ => X, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
      map := fun f => ⟨fun _ x => f x, fun _ _ => rfl⟩
      map_id := fun _ => natTrans_ext (fun _ _ => rfl)
      map_comp := fun _ _ => natTrans_ext (fun _ _ => rfl) }
  let refl : Functor (PshCat Z2SmallCat) SetCat.{0} :=
    { obj := fun P => Quot (z2Rel P)
      map := fun {P Q} α => Quot.lift (fun x => Quot.mk (z2Rel Q) (α.app PUnit.unit x))
        (fun x y hxy => by
          apply Quot.sound
          have h1 : Q.map true (α.app PUnit.unit x) = α.app PUnit.unit (P.map true x) :=
            (α.nat true x).symm
          exact h1.trans (congrArg (α.app PUnit.unit) hxy))
      map_id := fun P => funext (fun q => Quot.inductionOn q (fun _ => rfl))
      map_comp := fun β α => funext (fun q => Quot.inductionOn q (fun _ => rfl)) }
  let adj : Adjunction refl incl :=
    { homEquiv := fun P X =>
        { toFun := fun u =>
            { app := fun c => match c with
                | PUnit.unit => fun x => u (Quot.mk (z2Rel P) x)
              nat := fun {a b} f x => by
                cases a; cases b
                cases f
                · exact congrArg (fun z => u (Quot.mk (z2Rel P) z)) (P.map_id x)
                · have hq : Quot.mk (z2Rel P) x = Quot.mk (z2Rel P) (P.map true x) :=
                    Quot.sound (rfl : z2Rel P x (P.map true x))
                  exact congrArg u hq.symm }
          invFun := fun α => Quot.lift (α.app PUnit.unit) (fun x y hxy =>
            (α.nat true x).symm.trans (congrArg (α.app PUnit.unit) hxy))
          left_inv := fun u => funext (fun q => Quot.inductionOn q (fun _ => rfl))
          right_inv := fun α => natTrans_ext (fun c x => by cases c; rfl) }
      naturality_left := fun _ _ => natTrans_ext (fun c x => by cases c; rfl)
      naturality_right := fun _ _ => natTrans_ext (fun c x => by cases c; rfl) }
  let ff : IsFullyFaithful incl :=
    ⟨fun f g h => funext (fun x => congrFun (congrFun (congrArg NatTrans.app h) PUnit.unit) x),
     fun α => ⟨α.app PUnit.unit, natTrans_ext (fun c x => by cases c; rfl)⟩⟩
  let R : ReflectiveSubcat SetCat.{0} (PshCat Z2SmallCat) := ⟨incl, refl, adj, ff⟩
  have hnot_fp : ¬ PreservesFiniteProducts R.refl (PshCC Z2SmallCat).toHasFiniteProducts := by
    intro ⟨_, hbp⟩
    let G := YonedaObj Z2SmallCat PUnit.unit
    have hG_sub : ∀ a b : refl.obj G, a = b := by
      intro a b
      refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
      cases x <;> cases y
      · rfl
      · exact @Quot.sound _ (z2Rel G) false true rfl
      · exact (@Quot.sound _ (z2Rel G) false true rfl).symm
      · rfl
    let GG := PshProdObj G G
    let invar : refl.obj GG → Bool := Quot.lift (fun xy => xor xy.1 xy.2) (fun xy zw h => by
      dsimp [z2Rel, GG, PshProdObj, G, YonedaObj, Z2SmallCat] at h
      rw [← h]
      cases xy.1 <;> cases xy.2 <;> rfl)
    have hne : Quot.mk (z2Rel GG) (false, false) ≠ Quot.mk (z2Rel GG) (false, true) := by
      intro heq
      have h1 := congrArg invar heq
      exact Bool.false_ne_true h1
    let c1 : PUnit → refl.obj GG := fun _ => Quot.mk (z2Rel GG) (false, false)
    let c2 : PUnit → refl.obj GG := fun _ => Quot.mk (z2Rel GG) (false, true)
    rcases hbp G G PUnit (fun _ => Quot.mk (z2Rel G) false) (fun _ => Quot.mk (z2Rel G) false) with
      ⟨h0, _, huniq⟩
    have hc1 : c1 = h0 := huniq c1 (funext fun _ => hG_sub _ _) (funext fun _ => hG_sub _ _)
    have hc2 : c2 = h0 := huniq c2 (funext fun _ => hG_sub _ _) (funext fun _ => hG_sub _ _)
    exact hne (congrFun (hc1.trans hc2.symm) PUnit.unit)
  have hnot_ideal : ¬ IsExponentialIdeal R (PshCC Z2SmallCat) := fun hi =>
    hnot_fp ((day_reflection_theorem (PshCat Z2SmallCat) SetCat.{0} (PshCC Z2SmallCat) R).mpr hi)
  exact ⟨R, hnot_fp, hnot_ideal⟩

end OMA_mo_106302_Proof

open OMA.S_mo_106302 OMA_mo_106302_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_106302.main := by
  refine ⟨day_reflection_theorem, ?_, part3_positive_witness, part4_negative_witness⟩
  intro E
  constructor
  · rintro ⟨C, R, hfp⟩
    exact ⟨⟨reflHasSmallLimits R, reflHasSmallColimits R, reflCartesianClosed R hfp,
            reflSmallDenseSubcat R⟩⟩
  · rintro ⟨⟨limE, colimE, ccE, denseE⟩⟩
    exact complete_cocomplete_ccc_dense_to_reflective_exp_ideal E limE colimE ccE denseE
