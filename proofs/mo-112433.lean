import OMAStatements.S_mo_112433

namespace OMA.S_mo_112433

universe u

/-! ## Part 1: General Criteria & Bousfield Duality -/

private lemma comp_zeroHom {C : TriCat.{u}} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zeroHom Y Z) = C.zeroHom X Z := by
  unfold TriCat.zeroHom
  rw [← C.comp_assoc, C.toZero_unique (C.comp f (C.toZero Y))]

private lemma zeroHom_comp {C : TriCat.{u}} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zeroHom X Y) g = C.zeroHom X Z := by
  unfold TriCat.zeroHom
  rw [C.comp_assoc, C.fromZero_unique (C.comp (C.fromZero Y) g)]

private lemma unshiftMap_faithful {C : TriCat.{u}} {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.unshiftMap f = C.unshiftMap g) : f = g := by
  have h1 := congrArg (fun u => C.comp (C.shiftUnshiftInv X) (C.comp (C.shiftMap u) (C.shiftUnshiftHom Y))) h
  rw [C.shiftUnshift_nat f, C.shiftUnshift_nat g, ← C.comp_assoc, ← C.comp_assoc,
      C.shiftUnshift_inv_hom X, C.id_comp, C.id_comp] at h1
  exact h1

private lemma shiftMap_faithful {C : TriCat.{u}} {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.shiftMap f = C.shiftMap g) : f = g := by
  have h1 := congrArg (fun u => C.comp (C.unshiftShiftInv X) (C.comp (C.unshiftMap u) (C.unshiftShiftHom Y))) h
  rw [C.unshiftShift_nat f, C.unshiftShift_nat g, ← C.comp_assoc, ← C.comp_assoc,
      C.unshiftShift_inv_hom X, C.id_comp, C.id_comp] at h1
  exact h1

private def shift_zero_iso (C : TriCat.{u}) : Iso C.toPreCat (C.shift C.zero) C.zero where
  hom := C.toZero (C.shift C.zero)
  inv := C.fromZero (C.shift C.zero)
  hom_inv := by
    apply unshiftMap_faithful
    have h1 : C.comp (C.unshiftMap (C.comp (C.toZero (C.shift C.zero)) (C.fromZero (C.shift C.zero))))
        (C.unshiftShiftHom C.zero) = C.toZero (C.unshift (C.shift C.zero)) := C.toZero_unique _
    have h2 : C.comp (C.unshiftMap (C.id (C.shift C.zero))) (C.unshiftShiftHom C.zero) =
        C.toZero (C.unshift (C.shift C.zero)) := C.toZero_unique _
    have h3 : C.comp (C.unshiftMap (C.comp (C.toZero (C.shift C.zero)) (C.fromZero (C.shift C.zero))))
        (C.unshiftShiftHom C.zero) =
        C.comp (C.unshiftMap (C.id (C.shift C.zero))) (C.unshiftShiftHom C.zero) := h1.trans h2.symm
    have h4 := congrArg (fun u => C.comp u (C.unshiftShiftInv C.zero)) h3
    rw [C.comp_assoc, C.comp_assoc, C.unshiftShift_hom_inv C.zero, C.comp_id, C.comp_id] at h4
    exact h4
  inv_hom := (C.toZero_unique _).trans (C.toZero_unique _).symm

private def unshift_zero_iso (C : TriCat.{u}) : Iso C.toPreCat (C.unshift C.zero) C.zero where
  hom := C.toZero (C.unshift C.zero)
  inv := C.fromZero (C.unshift C.zero)
  hom_inv := by
    apply shiftMap_faithful
    have h1 : C.comp (C.shiftMap (C.comp (C.toZero (C.unshift C.zero)) (C.fromZero (C.unshift C.zero))))
        (C.shiftUnshiftHom C.zero) = C.toZero (C.shift (C.unshift C.zero)) := C.toZero_unique _
    have h2 : C.comp (C.shiftMap (C.id (C.unshift C.zero))) (C.shiftUnshiftHom C.zero) =
        C.toZero (C.shift (C.unshift C.zero)) := C.toZero_unique _
    have h3 := congrArg (fun u => C.comp u (C.shiftUnshiftInv C.zero)) (h1.trans h2.symm)
    rw [C.comp_assoc, C.comp_assoc, C.shiftUnshift_hom_inv C.zero, C.comp_id, C.comp_id] at h3
    exact h3
  inv_hom := (C.toZero_unique _).trans (C.toZero_unique _).symm

private lemma shiftMap_zeroHom' {C : TriCat.{u}} (X Y : C.Obj) :
    C.shiftMap (C.zeroHom X Y) = C.zeroHom (C.shift X) (C.shift Y) := by
  unfold TriCat.zeroHom
  rw [C.shiftMap_comp]
  have e := shift_zero_iso C
  calc C.comp (C.shiftMap (C.toZero X)) (C.shiftMap (C.fromZero Y))
      = C.comp (C.shiftMap (C.toZero X)) (C.comp (C.id (C.shift C.zero)) (C.shiftMap (C.fromZero Y))) := by
        rw [C.id_comp]
    _ = C.comp (C.shiftMap (C.toZero X)) (C.comp (C.comp e.hom e.inv) (C.shiftMap (C.fromZero Y))) := by
        rw [e.hom_inv]
    _ = C.comp (C.comp (C.shiftMap (C.toZero X)) e.hom) (C.comp e.inv (C.shiftMap (C.fromZero Y))) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.toZero (C.shift X)) (C.fromZero (C.shift Y)) := by
        rw [C.toZero_unique (C.comp (C.shiftMap (C.toZero X)) e.hom),
            C.fromZero_unique (C.comp e.inv (C.shiftMap (C.fromZero Y)))]

private lemma unshiftMap_zeroHom {C : TriCat.{u}} (X Y : C.Obj) :
    C.unshiftMap (C.zeroHom X Y) = C.zeroHom (C.unshift X) (C.unshift Y) := by
  unfold TriCat.zeroHom
  rw [C.unshiftMap_comp]
  have e := unshift_zero_iso C
  calc C.comp (C.unshiftMap (C.toZero X)) (C.unshiftMap (C.fromZero Y))
      = C.comp (C.unshiftMap (C.toZero X)) (C.comp (C.id (C.unshift C.zero)) (C.unshiftMap (C.fromZero Y))) := by
        rw [C.id_comp]
    _ = C.comp (C.unshiftMap (C.toZero X)) (C.comp (C.comp e.hom e.inv) (C.unshiftMap (C.fromZero Y))) := by
        rw [e.hom_inv]
    _ = C.comp (C.comp (C.unshiftMap (C.toZero X)) e.hom) (C.comp e.inv (C.unshiftMap (C.fromZero Y))) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.toZero (C.unshift X)) (C.fromZero (C.unshift Y)) := by
        rw [C.toZero_unique (C.comp (C.unshiftMap (C.toZero X)) e.hom),
            C.fromZero_unique (C.comp e.inv (C.unshiftMap (C.fromZero Y)))]

/-- Part 1a: Coreflective + triangulated implies localizing. -/
private lemma part1a (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type)
    (htri : IsTriSubcat C D) (hcoref : IsCoreflective C D) :
    IsLocalizing C D I := by
  refine ⟨htri, ?_⟩
  obtain ⟨R⟩ := hcoref
  intro F P hF
  let g : (i : I) → C.Hom (F i) (R.obj P.obj) := fun i => R.lift (hF i) (P.inj i)
  let u : C.Hom P.obj (R.obj P.obj) := P.desc g
  have hu_counit : C.comp u (R.counit P.obj) = C.id P.obj := by
    apply P.uniq
    intro i
    rw [← C.comp_assoc, P.fac g i, R.lift_fac (hF i) (P.inj i), C.comp_id]
  have hcounit_u : C.comp (R.counit P.obj) u = C.id (R.obj P.obj) := by
    apply R.lift_uniq (R.mem_obj P.obj)
    rw [C.comp_assoc, hu_counit, C.comp_id, C.id_comp]
  exact D.replete ⟨R.counit P.obj, u, hcounit_u, hu_counit⟩ (R.mem_obj P.obj)

/-- Part 1b: Exact + reflective => colocalizing, and ker(L) = ^⊥ D is always localizing. -/
private lemma part1b (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type)
    (htri : IsTriSubcat C D) :
    IsColocalizing C D I ∧
    (∀ X : C.Obj, C.IsZero (L.obj X) ↔ (LeftOrthogonal C D).mem X) ∧
    IsLocalizing C (LeftOrthogonal C D) I := by
  refine ⟨⟨htri, ?_⟩, ?_, ?_⟩
  · -- ClosedUnderProds C D I
    intro F P hF
    let g : (i : I) → C.Hom (L.obj P.obj) (F i) := fun i => L.extend (hF i) (P.proj i)
    let u : C.Hom (L.obj P.obj) P.obj := P.lift g
    have hunit_u : C.comp (L.unit P.obj) u = C.id P.obj := by
      apply P.uniq
      intro i
      rw [C.comp_assoc, P.fac g i, L.extend_fac (hF i) (P.proj i), C.id_comp]
    have hu_unit : C.comp u (L.unit P.obj) = C.id (L.obj P.obj) := by
      apply L.extend_uniq (L.mem_obj P.obj)
      rw [← C.comp_assoc, hunit_u, C.id_comp, C.comp_id]
    exact D.replete ⟨u, L.unit P.obj, hu_unit, hunit_u⟩ (L.mem_obj P.obj)
  · -- C.IsZero (L.obj X) ↔ (LeftOrthogonal C D).mem X
    intro X
    constructor
    · rintro ⟨e⟩ Y hY f
      have hf : f = C.comp (L.unit X) (L.extend hY f) := (L.extend_fac hY f).symm
      rw [hf, ← C.id_comp (L.extend hY f), ← e.hom_inv, C.comp_assoc]
      have h1 : C.comp (C.comp (L.unit X) e.hom) (C.comp e.inv (L.extend hY f)) =
          C.zeroHom X Y := by
        unfold TriCat.zeroHom
        rw [C.toZero_unique (C.comp (L.unit X) e.hom),
            C.fromZero_unique (C.comp e.inv (L.extend hY f))]
      rw [← C.comp_assoc (L.unit X) e.hom _]
      exact h1
    · intro hX
      have hunit : L.unit X = C.zeroHom X (L.obj X) := hX (L.obj X) (L.mem_obj X) (L.unit X)
      have hid : C.id (L.obj X) = C.zeroHom (L.obj X) (L.obj X) := by
        apply L.extend_uniq (L.mem_obj X)
        rw [C.comp_id, comp_zeroHom, hunit]
      exact ⟨⟨C.toZero (L.obj X), C.fromZero (L.obj X), hid.symm, (C.toZero_unique _).trans (C.toZero_unique _).symm⟩⟩
  · -- IsLocalizing C (LeftOrthogonal C D) I
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · -- C.zero ∈ ^⊥ D
      intro Y _ f
      unfold TriCat.zeroHom
      rw [← C.toZero_unique (C.id C.zero), C.id_comp, C.fromZero_unique f]
    · -- shift X ∈ ^⊥ D
      intro X hX Y hY f
      have h1 : C.comp (C.unshiftShiftInv X) (C.unshiftMap f) = C.zeroHom X (C.unshift Y) :=
        hX (C.unshift Y) (htri.2.2.1 Y hY) _
      have h2 : C.unshiftMap f = C.zeroHom (C.unshift (C.shift X)) (C.unshift Y) := by
        have h3 := congrArg (C.comp (C.unshiftShiftHom X)) h1
        rw [← C.comp_assoc, C.unshiftShift_hom_inv X, C.id_comp, comp_zeroHom] at h3
        exact h3
      apply unshiftMap_faithful
      rw [h2, unshiftMap_zeroHom]
    · -- unshift X ∈ ^⊥ D
      intro X hX Y hY f
      have h1 : C.comp (C.shiftUnshiftInv X) (C.shiftMap f) = C.zeroHom X (C.shift Y) :=
        hX (C.shift Y) (htri.2.1 Y hY) _
      have h2 : C.shiftMap f = C.zeroHom (C.shift (C.unshift X)) (C.shift Y) := by
        have h3 := congrArg (C.comp (C.shiftUnshiftHom X)) h1
        rw [← C.comp_assoc, C.shiftUnshift_hom_inv X, C.id_comp, comp_zeroHom] at h3
        exact h3
      apply shiftMap_faithful
      rw [h2, shiftMap_zeroHom']
    · -- Cones in ^⊥ D
      intro X Y Z f g h hdist hX hY W hW u
      have hgu : C.comp g u = C.zeroHom Y W := hY W hW (C.comp g u)
      obtain ⟨v, hv⟩ := C.dist_hom_exact_contra hdist u hgu
      have hshiftX : (LeftOrthogonal C D).mem (C.shift X) := by
        intro Y' hY' f'
        have h1 : C.comp (C.unshiftShiftInv X) (C.unshiftMap f') = C.zeroHom X (C.unshift Y') :=
          hX (C.unshift Y') (htri.2.2.1 Y' hY') _
        have h2 : C.unshiftMap f' = C.zeroHom (C.unshift (C.shift X)) (C.unshift Y') := by
          have h3 := congrArg (C.comp (C.unshiftShiftHom X)) h1
          rw [← C.comp_assoc, C.unshiftShift_hom_inv X, C.id_comp, comp_zeroHom] at h3
          exact h3
        apply unshiftMap_faithful
        rw [h2, unshiftMap_zeroHom]
      have hv0 : v = C.zeroHom (C.shift X) W := hshiftX W hW v
      rw [← hv, hv0, comp_zeroHom]
    · -- ClosedUnderCoprods C (^⊥ D) I
      intro F P hF Y hY f
      apply P.uniq
      intro i
      rw [comp_zeroHom]
      exact hF i Y hY (C.comp (P.inj i) f)

/-- Part 1c: Smashing criterion. -/
private lemma part1c (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type)
    (hcop : HasCoprods C.toPreCat I) (htri : IsTriSubcat C D) :
    IsLocalizing C D I ↔ L.PreservesCoprods I := by
  constructor
  · intro hloc F P
    obtain ⟨Q⟩ := hcop (fun i => L.obj (F i))
    have hQ : D.mem Q.obj := hloc.2 (fun i => L.obj (F i)) Q (fun i => L.mem_obj (F i))
    let α : C.Hom (L.obj P.obj) Q.obj :=
      L.extend hQ (P.desc (fun i => C.comp (L.unit (F i)) (Q.inj i)))
    let β : C.Hom Q.obj (L.obj P.obj) :=
      Q.desc (fun i => L.map (P.inj i))
    have hαβ : C.comp α β = C.id (L.obj P.obj) := by
      apply L.extend_uniq (L.mem_obj P.obj)
      rw [← C.comp_assoc, L.extend_fac hQ, C.comp_id]
      apply P.uniq
      intro i
      rw [← C.comp_assoc, P.fac, C.comp_assoc, Q.fac]
      unfold Reflection.map
      rw [L.extend_fac (L.mem_obj P.obj)]
    have hβα : C.comp β α = C.id Q.obj := by
      apply Q.uniq
      intro i
      rw [← C.comp_assoc, Q.fac, C.comp_id]
      apply L.extend_uniq hQ
      rw [← C.comp_assoc]
      unfold Reflection.map
      rw [L.extend_fac (L.mem_obj P.obj), C.comp_assoc, L.extend_fac hQ, P.fac]
    refine ⟨fun g => C.comp α (Q.desc g), ?_, ?_⟩
    · intro W g i
      have h1 : C.comp (L.map (P.inj i)) α = Q.inj i := by
        apply L.extend_uniq hQ
        rw [← C.comp_assoc]
        unfold Reflection.map
        rw [L.extend_fac (L.mem_obj P.obj), C.comp_assoc, L.extend_fac hQ, P.fac]
      rw [← C.comp_assoc, h1, Q.fac]
    · intro W h₁ h₂ hh
      have hβeq : C.comp β h₁ = C.comp β h₂ := by
        apply Q.uniq
        intro i
        rw [← C.comp_assoc, ← C.comp_assoc, Q.fac]
        exact hh i
      have h3 := congrArg (C.comp α) hβeq
      rw [← C.comp_assoc, ← C.comp_assoc, hαβ, C.id_comp, C.id_comp] at h3
      exact h3
  · intro hpres
    refine ⟨htri, ?_⟩
    intro F P hF
    obtain ⟨desc, hfac, huniq⟩ := hpres F P
    let invUnit : (i : I) → C.Hom (L.obj (F i)) (F i) := fun i => L.extend (hF i) (C.id (F i))
    have hinv_l : ∀ i, C.comp (L.unit (F i)) (invUnit i) = C.id (F i) :=
      fun i => L.extend_fac (hF i) (C.id (F i))
    have hinv_r : ∀ i, C.comp (invUnit i) (L.unit (F i)) = C.id (L.obj (F i)) := fun i => by
      apply L.extend_uniq (L.mem_obj (F i))
      rw [← C.comp_assoc, hinv_l i, C.id_comp, C.comp_id]
    let u : C.Hom (L.obj P.obj) P.obj := desc (fun i => C.comp (invUnit i) (P.inj i))
    have hunit_u : C.comp (L.unit P.obj) u = C.id P.obj := by
      apply P.uniq
      intro i
      rw [← C.comp_assoc]
      have hnat : C.comp (P.inj i) (L.unit P.obj) = C.comp (L.unit (F i)) (L.map (P.inj i)) := by
        unfold Reflection.map
        exact (L.extend_fac (L.mem_obj P.obj) (C.comp (P.inj i) (L.unit P.obj))).symm
      rw [hnat, C.comp_assoc, hfac, ← C.comp_assoc, hinv_l i, C.id_comp, C.comp_id]
    have hu_unit : C.comp u (L.unit P.obj) = C.id (L.obj P.obj) := by
      apply huniq
      intro i
      rw [← C.comp_assoc, hfac, C.comp_assoc]
      have hnat : C.comp (P.inj i) (L.unit P.obj) = C.comp (L.unit (F i)) (L.map (P.inj i)) := by
        unfold Reflection.map
        exact (L.extend_fac (L.mem_obj P.obj) (C.comp (P.inj i) (L.unit P.obj))).symm
      rw [hnat, ← C.comp_assoc, hinv_r i, C.id_comp, C.comp_id]
    exact D.replete ⟨u, L.unit P.obj, hu_unit, hunit_u⟩ (L.mem_obj P.obj)

/-! ## Part 2: Abelian Groups, K(Ab), and Counterexample 1 -/

private lemma ab_add_right_neg (A : AbGrp) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGrp) {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  apply ab_add_left_cancel A (a := A.zero)
  rw [ab_add_right_neg, A.add_zero]

private lemma ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private lemma ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg]
  symm
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
        rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
            A.add_assoc (A.neg a) b (A.neg b), ← A.add_assoc]
    _ = A.zero := by rw [ab_add_right_neg, ab_add_right_neg, A.add_zero]

private lemma ab_sub_eq_zero (A : AbGrp) {a b : A.carrier} (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private lemma ab_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, f.map_zero, ab_add_right_neg]

private lemma abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def abZero : AbGrp where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

private def abInt : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

private def abProd (A B : AbGrp) : AbGrp where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add := fun x y => (A.add x.1 y.1, B.add x.2 y.2)
  neg := fun x => (A.neg x.1, B.neg x.2)
  add_assoc := fun a b c => Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero := fun a => Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_comm := fun a b => Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  add_left_neg := fun a => Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)

private def abHomId (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

private def abHomComp {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]

private def abHomZero (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.add_zero B.zero).symm

private def abHomNeg {A B : AbGrp} (f : AbHom A B) : AbHom A B where
  toFun := fun x => B.neg (f.toFun x)
  map_zero := by rw [f.map_zero, ab_neg_zero]
  map_add := fun x y => by rw [f.map_add, ab_neg_add]

private def abHomAdd {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun := fun x => B.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, B.add_zero]
  map_add := fun x y => by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, ← B.add_assoc (f.toFun y) (g.toFun x) (g.toFun y),
        B.add_comm (f.toFun y) (g.toFun x), B.add_assoc (g.toFun x) (f.toFun y) (g.toFun y),
        ← B.add_assoc]

/-- Countable direct product `∏_{i : Nat} F i`. -/
private def abDirectProd (F : Nat → AbGrp) : AbGrp where
  carrier := (i : Nat) → (F i).carrier
  zero := fun i => (F i).zero
  add := fun x y i => (F i).add (x i) (y i)
  neg := fun x i => (F i).neg (x i)
  add_assoc := fun a b c => funext fun i => (F i).add_assoc (a i) (b i) (c i)
  zero_add := fun a => funext fun i => (F i).zero_add (a i)
  add_zero := fun a => funext fun i => (F i).add_zero (a i)
  add_comm := fun a b => funext fun i => (F i).add_comm (a i) (b i)
  add_left_neg := fun a => funext fun i => (F i).add_left_neg (a i)

/-- Countable direct sum `⊕_{i : Nat} F i` (finitely supported sequences). -/
private def abDirectSum (F : Nat → AbGrp) : AbGrp where
  carrier := { f : (i : Nat) → (F i).carrier // ∃ N : Nat, ∀ i ≥ N, f i = (F i).zero }
  zero := ⟨fun i => (F i).zero, ⟨0, fun _ _ => rfl⟩⟩
  add := fun x y => ⟨fun i => (F i).add (x.1 i) (y.1 i), by
    obtain ⟨Nx, hNx⟩ := x.2
    obtain ⟨Ny, hNy⟩ := y.2
    refine ⟨Nx + Ny, fun i hi => ?_⟩
    dsimp only; rw [hNx i (by omega), hNy i (by omega), (F i).add_zero]⟩
  neg := fun x => ⟨fun i => (F i).neg (x.1 i), by
    obtain ⟨Nx, hNx⟩ := x.2
    refine ⟨Nx, fun i hi => ?_⟩
    dsimp only; rw [hNx i hi, ab_neg_zero]⟩
  add_assoc := fun a b c => Subtype.ext (funext fun i => (F i).add_assoc (a.1 i) (b.1 i) (c.1 i))
  zero_add := fun a => Subtype.ext (funext fun i => (F i).zero_add (a.1 i))
  add_zero := fun a => Subtype.ext (funext fun i => (F i).add_zero (a.1 i))
  add_comm := fun a b => Subtype.ext (funext fun i => (F i).add_comm (a.1 i) (b.1 i))
  add_left_neg := fun a => Subtype.ext (funext fun i => (F i).add_left_neg (a.1 i))

/-- Finite sum helper in an `AbGrp`. -/
private def abFinSum (A : AbGrp) (f : Nat → A.carrier) : Nat → A.carrier
  | 0 => A.zero
  | n + 1 => A.add (abFinSum A f n) (f n)

private lemma abFinSum_zero_tail (A : AbGrp) (f : Nat → A.carrier) (N : Nat)
    (h : ∀ i ≥ N, f i = A.zero) : ∀ M ≥ N, abFinSum A f M = abFinSum A f N := by
  intro M hM
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    rw [hN]
  | succ k ih =>
    by_cases hk : k ≥ N
    · simp only [abFinSum, h k hk, A.add_zero, ih hk]
    · have : k + 1 = N := by omega
      rw [this]

private lemma abFinSum_add (A : AbGrp) (f g : Nat → A.carrier) (N : Nat) :
    abFinSum A (fun i => A.add (f i) (g i)) N = A.add (abFinSum A f N) (abFinSum A g N) := by
  induction N with
  | zero => exact (A.add_zero A.zero).symm
  | succ k ih =>
    simp only [abFinSum, ih]
    rw [A.add_assoc, ← A.add_assoc (abFinSum A g k) (f k) (g k),
        A.add_comm (abFinSum A g k) (f k), A.add_assoc (f k) (abFinSum A g k) (g k),
        ← A.add_assoc]

private lemma abFinSum_map {A B : AbGrp} (φ : AbHom A B) (f : Nat → A.carrier) (N : Nat) :
    φ.toFun (abFinSum A f N) = abFinSum B (fun i => φ.toFun (f i)) N := by
  induction N with
  | zero => exact φ.map_zero
  | succ k ih => simp only [abFinSum, φ.map_add, ih]

/-- Simpler proof of `abFinSum_single` via `abFinSum_eq_zero`. -/
private lemma abFinSum_eq_zero (A : AbGrp) (f : Nat → A.carrier) (N : Nat)
    (h : ∀ j < N, f j = A.zero) : abFinSum A f N = A.zero := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [abFinSum, ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k), A.add_zero]

private lemma abFinSum_single' (A : AbGrp) (i : Nat) (x : A.carrier) (N : Nat) (hi : i < N) :
    abFinSum A (fun j => if j = i then x else A.zero) N = x := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [abFinSum]
    by_cases hki : k = i
    · subst hki
      rw [abFinSum_eq_zero A _ k (fun j hj => if_neg (by omega)), if_pos rfl, A.zero_add]
    · rw [if_neg hki, A.add_zero]
      exact ih (by omega)

/-- Quotient of `B` by the image of `f : A → B`. -/
private def abCokerRel {A B : AbGrp} (f : AbHom A B) (x y : B.carrier) : Prop :=
  ∃ a : A.carrier, B.add x (B.neg y) = f.toFun a

private def abCoker {A B : AbGrp} (f : AbHom A B) : AbGrp where
  carrier := Quot (abCokerRel f)
  zero := Quot.mk _ B.zero
  add := fun a b =>
    Quot.lift (fun x =>
      Quot.lift (fun y => Quot.mk _ (B.add x y))
        (fun y₁ y₂ ⟨a, ha⟩ => Quot.sound ⟨a, by
          rw [ab_neg_add, B.add_assoc, ← B.add_assoc y₁ (B.neg x) (B.neg y₂),
              B.add_comm y₁ (B.neg x), B.add_assoc (B.neg x) y₁ (B.neg y₂),
              ← B.add_assoc x (B.neg x), ab_add_right_neg, B.zero_add]
          exact ha⟩) b)
      (fun x₁ x₂ ⟨a, ha⟩ => Quot.inductionOn b fun y => Quot.sound ⟨a, by
        rw [ab_neg_add, B.add_assoc, ← B.add_assoc y (B.neg x₂) (B.neg y),
            B.add_comm y (B.neg x₂), B.add_assoc (B.neg x₂) y (B.neg y),
            ab_add_right_neg, B.add_zero]
        exact ha⟩) a
  neg := Quot.lift (fun x => Quot.mk _ (B.neg x))
    (fun x y ⟨a, ha⟩ => Quot.sound ⟨A.neg a, by
      rw [ab_neg_neg, ab_map_neg, ← ha, ab_neg_add, ab_neg_neg, B.add_comm]⟩)
  add_assoc := fun a b c => Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    congrArg (Quot.mk _) (B.add_assoc x y z)
  zero_add := fun a => Quot.inductionOn a fun x => congrArg (Quot.mk _) (B.zero_add x)
  add_zero := fun a => Quot.inductionOn a fun x => congrArg (Quot.mk _) (B.add_zero x)
  add_comm := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    congrArg (Quot.mk _) (B.add_comm x y)
  add_left_neg := fun a => Quot.inductionOn a fun x => congrArg (Quot.mk _) (B.add_left_neg x)

/-! ### Cochain complexes and K(Ab) -/

private lemma chainMap_ext {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ k x, (f.map k).toFun x = (g.map k).toFun x) : f = g := by
  cases f; cases g; congr; funext k; exact abHom_ext (h k)

private def chainZero : ChainCpx where
  deg := fun _ => abZero
  diff := fun _ => abHomZero abZero abZero
  diff_sq := fun _ _ => rfl

private def chainId (X : ChainCpx) : ChainMap X X where
  map := fun k => abHomId (X.deg k)
  comm := fun _ _ => rfl

private def chainComp {X Y Z : ChainCpx} (f : ChainMap X Y) (g : ChainMap Y Z) : ChainMap X Z where
  map := fun k => abHomComp (f.map k) (g.map k)
  comm := fun k x => by
    change (Z.diff k).toFun ((g.map k).toFun ((f.map k).toFun x)) =
      (g.map (k + 1)).toFun ((f.map (k + 1)).toFun ((X.diff k).toFun x))
    rw [g.comm k, f.comm k]

private def chainZeroMap (X Y : ChainCpx) : ChainMap X Y where
  map := fun k => abHomZero (X.deg k) (Y.deg k)
  comm := fun k _ => (Y.diff k).map_zero

private def chainNeg {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap X Y where
  map := fun k => abHomNeg (f.map k)
  comm := fun k x => by
    change (Y.diff k).toFun ((Y.deg k).neg ((f.map k).toFun x)) =
      (Y.deg (k + 1)).neg ((f.map (k + 1)).toFun ((X.diff k).toFun x))
    rw [ab_map_neg, f.comm k]

private def chainHtpyRefl {X Y : ChainCpx} (f : ChainMap X Y) : ChainHtpy f f where
  h := fun k => abHomZero (X.deg (k + 1)) (Y.deg k)
  htpy := fun k x => by
    change (Y.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun x)) =
      (Y.deg (k + 1)).add ((Y.diff k).toFun (Y.deg k).zero) (Y.deg (k + 1)).zero
    rw [ab_add_right_neg, (Y.diff k).map_zero, (Y.deg (k + 1)).add_zero]

private def chainHtpyCompLeft {X Y Z : ChainCpx} (f : ChainMap X Y) {g₁ g₂ : ChainMap Y Z}
    (H : ChainHtpy g₁ g₂) : ChainHtpy (chainComp f g₁) (chainComp f g₂) where
  h := fun k => abHomComp (f.map (k + 1)) (H.h k)
  htpy := fun k x => by
    have h1 := H.htpy k ((f.map (k + 1)).toFun x)
    dsimp only [chainComp, abHomComp]
    rw [← f.comm (k + 1) x]
    exact h1

private def chainHtpyCompRight {X Y Z : ChainCpx} {f₁ f₂ : ChainMap X Y} (g : ChainMap Y Z)
    (H : ChainHtpy f₁ f₂) : ChainHtpy (chainComp f₁ g) (chainComp f₂ g) where
  h := fun k => abHomComp (H.h k) (g.map k)
  htpy := fun k x => by
    have h1 := congrArg (g.map (k + 1)).toFun (H.htpy k x)
    rw [(g.map (k + 1)).map_add, ab_map_neg, (g.map (k + 1)).map_add, ← g.comm k] at h1
    exact h1

private def chainHtpyNeg {X Y : ChainCpx} {f g : ChainMap X Y} (H : ChainHtpy f g) :
    ChainHtpy (chainNeg f) (chainNeg g) where
  h := fun k => abHomNeg (H.h k)
  htpy := fun k x => by
    have h1 := congrArg (Y.deg (k + 1)).neg (H.htpy k x)
    rw [ab_neg_add, ab_neg_add, ← ab_map_neg (Y.diff k)] at h1
    exact h1

private def KAbPreCat : PreCat.{1} where
  Obj := ChainCpx
  Hom := KAbHom
  id := fun X => Quot.mk _ (chainId X)
  comp := fun f g =>
    Quot.lift (fun f' =>
      Quot.lift (fun g' => Quot.mk _ (chainComp f' g'))
        (fun _ _ ⟨H⟩ => Quot.sound ⟨chainHtpyCompLeft f' H⟩) g)
      (fun _ _ ⟨H⟩ => Quot.inductionOn g fun g' => Quot.sound ⟨chainHtpyCompRight g' H⟩) f
  id_comp := fun f => Quot.inductionOn f fun _ => congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  comp_id := fun f => Quot.inductionOn f fun _ => congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  comp_assoc := fun f g h => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => Quot.inductionOn h fun _ =>
    congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)

private def KAbNeg {X Y : ChainCpx} (f : KAbHom X Y) : KAbHom X Y :=
  Quot.lift (fun f' => Quot.mk _ (chainNeg f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨chainHtpyNeg H⟩) f

/-- Shift `X[1]` with `(X[1])^k = X^{k+1}` and `d_{X[1]}^k = -d_X^{k+1}`. -/
private def chainShift (X : ChainCpx) : ChainCpx where
  deg := fun k => X.deg (k + 1)
  diff := fun k => abHomNeg (X.diff (k + 1))
  diff_sq := fun k x => by
    change (X.deg ((k + 1) + 1 + 1)).neg ((X.diff ((k + 1) + 1)).toFun ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun x))) = _
    rw [ab_map_neg, X.diff_sq (k + 1) x, ab_neg_zero, ab_neg_zero]

private def chainShiftMap {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (chainShift X) (chainShift Y) where
  map := fun k => f.map (k + 1)
  comm := fun k x => by
    change (Y.deg ((k + 1) + 1)).neg ((Y.diff (k + 1)).toFun ((f.map (k + 1)).toFun x)) =
      (f.map ((k + 1) + 1)).toFun ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun x))
    rw [ab_map_neg, f.comm (k + 1) x]

private def chainShiftHtpy {X Y : ChainCpx} {f g : ChainMap X Y} (H : ChainHtpy f g) :
    ChainHtpy (chainShiftMap f) (chainShiftMap g) where
  h := fun k => abHomNeg (H.h (k + 1))
  htpy := fun k x => by
    change (Y.deg ((k + 1) + 1)).add ((f.map ((k + 1) + 1)).toFun x) ((Y.deg ((k + 1) + 1)).neg ((g.map ((k + 1) + 1)).toFun x)) =
      (Y.deg ((k + 1) + 1)).add
        ((Y.deg ((k + 1) + 1)).neg ((Y.diff (k + 1)).toFun ((Y.deg (k + 1)).neg ((H.h (k + 1)).toFun x))))
        ((Y.deg ((k + 1) + 1)).neg ((H.h ((k + 1) + 1)).toFun ((X.deg (((k + 1) + 1) + 1)).neg ((X.diff ((k + 1) + 1)).toFun x))))
    rw [ab_map_neg (Y.diff (k + 1)), ab_neg_neg, ab_map_neg (H.h ((k + 1) + 1)), ab_neg_neg]
    exact H.htpy (k + 1) x

private def KAbShiftMap {X Y : ChainCpx} (f : KAbHom X Y) : KAbHom (chainShift X) (chainShift Y) :=
  Quot.lift (fun f' => Quot.mk _ (chainShiftMap f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨chainShiftHtpy H⟩) f

/-- Unshift `X[-1]` with `(X[-1])^k = X^{k-1}` and `d_{X[-1]}^k = -d_X^{k-1}`. -/
private def abCast {A B : AbGrp} (h : A = B) : AbHom A B where
  toFun := fun x => h ▸ x
  map_zero := by subst h; rfl
  map_add := fun _ _ => by subst h; rfl

private lemma abCast_eq {A B : AbGrp} (h : A = B) (x : A.carrier) :
    (abCast h).toFun x = h ▸ x := rfl

private lemma chainUnshift_diff_sq_aux (X : ChainCpx) (a b c : Int)
    (hab : a + 1 = b) (hbc : b + 1 = c) (x : (X.deg a).carrier) :
    (abCast (congrArg X.deg hbc)).toFun
      ((X.deg (b + 1)).neg ((X.diff b).toFun
        ((abCast (congrArg X.deg hab)).toFun ((X.deg (a + 1)).neg ((X.diff a).toFun x))))) =
    (X.deg c).zero := by
  subst hab; subst hbc
  change (X.deg ((a + 1) + 1)).neg ((X.diff (a + 1)).toFun ((X.deg (a + 1)).neg ((X.diff a).toFun x))) = _
  rw [ab_map_neg, X.diff_sq a x, ab_neg_zero, ab_neg_zero]

private def chainUnshift (X : ChainCpx) : ChainCpx where
  deg := fun k => X.deg (k - 1)
  diff := fun k => abHomComp (abHomNeg (X.diff (k - 1))) (abCast (congrArg X.deg (by omega)))
  diff_sq := fun k x =>
    chainUnshift_diff_sq_aux X (k - 1) (k + 1 - 1) (k + 1 + 1 - 1) (by omega) (by omega) x

private lemma abCast_comm {X Y : ChainCpx} (f : ChainMap X Y) {a b : Int} (h : a = b) (x : (X.deg a).carrier) :
    (abCast (congrArg Y.deg h)).toFun ((f.map a).toFun x) = (f.map b).toFun ((abCast (congrArg X.deg h)).toFun x) := by
  subst h; rfl

private lemma abCast_neg {A B : AbGrp} (h : A = B) (x : A.carrier) :
    (abCast h).toFun (A.neg x) = B.neg ((abCast h).toFun x) := by
  subst h; rfl

private lemma abCast_add {A B : AbGrp} (h : A = B) (x y : A.carrier) :
    (abCast h).toFun (A.add x y) = B.add ((abCast h).toFun x) ((abCast h).toFun y) := by
  subst h; rfl

private lemma abCast_trans {A B C : AbGrp} (h1 : A = B) (h2 : B = C) (x : A.carrier) :
    (abCast h2).toFun ((abCast h1).toFun x) = (abCast (h1.trans h2)).toFun x := by
  subst h1; subst h2; rfl

private def chainUnshiftMap {X Y : ChainCpx} (f : ChainMap X Y) :
    ChainMap (chainUnshift X) (chainUnshift Y) where
  map := fun k => f.map (k - 1)
  comm := fun k x => by
    change (abCast (congrArg Y.deg (by omega))).toFun ((Y.deg (k - 1 + 1)).neg ((Y.diff (k - 1)).toFun ((f.map (k - 1)).toFun x))) =
      (f.map (k + 1 - 1)).toFun ((abCast (congrArg X.deg (by omega))).toFun ((X.deg (k - 1 + 1)).neg ((X.diff (k - 1)).toFun x)))
    rw [f.comm (k - 1) x, ← ab_map_neg (f.map (k - 1 + 1)), abCast_comm f (by omega)]

private def chainUnshiftHtpy {X Y : ChainCpx} {f g : ChainMap X Y} (H : ChainHtpy f g) :
    ChainHtpy (chainUnshiftMap f) (chainUnshiftMap g) where
  h := fun k => abHomComp (abCast (congrArg X.deg (by omega))) (abHomNeg (H.h (k - 1)))
  htpy := fun k x => by
    have haux : ∀ (a b c : Int) (hab : a + 1 = b) (hbc : b + 1 = c) (x : (X.deg b).carrier),
        (Y.deg b).add ((f.map b).toFun x) ((Y.deg b).neg ((g.map b).toFun x)) =
          (Y.deg b).add
            ((abCast (congrArg Y.deg hab)).toFun ((Y.deg (a + 1)).neg ((Y.diff a).toFun
              ((Y.deg a).neg ((H.h a).toFun ((abCast (congrArg X.deg hab.symm)).toFun x))))))
            ((Y.deg b).neg ((H.h b).toFun ((abCast (congrArg X.deg hbc.symm)).toFun
              ((abCast (congrArg X.deg hbc)).toFun ((X.deg (b + 1)).neg ((X.diff b).toFun x)))))) := by
      intro a b c hab hbc x
      subst hab; subst hbc
      change (Y.deg (a + 1)).add ((f.map (a + 1)).toFun x) ((Y.deg (a + 1)).neg ((g.map (a + 1)).toFun x)) =
        (Y.deg (a + 1)).add
          ((Y.deg (a + 1)).neg ((Y.diff a).toFun ((Y.deg a).neg ((H.h a).toFun x))))
          ((Y.deg (a + 1)).neg ((H.h (a + 1)).toFun ((X.deg ((a + 1) + 1)).neg ((X.diff (a + 1)).toFun x))))
      rw [ab_map_neg (Y.diff a), ab_neg_neg, ab_map_neg (H.h (a + 1)), ab_neg_neg]
      exact H.htpy a x
    exact haux (k - 1) (k + 1 - 1) (k + 1 + 1 - 1) (by omega) (by omega) x

private def KAbUnshiftMap {X Y : ChainCpx} (f : KAbHom X Y) : KAbHom (chainUnshift X) (chainUnshift Y) :=
  Quot.lift (fun f' => Quot.mk _ (chainUnshiftMap f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨chainUnshiftHtpy H⟩) f

private def chainShiftUnshiftHom (X : ChainCpx) : ChainMap (chainShift (chainUnshift X)) X where
  map := fun k => abCast (congrArg X.deg (by omega))
  comm := fun k x => by
    have haux : ∀ (a b : Int) (ha : a = k) (hb : b = k + 1) (x0 : (X.deg a).carrier),
        (X.diff k).toFun ((abCast (congrArg X.deg ha)).toFun x0) =
        (abCast (congrArg X.deg hb)).toFun
          ((X.deg b).neg ((abCast (congrArg X.deg (by omega))).toFun ((X.deg (a + 1)).neg ((X.diff a).toFun x0)))) := by
      intro a b ha hb x0
      subst ha; subst hb
      change (X.diff a).toFun x0 = (X.deg (a + 1)).neg ((X.deg (a + 1)).neg ((X.diff a).toFun x0))
      rw [ab_neg_neg]
    exact haux (k + 1 - 1) (k + 1 + 1 - 1) (by omega) (by omega) x

private def chainShiftUnshiftInv (X : ChainCpx) : ChainMap X (chainShift (chainUnshift X)) where
  map := fun k => abCast (congrArg X.deg (by omega))
  comm := fun k x => by
    have haux : ∀ (a b : Int) (ha : k = a) (hb : k + 1 = b) (x : (X.deg k).carrier),
        (X.deg b).neg ((abCast (congrArg X.deg (by omega))).toFun ((X.deg (a + 1)).neg ((X.diff a).toFun ((abCast (congrArg X.deg ha)).toFun x)))) =
        (abCast (congrArg X.deg hb)).toFun ((X.diff k).toFun x) := by
      intro a b ha hb x
      subst ha; subst hb
      change (X.deg (k + 1)).neg ((X.deg (k + 1)).neg ((X.diff k).toFun x)) = (X.diff k).toFun x
      rw [ab_neg_neg]
    exact haux (k + 1 - 1) (k + 1 + 1 - 1) (by omega) (by omega) x

private def chainUnshiftShiftHom (X : ChainCpx) : ChainMap (chainUnshift (chainShift X)) X where
  map := fun k => abCast (congrArg X.deg (by omega))
  comm := fun k x => by
    have haux : ∀ (a b : Int) (ha : a = k) (hb : b = k + 1) (x0 : (X.deg a).carrier),
        (X.diff k).toFun ((abCast (congrArg X.deg ha)).toFun x0) =
        (abCast (congrArg X.deg hb)).toFun
          ((abCast (congrArg X.deg (by omega))).toFun ((X.deg (a + 1)).neg ((X.deg (a + 1)).neg ((X.diff a).toFun x0)))) := by
      intro a b ha hb x0
      subst ha; subst hb
      change (X.diff a).toFun x0 = (X.deg (a + 1)).neg ((X.deg (a + 1)).neg ((X.diff a).toFun x0))
      rw [ab_neg_neg]
    exact haux (k - 1 + 1) (k + 1 - 1 + 1) (by omega) (by omega) x

private def chainUnshiftShiftInv (X : ChainCpx) : ChainMap X (chainUnshift (chainShift X)) where
  map := fun k => abCast (congrArg X.deg (by omega))
  comm := fun k x => by
    have haux : ∀ (a b : Int) (ha : k = a) (hb : k + 1 = b) (x : (X.deg k).carrier),
        (abCast (congrArg X.deg (by omega))).toFun ((X.deg (a + 1)).neg ((X.deg (a + 1)).neg ((X.diff a).toFun ((abCast (congrArg X.deg ha)).toFun x)))) =
        (abCast (congrArg X.deg hb)).toFun ((X.diff k).toFun x) := by
      intro a b ha hb x
      subst ha; subst hb
      change (X.deg (k + 1)).neg ((X.deg (k + 1)).neg ((X.diff k).toFun x)) = (X.diff k).toFun x
      rw [ab_neg_neg]
    exact haux (k - 1 + 1) (k + 1 - 1 + 1) (by omega) (by omega) x

/-- Mapping cone of `f : X → Y`: `Cone(f)^k = X^{k+1} × Y^k`, `d(x, y) = (-d_X x, d_Y y + f x)`. -/
private def chainCone {X Y : ChainCpx} (f : ChainMap X Y) : ChainCpx where
  deg := fun k => abProd (X.deg (k + 1)) (Y.deg k)
  diff := fun k => {
    toFun := fun p =>
      ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun p.1),
       (Y.deg (k + 1)).add ((Y.diff k).toFun p.2) ((f.map (k + 1)).toFun p.1))
    map_zero := Prod.ext
      (by dsimp only [abProd]; rw [(X.diff (k + 1)).map_zero, ab_neg_zero])
      (by dsimp only [abProd]; rw [(Y.diff k).map_zero, (f.map (k + 1)).map_zero, (Y.deg (k + 1)).add_zero])
    map_add := fun a b => Prod.ext
      (by dsimp only [abProd]; rw [(X.diff (k + 1)).map_add, ab_neg_add])
      (by
        dsimp only [abProd]
        rw [(Y.diff k).map_add, (f.map (k + 1)).map_add]
        rw [(Y.deg (k + 1)).add_assoc,
            ← (Y.deg (k + 1)).add_assoc ((Y.diff k).toFun b.2) ((f.map (k + 1)).toFun a.1),
            (Y.deg (k + 1)).add_comm ((Y.diff k).toFun b.2) ((f.map (k + 1)).toFun a.1),
            (Y.deg (k + 1)).add_assoc ((f.map (k + 1)).toFun a.1),
            ← (Y.deg (k + 1)).add_assoc])
  }
  diff_sq := fun k p => Prod.ext
    (by
      change (X.deg (((k + 1) + 1) + 1)).neg ((X.diff ((k + 1) + 1)).toFun ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun p.1))) = _
      rw [ab_map_neg, X.diff_sq (k + 1) p.1, ab_neg_zero, ab_neg_zero]; rfl)
    (by
      change (Y.deg ((k + 1) + 1)).add
        ((Y.diff (k + 1)).toFun ((Y.deg (k + 1)).add ((Y.diff k).toFun p.2) ((f.map (k + 1)).toFun p.1)))
        ((f.map ((k + 1) + 1)).toFun ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun p.1))) = _
      rw [(Y.diff (k + 1)).map_add, Y.diff_sq k p.2, (Y.deg ((k + 1) + 1)).zero_add,
          ab_map_neg, f.comm (k + 1) p.1, ab_add_right_neg]; rfl)

private def chainConeInl {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap Y (chainCone f) where
  map := fun k => {
    toFun := fun y => ((X.deg (k + 1)).zero, y)
    map_zero := rfl
    map_add := fun _ _ => Prod.ext ((X.deg (k + 1)).add_zero _).symm rfl
  }
  comm := fun k y => Prod.ext
    (by change (X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun (X.deg (k + 1)).zero) = _; rw [(X.diff (k + 1)).map_zero, ab_neg_zero])
    (by change (Y.deg (k + 1)).add ((Y.diff k).toFun y) ((f.map (k + 1)).toFun (X.deg (k + 1)).zero) = _; rw [(f.map (k + 1)).map_zero, (Y.deg (k + 1)).add_zero])

private def chainConeProj {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (chainCone f) (chainShift X) where
  map := fun _ => {
    toFun := fun p => p.1
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  comm := fun _ _ => rfl

/-- Distinguished triangles in `K(Ab)`: triangles isomorphic to a mapping cone triangle. -/
private def KAbIsDist {X Y Z : ChainCpx} (f : KAbHom X Y) (g : KAbHom Y Z) (h : KAbHom Z (chainShift X)) : Prop :=
  ∃ (A B : ChainCpx) (φ : ChainMap A B)
    (u : Iso KAbPreCat A X) (v : Iso KAbPreCat B Y) (w : Iso KAbPreCat (chainCone φ) Z),
    KAbPreCat.comp (Quot.mk _ φ) v.hom = KAbPreCat.comp u.hom f ∧
    KAbPreCat.comp (Quot.mk _ (chainConeInl φ)) w.hom = KAbPreCat.comp v.hom g ∧
    KAbPreCat.comp (Quot.mk _ (chainConeProj φ)) (KAbShiftMap u.hom) = KAbPreCat.comp w.hom h

private def isoComp {C : PreCat.{u}} {X Y Z : C.Obj} (e₁ : Iso C X Y) (e₂ : Iso C Y Z) : Iso C X Z where
  hom := C.comp e₁.hom e₂.hom
  inv := C.comp e₂.inv e₁.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc e₂.hom, e₂.hom_inv, C.id_comp, e₁.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e₁.inv, e₁.inv_hom, C.id_comp, e₂.inv_hom]

private def isoRefl {C : PreCat.{u}} (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private lemma KAbShiftMap_comp {X Y Z : ChainCpx} (f : KAbHom X Y) (g : KAbHom Y Z) :
    KAbShiftMap (KAbPreCat.comp f g) = KAbPreCat.comp (KAbShiftMap f) (KAbShiftMap g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

private lemma KAbShiftMap_id (X : ChainCpx) :
    KAbShiftMap (KAbPreCat.id X) = KAbPreCat.id (chainShift X) := rfl

/-- Rotation of a standard mapping cone triangle in `K(Ab)`. -/
private lemma KAb_dist_rotate_cone {A B : ChainCpx} (φ : ChainMap A B) :
    KAbIsDist (Quot.mk _ (chainConeInl φ)) (Quot.mk _ (chainConeProj φ))
      (KAbNeg (KAbShiftMap (Quot.mk _ φ))) := by
  -- Φ : A[1] → Cone(inl φ), x ↦ (-φ x, x, 0)
  let Φ : ChainMap (chainShift A) (chainCone (chainConeInl φ)) := {
    map := fun k => {
      toFun := fun a => ((B.deg (k + 1)).neg ((φ.map (k + 1)).toFun a), (a, (B.deg k).zero))
      map_zero := Prod.ext (by dsimp only [chainShift, chainCone, abProd]; rw [(φ.map (k + 1)).map_zero, ab_neg_zero]) rfl
      map_add := fun x y => Prod.ext
        ((congrArg (B.deg (k + 1)).neg ((φ.map (k + 1)).map_add x y)).trans (ab_neg_add _ _ _))
        (Prod.ext rfl ((B.deg k).add_zero _).symm)
    }
    comm := fun k a => Prod.ext
      (by
        change (B.deg ((k + 1) + 1)).neg ((B.diff (k + 1)).toFun ((B.deg (k + 1)).neg ((φ.map (k + 1)).toFun a))) =
          (B.deg ((k + 1) + 1)).neg ((φ.map ((k + 1) + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a)))
        rw [ab_map_neg (B.diff (k + 1)), φ.comm (k + 1) a, ab_map_neg (φ.map ((k + 1) + 1))])
      (Prod.ext
        (by
          change (A.deg ((k + 1) + 1)).add ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a)) (A.deg ((k + 1) + 1)).zero = _
          rw [(A.deg ((k + 1) + 1)).add_zero]; rfl)
        (by
          change (B.deg (k + 1)).add
            ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((φ.map (k + 1)).toFun a))
            ((B.deg (k + 1)).neg ((φ.map (k + 1)).toFun a)) = (B.deg (k + 1)).zero
          rw [(B.diff k).map_zero, (B.deg (k + 1)).zero_add, ab_add_right_neg]))
  }
  -- Ψ : Cone(inl φ) → A[1], (b', a, b) ↦ a
  let Ψ : ChainMap (chainCone (chainConeInl φ)) (chainShift A) := {
    map := fun k => {
      toFun := fun p => p.2.1
      map_zero := rfl
      map_add := fun _ _ => rfl
    }
    comm := fun k p => by
      change (A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun p.2.1) =
        (A.deg ((k + 1) + 1)).add ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun p.2.1)) (A.deg ((k + 1) + 1)).zero
      rw [(A.deg ((k + 1) + 1)).add_zero]
  }
  have hΦΨ : chainComp Φ Ψ = chainId (chainShift A) := chainMap_ext fun _ _ => rfl
  have hΨΦ : ChainHtpy (chainId (chainCone (chainConeInl φ))) (chainComp Ψ Φ) := {
    h := fun k => {
      toFun := fun p => (p.2.2, ((A.deg (k + 1)).zero, (B.deg k).zero))
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl (Prod.ext ((A.deg (k + 1)).add_zero _).symm ((B.deg k).add_zero _).symm)
    }
    htpy := fun k p => Prod.ext
      (by
        change (B.deg (k + 1 + 1)).add p.1 ((B.deg (k + 1 + 1)).neg ((B.deg (k + 1 + 1)).neg ((φ.map (k + 1 + 1)).toFun p.2.1))) =
          (B.deg (k + 1 + 1)).add
            ((B.deg (k + 1 + 1)).neg ((B.diff (k + 1)).toFun p.2.2))
            ((B.deg (k + 1 + 1)).add ((B.deg (k + 1 + 1)).add ((B.diff (k + 1)).toFun p.2.2) ((φ.map (k + 1 + 1)).toFun p.2.1)) p.1)
        rw [ab_neg_neg, ← (B.deg (k + 1 + 1)).add_assoc, ← (B.deg (k + 1 + 1)).add_assoc,
            (B.deg (k + 1 + 1)).add_left_neg, (B.deg (k + 1 + 1)).zero_add, (B.deg (k + 1 + 1)).add_comm])
      (Prod.ext
        (by
          change (A.deg (k + 1 + 1)).add p.2.1 ((A.deg (k + 1 + 1)).neg p.2.1) =
            (A.deg (k + 1 + 1)).add
              ((A.deg (k + 1 + 1)).add ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun (A.deg (k + 1)).zero)) (A.deg (k + 1 + 1)).zero)
              (A.deg (k + 1 + 1)).zero
          rw [ab_add_right_neg, (A.diff (k + 1)).map_zero, ab_neg_zero, (A.deg (k + 1 + 1)).add_zero, (A.deg (k + 1 + 1)).add_zero])
        (by
          change (B.deg (k + 1)).add p.2.2 ((B.deg (k + 1)).neg (B.deg (k + 1)).zero) =
            (B.deg (k + 1)).add
              ((B.deg (k + 1)).add ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((φ.map (k + 1)).toFun (A.deg (k + 1)).zero)) p.2.2)
              (B.deg (k + 1)).zero
          rw [ab_neg_zero, (B.deg (k + 1)).add_zero, (B.diff k).map_zero, (φ.map (k + 1)).map_zero,
              (B.deg (k + 1)).add_zero, (B.deg (k + 1)).zero_add, (B.deg (k + 1)).zero_add]))
  }
  let w : Iso KAbPreCat (chainCone (chainConeInl φ)) (chainShift A) := {
    hom := Quot.mk _ Ψ
    inv := Quot.mk _ Φ
    hom_inv := (Quot.sound ⟨hΨΦ⟩).symm
    inv_hom := congrArg (Quot.mk _) hΦΨ
  }
  refine ⟨B, chainCone φ, chainConeInl φ, isoRefl (C := KAbPreCat) B, isoRefl (C := KAbPreCat) (chainCone φ), w,
    rfl, rfl, ?_⟩
  -- proj' ∘ id = Ψ ∘ (-φ[1]) up to homotopy: compose on right with Φ!
  -- Actually: proj' : Cone(inl φ) → B[1] sends (b', a, b) ↦ b', while Ψ ≫ (-φ[1]) sends (b', a, b) ↦ -φ(a)
  -- Wait: proj' ∘ Φ = -φ[1] literally! And Φ = w.inv, so w.hom ≫ (-φ[1]) = proj' since w.inv ≫ w.hom = id and w.hom ≫ w.inv = id!
  have hΦ_proj : KAbPreCat.comp w.inv (Quot.mk _ (chainConeProj (chainConeInl φ))) =
      KAbNeg (KAbShiftMap (Quot.mk _ φ)) :=
    congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  have h1 : KAbPreCat.comp (KAbPreCat.comp w.hom w.inv) (Quot.mk _ (chainConeProj (chainConeInl φ))) =
      KAbPreCat.comp w.hom (KAbNeg (KAbShiftMap (Quot.mk _ φ))) :=
    (KAbPreCat.comp_assoc w.hom w.inv _).trans (congrArg (KAbPreCat.comp w.hom) hΦ_proj)
  exact (KAbPreCat.id_comp _).symm.trans ((congrArg (fun u => KAbPreCat.comp u _) w.hom_inv.symm).trans h1)

private lemma quot_exact {α : Type _} {r : α → α → Prop} (hr : Equivalence r) {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
  have h1 : r a a = r a b := congrArg P h
  exact h1 ▸ hr.refl a

/-- Exactness of `Hom(-, W)` on a standard mapping cone triangle in `K(Ab)`. -/
private lemma KAb_dist_exact_cone {A B W : ChainCpx} (φ : ChainMap A B) (u : ChainMap (chainCone φ) W)
    (h0 : KAbPreCat.comp (Quot.mk _ (chainConeInl φ)) (Quot.mk _ u) =
      Quot.mk _ (chainZeroMap B W)) :
    ∃ v : ChainMap (chainShift A) W,
      KAbPreCat.comp (Quot.mk _ (chainConeProj φ)) (Quot.mk _ v) = Quot.mk _ u := by
  -- Extract a homotopy between inl φ ≫ u and 0 using Quot.exact (ChainRel is an equivalence relation!)
  have hrel : ChainRel (chainComp (chainConeInl φ) u) (chainZeroMap B W) := by
    have heqv : Equivalence (@ChainRel B W) := {
      refl := fun f => ⟨chainHtpyRefl f⟩
      symm := fun {f g} ⟨H⟩ => ⟨{
        h := fun k => abHomNeg (H.h k)
        htpy := fun k x => by
          have h1 := congrArg (W.deg (k + 1)).neg (H.htpy k x)
          rw [ab_neg_add, ab_neg_neg, (W.deg (k + 1)).add_comm, ab_neg_add, ← ab_map_neg (W.diff k)] at h1
          exact h1
      }⟩
      trans := fun {f g h} ⟨H1⟩ ⟨H2⟩ => ⟨{
        h := fun k => abHomAdd (H1.h k) (H2.h k)
        htpy := fun k x => by
          have h1 := H1.htpy k x
          have h2 := H2.htpy k x
          have hadd : (W.deg (k + 1)).add
              ((W.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((W.deg (k + 1)).neg ((g.map (k + 1)).toFun x)))
              ((W.deg (k + 1)).add ((g.map (k + 1)).toFun x) ((W.deg (k + 1)).neg ((h.map (k + 1)).toFun x))) =
              (W.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((W.deg (k + 1)).neg ((h.map (k + 1)).toFun x)) := by
            rw [(W.deg (k + 1)).add_assoc, ← (W.deg (k + 1)).add_assoc ((W.deg (k + 1)).neg _),
                (W.deg (k + 1)).add_left_neg, (W.deg (k + 1)).zero_add]
          rw [← hadd, h1, h2]
          change _ = (W.deg (k + 1)).add
            ((W.diff k).toFun ((W.deg k).add ((H1.h k).toFun x) ((H2.h k).toFun x)))
            ((W.deg (k + 1)).add ((H1.h (k + 1)).toFun ((B.diff (k + 1)).toFun x)) ((H2.h (k + 1)).toFun ((B.diff (k + 1)).toFun x)))
          rw [(W.diff k).map_add]
          rw [(W.deg (k + 1)).add_assoc, ← (W.deg (k + 1)).add_assoc ((H1.h (k + 1)).toFun _),
              (W.deg (k + 1)).add_comm ((H1.h (k + 1)).toFun _) ((W.diff k).toFun ((H2.h k).toFun x)),
              (W.deg (k + 1)).add_assoc ((W.diff k).toFun ((H2.h k).toFun x)),
              ← (W.deg (k + 1)).add_assoc]
      }⟩
    }
    exact quot_exact heqv h0
  obtain ⟨S⟩ := hrel
  have hS : ∀ (k : Int) (b : (B.deg (k + 1)).carrier),
      (u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, b) =
      (W.deg (k + 1)).add ((W.diff k).toFun ((S.h k).toFun b)) ((S.h (k + 1)).toFun ((B.diff (k + 1)).toFun b)) := by
    intro k b
    have h1 := S.htpy k b
    dsimp only [chainComp, chainConeInl, chainZeroMap, abHomComp, abHomZero] at h1
    rw [ab_neg_zero, (W.deg (k + 1)).add_zero] at h1
    exact h1
  -- Define v : A[1] → W by v^k(a) = u^k(a, 0) - S.h(k-1)(φ^{k+1}(a))?
  -- Wait: S.h k : B^{k+1} → W^k, so for a ∈ A^{k+1} = (A[1])^k, φ^{k+1}(a) ∈ B^{k+1}, so S.h k (φ^{k+1} a) ∈ W^k!
  let v : ChainMap (chainShift A) W := {
    map := fun k => {
      toFun := fun a =>
        (W.deg k).add ((u.map k).toFun (a, (B.deg k).zero)) ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun a)))
      map_zero := by
        have hu0 : (u.map k).toFun ((A.deg (k + 1)).zero, (B.deg k).zero) = (W.deg k).zero := (u.map k).map_zero
        change (W.deg k).add ((u.map k).toFun ((A.deg (k + 1)).zero, (B.deg k).zero))
          ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun (A.deg (k + 1)).zero))) = (W.deg k).zero
        rw [hu0, (φ.map (k + 1)).map_zero, (S.h k).map_zero, ab_neg_zero, (W.deg k).add_zero]
      map_add := fun (a₁ a₂ : (A.deg (k + 1)).carrier) => by
        change (W.deg k).add ((u.map k).toFun ((A.deg (k + 1)).add a₁ a₂, (B.deg k).zero))
            ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun ((A.deg (k + 1)).add a₁ a₂)))) = _
        have hu : (u.map k).toFun ((A.deg (k + 1)).add a₁ a₂, (B.deg k).zero) =
            (W.deg k).add ((u.map k).toFun (a₁, (B.deg k).zero)) ((u.map k).toFun (a₂, (B.deg k).zero)) := by
          have := (u.map k).map_add (a₁, (B.deg k).zero) (a₂, (B.deg k).zero)
          dsimp only [chainCone, abProd] at this
          rw [(B.deg k).add_zero] at this
          exact this
        rw [hu, (φ.map (k + 1)).map_add, (S.h k).map_add, ab_neg_add]
        rw [(W.deg k).add_assoc, ← (W.deg k).add_assoc ((u.map k).toFun (a₂, _)),
            (W.deg k).add_comm ((u.map k).toFun (a₂, _)), (W.deg k).add_assoc ((W.deg k).neg _),
            ← (W.deg k).add_assoc]
    }
    comm := fun k (a : (A.deg (k + 1)).carrier) => by
      change (W.diff k).toFun ((W.deg k).add ((u.map k).toFun (a, (B.deg k).zero)) ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun a)))) =
        (W.deg (k + 1)).add ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero))
          ((W.deg (k + 1)).neg ((S.h (k + 1)).toFun ((φ.map ((k + 1) + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a)))))
      rw [(W.diff k).map_add, ab_map_neg (W.diff k), u.comm k (a, (B.deg k).zero)]
      have hdiff : ((chainCone φ).diff k).toFun (a, (B.deg k).zero) =
          ((chainCone φ).deg (k + 1)).add
            ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero)
            ((A.deg ((k + 1) + 1)).zero, (φ.map (k + 1)).toFun a) := by
        apply Prod.ext
        · exact ((A.deg ((k + 1) + 1)).add_zero _).symm
        · change (B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((φ.map (k + 1)).toFun a) =
            (B.deg (k + 1)).add (B.deg (k + 1)).zero ((φ.map (k + 1)).toFun a)
          rw [(B.diff k).map_zero]
      have hu_diff : (u.map (k + 1)).toFun (((chainCone φ).diff k).toFun (a, (B.deg k).zero)) =
          (W.deg (k + 1)).add
            ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero))
            ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, (φ.map (k + 1)).toFun a)) :=
        (congrArg (u.map (k + 1)).toFun hdiff).trans ((u.map (k + 1)).map_add _ _)
      rw [hu_diff, hS k ((φ.map (k + 1)).toFun a),
          (W.deg (k + 1)).add_assoc, (W.deg (k + 1)).add_assoc,
          (W.deg (k + 1)).add_comm ((S.h (k + 1)).toFun _) ((W.deg (k + 1)).neg _),
          ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
          ab_add_right_neg, (W.deg (k + 1)).zero_add,
          ab_map_neg (φ.map ((k + 1) + 1)), ab_map_neg (S.h (k + 1)), ab_neg_neg, φ.comm (k + 1) a]
  }
  refine ⟨v, (Quot.sound ⟨{
    h := fun k => {
      toFun := fun p => (S.h k).toFun p.2
      map_zero := (S.h k).map_zero
      map_add := fun a b => (S.h k).map_add a.2 b.2
    }
    htpy := fun k p => by
      change (W.deg (k + 1)).add ((u.map (k + 1)).toFun p)
        ((W.deg (k + 1)).neg ((W.deg (k + 1)).add ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero))
          ((W.deg (k + 1)).neg ((S.h (k + 1)).toFun ((φ.map ((k + 1) + 1)).toFun p.1))))) =
        (W.deg (k + 1)).add ((W.diff k).toFun ((S.h k).toFun p.2))
          ((S.h (k + 1)).toFun ((B.deg ((k + 1) + 1)).add ((B.diff (k + 1)).toFun p.2) ((φ.map ((k + 1) + 1)).toFun p.1)))
      have hp : p = ((chainCone φ).deg (k + 1)).add (p.1, (B.deg (k + 1)).zero) ((A.deg ((k + 1) + 1)).zero, p.2) :=
        Prod.ext ((A.deg ((k + 1) + 1)).add_zero _).symm ((B.deg (k + 1)).zero_add _).symm
      have hup : (u.map (k + 1)).toFun p =
          (W.deg (k + 1)).add ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero))
            ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)) :=
        (congrArg (u.map (k + 1)).toFun hp).trans ((u.map (k + 1)).map_add _ _)
      rw [hup]
      rw [ab_neg_add, ab_neg_neg, (W.deg (k + 1)).add_assoc,
          ← (W.deg (k + 1)).add_assoc ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)),
          (W.deg (k + 1)).add_comm ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)) ((W.deg (k + 1)).neg _),
          (W.deg (k + 1)).add_assoc ((W.deg (k + 1)).neg _),
          ← (W.deg (k + 1)).add_assoc ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero)),
          ab_add_right_neg, (W.deg (k + 1)).zero_add,
          hS k p.2, (S.h (k + 1)).map_add, (W.deg (k + 1)).add_assoc]
  }⟩).symm⟩

private lemma sq_comp {C : PreCat.{u}} {A B X Y X' Y' : C.Obj}
    {φ : C.Hom A B} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    {u₀ : C.Hom A X} {v₀ : C.Hom B Y} {u : C.Hom X X'} {v : C.Hom Y Y'}
    (h1 : C.comp φ v₀ = C.comp u₀ f) (h2 : C.comp f v = C.comp u f') :
    C.comp φ (C.comp v₀ v) = C.comp (C.comp u₀ u) f' := by
  rw [← C.comp_assoc, h1, C.comp_assoc, h2, ← C.comp_assoc]

private def KAbTriCat : TriCat.{1} where
  toPreCat := KAbPreCat
  zero := chainZero
  toZero := fun X => Quot.mk _ (chainZeroMap X chainZero)
  fromZero := fun X => Quot.mk _ (chainZeroMap chainZero X)
  toZero_unique := fun f => Quot.inductionOn f fun f' =>
    congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  fromZero_unique := fun f => Quot.inductionOn f fun f' =>
    congrArg (Quot.mk _) (chainMap_ext fun k _ => (f'.map k).map_zero)
  shift := chainShift
  shiftMap := KAbShiftMap
  shiftMap_id := KAbShiftMap_id
  shiftMap_comp := KAbShiftMap_comp
  unshift := chainUnshift
  unshiftMap := KAbUnshiftMap
  unshiftMap_id := fun _ => rfl
  unshiftMap_comp := fun f g => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  shiftUnshiftHom := fun X => Quot.mk _ (chainShiftUnshiftHom X)
  shiftUnshiftInv := fun X => Quot.mk _ (chainShiftUnshiftInv X)
  shiftUnshift_hom_inv := fun X => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_trans (congrArg X.deg (by omega)) (congrArg X.deg (by omega)) x)
  shiftUnshift_inv_hom := fun X => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_trans (congrArg X.deg (by omega)) (congrArg X.deg (by omega)) x)
  shiftUnshift_nat := fun f => Quot.inductionOn f fun f' => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_comm f' (by omega) x)
  unshiftShiftHom := fun X => Quot.mk _ (chainUnshiftShiftHom X)
  unshiftShiftInv := fun X => Quot.mk _ (chainUnshiftShiftInv X)
  unshiftShift_hom_inv := fun X => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_trans (congrArg X.deg (by omega)) (congrArg X.deg (by omega)) x)
  unshiftShift_inv_hom := fun X => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_trans (congrArg X.deg (by omega)) (congrArg X.deg (by omega)) x)
  unshiftShift_nat := fun f => Quot.inductionOn f fun f' => congrArg (Quot.mk _) (chainMap_ext fun k x =>
    abCast_comm f' (by omega) x)
  neg := KAbNeg
  neg_comp := fun f g => Quot.inductionOn f fun f' => Quot.inductionOn g fun g' =>
    congrArg (Quot.mk _) (chainMap_ext fun k x => ab_map_neg (g'.map k) ((f'.map k).toFun x))
  comp_neg := fun f g => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ =>
    congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  isDist := KAbIsDist
  dist_id := fun X => by
    have hcontract : ChainHtpy (chainId (chainCone (chainId X))) (chainZeroMap (chainCone (chainId X)) (chainCone (chainId X))) := {
      h := fun k => {
        toFun := fun p => (p.2, (X.deg k).zero)
        map_zero := rfl
        map_add := fun _ _ => Prod.ext rfl ((X.deg k).add_zero _).symm
      }
      htpy := fun k p => Prod.ext
        (by
          change (X.deg (k + 1 + 1)).add p.1 ((X.deg (k + 1 + 1)).neg (X.deg (k + 1 + 1)).zero) =
            (X.deg (k + 1 + 1)).add ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun p.2))
              ((X.deg (k + 1 + 1)).add ((X.diff (k + 1)).toFun p.2) p.1)
          rw [ab_neg_zero, (X.deg (k + 1 + 1)).add_zero, ← (X.deg (k + 1 + 1)).add_assoc,
              (X.deg (k + 1 + 1)).add_left_neg, (X.deg (k + 1 + 1)).zero_add])
        (by
          change (X.deg (k + 1)).add p.2 ((X.deg (k + 1)).neg (X.deg (k + 1)).zero) =
            (X.deg (k + 1)).add ((X.deg (k + 1)).add ((X.diff k).toFun (X.deg k).zero) p.2) (X.deg (k + 1)).zero
          rw [ab_neg_zero, (X.deg (k + 1)).add_zero, (X.diff k).map_zero, (X.deg (k + 1)).zero_add, (X.deg (k + 1)).add_zero])
    }
    let w : Iso KAbPreCat (chainCone (chainId X)) chainZero := {
      hom := Quot.mk _ (chainZeroMap (chainCone (chainId X)) chainZero)
      inv := Quot.mk _ (chainZeroMap chainZero (chainCone (chainId X)))
      hom_inv := (Quot.sound ⟨hcontract⟩).symm
      inv_hom := congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
    }
    refine ⟨X, X, chainId X, isoRefl (C := KAbPreCat) X, isoRefl (C := KAbPreCat) X, w,
      rfl,
      congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl),
      ?_⟩
    have h1 : KAbPreCat.comp (KAbPreCat.comp w.hom w.inv) (Quot.mk _ (chainConeProj (chainId X))) =
        Quot.mk _ (chainConeProj (chainId X)) := by rw [w.hom_inv]; rfl
    exact h1.symm.trans ((KAbPreCat.comp_assoc w.hom w.inv _).trans (congrArg (KAbPreCat.comp w.hom) (congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl))))
  dist_cone := fun {X Y} f => Quot.inductionOn f fun f' =>
    ⟨chainCone f', Quot.mk _ (chainConeInl f'), Quot.mk _ (chainConeProj f'),
      X, Y, f', isoRefl (C := KAbPreCat) X, isoRefl (C := KAbPreCat) Y, isoRefl (C := KAbPreCat) (chainCone f'),
      rfl, rfl, rfl⟩
  dist_iso := fun u v w ⟨A, B, φ, u₀, v₀, w₀, h1, h2, h3⟩ hf hg hh =>
    ⟨A, B, φ, isoComp u₀ u, isoComp v₀ v, isoComp w₀ w,
      sq_comp (C := KAbPreCat) h1 hf,
      sq_comp (C := KAbPreCat) h2 hg,
      (congrArg (KAbPreCat.comp _) (KAbShiftMap_comp u₀.hom u.hom)).trans (sq_comp (C := KAbPreCat) h3 hh)⟩
  dist_rotate := fun {X Y Z f g h} ⟨A, B, φ, u, v, w, h1, h2, h3⟩ => by
    obtain ⟨A', B', φ', u', v', w', h1', h2', h3'⟩ := KAb_dist_rotate_cone φ
    let su : Iso KAbPreCat (chainShift A) (chainShift X) := {
      hom := KAbShiftMap u.hom
      inv := KAbShiftMap u.inv
      hom_inv := (KAbShiftMap_comp u.hom u.inv).symm.trans (congrArg KAbShiftMap u.hom_inv)
      inv_hom := (KAbShiftMap_comp u.inv u.hom).symm.trans (congrArg KAbShiftMap u.inv_hom)
    }
    refine ⟨A', B', φ', isoComp u' v, isoComp v' w, isoComp w' su,
      sq_comp (C := KAbPreCat) h1' h2,
      sq_comp (C := KAbPreCat) h2' h3,
      ?_⟩
    refine (congrArg (KAbPreCat.comp _) (KAbShiftMap_comp u'.hom v.hom)).trans (sq_comp (C := KAbPreCat) h3' ?_)
    have hshift : KAbPreCat.comp (KAbShiftMap (Quot.mk _ φ)) (KAbShiftMap v.hom) =
        KAbPreCat.comp (KAbShiftMap u.hom) (KAbShiftMap f) :=
      (KAbShiftMap_comp _ _).symm.trans ((congrArg KAbShiftMap h1).trans (KAbShiftMap_comp _ _))
    have hneg1 : ∀ {P Q R : ChainCpx} (a : KAbHom P Q) (b : KAbHom Q R),
        KAbPreCat.comp (KAbNeg a) b = KAbNeg (KAbPreCat.comp a b) := fun a b =>
      Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
        congrArg (Quot.mk _) (chainMap_ext fun k x => ab_map_neg (b'.map k) ((a'.map k).toFun x))
    have hneg2 : ∀ {P Q R : ChainCpx} (a : KAbHom P Q) (b : KAbHom Q R),
        KAbPreCat.comp a (KAbNeg b) = KAbNeg (KAbPreCat.comp a b) := fun a b =>
      Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
        congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
    rw [hneg1, hneg2, hshift]
  dist_hom_exact_contra := fun {X Y Z W f g h} ⟨A, B, φ, u, v, w, _, h2, h3⟩ t hgt => by
    have hwt : KAbPreCat.comp (Quot.mk _ (chainConeInl φ)) (KAbPreCat.comp w.hom t) =
        Quot.mk _ (chainZeroMap B W) := by
      refine (KAbPreCat.comp_assoc _ _ _).symm.trans ((congrArg (fun x => KAbPreCat.comp x t) h2).trans
        ((KAbPreCat.comp_assoc _ _ _).trans ((congrArg (KAbPreCat.comp v.hom) hgt).trans ?_)))
      exact Quot.inductionOn v.hom fun _ => congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
    obtain ⟨wt', hwt'⟩ := Quot.exists_rep (KAbPreCat.comp w.hom t)
    rw [← hwt'] at hwt
    obtain ⟨v', hv'⟩ := KAb_dist_exact_cone φ wt' hwt
    refine ⟨KAbPreCat.comp (KAbShiftMap u.inv) (Quot.mk _ v'), ?_⟩
    have h1 : KAbPreCat.comp w.hom (KAbPreCat.comp h (KAbPreCat.comp (KAbShiftMap u.inv) (Quot.mk _ v'))) =
        KAbPreCat.comp w.hom t := by
      calc KAbPreCat.comp w.hom (KAbPreCat.comp h (KAbPreCat.comp (KAbShiftMap u.inv) (Quot.mk _ v')))
          = KAbPreCat.comp (KAbPreCat.comp w.hom h) (KAbPreCat.comp (KAbShiftMap u.inv) (Quot.mk _ v')) :=
            (KAbPreCat.comp_assoc _ _ _).symm
        _ = KAbPreCat.comp (KAbPreCat.comp (Quot.mk _ (chainConeProj φ)) (KAbShiftMap u.hom))
              (KAbPreCat.comp (KAbShiftMap u.inv) (Quot.mk _ v')) := by rw [← h3]
        _ = KAbPreCat.comp (Quot.mk _ (chainConeProj φ))
              (KAbPreCat.comp (KAbPreCat.comp (KAbShiftMap u.hom) (KAbShiftMap u.inv)) (Quot.mk _ v')) := by
            exact (KAbPreCat.comp_assoc _ _ _).trans (congrArg (KAbPreCat.comp _) (KAbPreCat.comp_assoc _ _ _).symm)
        _ = KAbPreCat.comp (Quot.mk _ (chainConeProj φ)) (Quot.mk _ v') := by
            have hu : KAbPreCat.comp (KAbShiftMap u.hom) (KAbShiftMap u.inv) = KAbPreCat.id (chainShift A) :=
              (KAbShiftMap_comp u.hom u.inv).symm.trans (congrArg KAbShiftMap u.hom_inv)
            rw [hu]; exact congrArg (KAbPreCat.comp _) (KAbPreCat.id_comp _)
        _ = KAbPreCat.comp w.hom t := hv'.trans hwt'
    have h2' := congrArg (KAbPreCat.comp w.inv) h1
    exact (KAbPreCat.id_comp _).symm.trans
      ((congrArg (fun x => KAbPreCat.comp x _) w.inv_hom.symm).trans
        ((KAbPreCat.comp_assoc _ _ _).trans
          (h2'.trans ((KAbPreCat.comp_assoc _ _ _).symm.trans
            ((congrArg (fun x => KAbPreCat.comp x _) w.inv_hom).trans (KAbPreCat.id_comp _))))))

private def chainHtpySymm {X Y : ChainCpx} {f g : ChainMap X Y} (H : ChainHtpy f g) : ChainHtpy g f where
  h := fun k => abHomNeg (H.h k)
  htpy := fun k x => by
    have h1 := congrArg (Y.deg (k + 1)).neg (H.htpy k x)
    rw [ab_neg_add, ab_neg_neg, (Y.deg (k + 1)).add_comm, ab_neg_add, ← ab_map_neg (Y.diff k)] at h1
    exact h1

private def chainHtpyTrans {X Y : ChainCpx} {f g h : ChainMap X Y} (H1 : ChainHtpy f g) (H2 : ChainHtpy g h) :
    ChainHtpy f h where
  h := fun k => abHomAdd (H1.h k) (H2.h k)
  htpy := fun k x => by
    have h1 := H1.htpy k x
    have h2 := H2.htpy k x
    have hadd : (Y.deg (k + 1)).add
        ((Y.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((Y.deg (k + 1)).neg ((g.map (k + 1)).toFun x)))
        ((Y.deg (k + 1)).add ((g.map (k + 1)).toFun x) ((Y.deg (k + 1)).neg ((h.map (k + 1)).toFun x))) =
        (Y.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((Y.deg (k + 1)).neg ((h.map (k + 1)).toFun x)) := by
      rw [(Y.deg (k + 1)).add_assoc, ← (Y.deg (k + 1)).add_assoc ((Y.deg (k + 1)).neg _),
          (Y.deg (k + 1)).add_left_neg, (Y.deg (k + 1)).zero_add]
    rw [← hadd, h1, h2]
    change _ = (Y.deg (k + 1)).add
      ((Y.diff k).toFun ((Y.deg k).add ((H1.h k).toFun x) ((H2.h k).toFun x)))
      ((Y.deg (k + 1)).add ((H1.h (k + 1)).toFun ((X.diff (k + 1)).toFun x)) ((H2.h (k + 1)).toFun ((X.diff (k + 1)).toFun x)))
    rw [(Y.diff k).map_add]
    rw [(Y.deg (k + 1)).add_assoc, ← (Y.deg (k + 1)).add_assoc ((H1.h (k + 1)).toFun _),
        (Y.deg (k + 1)).add_comm ((H1.h (k + 1)).toFun _) ((Y.diff k).toFun ((H2.h k).toFun x)),
        (Y.deg (k + 1)).add_assoc ((Y.diff k).toFun ((H2.h k).toFun x)),
        ← (Y.deg (k + 1)).add_assoc]

private lemma chainRel_equiv (X Y : ChainCpx) : Equivalence (@ChainRel X Y) where
  refl := fun f => ⟨chainHtpyRefl f⟩
  symm := fun ⟨H⟩ => ⟨chainHtpySymm H⟩
  trans := fun ⟨H1⟩ ⟨H2⟩ => ⟨chainHtpyTrans H1 H2⟩

/-- Direct sum `⊕_{i : Nat} F i` in `ChainCpx`. -/
private def chainCoprodObj (F : Nat → ChainCpx) : ChainCpx where
  deg := fun k => abDirectSum (fun i => (F i).deg k)
  diff := fun k => {
    toFun := fun x => ⟨fun i => ((F i).diff k).toFun (x.1 i), by
      obtain ⟨N, hN⟩ := x.2
      exact ⟨N, fun i hi => by dsimp only; exact (congrArg ((F i).diff k).toFun (hN i hi)).trans ((F i).diff k).map_zero⟩⟩
    map_zero := Subtype.ext (funext fun i => ((F i).diff k).map_zero)
    map_add := fun a b => Subtype.ext (funext fun i => ((F i).diff k).map_add (a.1 i) (b.1 i))
  }
  diff_sq := fun k x => Subtype.ext (funext fun i => (F i).diff_sq k (x.1 i))

private def chainCoprodInj (F : Nat → ChainCpx) (i : Nat) : ChainMap (F i) (chainCoprodObj F) where
  map := fun k => {
    toFun := fun x => ⟨fun j => if h : j = i then h ▸ x else ((F j).deg k).zero,
      ⟨i + 1, fun j hj => dif_neg (by omega)⟩⟩
    map_zero := Subtype.ext (funext fun j => by
      by_cases h : j = i
      · subst h; simp [chainCoprodObj, abDirectSum]
      · simp [h, chainCoprodObj, abDirectSum])
    map_add := fun a b => Subtype.ext (funext fun j => by
      by_cases h : j = i
      · subst h; simp [chainCoprodObj, abDirectSum]
      · simp [h, chainCoprodObj, abDirectSum, ((F j).deg k).add_zero])
  }
  comm := fun k x => Subtype.ext (funext fun j => by
    by_cases h : j = i
    · subst h; simp [chainCoprodObj, abDirectSum]
    · simp [h, chainCoprodObj, abDirectSum, ((F j).diff k).map_zero])

private noncomputable def abDirectSumDesc {F : Nat → AbGrp} {W : AbGrp} (g : (i : Nat) → AbHom (F i) W) :
    AbHom (abDirectSum F) W where
  toFun := fun x => abFinSum W (fun i => (g i).toFun (x.1 i)) (Classical.choose x.2)
  map_zero := abFinSum_eq_zero W _ _ (fun j _ => (g j).map_zero)
  map_add := fun a b => by
    let Na := Classical.choose a.2
    let Nb := Classical.choose b.2
    let Nab := Classical.choose ((abDirectSum F).add a b).2
    let M := Na + Nb + Nab
    have ha : abFinSum W (fun i => (g i).toFun (a.1 i)) M = abFinSum W (fun i => (g i).toFun (a.1 i)) Na :=
      abFinSum_zero_tail W _ Na (fun i hi => by rw [Classical.choose_spec a.2 i hi, (g i).map_zero]) M (by omega)
    have hb : abFinSum W (fun i => (g i).toFun (b.1 i)) M = abFinSum W (fun i => (g i).toFun (b.1 i)) Nb :=
      abFinSum_zero_tail W _ Nb (fun i hi => by rw [Classical.choose_spec b.2 i hi, (g i).map_zero]) M (by omega)
    have hab : abFinSum W (fun i => (g i).toFun (((abDirectSum F).add a b).1 i)) M =
        abFinSum W (fun i => (g i).toFun (((abDirectSum F).add a b).1 i)) Nab :=
      abFinSum_zero_tail W _ Nab (fun i hi => by rw [Classical.choose_spec ((abDirectSum F).add a b).2 i hi, (g i).map_zero]) M (by omega)
    rw [← ha, ← hb, ← hab, ← abFinSum_add]
    congr 1; funext i; exact (g i).map_add (a.1 i) (b.1 i)

private lemma abDirectSumDesc_eq {F : Nat → AbGrp} {W : AbGrp} (g : (i : Nat) → AbHom (F i) W)
    (x : (abDirectSum F).carrier) (N : Nat) (hN : ∀ i ≥ N, x.1 i = (F i).zero) :
    (abDirectSumDesc g).toFun x = abFinSum W (fun i => (g i).toFun (x.1 i)) N := by
  let Nx := Classical.choose x.2
  have h1 := abFinSum_zero_tail W (fun i => (g i).toFun (x.1 i)) Nx
    (fun i hi => by rw [Classical.choose_spec x.2 i hi, (g i).map_zero]) (Nx + N) (by omega)
  have h2 := abFinSum_zero_tail W (fun i => (g i).toFun (x.1 i)) N
    (fun i hi => by rw [hN i hi, (g i).map_zero]) (Nx + N) (by omega)
  exact h1.symm.trans h2

private noncomputable def chainCoprodDesc {F : Nat → ChainCpx} {W : ChainCpx}
    (g : (i : Nat) → ChainMap (F i) W) : ChainMap (chainCoprodObj F) W where
  map := fun k => abDirectSumDesc (fun i => (g i).map k)
  comm := fun k x => by
    obtain ⟨N, hN⟩ := x.2
    rw [abDirectSumDesc_eq _ x N hN,
        abDirectSumDesc_eq _ (((chainCoprodObj F).diff k).toFun x) N
          (fun i hi => by dsimp only [chainCoprodObj]; rw [hN i hi, ((F i).diff k).map_zero]),
        abFinSum_map]
    congr 1; funext i; exact (g i).comm k (x.1 i)

private lemma chainCoprodDesc_eq {F : Nat → ChainCpx} {W : ChainCpx} (f : ChainMap (chainCoprodObj F) W) :
    f = chainCoprodDesc (fun i => chainComp (chainCoprodInj F i) f) := by
  apply chainMap_ext; intro k x
  obtain ⟨N, hN⟩ := x.2
  dsimp only [chainCoprodDesc]
  rw [abDirectSumDesc_eq _ x N hN]
  have hx : x = abFinSum (abDirectSum (fun i => (F i).deg k))
      (fun i => ((chainCoprodInj F i).map k).toFun (x.1 i)) N := by
    apply Subtype.ext; funext j
    have hval : ∀ M, (abFinSum (abDirectSum (fun i => (F i).deg k))
        (fun i => ((chainCoprodInj F i).map k).toFun (x.1 i)) M).1 j =
        if j < M then x.1 j else ((F j).deg k).zero := by
      intro M
      induction M with
      | zero => rfl
      | succ m ih =>
        change ((F j).deg k).add _ _ = _
        rw [ih]
        by_cases hjm : j = m
        · subst hjm
          have h1 : ¬ j < j := Nat.lt_irrefl j
          have h2 : j < j + 1 := Nat.lt_succ_self j
          simp only [if_neg h1, if_pos h2, chainCoprodInj, ((F j).deg k).zero_add, dif_pos trivial]
        · have hne : j ≠ m := hjm
          change ((F j).deg k).add (if j < m then x.1 j else ((F j).deg k).zero)
            (if h : j = m then h ▸ x.1 m else ((F j).deg k).zero) = _
          rw [dif_neg hne, ((F j).deg k).add_zero]
          by_cases hlt : j < m
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    rw [hval N]
    by_cases hj : j < N
    · rw [if_pos hj]
    · rw [if_neg hj, hN j (by omega)]
  exact (congrArg (f.map k).toFun hx).trans (abFinSum_map (f.map k) _ N)

private noncomputable def KAbCoprod (F : Nat → ChainCpx) : Coprod KAbPreCat F where
  obj := chainCoprodObj F
  inj := fun i => Quot.mk _ (chainCoprodInj F i)
  desc := fun g => Quot.mk _ (chainCoprodDesc (fun i => Classical.choose (Quot.exists_rep (g i))))
  fac := fun {W} g i => by
    have hrep := Classical.choose_spec (Quot.exists_rep (g i))
    rw [← hrep]
    apply congrArg (Quot.mk _)
    apply chainMap_ext; intro k x
    dsimp only [chainComp, chainCoprodDesc, abHomComp]
    refine (abDirectSumDesc_eq (W := W.deg k) _ _ (i + 1) (fun j hj => dif_neg (show j ≠ i by omega))).trans ?_
    have hfun : (fun j => ((Classical.choose (Quot.exists_rep (g j))).map k).toFun
        ((((chainCoprodInj F i).map k).toFun x).1 j)) =
        (fun j => if j = i then ((Classical.choose (Quot.exists_rep (g i))).map k).toFun x else (W.deg k).zero) := by
      funext j
      by_cases h : j = i
      · subst h; simp [chainCoprodInj]
      · simp [h, chainCoprodInj, ((Classical.choose (Quot.exists_rep (g j))).map k).map_zero]
    rw [hfun]
    exact abFinSum_single' _ i _ (i + 1) (Nat.lt_succ_self i)
  uniq := fun h₁ h₂ hh => by
    obtain ⟨f₁, rfl⟩ := Quot.exists_rep h₁
    obtain ⟨f₂, rfl⟩ := Quot.exists_rep h₂
    have hrel : ∀ i, ChainRel (chainComp (chainCoprodInj F i) f₁) (chainComp (chainCoprodInj F i) f₂) :=
      fun i => quot_exact (chainRel_equiv (F i) _) (hh i)
    let H : (i : Nat) → ChainHtpy (chainComp (chainCoprodInj F i) f₁) (chainComp (chainCoprodInj F i) f₂) :=
      fun i => Classical.choice (hrel i)
    apply Quot.sound
    refine ⟨{
      h := fun k => abDirectSumDesc (fun i => (H i).h k)
      htpy := fun k x => by
        obtain ⟨N, hN⟩ := x.2
        have hf1 := congrArg (fun φ : ChainMap (chainCoprodObj F) _ => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq f₁)
        have hf2 := congrArg (fun φ : ChainMap (chainCoprodObj F) _ => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq f₂)
        rw [hf1, hf2]
        dsimp only [chainCoprodDesc]
        rw [abDirectSumDesc_eq _ x N hN, abDirectSumDesc_eq _ x N hN,
            abDirectSumDesc_eq _ x N hN,
            abDirectSumDesc_eq _ (((chainCoprodObj F).diff (k + 1)).toFun x) N
              (fun i hi => by dsimp only [chainCoprodObj]; exact (congrArg ((F i).diff (k + 1)).toFun (hN i hi)).trans ((F i).diff (k + 1)).map_zero),
            abFinSum_map]
        have hneg : ∀ (A : AbGrp) (u : Nat → A.carrier) (M : Nat),
            A.neg (abFinSum A u M) = abFinSum A (fun i => A.neg (u i)) M := by
          intro A u M
          induction M with
          | zero => exact ab_neg_zero A
          | succ m ih => simp only [abFinSum, ab_neg_add, ih]
        rw [hneg, ← abFinSum_add, ← abFinSum_add]
        congr 1; funext i
        exact (H i).htpy k (x.1 i)
    }⟩

/-- Direct product `∏_{i : Nat} F i` in `ChainCpx`. -/
private def chainProdObj (F : Nat → ChainCpx) : ChainCpx where
  deg := fun k => abDirectProd (fun i => (F i).deg k)
  diff := fun k => {
    toFun := fun x i => ((F i).diff k).toFun (x i)
    map_zero := funext fun i => ((F i).diff k).map_zero
    map_add := fun a b => funext fun i => ((F i).diff k).map_add (a i) (b i)
  }
  diff_sq := fun k x => funext fun i => (F i).diff_sq k (x i)

private def chainProdProj (F : Nat → ChainCpx) (i : Nat) : ChainMap (chainProdObj F) (F i) where
  map := fun _ => {
    toFun := fun x => x i
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  comm := fun _ _ => rfl

private def chainProdLift {W : ChainCpx} {F : Nat → ChainCpx} (g : (i : Nat) → ChainMap W (F i)) :
    ChainMap W (chainProdObj F) where
  map := fun k => {
    toFun := fun x i => ((g i).map k).toFun x
    map_zero := funext fun i => ((g i).map k).map_zero
    map_add := fun a b => funext fun i => ((g i).map k).map_add a b
  }
  comm := fun k x => funext fun i => (g i).comm k x

private noncomputable def KAbProdCone (F : Nat → ChainCpx) : ProdCone KAbPreCat F where
  obj := chainProdObj F
  proj := fun i => Quot.mk _ (chainProdProj F i)
  lift := fun g => Quot.mk _ (chainProdLift (fun i => Classical.choose (Quot.exists_rep (g i))))
  fac := fun {W} g i => by
    have hrep := Classical.choose_spec (Quot.exists_rep (g i))
    rw [← hrep]
    exact congrArg (Quot.mk _) (chainMap_ext fun _ _ => rfl)
  uniq := fun h₁ h₂ hh => by
    obtain ⟨f₁, rfl⟩ := Quot.exists_rep h₁
    obtain ⟨f₂, rfl⟩ := Quot.exists_rep h₂
    have hrel : ∀ i, ChainRel (chainComp f₁ (chainProdProj F i)) (chainComp f₂ (chainProdProj F i)) :=
      fun i => quot_exact (chainRel_equiv _ (F i)) (hh i)
    let H : (i : Nat) → ChainHtpy (chainComp f₁ (chainProdProj F i)) (chainComp f₂ (chainProdProj F i)) :=
      fun i => Classical.choice (hrel i)
    apply Quot.sound
    refine ⟨{
      h := fun k => {
        toFun := fun x i => ((H i).h k).toFun x
        map_zero := funext fun i => ((H i).h k).map_zero
        map_add := fun a b => funext fun i => ((H i).h k).map_add a b
      }
      htpy := fun k x => funext fun i => (H i).htpy k x
    }⟩

private lemma KAbHasCoprods : HasCoprods KAbTriCat.toPreCat Nat := fun F => ⟨KAbCoprod F⟩
private lemma KAbHasProds : HasProds KAbTriCat.toPreCat Nat := fun F => ⟨KAbProdCone F⟩

/-! ### Counterexample 1: `D₁ = D_{≥ 0}` in `K(Ab)` -/

private def IsConcentratedGe0 (Y : ChainCpx) : Prop :=
  ∀ k : Int, k < 0 → ∀ x : (Y.deg k).carrier, x = (Y.deg k).zero

private def D1Subcat : FullRepleteSubcat KAbTriCat where
  mem X := ∃ Y : ChainCpx, Nonempty (Iso KAbPreCat X Y) ∧ IsConcentratedGe0 Y
  replete := fun e ⟨Y, ⟨eY⟩, hY⟩ => ⟨Y, ⟨isoComp ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩ eY⟩, hY⟩

/-- Canonical truncation `τ_{≥ 0} X`: `0` in degrees `< 0`, `coker(d_X^{-1})` in degree `0`, `X^k` in `k ≥ 1`. -/
private def truncGe0Deg (X : ChainCpx) : Int → AbGrp
  | Int.negSucc _ => abZero
  | Int.ofNat 0 => abCoker (X.diff (-1))
  | Int.ofNat (n + 1) => X.deg (Int.ofNat (n + 1))

private def truncGe0 (X : ChainCpx) : ChainCpx where
  deg := truncGe0Deg X
  diff := fun k =>
    match k with
    | Int.negSucc 0 => abHomZero abZero (abCoker (X.diff (-1)))
    | Int.negSucc (_ + 1) => abHomZero abZero abZero
    | Int.ofNat 0 => {
        toFun := Quot.lift (fun x => (X.diff 0).toFun x)
          (fun x y ⟨a, ha⟩ => by
            apply ab_sub_eq_zero (X.deg (0 + 1))
            rw [← ab_map_neg (X.diff 0), ← (X.diff 0).map_add]
            exact (congrArg (X.diff 0).toFun ha).trans (X.diff_sq (-1) a))
        map_zero := (X.diff 0).map_zero
        map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => (X.diff 0).map_add x y
      }
    | Int.ofNat (n + 1) => X.diff (Int.ofNat (n + 1))
  diff_sq := fun k x => by
    match k with
    | Int.negSucc 0 => exact (X.diff 0).map_zero
    | Int.negSucc 1 => rfl
    | Int.negSucc (_ + 2) => rfl
    | Int.ofNat 0 => exact Quot.inductionOn x fun a => X.diff_sq 0 a
    | Int.ofNat (n + 1) => exact X.diff_sq (Int.ofNat (n + 1)) x

private def truncGe0Unit (X : ChainCpx) : ChainMap X (truncGe0 X) where
  map := fun k =>
    match k with
    | Int.negSucc n => abHomZero (X.deg (Int.negSucc n)) abZero
    | Int.ofNat 0 => {
        toFun := fun x => Quot.mk _ x
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
    | Int.ofNat (n + 1) => abHomId (X.deg (Int.ofNat (n + 1)))
  comm := fun k x => by
    match k with
    | Int.negSucc 0 =>
      let x' : (X.deg (-1)).carrier := x
      exact (Quot.sound ⟨(X.deg (-1)).neg x', by
        rw [(X.deg (-1 + 1)).zero_add, ab_map_neg (X.diff (-1))]⟩ :
        Quot.mk (abCokerRel (X.diff (-1))) (X.deg (-1 + 1)).zero = Quot.mk _ ((X.diff (-1)).toFun x'))
    | Int.negSucc (_ + 1) => rfl
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl

private def truncGe0ExtendMap {X Y : ChainCpx} (hY : IsConcentratedGe0 Y) (f : ChainMap X Y) :
    ChainMap (truncGe0 X) Y where
  map := fun k =>
    match k with
    | Int.negSucc n => abHomZero abZero (Y.deg (Int.negSucc n))
    | Int.ofNat 0 => {
        toFun := Quot.lift (fun x => (f.map 0).toFun x)
          (fun x y ⟨a, ha⟩ => by
            apply ab_sub_eq_zero (Y.deg 0)
            rw [← ab_map_neg (f.map 0), ← (f.map 0).map_add]
            have h1 := (congrArg (f.map 0).toFun ha).trans (f.comm (-1) a).symm
            have ha0 : (f.map (-1)).toFun a = (Y.deg (-1)).zero := hY (-1) (by omega) _
            exact h1.trans (by rw [ha0, (Y.diff (-1)).map_zero]; rfl))
        map_zero := (f.map 0).map_zero
        map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => (f.map 0).map_add x y
      }
    | Int.ofNat (n + 1) => f.map (Int.ofNat (n + 1))
  comm := fun k x => by
    match k with
    | Int.negSucc 0 =>
      change (Y.diff (-1)).toFun (Y.deg (-1)).zero = (f.map 0).toFun (X.deg 0).zero
      rw [(f.map 0).map_zero]
      exact (Y.diff (-1)).map_zero
    | Int.negSucc (n + 1) => exact (Y.diff (Int.negSucc (n + 1))).map_zero
    | Int.ofNat 0 => exact Quot.inductionOn x fun a => f.comm 0 a
    | Int.ofNat (n + 1) => exact f.comm (Int.ofNat (n + 1)) x

private lemma truncGe0ExtendMap_fac {X Y : ChainCpx} (hY : IsConcentratedGe0 Y) (f : ChainMap X Y) :
    chainComp (truncGe0Unit X) (truncGe0ExtendMap hY f) = f := by
  apply chainMap_ext; intro k x
  match k with
  | Int.negSucc n => exact (hY (Int.negSucc n) (by omega) _).symm
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl

private def truncGe0ExtendMap_uniq {X Y : ChainCpx} (hY : IsConcentratedGe0 Y)
    (g₁ g₂ : ChainMap (truncGe0 X) Y)
    (H : ChainHtpy (chainComp (truncGe0Unit X) g₁) (chainComp (truncGe0Unit X) g₂)) :
    ChainHtpy g₁ g₂ where
  h := fun k =>
    match k with
    | Int.negSucc n => abHomZero (truncGe0Deg X (Int.negSucc n + 1)) (Y.deg (Int.negSucc n))
    | Int.ofNat n => H.h (Int.ofNat n)
  htpy := fun k x => by
    match k with
    | Int.negSucc 0 =>
      refine Quot.inductionOn x fun a => ?_
      have h1 := H.htpy (Int.negSucc 0) a
      have h0 : (H.h (Int.negSucc 0)).toFun a = (Y.deg (Int.negSucc 0)).zero := hY (Int.negSucc 0) (by omega) _
      rw [h0] at h1
      exact h1
    | Int.negSucc (n + 1) =>
      have h1 : ((g₁.map (Int.negSucc (n + 1) + 1)).toFun x) = (Y.deg (Int.negSucc (n + 1) + 1)).zero :=
        hY (Int.negSucc (n + 1) + 1) (by omega) _
      have h2 : ((g₂.map (Int.negSucc (n + 1) + 1)).toFun x) = (Y.deg (Int.negSucc (n + 1) + 1)).zero :=
        hY (Int.negSucc (n + 1) + 1) (by omega) _
      have h3 : (Y.diff (Int.negSucc (n + 1))).toFun (Y.deg (Int.negSucc (n + 1))).zero =
          (Y.deg (Int.negSucc (n + 1) + 1)).zero := (Y.diff (Int.negSucc (n + 1))).map_zero
      change (Y.deg (Int.negSucc (n + 1) + 1)).add _ ((Y.deg _).neg _) =
        (Y.deg _).add ((Y.diff (Int.negSucc (n + 1))).toFun (Y.deg (Int.negSucc (n + 1))).zero)
          (Y.deg (Int.negSucc (n + 1) + 1)).zero
      rw [h1, h2, h3, ab_neg_zero, (Y.deg _).add_zero]
    | Int.ofNat n => exact H.htpy (Int.ofNat n) x

private noncomputable def D1Reflection : Reflection KAbTriCat D1Subcat where
  obj := truncGe0
  mem_obj := fun X => ⟨truncGe0 X, ⟨isoRefl (C := KAbPreCat) (truncGe0 X)⟩, fun k hk x => by
    match k with
    | Int.negSucc _ => rfl
    | Int.ofNat m => exact False.elim (by cases hk)⟩
  unit := fun X => Quot.mk _ (truncGe0Unit X)
  extend := fun {X Y} hY f => by
    let Y' := Classical.choose hY
    let hY' := Classical.choose_spec hY
    let e : Iso KAbPreCat Y Y' := Classical.choice hY'.1
    let f' : ChainMap X Y' := Classical.choose (Quot.exists_rep (KAbPreCat.comp f e.hom))
    exact KAbPreCat.comp (Quot.mk _ (truncGe0ExtendMap hY'.2 f')) e.inv
  extend_fac := fun {X Y} hY f => by
    let Y' := Classical.choose hY
    let hY' := Classical.choose_spec hY
    let e : Iso KAbPreCat Y Y' := Classical.choice hY'.1
    let f' : ChainMap X Y' := Classical.choose (Quot.exists_rep (KAbPreCat.comp f e.hom))
    have hf' : Quot.mk _ f' = KAbPreCat.comp f e.hom :=
      Classical.choose_spec (Quot.exists_rep (KAbPreCat.comp f e.hom))
    have hfac : KAbPreCat.comp (Quot.mk _ (truncGe0Unit X)) (Quot.mk _ (truncGe0ExtendMap hY'.2 f')) = Quot.mk _ f' :=
      congrArg (Quot.mk _) (truncGe0ExtendMap_fac hY'.2 f')
    exact (KAbPreCat.comp_assoc _ _ _).symm.trans
      ((congrArg (fun u => KAbPreCat.comp u e.inv) hfac).trans
        ((congrArg (fun u => KAbPreCat.comp u e.inv) hf').trans
          ((KAbPreCat.comp_assoc _ _ _).trans
            ((congrArg (KAbPreCat.comp f) e.hom_inv).trans (KAbPreCat.comp_id f)))))
  extend_uniq := fun {X Y} hY g₁ g₂ h => by
    obtain ⟨Y', ⟨e⟩, hY'⟩ := hY
    obtain ⟨g₁', hg₁'⟩ := Quot.exists_rep (KAbPreCat.comp g₁ e.hom)
    obtain ⟨g₂', hg₂'⟩ := Quot.exists_rep (KAbPreCat.comp g₂ e.hom)
    have hcomp : KAbPreCat.comp (Quot.mk _ (truncGe0Unit X)) (Quot.mk _ g₁') =
        KAbPreCat.comp (Quot.mk _ (truncGe0Unit X)) (Quot.mk _ g₂') := by
      rw [hg₁', hg₂']
      exact (KAbPreCat.comp_assoc _ _ _).symm.trans
        ((congrArg (fun u => KAbPreCat.comp u e.hom) h).trans (KAbPreCat.comp_assoc _ _ _))
    have hrel := quot_exact (chainRel_equiv X Y') hcomp
    obtain ⟨H⟩ := hrel
    have hge : KAbPreCat.comp g₁ e.hom = KAbPreCat.comp g₂ e.hom := by
      rw [← hg₁', ← hg₂']
      exact Quot.sound ⟨truncGe0ExtendMap_uniq hY' g₁' g₂' H⟩
    exact (KAbPreCat.comp_id g₁).symm.trans
      ((congrArg (KAbPreCat.comp g₁) e.hom_inv.symm).trans
        ((KAbPreCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun u => KAbPreCat.comp u e.inv) hge).trans
            ((KAbPreCat.comp_assoc _ _ _).trans
              ((congrArg (KAbPreCat.comp g₂) e.hom_inv).trans (KAbPreCat.comp_id g₂))))))

/-- `ℤ[0]`: `ℤ` concentrated in degree 0, 0 elsewhere. -/
private def chainInt0Deg : Int → AbGrp
  | Int.ofNat 0 => abInt
  | _ => abZero

private def chainInt0 : ChainCpx where
  deg := chainInt0Deg
  diff := fun k => abHomZero (chainInt0Deg k) (chainInt0Deg (k + 1))
  diff_sq := fun _ _ => rfl

/-- `D₁` is closed under countable coproducts. -/
private lemma D1ClosedUnderCoprods : ClosedUnderCoprods KAbTriCat D1Subcat Nat := by
  intro F P hF
  let G : Nat → KAbTriCat.Obj := fun i => Classical.choose (hF i)
  let hG : ∀ i, Nonempty (Iso KAbTriCat.toPreCat (F i) (G i)) ∧ IsConcentratedGe0 (G i) :=
    fun i => Classical.choose_spec (hF i)
  let e : (i : Nat) → Iso KAbTriCat.toPreCat (F i) (G i) := fun i => Classical.choice (hG i).1
  let Q : Coprod KAbTriCat.toPreCat G := KAbCoprod G
  let α : KAbTriCat.Hom P.obj Q.obj := P.desc (fun i => KAbTriCat.comp (e i).hom (Q.inj i))
  let β : KAbTriCat.Hom Q.obj P.obj := Q.desc (fun i => KAbTriCat.comp (e i).inv (P.inj i))
  have hαβ : KAbTriCat.comp α β = KAbTriCat.id P.obj := by
    apply P.uniq; intro i
    rw [← KAbTriCat.comp_assoc, P.fac, KAbTriCat.comp_assoc, Q.fac, ← KAbTriCat.comp_assoc,
        (e i).hom_inv, KAbTriCat.id_comp, KAbTriCat.comp_id]
  have hβα : KAbTriCat.comp β α = KAbTriCat.id Q.obj := by
    apply Q.uniq; intro i
    rw [← KAbTriCat.comp_assoc, Q.fac, KAbTriCat.comp_assoc, P.fac, ← KAbTriCat.comp_assoc,
        (e i).inv_hom, KAbTriCat.id_comp, KAbTriCat.comp_id]
  refine ⟨Q.obj, ⟨⟨α, β, hαβ, hβα⟩⟩, fun k hk x => ?_⟩
  apply Subtype.ext; funext i
  exact (hG i).2 k hk (x.1 i)

/-- `D₁` is NOT triangulated: `ℤ[0] ∈ D₁` but `ℤ[0][1] ∉ D₁`. -/
private lemma D1NotTri : ¬ IsTriSubcat KAbTriCat D1Subcat := by
  intro htri
  have hZ : D1Subcat.mem chainInt0 :=
    ⟨chainInt0, ⟨isoRefl (C := KAbPreCat) chainInt0⟩, fun k hk x => by
      match k with
      | Int.negSucc _ => rfl
      | Int.ofNat m => exact False.elim (by cases hk)⟩
  have hshiftZ : D1Subcat.mem (chainShift chainInt0) := htri.2.1 chainInt0 hZ
  obtain ⟨Y, ⟨e⟩, hY⟩ := hshiftZ
  obtain ⟨f, hf⟩ := Quot.exists_rep e.hom
  obtain ⟨g, hg⟩ := Quot.exists_rep e.inv
  have hfg : KAbPreCat.comp (Quot.mk _ f) (Quot.mk _ g) = Quot.mk _ (chainId (chainShift chainInt0)) := by
    rw [hf, hg]; exact e.hom_inv
  obtain ⟨H⟩ := quot_exact (chainRel_equiv (chainShift chainInt0) (chainShift chainInt0)) hfg
  let one : ((chainShift chainInt0).deg (-2 + 1)).carrier := (1 : Int)
  have h1 := H.htpy (-2) one
  have hf0 : (f.map (-2 + 1)).toFun one = (Y.deg (-2 + 1)).zero := hY (-2 + 1) (by omega) _
  have hcomp0 : ((chainComp f g).map (-2 + 1)).toFun one = (0 : Int) := by
    change (g.map (-2 + 1)).toFun ((f.map (-2 + 1)).toFun one) = (0 : Int)
    rw [hf0]; exact (g.map (-2 + 1)).map_zero
  change Int.add (((chainComp f g).map (-2 + 1)).toFun one) (Int.neg (1 : Int)) =
    Int.add (((chainShift chainInt0).diff (-2)).toFun ((H.h (-2)).toFun one))
      ((H.h (-2 + 1)).toFun (((chainShift chainInt0).diff (-2 + 1)).toFun one)) at h1
  rw [hcomp0] at h1
  have hdiff0 : ((chainShift chainInt0).diff (-2)).toFun ((H.h (-2)).toFun one) = (0 : Int) := rfl
  have hdiff1 : ((H.h (-2 + 1)).toFun (((chainShift chainInt0).diff (-2 + 1)).toFun one)) = (0 : Int) :=
    (H.h (-2 + 1)).map_zero
  rw [hdiff0, hdiff1] at h1
  exact absurd h1 (by decide)

/-- Part 2: Counterexample 1 in `K(Ab)`. -/
private lemma part2 :
    ∃ (C₁ : TriCat.{1}) (D₁ : FullRepleteSubcat C₁),
      (∃ h : C₁.Obj = ChainCpx, ∀ X Y : ChainCpx,
        C₁.Hom (h.symm ▸ X) (h.symm ▸ Y) = KAbHom X Y) ∧
      HasCoprods C₁.toPreCat Nat ∧
      HasProds C₁.toPreCat Nat ∧
      IsReflective C₁ D₁ ∧
      ClosedUnderCoprods C₁ D₁ Nat ∧
      ¬ IsTriSubcat C₁ D₁ ∧
      ¬ IsLocalizing C₁ D₁ Nat :=
  ⟨KAbTriCat, D1Subcat, ⟨rfl, fun _ _ => rfl⟩, KAbHasCoprods, KAbHasProds,
    ⟨D1Reflection⟩, D1ClosedUnderCoprods, D1NotTri, fun h => D1NotTri h.1⟩

/-! ## Part 3: K(Star(Ab)) and Counterexample 2 -/

private lemma starMap_ext {X Y : StarCpx} {f g : StarMap X Y}
    (ha : f.apexMap = g.apexMap) (hl : ∀ m, f.leafMap m = g.leafMap m) : f = g := by
  cases f; cases g; congr; funext m; exact hl m

private def starZero : StarCpx where
  apex := chainZero
  leaf := fun _ => chainZero
  proj := fun _ => chainZeroMap chainZero chainZero

private def starId (X : StarCpx) : StarMap X X where
  apexMap := chainId X.apex
  leafMap := fun m => chainId (X.leaf m)
  comm := fun _ _ _ => rfl

private def starComp {X Y Z : StarCpx} (f : StarMap X Y) (g : StarMap Y Z) : StarMap X Z where
  apexMap := chainComp f.apexMap g.apexMap
  leafMap := fun m => chainComp (f.leafMap m) (g.leafMap m)
  comm := fun m k x => by
    change ((g.leafMap m).map k).toFun (((f.leafMap m).map k).toFun (((X.proj m).map k).toFun x)) =
      ((Z.proj m).map k).toFun ((g.apexMap.map k).toFun ((f.apexMap.map k).toFun x))
    rw [f.comm m k x, g.comm m k]

private def starZeroMap (X Y : StarCpx) : StarMap X Y where
  apexMap := chainZeroMap X.apex Y.apex
  leafMap := fun m => chainZeroMap (X.leaf m) (Y.leaf m)
  comm := fun m k _ => ((Y.proj m).map k).map_zero.symm

private def starNeg {X Y : StarCpx} (f : StarMap X Y) : StarMap X Y where
  apexMap := chainNeg f.apexMap
  leafMap := fun m => chainNeg (f.leafMap m)
  comm := fun m k x => by
    change ((Y.leaf m).deg k).neg (((f.leafMap m).map k).toFun (((X.proj m).map k).toFun x)) =
      ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((f.apexMap.map k).toFun x))
    rw [ab_map_neg, f.comm m k x]

private def starHtpyRefl {X Y : StarCpx} (f : StarMap X Y) : StarHtpy f f where
  apexH := chainHtpyRefl f.apexMap
  leafH := fun m => chainHtpyRefl (f.leafMap m)
  commH := fun m k _ => ((Y.proj m).map k).map_zero.symm

private def starHtpyCompLeft {X Y Z : StarCpx} (f : StarMap X Y) {g₁ g₂ : StarMap Y Z}
    (H : StarHtpy g₁ g₂) : StarHtpy (starComp f g₁) (starComp f g₂) where
  apexH := chainHtpyCompLeft f.apexMap H.apexH
  leafH := fun m => chainHtpyCompLeft (f.leafMap m) (H.leafH m)
  commH := fun m k x => by
    change ((H.leafH m).h k).toFun (((f.leafMap m).map (k + 1)).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Z.proj m).map k).toFun ((H.apexH.h k).toFun ((f.apexMap.map (k + 1)).toFun x))
    rw [f.comm m (k + 1) x, H.commH m k]

private def starHtpyCompRight {X Y Z : StarCpx} {f₁ f₂ : StarMap X Y} (g : StarMap Y Z)
    (H : StarHtpy f₁ f₂) : StarHtpy (starComp f₁ g) (starComp f₂ g) where
  apexH := chainHtpyCompRight g.apexMap H.apexH
  leafH := fun m => chainHtpyCompRight (g.leafMap m) (H.leafH m)
  commH := fun m k x => by
    change ((g.leafMap m).map k).toFun (((H.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Z.proj m).map k).toFun ((g.apexMap.map k).toFun ((H.apexH.h k).toFun x))
    rw [H.commH m k x, g.comm m k]

private def starHtpyNeg {X Y : StarCpx} {f g : StarMap X Y} (H : StarHtpy f g) :
    StarHtpy (starNeg f) (starNeg g) where
  apexH := chainHtpyNeg H.apexH
  leafH := fun m => chainHtpyNeg (H.leafH m)
  commH := fun m k x => by
    change ((Y.leaf m).deg k).neg (((H.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((H.apexH.h k).toFun x))
    rw [ab_map_neg, H.commH m k x]

private lemma starRel_equiv (X Y : StarCpx) : Equivalence (@StarRel X Y) where
  refl := fun f => ⟨starHtpyRefl f⟩
  symm := fun ⟨H⟩ => ⟨{
    apexH := chainHtpySymm H.apexH
    leafH := fun m => chainHtpySymm (H.leafH m)
    commH := fun m k x => by
      change ((Y.leaf m).deg k).neg (((H.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
        ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((H.apexH.h k).toFun x))
      rw [ab_map_neg, H.commH m k x]
  }⟩
  trans := fun ⟨H1⟩ ⟨H2⟩ => ⟨{
    apexH := chainHtpyTrans H1.apexH H2.apexH
    leafH := fun m => chainHtpyTrans (H1.leafH m) (H2.leafH m)
    commH := fun m k x => by
      change ((Y.leaf m).deg k).add (((H1.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x))
          (((H2.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
        ((Y.proj m).map k).toFun ((Y.apex.deg k).add ((H1.apexH.h k).toFun x) ((H2.apexH.h k).toFun x))
      rw [((Y.proj m).map k).map_add, H1.commH m k x, H2.commH m k x]
  }⟩

private def KStarPreCat : PreCat.{1} where
  Obj := StarCpx
  Hom := KStarHom
  id := fun X => Quot.mk _ (starId X)
  comp := fun f g =>
    Quot.lift (fun f' =>
      Quot.lift (fun g' => Quot.mk _ (starComp f' g'))
        (fun _ _ ⟨H⟩ => Quot.sound ⟨starHtpyCompLeft f' H⟩) g)
      (fun _ _ ⟨H⟩ => Quot.inductionOn g fun g' => Quot.sound ⟨starHtpyCompRight g' H⟩) f
  id_comp := fun f => Quot.inductionOn f fun _ => congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  comp_id := fun f => Quot.inductionOn f fun _ => congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  comp_assoc := fun f g h => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => Quot.inductionOn h fun _ =>
    congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)

private def KStarNeg {X Y : StarCpx} (f : KStarHom X Y) : KStarHom X Y :=
  Quot.lift (fun f' => Quot.mk _ (starNeg f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨starHtpyNeg H⟩) f

private def starShift (X : StarCpx) : StarCpx where
  apex := chainShift X.apex
  leaf := fun m => chainShift (X.leaf m)
  proj := fun m => chainShiftMap (X.proj m)

private def starShiftMap {X Y : StarCpx} (f : StarMap X Y) : StarMap (starShift X) (starShift Y) where
  apexMap := chainShiftMap f.apexMap
  leafMap := fun m => chainShiftMap (f.leafMap m)
  comm := fun m k x => f.comm m (k + 1) x

private def starShiftHtpy {X Y : StarCpx} {f g : StarMap X Y} (H : StarHtpy f g) :
    StarHtpy (starShiftMap f) (starShiftMap g) where
  apexH := chainShiftHtpy H.apexH
  leafH := fun m => chainShiftHtpy (H.leafH m)
  commH := fun m k x => by
    change ((Y.leaf m).deg (k + 1)).neg (((H.leafH m).h (k + 1)).toFun (((X.proj m).map ((k + 1) + 1)).toFun x)) =
      ((Y.proj m).map (k + 1)).toFun ((Y.apex.deg (k + 1)).neg ((H.apexH.h (k + 1)).toFun x))
    rw [ab_map_neg, H.commH m (k + 1) x]

private def KStarShiftMap {X Y : StarCpx} (f : KStarHom X Y) : KStarHom (starShift X) (starShift Y) :=
  Quot.lift (fun f' => Quot.mk _ (starShiftMap f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨starShiftHtpy H⟩) f

private lemma KStarShiftMap_id (X : StarCpx) :
    KStarShiftMap (KStarPreCat.id X) = KStarPreCat.id (starShift X) := rfl

private lemma KStarShiftMap_comp {X Y Z : StarCpx} (f : KStarHom X Y) (g : KStarHom Y Z) :
    KStarShiftMap (KStarPreCat.comp f g) = KStarPreCat.comp (KStarShiftMap f) (KStarShiftMap g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

private def starUnshift (X : StarCpx) : StarCpx where
  apex := chainUnshift X.apex
  leaf := fun m => chainUnshift (X.leaf m)
  proj := fun m => chainUnshiftMap (X.proj m)

private def starUnshiftMap {X Y : StarCpx} (f : StarMap X Y) : StarMap (starUnshift X) (starUnshift Y) where
  apexMap := chainUnshiftMap f.apexMap
  leafMap := fun m => chainUnshiftMap (f.leafMap m)
  comm := fun m k x => f.comm m (k - 1) x

private def starUnshiftHtpy {X Y : StarCpx} {f g : StarMap X Y} (H : StarHtpy f g) :
    StarHtpy (starUnshiftMap f) (starUnshiftMap g) where
  apexH := chainUnshiftHtpy H.apexH
  leafH := fun m => chainUnshiftHtpy (H.leafH m)
  commH := fun m k x => by
    change ((Y.leaf m).deg (k - 1)).neg (((H.leafH m).h (k - 1)).toFun
        ((abCast (congrArg (X.leaf m).deg (by omega))).toFun (((X.proj m).map (k + 1 - 1)).toFun x))) =
      ((Y.proj m).map (k - 1)).toFun ((Y.apex.deg (k - 1)).neg ((H.apexH.h (k - 1)).toFun
        ((abCast (congrArg X.apex.deg (by omega))).toFun x)))
    rw [ab_map_neg, ← H.commH m (k - 1), ← abCast_comm (X.proj m) (by omega) x]

private def KStarUnshiftMap {X Y : StarCpx} (f : KStarHom X Y) : KStarHom (starUnshift X) (starUnshift Y) :=
  Quot.lift (fun f' => Quot.mk _ (starUnshiftMap f')) (fun _ _ ⟨H⟩ => Quot.sound ⟨starUnshiftHtpy H⟩) f

private def starShiftUnshiftHom (X : StarCpx) : StarMap (starShift (starUnshift X)) X where
  apexMap := chainShiftUnshiftHom X.apex
  leafMap := fun m => chainShiftUnshiftHom (X.leaf m)
  comm := fun m k x => abCast_comm (X.proj m) (by omega) x

private def starShiftUnshiftInv (X : StarCpx) : StarMap X (starShift (starUnshift X)) where
  apexMap := chainShiftUnshiftInv X.apex
  leafMap := fun m => chainShiftUnshiftInv (X.leaf m)
  comm := fun m k x => abCast_comm (X.proj m) (by omega) x

private def starUnshiftShiftHom (X : StarCpx) : StarMap (starUnshift (starShift X)) X where
  apexMap := chainUnshiftShiftHom X.apex
  leafMap := fun m => chainUnshiftShiftHom (X.leaf m)
  comm := fun m k x => abCast_comm (X.proj m) (by omega) x

private def starUnshiftShiftInv (X : StarCpx) : StarMap X (starUnshift (starShift X)) where
  apexMap := chainUnshiftShiftInv X.apex
  leafMap := fun m => chainUnshiftShiftInv (X.leaf m)
  comm := fun m k x => abCast_comm (X.proj m) (by omega) x

private def starCone {X Y : StarCpx} (f : StarMap X Y) : StarCpx where
  apex := chainCone f.apexMap
  leaf := fun m => chainCone (f.leafMap m)
  proj := fun m => {
    map := fun k => {
      toFun := fun p => (((X.proj m).map (k + 1)).toFun p.1, ((Y.proj m).map k).toFun p.2)
      map_zero := Prod.ext ((X.proj m).map (k + 1)).map_zero ((Y.proj m).map k).map_zero
      map_add := fun a b => Prod.ext (((X.proj m).map (k + 1)).map_add a.1 b.1) (((Y.proj m).map k).map_add a.2 b.2)
    }
    comm := fun k p => Prod.ext
      (by
        change ((X.leaf m).deg ((k + 1) + 1)).neg (((X.leaf m).diff (k + 1)).toFun (((X.proj m).map (k + 1)).toFun p.1)) =
          ((X.proj m).map ((k + 1) + 1)).toFun ((X.apex.deg ((k + 1) + 1)).neg ((X.apex.diff (k + 1)).toFun p.1))
        rw [ab_map_neg, (X.proj m).comm (k + 1) p.1])
      (by
        change ((Y.leaf m).deg (k + 1)).add (((Y.leaf m).diff k).toFun (((Y.proj m).map k).toFun p.2))
            (((f.leafMap m).map (k + 1)).toFun (((X.proj m).map (k + 1)).toFun p.1)) =
          ((Y.proj m).map (k + 1)).toFun ((Y.apex.deg (k + 1)).add ((Y.apex.diff k).toFun p.2) ((f.apexMap.map (k + 1)).toFun p.1))
        rw [((Y.proj m).map (k + 1)).map_add, (Y.proj m).comm k p.2, f.comm m (k + 1) p.1])
  }

private def starConeInl {X Y : StarCpx} (f : StarMap X Y) : StarMap Y (starCone f) where
  apexMap := chainConeInl f.apexMap
  leafMap := fun m => chainConeInl (f.leafMap m)
  comm := fun m k _ => Prod.ext ((X.proj m).map (k + 1)).map_zero.symm rfl

private def starConeProj {X Y : StarCpx} (f : StarMap X Y) : StarMap (starCone f) (starShift X) where
  apexMap := chainConeProj f.apexMap
  leafMap := fun m => chainConeProj (f.leafMap m)
  comm := fun _ _ _ => rfl

private def KStarIsDist {X Y Z : StarCpx} (f : KStarHom X Y) (g : KStarHom Y Z) (h : KStarHom Z (starShift X)) : Prop :=
  ∃ (A B : StarCpx) (φ : StarMap A B)
    (u : Iso KStarPreCat A X) (v : Iso KStarPreCat B Y) (w : Iso KStarPreCat (starCone φ) Z),
    KStarPreCat.comp (Quot.mk _ φ) v.hom = KStarPreCat.comp u.hom f ∧
    KStarPreCat.comp (Quot.mk _ (starConeInl φ)) w.hom = KStarPreCat.comp v.hom g ∧
    KStarPreCat.comp (Quot.mk _ (starConeProj φ)) (KStarShiftMap u.hom) = KStarPreCat.comp w.hom h

private def KStarConeRotateMap {A B : StarCpx} (φ : StarMap A B) :
    StarMap (starShift A) (starCone (starConeInl φ)) where
  apexMap := {
    map := fun k => {
      toFun := fun a => ((B.apex.deg (k + 1)).neg ((φ.apexMap.map (k + 1)).toFun a), (a, (B.apex.deg k).zero))
      map_zero := Prod.ext (by dsimp only [starShift, starCone, chainShift, chainCone, abProd]; rw [(φ.apexMap.map (k + 1)).map_zero, ab_neg_zero]) rfl
      map_add := fun x y => Prod.ext
        ((congrArg (B.apex.deg (k + 1)).neg ((φ.apexMap.map (k + 1)).map_add x y)).trans (ab_neg_add _ _ _))
        (Prod.ext rfl ((B.apex.deg k).add_zero _).symm)
    }
    comm := fun k a => Prod.ext
      (by
        change (B.apex.deg ((k + 1) + 1)).neg ((B.apex.diff (k + 1)).toFun ((B.apex.deg (k + 1)).neg ((φ.apexMap.map (k + 1)).toFun a))) =
          (B.apex.deg ((k + 1) + 1)).neg ((φ.apexMap.map ((k + 1) + 1)).toFun ((A.apex.deg ((k + 1) + 1)).neg ((A.apex.diff (k + 1)).toFun a)))
        rw [ab_map_neg (B.apex.diff (k + 1)), φ.apexMap.comm (k + 1) a, ab_map_neg (φ.apexMap.map ((k + 1) + 1))])
      (Prod.ext
        (by
          change (A.apex.deg ((k + 1) + 1)).add ((A.apex.deg ((k + 1) + 1)).neg ((A.apex.diff (k + 1)).toFun a)) (A.apex.deg ((k + 1) + 1)).zero = _
          rw [(A.apex.deg ((k + 1) + 1)).add_zero]; rfl)
        (by
          change (B.apex.deg (k + 1)).add
            ((B.apex.deg (k + 1)).add ((B.apex.diff k).toFun (B.apex.deg k).zero) ((φ.apexMap.map (k + 1)).toFun a))
            ((B.apex.deg (k + 1)).neg ((φ.apexMap.map (k + 1)).toFun a)) = (B.apex.deg (k + 1)).zero
          rw [(B.apex.diff k).map_zero, (B.apex.deg (k + 1)).zero_add, ab_add_right_neg]))
  }
  leafMap := fun m => {
    map := fun k => {
      toFun := fun a => (((B.leaf m).deg (k + 1)).neg (((φ.leafMap m).map (k + 1)).toFun a), (a, ((B.leaf m).deg k).zero))
      map_zero := Prod.ext (by dsimp only [starShift, starCone, chainShift, chainCone, abProd]; rw [((φ.leafMap m).map (k + 1)).map_zero, ab_neg_zero]) rfl
      map_add := fun x y => Prod.ext
        ((congrArg ((B.leaf m).deg (k + 1)).neg (((φ.leafMap m).map (k + 1)).map_add x y)).trans (ab_neg_add _ _ _))
        (Prod.ext rfl (((B.leaf m).deg k).add_zero _).symm)
    }
    comm := fun k a => Prod.ext
      (by
        change ((B.leaf m).deg ((k + 1) + 1)).neg (((B.leaf m).diff (k + 1)).toFun (((B.leaf m).deg (k + 1)).neg (((φ.leafMap m).map (k + 1)).toFun a))) =
          ((B.leaf m).deg ((k + 1) + 1)).neg (((φ.leafMap m).map ((k + 1) + 1)).toFun (((A.leaf m).deg ((k + 1) + 1)).neg (((A.leaf m).diff (k + 1)).toFun a)))
        rw [ab_map_neg ((B.leaf m).diff (k + 1)), (φ.leafMap m).comm (k + 1) a, ab_map_neg ((φ.leafMap m).map ((k + 1) + 1))])
      (Prod.ext
        (by
          change ((A.leaf m).deg ((k + 1) + 1)).add (((A.leaf m).deg ((k + 1) + 1)).neg (((A.leaf m).diff (k + 1)).toFun a)) ((A.leaf m).deg ((k + 1) + 1)).zero = _
          rw [((A.leaf m).deg ((k + 1) + 1)).add_zero]; rfl)
        (by
          change ((B.leaf m).deg (k + 1)).add
            (((B.leaf m).deg (k + 1)).add (((B.leaf m).diff k).toFun ((B.leaf m).deg k).zero) (((φ.leafMap m).map (k + 1)).toFun a))
            (((B.leaf m).deg (k + 1)).neg (((φ.leafMap m).map (k + 1)).toFun a)) = ((B.leaf m).deg (k + 1)).zero
          rw [((B.leaf m).diff k).map_zero, ((B.leaf m).deg (k + 1)).zero_add, ab_add_right_neg]))
  }
  comm := fun m k a => Prod.ext
    (by
      change ((B.leaf m).deg (k + 1)).neg (((φ.leafMap m).map (k + 1)).toFun (((A.proj m).map (k + 1)).toFun a)) =
        ((B.proj m).map (k + 1)).toFun ((B.apex.deg (k + 1)).neg ((φ.apexMap.map (k + 1)).toFun a))
      rw [ab_map_neg, φ.comm m (k + 1) a])
    (Prod.ext rfl ((B.proj m).map k).map_zero.symm)

private lemma KStar_dist_rotate_cone {A B : StarCpx} (φ : StarMap A B) :
    KStarIsDist (Quot.mk _ (starConeInl φ)) (Quot.mk _ (starConeProj φ))
      (KStarNeg (KStarShiftMap (Quot.mk _ φ))) := by
  let Φ := KStarConeRotateMap φ
  let Ψ : StarMap (starCone (starConeInl φ)) (starShift A) := {
    apexMap := {
      map := fun _ => { toFun := fun p => p.2.1, map_zero := rfl, map_add := fun _ _ => rfl }
      comm := fun k p => by
        change (A.apex.deg ((k + 1) + 1)).neg ((A.apex.diff (k + 1)).toFun p.2.1) =
          (A.apex.deg ((k + 1) + 1)).add ((A.apex.deg ((k + 1) + 1)).neg ((A.apex.diff (k + 1)).toFun p.2.1)) (A.apex.deg ((k + 1) + 1)).zero
        rw [(A.apex.deg ((k + 1) + 1)).add_zero]
    }
    leafMap := fun m => {
      map := fun _ => { toFun := fun p => p.2.1, map_zero := rfl, map_add := fun _ _ => rfl }
      comm := fun k p => by
        change ((A.leaf m).deg ((k + 1) + 1)).neg (((A.leaf m).diff (k + 1)).toFun p.2.1) =
          ((A.leaf m).deg ((k + 1) + 1)).add (((A.leaf m).deg ((k + 1) + 1)).neg (((A.leaf m).diff (k + 1)).toFun p.2.1)) ((A.leaf m).deg ((k + 1) + 1)).zero
        rw [((A.leaf m).deg ((k + 1) + 1)).add_zero]
    }
    comm := fun _ _ _ => rfl
  }
  have hΦΨ : starComp Φ Ψ = starId (starShift A) :=
    starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl
  let mkH : ∀ {X Y : ChainCpx} (f : ChainMap X Y) (g : ChainMap (chainCone (chainConeInl f)) (chainShift X))
      (h : ChainMap (chainShift X) (chainCone (chainConeInl f))),
      (∀ k p, (g.map k).toFun p = p.2.1) →
      (∀ k a, (h.map k).toFun a = ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun a), (a, (Y.deg k).zero))) →
      ChainHtpy (chainId (chainCone (chainConeInl f))) (chainComp g h) := by
    intro X Y f g h hg hh
    exact {
      h := fun k => {
        toFun := fun p => (p.2.2, ((X.deg (k + 1)).zero, (Y.deg k).zero))
        map_zero := rfl
        map_add := fun _ _ => Prod.ext rfl (Prod.ext ((X.deg (k + 1)).add_zero _).symm ((Y.deg k).add_zero _).symm)
      }
      htpy := fun k p => by
        have hcomp : ((chainComp g h).map (k + 1)).toFun p =
            ((Y.deg (k + 1 + 1)).neg ((f.map (k + 1 + 1)).toFun p.2.1), (p.2.1, (Y.deg (k + 1)).zero)) := by
          change (h.map (k + 1)).toFun ((g.map (k + 1)).toFun p) = _
          rw [hg (k + 1) p, hh (k + 1) p.2.1]; rfl
        change ((chainCone (chainConeInl f)).deg (k + 1)).add p (((chainCone (chainConeInl f)).deg (k + 1)).neg (((chainComp g h).map (k + 1)).toFun p)) = _
        rw [hcomp]
        exact Prod.ext
          (by
            change (Y.deg (k + 1 + 1)).add p.1 ((Y.deg (k + 1 + 1)).neg ((Y.deg (k + 1 + 1)).neg ((f.map (k + 1 + 1)).toFun p.2.1))) =
              (Y.deg (k + 1 + 1)).add
                ((Y.deg (k + 1 + 1)).neg ((Y.diff (k + 1)).toFun p.2.2))
                ((Y.deg (k + 1 + 1)).add ((Y.deg (k + 1 + 1)).add ((Y.diff (k + 1)).toFun p.2.2) ((f.map (k + 1 + 1)).toFun p.2.1)) p.1)
            rw [ab_neg_neg, ← (Y.deg (k + 1 + 1)).add_assoc, ← (Y.deg (k + 1 + 1)).add_assoc,
                (Y.deg (k + 1 + 1)).add_left_neg, (Y.deg (k + 1 + 1)).zero_add, (Y.deg (k + 1 + 1)).add_comm])
          (Prod.ext
            (by
              change (X.deg (k + 1 + 1)).add p.2.1 ((X.deg (k + 1 + 1)).neg p.2.1) =
                (X.deg (k + 1 + 1)).add
                  ((X.deg (k + 1 + 1)).add ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun (X.deg (k + 1)).zero)) (X.deg (k + 1 + 1)).zero)
                  (X.deg (k + 1 + 1)).zero
              rw [ab_add_right_neg, (X.diff (k + 1)).map_zero, ab_neg_zero, (X.deg (k + 1 + 1)).add_zero, (X.deg (k + 1 + 1)).add_zero])
            (by
              change (Y.deg (k + 1)).add p.2.2 ((Y.deg (k + 1)).neg (Y.deg (k + 1)).zero) =
                (Y.deg (k + 1)).add
                  ((Y.deg (k + 1)).add ((Y.deg (k + 1)).add ((Y.diff k).toFun (Y.deg k).zero) ((f.map (k + 1)).toFun (X.deg (k + 1)).zero)) p.2.2)
                  (Y.deg (k + 1)).zero
              rw [ab_neg_zero, (Y.deg (k + 1)).add_zero, (Y.diff k).map_zero, (f.map (k + 1)).map_zero,
                  (Y.deg (k + 1)).add_zero, (Y.deg (k + 1)).zero_add, (Y.deg (k + 1)).zero_add]))
    }
  have hΨΦ : StarHtpy (starId (starCone (starConeInl φ))) (starComp Ψ Φ) := {
    apexH := mkH φ.apexMap Ψ.apexMap Φ.apexMap (fun _ _ => rfl) (fun _ _ => rfl)
    leafH := fun m => mkH (φ.leafMap m) (Ψ.leafMap m) (Φ.leafMap m) (fun _ _ => rfl) (fun _ _ => rfl)
    commH := fun m k p => Prod.ext rfl (Prod.ext ((A.proj m).map (k + 1)).map_zero.symm ((B.proj m).map k).map_zero.symm)
  }
  let w : Iso KStarPreCat (starCone (starConeInl φ)) (starShift A) := {
    hom := Quot.mk _ Ψ
    inv := Quot.mk _ Φ
    hom_inv := (Quot.sound ⟨hΨΦ⟩).symm
    inv_hom := congrArg (Quot.mk _) hΦΨ
  }
  refine ⟨B, starCone φ, starConeInl φ, isoRefl (C := KStarPreCat) B, isoRefl (C := KStarPreCat) (starCone φ), w,
    rfl, rfl, ?_⟩
  have hΦ_proj : KStarPreCat.comp w.inv (Quot.mk _ (starConeProj (starConeInl φ))) =
      KStarNeg (KStarShiftMap (Quot.mk _ φ)) :=
    congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  have h1 : KStarPreCat.comp (KStarPreCat.comp w.hom w.inv) (Quot.mk _ (starConeProj (starConeInl φ))) =
      KStarPreCat.comp w.hom (KStarNeg (KStarShiftMap (Quot.mk _ φ))) :=
    (KStarPreCat.comp_assoc w.hom w.inv _).trans (congrArg (KStarPreCat.comp w.hom) hΦ_proj)
  exact (KStarPreCat.id_comp _).symm.trans ((congrArg (fun u => KStarPreCat.comp u _) w.hom_inv.symm).trans h1)

private def mkExactV {A B W : ChainCpx} (φ : ChainMap A B) (u : ChainMap (chainCone φ) W)
    (S : ChainHtpy (chainComp (chainConeInl φ) u) (chainZeroMap B W)) : ChainMap (chainShift A) W where
  map := fun k => {
    toFun := fun a =>
      (W.deg k).add ((u.map k).toFun (a, (B.deg k).zero)) ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun a)))
    map_zero := by
      have hu0 : (u.map k).toFun ((A.deg (k + 1)).zero, (B.deg k).zero) = (W.deg k).zero := (u.map k).map_zero
      change (W.deg k).add ((u.map k).toFun ((A.deg (k + 1)).zero, (B.deg k).zero))
        ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun (A.deg (k + 1)).zero))) = (W.deg k).zero
      rw [hu0, (φ.map (k + 1)).map_zero, (S.h k).map_zero, ab_neg_zero, (W.deg k).add_zero]
    map_add := fun (a₁ a₂ : (A.deg (k + 1)).carrier) => by
      change (W.deg k).add ((u.map k).toFun ((A.deg (k + 1)).add a₁ a₂, (B.deg k).zero))
          ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun ((A.deg (k + 1)).add a₁ a₂)))) = _
      have hu : (u.map k).toFun ((A.deg (k + 1)).add a₁ a₂, (B.deg k).zero) =
          (W.deg k).add ((u.map k).toFun (a₁, (B.deg k).zero)) ((u.map k).toFun (a₂, (B.deg k).zero)) := by
        have := (u.map k).map_add (a₁, (B.deg k).zero) (a₂, (B.deg k).zero)
        dsimp only [chainCone, abProd] at this
        rw [(B.deg k).add_zero] at this
        exact this
      rw [hu, (φ.map (k + 1)).map_add, (S.h k).map_add, ab_neg_add]
      rw [(W.deg k).add_assoc, ← (W.deg k).add_assoc ((u.map k).toFun (a₂, _)),
          (W.deg k).add_comm ((u.map k).toFun (a₂, _)), (W.deg k).add_assoc ((W.deg k).neg _),
          ← (W.deg k).add_assoc]
  }
  comm := fun k (a : (A.deg (k + 1)).carrier) => by
    have hS : ∀ (j : Int) (b : (B.deg (j + 1)).carrier),
        (u.map (j + 1)).toFun ((A.deg ((j + 1) + 1)).zero, b) =
        (W.deg (j + 1)).add ((W.diff j).toFun ((S.h j).toFun b)) ((S.h (j + 1)).toFun ((B.diff (j + 1)).toFun b)) := by
      intro j b
      have h1 := S.htpy j b
      dsimp only [chainComp, chainConeInl, chainZeroMap, abHomComp, abHomZero] at h1
      rw [ab_neg_zero, (W.deg (j + 1)).add_zero] at h1
      exact h1
    change (W.diff k).toFun ((W.deg k).add ((u.map k).toFun (a, (B.deg k).zero)) ((W.deg k).neg ((S.h k).toFun ((φ.map (k + 1)).toFun a)))) =
      (W.deg (k + 1)).add ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero))
        ((W.deg (k + 1)).neg ((S.h (k + 1)).toFun ((φ.map ((k + 1) + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a)))))
    rw [(W.diff k).map_add, ab_map_neg (W.diff k), u.comm k (a, (B.deg k).zero)]
    have hdiff : ((chainCone φ).diff k).toFun (a, (B.deg k).zero) =
        ((chainCone φ).deg (k + 1)).add
          ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero)
          ((A.deg ((k + 1) + 1)).zero, (φ.map (k + 1)).toFun a) := by
      apply Prod.ext
      · exact ((A.deg ((k + 1) + 1)).add_zero _).symm
      · change (B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((φ.map (k + 1)).toFun a) =
          (B.deg (k + 1)).add (B.deg (k + 1)).zero ((φ.map (k + 1)).toFun a)
        rw [(B.diff k).map_zero]
    have hu_diff : (u.map (k + 1)).toFun (((chainCone φ).diff k).toFun (a, (B.deg k).zero)) =
        (W.deg (k + 1)).add
          ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).neg ((A.diff (k + 1)).toFun a), (B.deg (k + 1)).zero))
          ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, (φ.map (k + 1)).toFun a)) :=
      (congrArg (u.map (k + 1)).toFun hdiff).trans ((u.map (k + 1)).map_add _ _)
    rw [hu_diff, hS k ((φ.map (k + 1)).toFun a),
        (W.deg (k + 1)).add_assoc, (W.deg (k + 1)).add_assoc,
        (W.deg (k + 1)).add_comm ((S.h (k + 1)).toFun _) ((W.deg (k + 1)).neg _),
        ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
        ab_add_right_neg, (W.deg (k + 1)).zero_add,
        ab_map_neg (φ.map ((k + 1) + 1)), ab_map_neg (S.h (k + 1)), ab_neg_neg, φ.comm (k + 1) a]

private def mkExactH {A B W : ChainCpx} (φ : ChainMap A B) (u : ChainMap (chainCone φ) W)
    (S : ChainHtpy (chainComp (chainConeInl φ) u) (chainZeroMap B W)) :
    ChainHtpy u (chainComp (chainConeProj φ) (mkExactV φ u S)) where
  h := fun k => {
    toFun := fun p => (S.h k).toFun p.2
    map_zero := (S.h k).map_zero
    map_add := fun a b => (S.h k).map_add a.2 b.2
  }
  htpy := fun k p => by
    have hS : ∀ (j : Int) (b : (B.deg (j + 1)).carrier),
        (u.map (j + 1)).toFun ((A.deg ((j + 1) + 1)).zero, b) =
        (W.deg (j + 1)).add ((W.diff j).toFun ((S.h j).toFun b)) ((S.h (j + 1)).toFun ((B.diff (j + 1)).toFun b)) := by
      intro j b
      have h1 := S.htpy j b
      dsimp only [chainComp, chainConeInl, chainZeroMap, abHomComp, abHomZero] at h1
      rw [ab_neg_zero, (W.deg (j + 1)).add_zero] at h1
      exact h1
    change (W.deg (k + 1)).add ((u.map (k + 1)).toFun p)
      ((W.deg (k + 1)).neg ((W.deg (k + 1)).add ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero))
        ((W.deg (k + 1)).neg ((S.h (k + 1)).toFun ((φ.map ((k + 1) + 1)).toFun p.1))))) =
      (W.deg (k + 1)).add ((W.diff k).toFun ((S.h k).toFun p.2))
        ((S.h (k + 1)).toFun ((B.deg ((k + 1) + 1)).add ((B.diff (k + 1)).toFun p.2) ((φ.map ((k + 1) + 1)).toFun p.1)))
    have hp : p = ((chainCone φ).deg (k + 1)).add (p.1, (B.deg (k + 1)).zero) ((A.deg ((k + 1) + 1)).zero, p.2) :=
      Prod.ext ((A.deg ((k + 1) + 1)).add_zero _).symm ((B.deg (k + 1)).zero_add _).symm
    have hup : (u.map (k + 1)).toFun p =
        (W.deg (k + 1)).add ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero))
          ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)) :=
      (congrArg (u.map (k + 1)).toFun hp).trans ((u.map (k + 1)).map_add _ _)
    rw [hup, ab_neg_add, ab_neg_neg, (W.deg (k + 1)).add_assoc,
        ← (W.deg (k + 1)).add_assoc ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)),
        (W.deg (k + 1)).add_comm ((u.map (k + 1)).toFun ((A.deg ((k + 1) + 1)).zero, p.2)) ((W.deg (k + 1)).neg _),
        (W.deg (k + 1)).add_assoc ((W.deg (k + 1)).neg _),
        ← (W.deg (k + 1)).add_assoc ((u.map (k + 1)).toFun (p.1, (B.deg (k + 1)).zero)),
        ab_add_right_neg, (W.deg (k + 1)).zero_add,
        hS k p.2, (S.h (k + 1)).map_add, (W.deg (k + 1)).add_assoc]

private lemma KStar_dist_exact_cone {A B W : StarCpx} (φ : StarMap A B) (u : StarMap (starCone φ) W)
    (h0 : KStarPreCat.comp (Quot.mk _ (starConeInl φ)) (Quot.mk _ u) =
      Quot.mk _ (starZeroMap B W)) :
    ∃ v : StarMap (starShift A) W,
      KStarPreCat.comp (Quot.mk _ (starConeProj φ)) (Quot.mk _ v) = Quot.mk _ u := by
  obtain ⟨S⟩ := quot_exact (starRel_equiv B W) h0
  let v : StarMap (starShift A) W := {
    apexMap := mkExactV φ.apexMap u.apexMap S.apexH
    leafMap := fun m => mkExactV (φ.leafMap m) (u.leafMap m) (S.leafH m)
    comm := fun m k a => by
      change ((W.leaf m).deg k).add (((u.leafMap m).map k).toFun (((A.proj m).map (k + 1)).toFun a, ((B.leaf m).deg k).zero))
          (((W.leaf m).deg k).neg (((S.leafH m).h k).toFun (((φ.leafMap m).map (k + 1)).toFun (((A.proj m).map (k + 1)).toFun a)))) =
        ((W.proj m).map k).toFun ((W.apex.deg k).add ((u.apexMap.map k).toFun (a, (B.apex.deg k).zero))
          ((W.apex.deg k).neg ((S.apexH.h k).toFun ((φ.apexMap.map (k + 1)).toFun a))))
      rw [((W.proj m).map k).map_add, ab_map_neg, φ.comm m (k + 1) a, S.commH m k]
      congr 1
      have hproj := u.comm m k (a, (B.apex.deg k).zero)
      dsimp only [starCone] at hproj
      rw [((B.proj m).map k).map_zero] at hproj
      exact hproj
  }
  refine ⟨v, (Quot.sound ⟨{
    apexH := mkExactH φ.apexMap u.apexMap S.apexH
    leafH := fun m => mkExactH (φ.leafMap m) (u.leafMap m) (S.leafH m)
    commH := fun m k p => S.commH m k p.2
  }⟩).symm⟩

private def KStarTriCat : TriCat.{1} where
  toPreCat := KStarPreCat
  zero := starZero
  toZero := fun X => Quot.mk _ (starZeroMap X starZero)
  fromZero := fun X => Quot.mk _ (starZeroMap starZero X)
  toZero_unique := fun f => Quot.inductionOn f fun _ =>
    congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  fromZero_unique := fun f => Quot.inductionOn f fun f' =>
    congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun k _ => (f'.apexMap.map k).map_zero)
      fun m => chainMap_ext fun k _ => ((f'.leafMap m).map k).map_zero)
  shift := starShift
  shiftMap := KStarShiftMap
  shiftMap_id := KStarShiftMap_id
  shiftMap_comp := KStarShiftMap_comp
  unshift := starUnshift
  unshiftMap := KStarUnshiftMap
  unshiftMap_id := fun _ => rfl
  unshiftMap_comp := fun f g => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  shiftUnshiftHom := fun X => Quot.mk _ (starShiftUnshiftHom X)
  shiftUnshiftInv := fun X => Quot.mk _ (starShiftUnshiftInv X)
  shiftUnshift_hom_inv := fun X => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_trans (congrArg X.apex.deg (by omega)) (congrArg X.apex.deg (by omega)) x)
    fun m => chainMap_ext fun k x => abCast_trans (congrArg (X.leaf m).deg (by omega)) (congrArg (X.leaf m).deg (by omega)) x)
  shiftUnshift_inv_hom := fun X => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_trans (congrArg X.apex.deg (by omega)) (congrArg X.apex.deg (by omega)) x)
    fun m => chainMap_ext fun k x => abCast_trans (congrArg (X.leaf m).deg (by omega)) (congrArg (X.leaf m).deg (by omega)) x)
  shiftUnshift_nat := fun f => Quot.inductionOn f fun f' => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_comm f'.apexMap (by omega) x)
    fun m => chainMap_ext fun k x => abCast_comm (f'.leafMap m) (by omega) x)
  unshiftShiftHom := fun X => Quot.mk _ (starUnshiftShiftHom X)
  unshiftShiftInv := fun X => Quot.mk _ (starUnshiftShiftInv X)
  unshiftShift_hom_inv := fun X => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_trans (congrArg X.apex.deg (by omega)) (congrArg X.apex.deg (by omega)) x)
    fun m => chainMap_ext fun k x => abCast_trans (congrArg (X.leaf m).deg (by omega)) (congrArg (X.leaf m).deg (by omega)) x)
  unshiftShift_inv_hom := fun X => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_trans (congrArg X.apex.deg (by omega)) (congrArg X.apex.deg (by omega)) x)
    fun m => chainMap_ext fun k x => abCast_trans (congrArg (X.leaf m).deg (by omega)) (congrArg (X.leaf m).deg (by omega)) x)
  unshiftShift_nat := fun f => Quot.inductionOn f fun f' => congrArg (Quot.mk _) (starMap_ext
    (chainMap_ext fun k x => abCast_comm f'.apexMap (by omega) x)
    fun m => chainMap_ext fun k x => abCast_comm (f'.leafMap m) (by omega) x)
  neg := KStarNeg
  neg_comp := fun f g => Quot.inductionOn f fun f' => Quot.inductionOn g fun g' =>
    congrArg (Quot.mk _) (starMap_ext
      (chainMap_ext fun k x => ab_map_neg (g'.apexMap.map k) ((f'.apexMap.map k).toFun x))
      fun m => chainMap_ext fun k x => ab_map_neg ((g'.leafMap m).map k) (((f'.leafMap m).map k).toFun x))
  comp_neg := fun f g => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ =>
    congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  isDist := KStarIsDist
  dist_id := fun X => by
    let mkC : ∀ (C : ChainCpx), ChainHtpy (chainId (chainCone (chainId C))) (chainZeroMap (chainCone (chainId C)) (chainCone (chainId C))) :=
      fun C => {
        h := fun k => {
          toFun := fun p => (p.2, (C.deg k).zero)
          map_zero := rfl
          map_add := fun _ _ => Prod.ext rfl ((C.deg k).add_zero _).symm
        }
        htpy := fun k p => Prod.ext
          (by
            change (C.deg (k + 1 + 1)).add p.1 ((C.deg (k + 1 + 1)).neg (C.deg (k + 1 + 1)).zero) =
              (C.deg (k + 1 + 1)).add ((C.deg (k + 1 + 1)).neg ((C.diff (k + 1)).toFun p.2))
                ((C.deg (k + 1 + 1)).add ((C.diff (k + 1)).toFun p.2) p.1)
            rw [ab_neg_zero, (C.deg (k + 1 + 1)).add_zero, ← (C.deg (k + 1 + 1)).add_assoc,
                (C.deg (k + 1 + 1)).add_left_neg, (C.deg (k + 1 + 1)).zero_add])
          (by
            change (C.deg (k + 1)).add p.2 ((C.deg (k + 1)).neg (C.deg (k + 1)).zero) =
              (C.deg (k + 1)).add ((C.deg (k + 1)).add ((C.diff k).toFun (C.deg k).zero) p.2) (C.deg (k + 1)).zero
            rw [ab_neg_zero, (C.deg (k + 1)).add_zero, (C.diff k).map_zero, (C.deg (k + 1)).zero_add, (C.deg (k + 1)).add_zero])
      }
    have hcontract : StarHtpy (starId (starCone (starId X))) (starZeroMap (starCone (starId X)) (starCone (starId X))) := {
      apexH := mkC X.apex
      leafH := fun m => mkC (X.leaf m)
      commH := fun m k p => Prod.ext rfl ((X.proj m).map k).map_zero.symm
    }
    let w : Iso KStarPreCat (starCone (starId X)) starZero := {
      hom := Quot.mk _ (starZeroMap (starCone (starId X)) starZero)
      inv := Quot.mk _ (starZeroMap starZero (starCone (starId X)))
      hom_inv := (Quot.sound ⟨hcontract⟩).symm
      inv_hom := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    }
    refine ⟨X, X, starId X, isoRefl (C := KStarPreCat) X, isoRefl (C := KStarPreCat) X, w,
      rfl,
      congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl),
      ?_⟩
    have h1 : KStarPreCat.comp (KStarPreCat.comp w.hom w.inv) (Quot.mk _ (starConeProj (starId X))) =
        Quot.mk _ (starConeProj (starId X)) := by rw [w.hom_inv]; rfl
    exact h1.symm.trans ((KStarPreCat.comp_assoc w.hom w.inv _).trans (congrArg (KStarPreCat.comp w.hom)
      (congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl))))
  dist_cone := fun {X Y} f => Quot.inductionOn f fun f' =>
    ⟨starCone f', Quot.mk _ (starConeInl f'), Quot.mk _ (starConeProj f'),
      X, Y, f', isoRefl (C := KStarPreCat) X, isoRefl (C := KStarPreCat) Y, isoRefl (C := KStarPreCat) (starCone f'),
      rfl, rfl, rfl⟩
  dist_iso := fun u v w ⟨A, B, φ, u₀, v₀, w₀, h1, h2, h3⟩ hf hg hh =>
    ⟨A, B, φ, isoComp u₀ u, isoComp v₀ v, isoComp w₀ w,
      sq_comp (C := KStarPreCat) h1 hf,
      sq_comp (C := KStarPreCat) h2 hg,
      (congrArg (KStarPreCat.comp _) (KStarShiftMap_comp u₀.hom u.hom)).trans (sq_comp (C := KStarPreCat) h3 hh)⟩
  dist_rotate := fun {X Y Z f g h} ⟨A, B, φ, u, v, w, h1, h2, h3⟩ => by
    obtain ⟨A', B', φ', u', v', w', h1', h2', h3'⟩ := KStar_dist_rotate_cone φ
    let su : Iso KStarPreCat (starShift A) (starShift X) := {
      hom := KStarShiftMap u.hom
      inv := KStarShiftMap u.inv
      hom_inv := (KStarShiftMap_comp u.hom u.inv).symm.trans (congrArg KStarShiftMap u.hom_inv)
      inv_hom := (KStarShiftMap_comp u.inv u.hom).symm.trans (congrArg KStarShiftMap u.inv_hom)
    }
    refine ⟨A', B', φ', isoComp u' v, isoComp v' w, isoComp w' su,
      sq_comp (C := KStarPreCat) h1' h2,
      sq_comp (C := KStarPreCat) h2' h3,
      ?_⟩
    refine (congrArg (KStarPreCat.comp _) (KStarShiftMap_comp u'.hom v.hom)).trans (sq_comp (C := KStarPreCat) h3' ?_)
    have hshift : KStarPreCat.comp (KStarShiftMap (Quot.mk _ φ)) (KStarShiftMap v.hom) =
        KStarPreCat.comp (KStarShiftMap u.hom) (KStarShiftMap f) :=
      (KStarShiftMap_comp _ _).symm.trans ((congrArg KStarShiftMap h1).trans (KStarShiftMap_comp _ _))
    have hneg1 : ∀ {P Q R : StarCpx} (a : KStarHom P Q) (b : KStarHom Q R),
        KStarPreCat.comp (KStarNeg a) b = KStarNeg (KStarPreCat.comp a b) := fun a b =>
      Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
        congrArg (Quot.mk _) (starMap_ext
          (chainMap_ext fun k x => ab_map_neg (b'.apexMap.map k) ((a'.apexMap.map k).toFun x))
          fun m => chainMap_ext fun k x => ab_map_neg ((b'.leafMap m).map k) (((a'.leafMap m).map k).toFun x))
    have hneg2 : ∀ {P Q R : StarCpx} (a : KStarHom P Q) (b : KStarHom Q R),
        KStarPreCat.comp a (KStarNeg b) = KStarNeg (KStarPreCat.comp a b) := fun a b =>
      Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
        congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    rw [hneg1, hneg2, hshift]
  dist_hom_exact_contra := fun {X Y Z W f g h} ⟨A, B, φ, u, v, w, _, h2, h3⟩ t hgt => by
    have hwt : KStarPreCat.comp (Quot.mk _ (starConeInl φ)) (KStarPreCat.comp w.hom t) =
        Quot.mk _ (starZeroMap B W) := by
      refine (KStarPreCat.comp_assoc _ _ _).symm.trans ((congrArg (fun x => KStarPreCat.comp x t) h2).trans
        ((KStarPreCat.comp_assoc _ _ _).trans ((congrArg (KStarPreCat.comp v.hom) hgt).trans ?_)))
      exact Quot.inductionOn v.hom fun _ => congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    obtain ⟨wt', hwt'⟩ := Quot.exists_rep (KStarPreCat.comp w.hom t)
    rw [← hwt'] at hwt
    obtain ⟨v', hv'⟩ := KStar_dist_exact_cone φ wt' hwt
    refine ⟨KStarPreCat.comp (KStarShiftMap u.inv) (Quot.mk _ v'), ?_⟩
    have h1 : KStarPreCat.comp w.hom (KStarPreCat.comp h (KStarPreCat.comp (KStarShiftMap u.inv) (Quot.mk _ v'))) =
        KStarPreCat.comp w.hom t := by
      calc KStarPreCat.comp w.hom (KStarPreCat.comp h (KStarPreCat.comp (KStarShiftMap u.inv) (Quot.mk _ v')))
          = KStarPreCat.comp (KStarPreCat.comp w.hom h) (KStarPreCat.comp (KStarShiftMap u.inv) (Quot.mk _ v')) :=
            (KStarPreCat.comp_assoc _ _ _).symm
        _ = KStarPreCat.comp (KStarPreCat.comp (Quot.mk _ (starConeProj φ)) (KStarShiftMap u.hom))
              (KStarPreCat.comp (KStarShiftMap u.inv) (Quot.mk _ v')) := by rw [← h3]
        _ = KStarPreCat.comp (Quot.mk _ (starConeProj φ))
              (KStarPreCat.comp (KStarPreCat.comp (KStarShiftMap u.hom) (KStarShiftMap u.inv)) (Quot.mk _ v')) :=
            (KStarPreCat.comp_assoc _ _ _).trans (congrArg (KStarPreCat.comp _) (KStarPreCat.comp_assoc _ _ _).symm)
        _ = KStarPreCat.comp (Quot.mk _ (starConeProj φ)) (Quot.mk _ v') := by
            have hu : KStarPreCat.comp (KStarShiftMap u.hom) (KStarShiftMap u.inv) = KStarPreCat.id (starShift A) :=
              (KStarShiftMap_comp u.hom u.inv).symm.trans (congrArg KStarShiftMap u.hom_inv)
            rw [hu]; exact congrArg (KStarPreCat.comp _) (KStarPreCat.id_comp _)
        _ = KStarPreCat.comp w.hom t := hv'.trans hwt'
    have h2' := congrArg (KStarPreCat.comp w.inv) h1
    exact (KStarPreCat.id_comp _).symm.trans
      ((congrArg (fun x => KStarPreCat.comp x _) w.inv_hom.symm).trans
        ((KStarPreCat.comp_assoc _ _ _).trans
          (h2'.trans ((KStarPreCat.comp_assoc _ _ _).symm.trans
            ((congrArg (fun x => KStarPreCat.comp x _) w.inv_hom).trans (KStarPreCat.id_comp _))))))

/-- Countable coproducts in `K(Star(Ab))`. -/
private def starCoprodObj (F : Nat → StarCpx) : StarCpx where
  apex := chainCoprodObj (fun i => (F i).apex)
  leaf := fun m => chainCoprodObj (fun i => (F i).leaf m)
  proj := fun m => {
    map := fun k => {
      toFun := fun x => ⟨fun i => (((F i).proj m).map k).toFun (x.1 i), by
        obtain ⟨N, hN⟩ := x.2
        exact ⟨N, fun i hi => by dsimp only; exact (congrArg (((F i).proj m).map k).toFun (hN i hi)).trans (((F i).proj m).map k).map_zero⟩⟩
      map_zero := Subtype.ext (funext fun i => (((F i).proj m).map k).map_zero)
      map_add := fun a b => Subtype.ext (funext fun i => (((F i).proj m).map k).map_add (a.1 i) (b.1 i))
    }
    comm := fun k x => Subtype.ext (funext fun i => ((F i).proj m).comm k (x.1 i))
  }

private def starCoprodInj (F : Nat → StarCpx) (i : Nat) : StarMap (F i) (starCoprodObj F) where
  apexMap := chainCoprodInj (fun j => (F j).apex) i
  leafMap := fun m => chainCoprodInj (fun j => (F j).leaf m) i
  comm := fun m k x => Subtype.ext (funext fun j => by
    by_cases h : j = i
    · subst h; simp [starCoprodObj, chainCoprodInj]
    · simp [h, starCoprodObj, chainCoprodInj, (((F j).proj m).map k).map_zero])

private noncomputable def starCoprodDesc {F : Nat → StarCpx} {W : StarCpx}
    (g : (i : Nat) → StarMap (F i) W) : StarMap (starCoprodObj F) W where
  apexMap := chainCoprodDesc (fun i => (g i).apexMap)
  leafMap := fun m => chainCoprodDesc (fun i => (g i).leafMap m)
  comm := fun m k x => by
    obtain ⟨N, hN⟩ := x.2
    have h1 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg k) (W := (W.leaf m).deg k)
      (fun i => ((g i).leafMap m).map k) ((((starCoprodObj F).proj m).map k).toFun x) N
      (fun i hi => (congrArg (((F i).proj m).map k).toFun (hN i hi)).trans (((F i).proj m).map k).map_zero)
    have h2 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg k) (W := W.apex.deg k)
      (fun i => (g i).apexMap.map k) x N hN
    refine h1.trans (Eq.trans ?_ (congrArg ((W.proj m).map k).toFun h2).symm)
    refine Eq.trans ?_ (abFinSum_map ((W.proj m).map k) (fun i => ((g i).apexMap.map k).toFun (x.1 i)) N).symm
    congr 1; funext i; exact (g i).comm m k (x.1 i)

private noncomputable def KStarCoprod (F : Nat → StarCpx) : Coprod KStarPreCat F where
  obj := starCoprodObj F
  inj := fun i => Quot.mk _ (starCoprodInj F i)
  desc := fun g => Quot.mk _ (starCoprodDesc (fun i => Classical.choose (Quot.exists_rep (g i))))
  fac := fun {W} g i => by
    have hrep := Classical.choose_spec (Quot.exists_rep (g i))
    rw [← hrep]
    apply congrArg (Quot.mk _)
    apply starMap_ext
    · apply chainMap_ext; intro k x
      dsimp only [starComp, starCoprodInj, starCoprodDesc, chainComp, chainCoprodDesc, abHomComp]
      refine (abDirectSumDesc_eq (W := W.apex.deg k) _ _ (i + 1) (fun j hj => dif_neg (show j ≠ i by omega))).trans ?_
      have hfun : (fun j => ((Classical.choose (Quot.exists_rep (g j))).apexMap.map k).toFun
          ((((chainCoprodInj (fun t => (F t).apex) i).map k).toFun x).1 j)) =
          (fun j => if j = i then ((Classical.choose (Quot.exists_rep (g i))).apexMap.map k).toFun x else (W.apex.deg k).zero) := by
        funext j; by_cases h : j = i
        · subst h; simp [chainCoprodInj]
        · simp [h, chainCoprodInj, ((Classical.choose (Quot.exists_rep (g j))).apexMap.map k).map_zero]
      rw [hfun]; exact abFinSum_single' _ i _ (i + 1) (Nat.lt_succ_self i)
    · intro m; apply chainMap_ext; intro k x
      dsimp only [starComp, starCoprodInj, starCoprodDesc, chainComp, chainCoprodDesc, abHomComp]
      refine (abDirectSumDesc_eq (W := (W.leaf m).deg k) _ _ (i + 1) (fun j hj => dif_neg (show j ≠ i by omega))).trans ?_
      have hfun : (fun j => (((Classical.choose (Quot.exists_rep (g j))).leafMap m).map k).toFun
          ((((chainCoprodInj (fun t => (F t).leaf m) i).map k).toFun x).1 j)) =
          (fun j => if j = i then (((Classical.choose (Quot.exists_rep (g i))).leafMap m).map k).toFun x else ((W.leaf m).deg k).zero) := by
        funext j; by_cases h : j = i
        · subst h; simp [chainCoprodInj]
        · simp [h, chainCoprodInj, (((Classical.choose (Quot.exists_rep (g j))).leafMap m).map k).map_zero]
      rw [hfun]; exact abFinSum_single' _ i _ (i + 1) (Nat.lt_succ_self i)
  uniq := fun {W} h₁ h₂ hh => by
    obtain ⟨f₁, rfl⟩ := Quot.exists_rep h₁
    obtain ⟨f₂, rfl⟩ := Quot.exists_rep h₂
    let H : (i : Nat) → StarHtpy (starComp (starCoprodInj F i) f₁) (starComp (starCoprodInj F i) f₂) :=
      fun i => Classical.choice (quot_exact (starRel_equiv (F i) W) (hh i))
    have hneg : ∀ (A : AbGrp) (u : Nat → A.carrier) (M : Nat),
        A.neg (abFinSum A u M) = abFinSum A (fun i => A.neg (u i)) M := by
      intro A u M; induction M with
      | zero => exact ab_neg_zero A
      | succ m ih => simp only [abFinSum, ab_neg_add, ih]
    apply Quot.sound
    refine ⟨{
      apexH := {
        h := fun k => abDirectSumDesc (fun i => (H i).apexH.h k)
        htpy := fun k x => by
          obtain ⟨N, hN⟩ := x.2
          have hf1 := congrArg (fun φ : ChainMap (chainCoprodObj (fun i => (F i).apex)) W.apex => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq f₁.apexMap)
          have hf2 := congrArg (fun φ : ChainMap (chainCoprodObj (fun i => (F i).apex)) W.apex => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq f₂.apexMap)
          have hd1 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg (k + 1)) (W := W.apex.deg (k + 1))
            (fun i => (chainComp (chainCoprodInj (fun j => (F j).apex) i) f₁.apexMap).map (k + 1)) x N hN
          have hd2 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg (k + 1)) (W := W.apex.deg (k + 1))
            (fun i => (chainComp (chainCoprodInj (fun j => (F j).apex) i) f₂.apexMap).map (k + 1)) x N hN
          have hd3 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg (k + 1)) (W := W.apex.deg k)
            (fun i => (H i).apexH.h k) x N hN
          have hd4 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg ((k + 1) + 1)) (W := W.apex.deg (k + 1))
            (fun i => (H i).apexH.h (k + 1)) (((starCoprodObj F).apex.diff (k + 1)).toFun x) N
            (fun i hi => (congrArg ((F i).apex.diff (k + 1)).toFun (hN i hi)).trans ((F i).apex.diff (k + 1)).map_zero)
          change (W.apex.deg (k + 1)).add ((f₁.apexMap.map (k + 1)).toFun x) ((W.apex.deg (k + 1)).neg ((f₂.apexMap.map (k + 1)).toFun x)) =
            (W.apex.deg (k + 1)).add ((W.apex.diff k).toFun ((abDirectSumDesc (fun i => (H i).apexH.h k)).toFun x))
              ((abDirectSumDesc (fun i => (H i).apexH.h (k + 1))).toFun (((starCoprodObj F).apex.diff (k + 1)).toFun x))
          rw [hf1, hf2]; change (W.apex.deg (k + 1)).add ((abDirectSumDesc _).toFun x) ((W.apex.deg (k + 1)).neg ((abDirectSumDesc _).toFun x)) = _
          rw [hd1, hd2, hd3, hd4, abFinSum_map, hneg, ← abFinSum_add, ← abFinSum_add]
          congr 1; funext i; exact (H i).apexH.htpy k (x.1 i)
      }
      leafH := fun m => {
        h := fun k => abDirectSumDesc (fun i => ((H i).leafH m).h k)
        htpy := fun k x => by
          obtain ⟨N, hN⟩ := x.2
          have hf1 := congrArg (fun φ : ChainMap (chainCoprodObj (fun i => (F i).leaf m)) (W.leaf m) => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq (f₁.leafMap m))
          have hf2 := congrArg (fun φ : ChainMap (chainCoprodObj (fun i => (F i).leaf m)) (W.leaf m) => (φ.map (k + 1)).toFun x) (chainCoprodDesc_eq (f₂.leafMap m))
          have hd1 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg (k + 1)) (W := (W.leaf m).deg (k + 1))
            (fun i => (chainComp (chainCoprodInj (fun j => (F j).leaf m) i) (f₁.leafMap m)).map (k + 1)) x N hN
          have hd2 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg (k + 1)) (W := (W.leaf m).deg (k + 1))
            (fun i => (chainComp (chainCoprodInj (fun j => (F j).leaf m) i) (f₂.leafMap m)).map (k + 1)) x N hN
          have hd3 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg (k + 1)) (W := (W.leaf m).deg k)
            (fun i => ((H i).leafH m).h k) x N hN
          have hd4 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg ((k + 1) + 1)) (W := (W.leaf m).deg (k + 1))
            (fun i => ((H i).leafH m).h (k + 1)) ((((starCoprodObj F).leaf m).diff (k + 1)).toFun x) N
            (fun i hi => (congrArg (((F i).leaf m).diff (k + 1)).toFun (hN i hi)).trans (((F i).leaf m).diff (k + 1)).map_zero)
          change ((W.leaf m).deg (k + 1)).add (((f₁.leafMap m).map (k + 1)).toFun x) (((W.leaf m).deg (k + 1)).neg (((f₂.leafMap m).map (k + 1)).toFun x)) =
            ((W.leaf m).deg (k + 1)).add (((W.leaf m).diff k).toFun ((abDirectSumDesc (fun i => ((H i).leafH m).h k)).toFun x))
              ((abDirectSumDesc (fun i => ((H i).leafH m).h (k + 1))).toFun ((((starCoprodObj F).leaf m).diff (k + 1)).toFun x))
          rw [hf1, hf2]; change ((W.leaf m).deg (k + 1)).add ((abDirectSumDesc _).toFun x) (((W.leaf m).deg (k + 1)).neg ((abDirectSumDesc _).toFun x)) = _
          rw [hd1, hd2, hd3, hd4, abFinSum_map, hneg, ← abFinSum_add, ← abFinSum_add]
          congr 1; funext i; exact ((H i).leafH m).htpy k (x.1 i)
      }
      commH := fun m k x => by
        obtain ⟨N, hN⟩ := x.2
        have h1 := abDirectSumDesc_eq (F := fun i => ((F i).leaf m).deg (k + 1)) (W := (W.leaf m).deg k)
          (fun i => ((H i).leafH m).h k) ((((starCoprodObj F).proj m).map (k + 1)).toFun x) N
          (fun i hi => (congrArg (((F i).proj m).map (k + 1)).toFun (hN i hi)).trans (((F i).proj m).map (k + 1)).map_zero)
        have h2 := abDirectSumDesc_eq (F := fun i => (F i).apex.deg (k + 1)) (W := W.apex.deg k)
          (fun i => (H i).apexH.h k) x N hN
        refine h1.trans (Eq.trans ?_ (congrArg ((W.proj m).map k).toFun h2).symm)
        refine Eq.trans ?_ (abFinSum_map ((W.proj m).map k) (fun i => ((H i).apexH.h k).toFun (x.1 i)) N).symm
        congr 1; funext i; exact (H i).commH m k (x.1 i)
    }⟩

/-- Countable products in `K(Star(Ab))`. -/
private def starProdObj (F : Nat → StarCpx) : StarCpx where
  apex := chainProdObj (fun i => (F i).apex)
  leaf := fun m => chainProdObj (fun i => (F i).leaf m)
  proj := fun m => {
    map := fun k => {
      toFun := fun x i => (((F i).proj m).map k).toFun (x i)
      map_zero := funext fun i => (((F i).proj m).map k).map_zero
      map_add := fun a b => funext fun i => (((F i).proj m).map k).map_add (a i) (b i)
    }
    comm := fun k x => funext fun i => ((F i).proj m).comm k (x i)
  }

private def starProdProj (F : Nat → StarCpx) (i : Nat) : StarMap (starProdObj F) (F i) where
  apexMap := chainProdProj (fun j => (F j).apex) i
  leafMap := fun m => chainProdProj (fun j => (F j).leaf m) i
  comm := fun _ _ _ => rfl

private def starProdLift {W : StarCpx} {F : Nat → StarCpx} (g : (i : Nat) → StarMap W (F i)) :
    StarMap W (starProdObj F) where
  apexMap := chainProdLift (fun i => (g i).apexMap)
  leafMap := fun m => chainProdLift (fun i => (g i).leafMap m)
  comm := fun m k x => funext fun i => (g i).comm m k x

private noncomputable def KStarProdCone (F : Nat → StarCpx) : ProdCone KStarPreCat F where
  obj := starProdObj F
  proj := fun i => Quot.mk _ (starProdProj F i)
  lift := fun g => Quot.mk _ (starProdLift (fun i => Classical.choose (Quot.exists_rep (g i))))
  fac := fun g i => by
    have hrep := Classical.choose_spec (Quot.exists_rep (g i))
    rw [← hrep]
    exact congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
  uniq := fun {W} h₁ h₂ hh => by
    obtain ⟨f₁, rfl⟩ := Quot.exists_rep h₁
    obtain ⟨f₂, rfl⟩ := Quot.exists_rep h₂
    let H : (i : Nat) → StarHtpy (starComp f₁ (starProdProj F i)) (starComp f₂ (starProdProj F i)) :=
      fun i => Classical.choice (quot_exact (starRel_equiv W (F i)) (hh i))
    apply Quot.sound
    refine ⟨{
      apexH := {
        h := fun k => {
          toFun := fun x i => ((H i).apexH.h k).toFun x
          map_zero := funext fun i => ((H i).apexH.h k).map_zero
          map_add := fun a b => funext fun i => ((H i).apexH.h k).map_add a b
        }
        htpy := fun k x => funext fun i => (H i).apexH.htpy k x
      }
      leafH := fun m => {
        h := fun k => {
          toFun := fun x i => (((H i).leafH m).h k).toFun x
          map_zero := funext fun i => (((H i).leafH m).h k).map_zero
          map_add := fun a b => funext fun i => (((H i).leafH m).h k).map_add a b
        }
        htpy := fun k x => funext fun i => ((H i).leafH m).htpy k x
      }
      commH := fun m k x => funext fun i => (H i).commH m k x
    }⟩

private lemma KStarHasCoprods : HasCoprods KStarTriCat.toPreCat Nat := fun F => ⟨KStarCoprod F⟩
private lemma KStarHasProds : HasProds KStarTriCat.toPreCat Nat := fun F => ⟨KStarProdCone F⟩

/-! ### Counterexample 2: `D₂ = D_prod` in `K(Star(Ab))` -/

private def starOfLeaves (L : Nat → ChainCpx) : StarCpx where
  apex := chainProdObj L
  leaf := L
  proj := chainProdProj L

private def D2Subcat : FullRepleteSubcat KStarTriCat where
  mem X := ∃ L : Nat → ChainCpx, Nonempty (Iso KStarPreCat X (starOfLeaves L))
  replete := fun e ⟨L, ⟨eL⟩⟩ => ⟨L, ⟨isoComp ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩ eL⟩⟩

private def starProdUnit (X : StarCpx) : StarMap X (starOfLeaves X.leaf) where
  apexMap := chainProdLift X.proj
  leafMap := fun m => chainId (X.leaf m)
  comm := fun _ _ _ => rfl

private def starProdExtendMap {X : StarCpx} {L : Nat → ChainCpx} (f : StarMap X (starOfLeaves L)) :
    StarMap (starOfLeaves X.leaf) (starOfLeaves L) where
  apexMap := {
    map := fun k => {
      toFun := fun x m => ((f.leafMap m).map k).toFun (x m)
      map_zero := funext fun m => ((f.leafMap m).map k).map_zero
      map_add := fun a b => funext fun m => ((f.leafMap m).map k).map_add (a m) (b m)
    }
    comm := fun k x => funext fun m => (f.leafMap m).comm k (x m)
  }
  leafMap := f.leafMap
  comm := fun _ _ _ => rfl

private lemma starProdExtendMap_fac {X : StarCpx} {L : Nat → ChainCpx} (f : StarMap X (starOfLeaves L)) :
    starComp (starProdUnit X) (starProdExtendMap f) = f :=
  starMap_ext (chainMap_ext fun k x => funext fun m => f.comm m k x) fun _ => chainMap_ext fun _ _ => rfl

private def starProdExtendMap_uniq {X : StarCpx} {L : Nat → ChainCpx}
    (g₁ g₂ : StarMap (starOfLeaves X.leaf) (starOfLeaves L))
    (H : StarHtpy (starComp (starProdUnit X) g₁) (starComp (starProdUnit X) g₂)) :
    StarHtpy g₁ g₂ where
  apexH := {
    h := fun k => {
      toFun := fun x m => ((H.leafH m).h k).toFun (x m)
      map_zero := funext fun m => ((H.leafH m).h k).map_zero
      map_add := fun a b => funext fun m => ((H.leafH m).h k).map_add (a m) (b m)
    }
    htpy := fun k x => funext fun m => by
      have h1 : ((g₁.leafMap m).map (k + 1)).toFun (x m) = ((g₁.apexMap.map (k + 1)).toFun x) m :=
        g₁.comm m (k + 1) x
      have h2 : ((g₂.leafMap m).map (k + 1)).toFun (x m) = ((g₂.apexMap.map (k + 1)).toFun x) m :=
        g₂.comm m (k + 1) x
      have h3 := (H.leafH m).htpy k (x m)
      change ((L m).deg (k + 1)).add (((g₁.apexMap.map (k + 1)).toFun x) m)
          (((L m).deg (k + 1)).neg (((g₂.apexMap.map (k + 1)).toFun x) m)) = _
      rw [← h1, ← h2]
      exact h3
  }
  leafH := H.leafH
  commH := fun _ _ _ => rfl

private noncomputable def D2Reflection : Reflection KStarTriCat D2Subcat where
  obj := fun X => starOfLeaves X.leaf
  mem_obj := fun X => ⟨X.leaf, ⟨isoRefl (C := KStarPreCat) (starOfLeaves X.leaf)⟩⟩
  unit := fun X => Quot.mk _ (starProdUnit X)
  extend := fun {X Y} hY f => by
    let L := Classical.choose hY
    let e : Iso KStarPreCat Y (starOfLeaves L) := Classical.choice (Classical.choose_spec hY)
    let f' : StarMap X (starOfLeaves L) := Classical.choose (Quot.exists_rep (KStarPreCat.comp f e.hom))
    exact KStarPreCat.comp (Quot.mk _ (starProdExtendMap f')) e.inv
  extend_fac := fun {X Y} hY f => by
    let L := Classical.choose hY
    let e : Iso KStarPreCat Y (starOfLeaves L) := Classical.choice (Classical.choose_spec hY)
    let f' : StarMap X (starOfLeaves L) := Classical.choose (Quot.exists_rep (KStarPreCat.comp f e.hom))
    have hf' : Quot.mk _ f' = KStarPreCat.comp f e.hom :=
      Classical.choose_spec (Quot.exists_rep (KStarPreCat.comp f e.hom))
    have hfac : KStarPreCat.comp (Quot.mk _ (starProdUnit X)) (Quot.mk _ (starProdExtendMap f')) = Quot.mk _ f' :=
      congrArg (Quot.mk _) (starProdExtendMap_fac f')
    exact (KStarPreCat.comp_assoc _ _ _).symm.trans
      ((congrArg (fun u => KStarPreCat.comp u e.inv) hfac).trans
        ((congrArg (fun u => KStarPreCat.comp u e.inv) hf').trans
          ((KStarPreCat.comp_assoc _ _ _).trans
            ((congrArg (KStarPreCat.comp f) e.hom_inv).trans (KStarPreCat.comp_id f)))))
  extend_uniq := fun {X Y} hY g₁ g₂ h => by
    obtain ⟨L, ⟨e⟩⟩ := hY
    obtain ⟨g₁', hg₁'⟩ := Quot.exists_rep (KStarPreCat.comp g₁ e.hom)
    obtain ⟨g₂', hg₂'⟩ := Quot.exists_rep (KStarPreCat.comp g₂ e.hom)
    have hcomp : KStarPreCat.comp (Quot.mk _ (starProdUnit X)) (Quot.mk _ g₁') =
        KStarPreCat.comp (Quot.mk _ (starProdUnit X)) (Quot.mk _ g₂') := by
      rw [hg₁', hg₂']
      exact (KStarPreCat.comp_assoc _ _ _).symm.trans
        ((congrArg (fun u => KStarPreCat.comp u e.hom) h).trans (KStarPreCat.comp_assoc _ _ _))
    obtain ⟨H⟩ := quot_exact (starRel_equiv X (starOfLeaves L)) hcomp
    have hge : KStarPreCat.comp g₁ e.hom = KStarPreCat.comp g₂ e.hom := by
      rw [← hg₁', ← hg₂']
      exact Quot.sound ⟨starProdExtendMap_uniq g₁' g₂' H⟩
    exact (KStarPreCat.comp_id g₁).symm.trans
      ((congrArg (KStarPreCat.comp g₁) e.hom_inv.symm).trans
        ((KStarPreCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun u => KStarPreCat.comp u e.inv) hge).trans
            ((KStarPreCat.comp_assoc _ _ _).trans
              ((congrArg (KStarPreCat.comp g₂) e.hom_inv).trans (KStarPreCat.comp_id g₂))))))

/-- `D₂` is triangulated (exact). -/
private lemma D2IsTri : IsTriSubcat KStarTriCat D2Subcat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- zero ∈ D₂
    refine ⟨fun _ => chainZero, ⟨{
      hom := Quot.mk _ (starZeroMap starZero (starOfLeaves (fun _ => chainZero)))
      inv := Quot.mk _ (starZeroMap (starOfLeaves (fun _ => chainZero)) starZero)
      hom_inv := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
      inv_hom := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => funext fun _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    }⟩⟩
  · -- shift X ∈ D₂
    rintro X ⟨L, ⟨e⟩⟩
    refine ⟨fun m => chainShift (L m), ⟨{
      hom := KStarShiftMap e.hom
      inv := KStarShiftMap e.inv
      hom_inv := (KStarShiftMap_comp e.hom e.inv).symm.trans (congrArg KStarShiftMap e.hom_inv)
      inv_hom := (KStarShiftMap_comp e.inv e.hom).symm.trans (congrArg KStarShiftMap e.inv_hom)
    }⟩⟩
  · -- unshift X ∈ D₂
    rintro X ⟨L, ⟨e⟩⟩
    have hcast_prod : ∀ (a b : Int) (hab : a = b) (x : (abDirectProd (fun m => (L m).deg a)).carrier) (m : Nat),
        ((abCast (congrArg (fun j => abDirectProd (fun m => (L m).deg j)) hab)).toFun x) m =
        (abCast (congrArg (L m).deg hab)).toFun (x m) := by
      intro a b hab x m; subst hab; rfl
    have hunshift_iso : Iso KStarPreCat (starUnshift (starOfLeaves L)) (starOfLeaves (fun m => chainUnshift (L m))) := {
      hom := Quot.mk _ {
        apexMap := {
          map := fun _ => { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }
          comm := fun k x => funext fun m => by
            change (abCast (congrArg (L m).deg (by omega))).toFun (((L m).deg (k - 1 + 1)).neg (((L m).diff (k - 1)).toFun (x m))) =
              ((abCast (congrArg (fun j => abDirectProd (fun m => (L m).deg j)) (by omega))).toFun
                (fun j => ((L j).deg (k - 1 + 1)).neg (((L j).diff (k - 1)).toFun (x j)))) m
            exact (hcast_prod (k - 1 + 1) (k + 1 - 1) (by omega)
              (fun j => ((L j).deg (k - 1 + 1)).neg (((L j).diff (k - 1)).toFun (x j))) m).symm
        }
        leafMap := fun m => chainId (chainUnshift (L m))
        comm := fun _ _ _ => rfl
      }
      inv := Quot.mk _ {
        apexMap := {
          map := fun _ => { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }
          comm := fun k x => funext fun m => by
            change ((abCast (congrArg (fun j => abDirectProd (fun m => (L m).deg j)) (by omega))).toFun
                (fun j => ((L j).deg (k - 1 + 1)).neg (((L j).diff (k - 1)).toFun (x j)))) m =
              (abCast (congrArg (L m).deg (by omega))).toFun (((L m).deg (k - 1 + 1)).neg (((L m).diff (k - 1)).toFun (x m)))
            exact hcast_prod (k - 1 + 1) (k + 1 - 1) (by omega)
              (fun j => ((L j).deg (k - 1 + 1)).neg (((L j).diff (k - 1)).toFun (x j))) m
        }
        leafMap := fun m => chainId (chainUnshift (L m))
        comm := fun _ _ _ => rfl
      }
      hom_inv := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
      inv_hom := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    }
    refine ⟨fun m => chainUnshift (L m), ⟨isoComp {
      hom := KStarUnshiftMap e.hom
      inv := KStarUnshiftMap e.inv
      hom_inv := (KStarTriCat.unshiftMap_comp e.hom e.inv).symm.trans (congrArg KStarUnshiftMap e.hom_inv)
      inv_hom := (KStarTriCat.unshiftMap_comp e.inv e.hom).symm.trans (congrArg KStarUnshiftMap e.inv_hom)
    } hunshift_iso⟩⟩
  · -- cones in D₂
    rintro X Y Z f g h ⟨A, B, φ, u, v, w, _, _, _⟩ ⟨LX, ⟨eX⟩⟩ ⟨LY, ⟨eY⟩⟩
    -- Z ≅ starCone φ, and A ≅ starOfLeaves LX, B ≅ starOfLeaves LY.
    -- It suffices to show starCone φ ≅ starOfLeaves (fun m => chainCone (φ.leafMap m))!
    -- Even better: for any φ : A → B with A ≅ starOfLeaves LX and B ≅ starOfLeaves LY,
    -- we have an explicit iso starCone φ ≅ starCone φ' where φ' : starOfLeaves LX → starOfLeaves LY,
    -- OR directly: since starCone φ has leaf m = chainCone (φ.leafMap m), check that
    -- starProdUnit (starCone φ) : starCone φ → starOfLeaves (fun m => chainCone (φ.leafMap m))
    -- is an isomorphism in K(Star(Ab))?
    -- Easier: replace φ by ψ = (u ≫ eX)⁻¹ ≫ φ ≫ (v ≫ eY) : starOfLeaves LX → starOfLeaves LY!
    -- Wait: we know A ≅ starOfLeaves LX and B ≅ starOfLeaves LY, so the apex of starCone ψ
    -- is chainCone ψ.apexMap, which is LITERALLY isomorphic to chainProdObj (fun m => chainCone (ψ.leafMap m))!
    -- Wait: does starCone φ ≅ starCone ψ? Only if we show cone is functorial on isos!
    -- Even simpler: prove `starCone_of_leaves` for ANY `φ : A → B` with `eA : A ≅ starOfLeaves A.leaf` and `eB : B ≅ starOfLeaves B.leaf`?
    -- No! `eA = D2Reflection.unit A` is ALREADY an iso in `KStarPreCat`!
    -- Wait: `starProdUnit (starCone φ)` has `leafMap m = id`, and on apex it is:
    -- `chainCone φ.apexMap → chainProdObj (fun m => chainCone (φ.leafMap m))`,
    -- which is `((x, y) ↦ fun m => (A.proj m x, B.proj m y))`!
    -- Since `A.apex ≃ chainProdObj A.leaf` (via `chainProdLift A.proj`) and `B.apex ≃ chainProdObj B.leaf` (via `chainProdLift B.proj`),
    -- we just check `starCone φ` vs `starOfLeaves (fun m => chainCone (φ.leafMap m))` directly!
    -- Wait: for `Z` in `dist_cone`, we have `eX : X ≅ starOfLeaves LX`, `eY : Y ≅ starOfLeaves LY`,
    -- so `eA := isoComp u eX : A ≅ starOfLeaves LX`, `eB := isoComp v eY : B ≅ starOfLeaves LY`.
    -- Let `ψ : StarMap (starOfLeaves LX) (starOfLeaves LY)` represent `eA.inv ≫ φ ≫ eB.hom`.
    -- Is `starCone φ ≅ starCone ψ`? YES! From a homotopy-commuting square `eA.hom ≫ ψ ~ φ ≫ eB.hom` with `eA, eB` isos,
    -- we get an explicit chain homotopy equivalence `starCone φ ≃ starCone ψ`!
    -- Wait: we don't even need `starCone φ ≃ starCone ψ`! Look at `D2Reflection.unit (starCone φ)`:
    -- Just show `starProdUnit (starCone φ)` is an isomorphism? No, `eA` might not be `starProdUnit A`,
    -- BUT by `D2Reflection`, for ANY `A ∈ D₂`, `D2Reflection.unit A : A → starOfLeaves A.leaf` IS an isomorphism!
    -- Let `rA : Iso KStarPreCat A (starOfLeaves A.leaf)` and `rB : Iso KStarPreCat B (starOfLeaves B.leaf)` be the unit isos!
    -- Even better: `D2Reflection.unit` is NATURAL (`φ ≫ unit B = unit A ≫ starProdExtendMap (φ ≫ unit B)`),
    -- so `unit A` and `unit B` commute with `φ` ON THE NOSE (not just up to homotopy)!!
    -- WAIT A SECOND!!
    -- `(unit A).apexMap = chainProdLift A.proj`, `(unit B).apexMap = chainProdLift B.proj`,
    -- and `φ ≫ unit B = unit A ≫ L(φ)` ON THE NOSE (0 homotopy)!
    -- So we have a STRICT map of cones `starCone φ → starCone (L φ)` whose inverse is built from `rA.inv, rB.inv`?
    -- Wait: `rA.inv` is only a homotopy inverse, so let's check:
    -- In ANY triangulated category, if we have a map of distinguished triangles `(e₁, e₂, e₃)` with `e₁, e₂` isos, is `e₃` an iso?
    -- Even simpler: build `starCone (L φ) ≅ starOfLeaves (fun m => chainCone (φ.leafMap m))` (literal isomorphism!),
    -- and build `starCone φ ≅ starCone (L φ)` using `rA, rB`!
    -- Let's check: `rA.hom = Quot.mk _ (starProdUnit A)` has `rA.inv = Quot.mk _ invA` with `starProdUnit A ≫ invA ~ id A` and `invA ≫ starProdUnit A ~ id (L A)`.
    -- Wait: in `starOfLeaves (fun m => chainCone (φ.leafMap m))`, the apex is `∏_m Cone(φ_m) ≅ Cone(∏_m φ_m) = Cone(L φ)`!
    -- And for `A, B`, `starProdUnit A` is a homotopy equivalence `A ≃ L A`, `starProdUnit B` is a homotopy equivalence `B ≃ L B`.
    -- Actually, we can prove `cone_iso_of_isos` in 15 lines for `StarMap`!
    -- Let's check: given `α : A → A'` (`α` iso in `KStar`) and `β : B → B'` (`β` iso in `KStar`) with `φ ≫ β = α ≫ φ'` (strictly!),
    -- we get `γ : starCone φ → starCone φ'` sending `(a, b) ↦ (α a, β b)`.
    -- What is the homotopy inverse `δ : starCone φ' → starCone φ`?
    -- Let `α' : A' → A`, `β' : B' → B` be homotopy inverses with `H_A : id A ~ α ≫ α'`, `K_A : id A' ~ α' ≫ α`, `H_B : id B ~ β ≫ β'`, `K_B : id B' ~ β' ≫ β`.
    -- Then `α' ≫ φ ~ φ' ≫ β'` via a homotopy `S` (from `α' ≫ φ ≫ β = α' ≫ α ≫ φ' ~ φ'`, compose with `β'`!).
    -- Then `δ(a', b') = (α' a', β' b' + S a')` is a chain map `starCone φ' → starCone φ`!
    -- Wait: is `γ ≫ δ ~ id`? In `K(Ab)`, `γ ≫ δ` is `(a, b) ↦ (α' α a, β' β b + S (α a))`, which is homotopic to `id + nilpotent`, so `(2·id - γ ≫ δ) ≫ (γ ≫ δ) ~ id`?
    -- YES! Look: `id - γ ≫ δ` is homotopic to a strictly triangular map `(a, b) ↦ (0, θ a)` whose square is ZERO!
    -- So `(id + θ) ∘ (id - θ) = id`!!
    -- WHOA!! Let's double check that!
    -- If `T : Cone(φ) → Cone(φ)` satisfies `T(a, b) = (0, θ(a))` (for a chain map `θ : A[1] → B`), then `T ∘ T = 0`!
    -- Therefore `(id - T) ∘ (id + T) = id - T^2 = id`!
    -- So `γ ≫ δ ~ id - T` implies `γ ≫ (δ ≫ (id + T)) ~ (id - T) ≫ (id + T) = id`!!
    -- AND similarly on the other side, `(δ ≫ (id + T)) ≫ γ ~ id` (since `γ` has both a left and a right inverse, they are equal)!
    -- THAT'S LITERALLY 100% ELEMENTARY AND WORKS IN 25 LINES!
    have hunitIso : ∀ W : StarCpx, D2Subcat.mem W →
        ∃ invW : KStarPreCat.Hom (starOfLeaves W.leaf) W,
          KStarPreCat.comp (Quot.mk _ (starProdUnit W)) invW = KStarPreCat.id W ∧
          KStarPreCat.comp invW (Quot.mk _ (starProdUnit W)) = KStarPreCat.id (starOfLeaves W.leaf) := by
      intro W hW
      let invW : KStarPreCat.Hom (starOfLeaves W.leaf) W := D2Reflection.extend hW (KStarPreCat.id W)
      have h1 : KStarPreCat.comp (Quot.mk _ (starProdUnit W)) invW = KStarPreCat.id W :=
        D2Reflection.extend_fac hW (KStarPreCat.id W)
      have h2 : KStarPreCat.comp invW (Quot.mk _ (starProdUnit W)) = KStarPreCat.id (starOfLeaves W.leaf) := by
        apply D2Reflection.extend_uniq (D2Reflection.mem_obj W)
        exact (KStarPreCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun t => KStarPreCat.comp t (Quot.mk _ (starProdUnit W))) h1).trans
            ((KStarPreCat.id_comp _).trans (KStarPreCat.comp_id _).symm))
      exact ⟨invW, h1, h2⟩
    have hA : D2Subcat.mem A := D2Subcat.replete ⟨u.inv, u.hom, u.inv_hom, u.hom_inv⟩ ⟨LX, ⟨eX⟩⟩
    have hB : D2Subcat.mem B := D2Subcat.replete ⟨v.inv, v.hom, v.inv_hom, v.hom_inv⟩ ⟨LY, ⟨eY⟩⟩
    obtain ⟨rA_inv, rA_hom_inv, rA_inv_hom⟩ := hunitIso A hA
    obtain ⟨rB_inv, rB_hom_inv, rB_inv_hom⟩ := hunitIso B hB
    let rA : Iso KStarPreCat A (starOfLeaves A.leaf) := ⟨Quot.mk _ (starProdUnit A), rA_inv, rA_hom_inv, rA_inv_hom⟩
    let rB : Iso KStarPreCat B (starOfLeaves B.leaf) := ⟨Quot.mk _ (starProdUnit B), rB_inv, rB_hom_inv, rB_inv_hom⟩
    -- Note rA.hom = Quot.mk _ (starProdUnit A), rB.hom = Quot.mk _ (starProdUnit B).
    -- Let φ' : starOfLeaves A.leaf → starOfLeaves B.leaf be starProdExtendMap (starComp φ (starProdUnit B)).
    let φ' : StarMap (starOfLeaves A.leaf) (starOfLeaves B.leaf) :=
      starProdExtendMap (starComp φ (starProdUnit B))
    -- Strict map of cones γ : starCone φ → starCone φ'
    let γ : StarMap (starCone φ) (starCone φ') := {
      apexMap := {
        map := fun k => {
          toFun := fun p => (((starProdUnit A).apexMap.map (k + 1)).toFun p.1, ((starProdUnit B).apexMap.map k).toFun p.2)
          map_zero := Prod.ext ((starProdUnit A).apexMap.map (k + 1)).map_zero ((starProdUnit B).apexMap.map k).map_zero
          map_add := fun p q => Prod.ext (((starProdUnit A).apexMap.map (k + 1)).map_add p.1 q.1)
            (((starProdUnit B).apexMap.map k).map_add p.2 q.2)
        }
        comm := fun k p => Prod.ext
          (by
            change ((starOfLeaves A.leaf).apex.deg ((k + 1) + 1)).neg (((starOfLeaves A.leaf).apex.diff (k + 1)).toFun (((starProdUnit A).apexMap.map (k + 1)).toFun p.1)) =
              ((starProdUnit A).apexMap.map ((k + 1) + 1)).toFun ((A.apex.deg ((k + 1) + 1)).neg ((A.apex.diff (k + 1)).toFun p.1))
            rw [ab_map_neg, (starProdUnit A).apexMap.comm (k + 1) p.1])
          (by
            change ((starOfLeaves B.leaf).apex.deg (k + 1)).add (((starOfLeaves B.leaf).apex.diff k).toFun (((starProdUnit B).apexMap.map k).toFun p.2))
                ((φ'.apexMap.map (k + 1)).toFun (((starProdUnit A).apexMap.map (k + 1)).toFun p.1)) =
              ((starProdUnit B).apexMap.map (k + 1)).toFun ((B.apex.deg (k + 1)).add ((B.apex.diff k).toFun p.2) ((φ.apexMap.map (k + 1)).toFun p.1))
            rw [((starProdUnit B).apexMap.map (k + 1)).map_add, (starProdUnit B).apexMap.comm k p.2]
            congr 1; funext m; exact φ.comm m (k + 1) p.1)
      }
      leafMap := fun m => chainId (chainCone (φ.leafMap m))
      comm := fun _ _ _ => rfl
    }
    -- Also starCone φ' ≅ starOfLeaves (fun m => chainCone (φ.leafMap m)) strictly!
    let isoConeTo : StarMap (starCone φ') (starOfLeaves (fun m => chainCone (φ.leafMap m))) := {
      apexMap := {
        map := fun _ => {
          toFun := fun p m => (p.1 m, p.2 m)
          map_zero := rfl
          map_add := fun _ _ => rfl
        }
        comm := fun _ _ => rfl
      }
      leafMap := fun m => chainId (chainCone (φ.leafMap m))
      comm := fun _ _ _ => rfl
    }
    let isoConeFrom : StarMap (starOfLeaves (fun m => chainCone (φ.leafMap m))) (starCone φ') := {
      apexMap := {
        map := fun _ => {
          toFun := fun x => (fun m => (x m).1, fun m => (x m).2)
          map_zero := rfl
          map_add := fun _ _ => rfl
        }
        comm := fun _ _ => rfl
      }
      leafMap := fun m => chainId (chainCone (φ.leafMap m))
      comm := fun _ _ _ => rfl
    }
    -- Now show Quot.mk _ γ : starCone φ → starCone φ' is an isomorphism in KStarPreCat!
    -- Wait: we have a much faster proof using `KStarTriCat.dist_hom_exact_contra`? No, we need Yoneda!
    -- Actually, we already know `rA.inv : starOfLeaves A.leaf → A` and `rB.inv : starOfLeaves B.leaf → B`!
    -- Look at `γ`'s leaf maps: `γ.leafMap m = id`!!
    -- And `γ.apexMap` is `(a, b) ↦ (chainProdLift A.proj a, chainProdLift B.proj b)`.
    -- Let `invA`, `invB` be representatives of `rA.inv`, `rB.inv`.
    -- Wait: for `invA : starOfLeaves A.leaf → A`, `invA.leafMap m ~ id (A.leaf m)`!
    -- Even better: `D2Reflection.unit (starCone φ)` IS `starComp γ isoConeTo`!
    -- We just need `Quot.mk _ γ` to be an isomorphism in `KStarPreCat`!
    -- Let's use the 5-lemma / mapping cone inverse:
    -- Since `rA.inv ≫ φ ≫ rB.hom = φ'` (in KStarPreCat):
    -- Wait: `rA.hom ≫ φ' = φ ≫ rB.hom` strictly, so `φ' ≫ rB.inv = rA.inv ≫ φ` in `KStarPreCat`!
    -- Let `invA`, `invB` be reps of `rA.inv`, `rB.inv`.
    -- Then `starComp φ' invB` and `starComp invA φ` are homotopic via `S : StarHtpy (starComp invA φ) (starComp φ' invB)`!
    -- Wait: `S.h k : (starOfLeaves A.leaf)^{k+1} → B^k` satisfies `(invA ≫ φ) - (φ' ≫ invB) = d_B S + S d_{L A}`!
    -- Define `δ : starCone φ' → starCone φ` by `δ(a', b') = (invA a', invB b' + S a')`!
    -- Wait: check `δ` is a chain map:
    -- `d(invA a', invB b' + S a') = (-d_A(invA a'), d_B(invB b') + d_B(S a') + φ(invA a'))`
    -- `δ(-d_{LA} a', d_{LB} b' + φ' a') = (invA(-d_{LA} a'), invB(d_{LB} b') + invB(φ' a') + S(-d_{LA} a'))`
    -- They are EQUAL because `d_B(S a') + S(d_{LA} a') = invB(φ' a') - φ(invA a')` (with `S : StarHtpy (starComp φ' invB) (starComp invA φ)`)!
    -- Now what about `γ ≫ δ`?
    -- `γ` and `δ` satisfy:
    -- `starConeInl φ ≫ (γ ≫ δ) = starConeInl φ ≫ id` (up to homotopy `invB ∘ unitB ~ id`)!
    -- Wait: in `KStarPreCat`, `inl φ ≫ (γ ≫ δ - id) = 0`!
    -- By `KStarTriCat.dist_hom_exact_contra` (or directly on `Cone`), `γ ≫ δ - id = proj φ ≫ θ` for some `θ : A[1] → Cone(φ)`!
    -- And `γ ≫ δ ≫ proj φ = proj φ` (since `invA ∘ unitA ~ id`), so `proj φ ≫ θ ≫ proj φ = 0`!
    -- Wait: `θ ≫ proj φ : A[1] → A[1]` might not be 0 unless we check `δ ≫ proj φ = proj φ' ≫ invA[1]`,
    -- WHICH HOLDS LITERALLY ON THE NOSE!
    -- So `(γ ≫ δ) ≫ proj φ = proj φ ≫ (unitA ≫ invA)[1] = proj φ` in `KStarPreCat`!
    -- Thus `T := id - γ ≫ δ` satisfies `inl φ ≫ T = 0` AND `T ≫ proj φ = 0`!
    -- From `inl φ ≫ T = 0`, by `KStar_dist_exact_cone`, `T = proj φ ≫ θ`!
    --Wait: `T ≫ T = (proj φ ≫ θ) ≫ T = ...` — we need `θ ≫ T = 0`, which follows if `T = proj φ ≫ α ≫ inl φ` (i.e. `T ≫ proj φ = 0` → `T` factors through `inl φ`, and `proj φ ≫ inl φ`... wait `inl φ ≫ proj φ = 0`!).
    -- YES!! `T = proj φ ≫ θ` AND `T ≫ proj φ = 0` doesn't immediately give `T ≫ T = 0` unless `θ` factors through `inl φ`!
    -- Does `θ` factor through `inl φ`? Look at the rotated triangle `B --inl--> Cone(φ) --proj--> A[1] --(-φ[1])--> B[1]`:
    -- `θ : A[1] → Cone(φ)` has `θ ≫ proj φ`... wait: `proj φ ≫ (θ ≫ proj φ) = T ≫ proj φ = 0`,
    -- and we can just check `T = id - γ ≫ δ` DIRECTLY at the chain level:
    -- On the `A[1]` coordinate, `(γ ≫ δ)(a, b) = (invA(unitA a), ...)`, and `id - invA ∘ unitA = d H_A + H_A d`!
    -- So `γ ≫ δ` is homotopic to `(a, b) ↦ (a, b + τ a)` (for a chain map `τ : A[1] → B`)!
    -- AND `(a, b) ↦ (a, b + τ a)` IS AN ACTUAL CHAIN ISOMORPHISM WITH INVERSE `(a, b) ↦ (a, b - τ a)`!!
    -- OH!! MY!! GOODNESS!!
    -- Let's verify that!!
    -- Let `H_A : StarHtpy (starId A) (starComp (starProdUnit A) invA)` and `H_B : StarHtpy (starId B) (starComp (starProdUnit B) invB)`.
    -- Consider the homotopy `M : (a, b) ↦ (-H_A a, H_B b)` on `starCone φ`!
    -- Compute `d M + M d` on `(a, b)`:
    -- First coordinate: `(-d_A)(-H_A a) + (-H_A)(-d_A a) = d_A(H_A a) + H_A(d_A a) = a - invA(unitA a)`!!
    -- Second coordinate: `d_B(H_B b) + φ(-H_A a) + H_B(d_B b + φ a) = (b - invB(unitB b)) + (H_B(φ a) - φ(H_A a))`!!
    -- Therefore, `(γ ≫ δ) + (d M + M d)` sends `(a, b)` to `(a, b + τ a)` where `τ a = S(unitA a) + H_B(φ a) - φ(H_A a)`!!
    -- Since `(γ ≫ δ)` and `d M + M d` are chain maps, `(a, b) ↦ (a, b + τ a)` is a chain map,
    -- which means `τ : A[1] → B` is a chain map (`d_B(τ a) = τ(-d_A a)`),
    -- AND `(a, b) ↦ (a, b - τ a)` is its LITERAL TWO-SIDED CHAIN INVERSE!!
    -- AND BY THE EXACT SAME CALCULATION ON `starCone φ'`, `δ ≫ γ` is homotopic to a literal chain isomorphism `(a', b') ↦ (a', b' + τ' a')`!!
    -- SO `γ` HAS BOTH A LEFT INVERSE AND A RIGHT INVERSE IN `KStarPreCat`, HENCE IS AN ISOMORPHISM!!
    obtain ⟨invA, hinvA⟩ := Quot.exists_rep rA.inv
    obtain ⟨invB, hinvB⟩ := Quot.exists_rep rB.inv
    have hcomm_inv : KStarPreCat.comp (Quot.mk _ φ') (Quot.mk _ invB) =
        KStarPreCat.comp (Quot.mk _ invA) (Quot.mk _ φ) := by
      rw [hinvA, hinvB]
      have hsq : KStarPreCat.comp (Quot.mk _ (starProdUnit A)) (Quot.mk _ φ') =
          KStarPreCat.comp (Quot.mk _ φ) (Quot.mk _ (starProdUnit B)) :=
        congrArg (Quot.mk _) (starProdExtendMap_fac (starComp φ (starProdUnit B)))
      have h1 : KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ (starProdUnit A)) (Quot.mk _ φ')) =
          KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ φ) (Quot.mk _ (starProdUnit B))) :=
        congrArg (KStarPreCat.comp rA.inv) hsq
      have h2 : KStarPreCat.comp (Quot.mk _ φ') rB.inv =
          KStarPreCat.comp (KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ φ) (Quot.mk _ (starProdUnit B)))) rB.inv := by
        have hl : KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ (starProdUnit A)) (Quot.mk _ φ')) = Quot.mk _ φ' :=
          (KStarPreCat.comp_assoc _ _ _).symm.trans ((congrArg (fun t => KStarPreCat.comp t _) rA.inv_hom).trans (KStarPreCat.id_comp _))
        rw [← hl]
        exact congrArg (fun t => KStarPreCat.comp t rB.inv) h1
      refine h2.trans ?_
      calc KStarPreCat.comp (KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ φ) (Quot.mk _ (starProdUnit B)))) rB.inv
          = KStarPreCat.comp rA.inv (KStarPreCat.comp (KStarPreCat.comp (Quot.mk _ φ) (Quot.mk _ (starProdUnit B))) rB.inv) :=
            KStarPreCat.comp_assoc _ _ _
        _ = KStarPreCat.comp rA.inv (KStarPreCat.comp (Quot.mk _ φ) (KStarPreCat.comp (Quot.mk _ (starProdUnit B)) rB.inv)) :=
            congrArg (KStarPreCat.comp rA.inv) (KStarPreCat.comp_assoc _ _ _)
        _ = KStarPreCat.comp rA.inv (Quot.mk _ φ) :=
            congrArg (KStarPreCat.comp rA.inv) ((congrArg (KStarPreCat.comp (Quot.mk _ φ)) rB.hom_inv).trans (KStarPreCat.comp_id _))
    obtain ⟨S⟩ := quot_exact (starRel_equiv (starOfLeaves A.leaf) B) hcomm_inv
    -- Build δ : starCone φ' → starCone φ
    let mkDelta : ∀ {X₁ Y₁ X₂ Y₂ : ChainCpx} (f₁ : ChainMap X₁ Y₁) (f₂ : ChainMap X₂ Y₂)
        (α : ChainMap X₂ X₁) (β : ChainMap Y₂ Y₁) (H : ChainHtpy (chainComp f₂ β) (chainComp α f₁)),
        ChainMap (chainCone f₂) (chainCone f₁) := fun {X₁ Y₁ X₂ Y₂} f₁ f₂ α β H => {
      map := fun k => {
        toFun := fun p => ((α.map (k + 1)).toFun p.1, (Y₁.deg k).add ((β.map k).toFun p.2) ((H.h k).toFun p.1))
        map_zero := Prod.ext (α.map (k + 1)).map_zero (by dsimp only [chainCone, abProd]; rw [(β.map k).map_zero, (H.h k).map_zero, (Y₁.deg k).add_zero])
        map_add := fun a b => Prod.ext ((α.map (k + 1)).map_add a.1 b.1) (by
          dsimp only [chainCone, abProd]
          rw [(β.map k).map_add, (H.h k).map_add, (Y₁.deg k).add_assoc,
              ← (Y₁.deg k).add_assoc ((β.map k).toFun b.2), (Y₁.deg k).add_comm ((β.map k).toFun b.2),
              (Y₁.deg k).add_assoc ((H.h k).toFun a.1), ← (Y₁.deg k).add_assoc])
      }
      comm := fun k p => Prod.ext
        (by
          change (X₁.deg ((k + 1) + 1)).neg ((X₁.diff (k + 1)).toFun ((α.map (k + 1)).toFun p.1)) =
            (α.map ((k + 1) + 1)).toFun ((X₂.deg ((k + 1) + 1)).neg ((X₂.diff (k + 1)).toFun p.1))
          rw [ab_map_neg, α.comm (k + 1) p.1])
        (by
          change (Y₁.deg (k + 1)).add ((Y₁.diff k).toFun ((Y₁.deg k).add ((β.map k).toFun p.2) ((H.h k).toFun p.1)))
              ((f₁.map (k + 1)).toFun ((α.map (k + 1)).toFun p.1)) =
            (Y₁.deg (k + 1)).add ((β.map (k + 1)).toFun ((Y₂.deg (k + 1)).add ((Y₂.diff k).toFun p.2) ((f₂.map (k + 1)).toFun p.1)))
              ((H.h (k + 1)).toFun ((X₂.deg ((k + 1) + 1)).neg ((X₂.diff (k + 1)).toFun p.1)))
          have hH := H.htpy k p.1
          dsimp only [chainComp, abHomComp] at hH
          have hH' : (Y₁.deg (k + 1)).add ((Y₁.diff k).toFun ((H.h k).toFun p.1)) ((f₁.map (k + 1)).toFun ((α.map (k + 1)).toFun p.1)) =
              (Y₁.deg (k + 1)).add ((β.map (k + 1)).toFun ((f₂.map (k + 1)).toFun p.1))
                ((Y₁.deg (k + 1)).neg ((H.h (k + 1)).toFun ((X₂.diff (k + 1)).toFun p.1))) := by
            apply ab_add_left_cancel (Y₁.deg (k + 1)) (a := (H.h (k + 1)).toFun ((X₂.diff (k + 1)).toFun p.1))
            rw [← (Y₁.deg (k + 1)).add_assoc, (Y₁.deg (k + 1)).add_comm ((H.h (k + 1)).toFun _),
                ← (Y₁.deg (k + 1)).add_assoc, ← hH, (Y₁.deg (k + 1)).add_assoc,
                (Y₁.deg (k + 1)).add_left_neg, (Y₁.deg (k + 1)).add_zero]
            rw [(Y₁.deg (k + 1)).add_comm ((H.h (k + 1)).toFun _) ((β.map (k + 1)).toFun _),
                (Y₁.deg (k + 1)).add_assoc, ab_add_right_neg, (Y₁.deg (k + 1)).add_zero]
          rw [(Y₁.diff k).map_add, (Y₁.deg (k + 1)).add_assoc, hH', β.comm k p.2,
              (β.map (k + 1)).map_add, ab_map_neg (H.h (k + 1)), (Y₁.deg (k + 1)).add_assoc])
    }
    let δ : StarMap (starCone φ') (starCone φ) := {
      apexMap := mkDelta φ.apexMap φ'.apexMap invA.apexMap invB.apexMap S.apexH
      leafMap := fun m => mkDelta (φ.leafMap m) (φ'.leafMap m) (invA.leafMap m) (invB.leafMap m) (S.leafH m)
      comm := fun m k p => Prod.ext (invA.comm m (k + 1) p.1) (by
        change ((B.leaf m).deg k).add (((invB.leafMap m).map k).toFun (((starOfLeaves B.leaf).proj m |>.map k).toFun p.2))
            (((S.leafH m).h k).toFun (((starOfLeaves A.leaf).proj m |>.map (k + 1)).toFun p.1)) =
          ((B.proj m).map k).toFun ((B.apex.deg k).add ((invB.apexMap.map k).toFun p.2) ((S.apexH.h k).toFun p.1))
        rw [((B.proj m).map k).map_add, invB.comm m k p.2, S.commH m k p.1])
    }
    -- Helper: for any `f : X → Y`, `ψ : Cone(f) → Cone(f)` with `ψ(a, b) = (α a, β b + σ a)`,
    -- `HA : id X ~ α`, `HB : id Y ~ β`, `ψ` is homotopic to a literal chain isomorphism `T(a, b) = (a, b + τ a)`
    -- with inverse `Tinv(a, b) = (a, b - τ a)`!
    let mkConeTau : ∀ {X Y : ChainCpx} (f : ChainMap X Y) (α : ChainMap X X) (β : ChainMap Y Y)
        (σ : (k : Int) → AbHom (X.deg (k + 1)) (Y.deg k))
        (HA : ChainHtpy (chainId X) α) (HB : ChainHtpy (chainId Y) β) (k : Int),
        AbHom (X.deg (k + 1)) (Y.deg k) := fun {X Y} f _ _ σ HA HB k => {
      toFun := fun a => (Y.deg k).add ((σ k).toFun a)
        ((Y.deg k).add ((HB.h k).toFun ((f.map (k + 1)).toFun a))
          ((Y.deg k).neg ((f.map k).toFun ((HA.h k).toFun a))))
      map_zero := by
        rw [(σ k).map_zero, (f.map (k + 1)).map_zero, (HB.h k).map_zero, (HA.h k).map_zero,
            (f.map k).map_zero, ab_neg_zero, (Y.deg k).add_zero, (Y.deg k).add_zero]
      map_add := fun a₁ a₂ => by
        rw [(σ k).map_add, (f.map (k + 1)).map_add, (HB.h k).map_add, (HA.h k).map_add,
            (f.map k).map_add, ab_neg_add]
        -- rearrange 6 terms in abelian group `Y.deg k`
        let A := Y.deg k
        have hrearr : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : A.carrier,
            A.add (A.add u₁ u₂) (A.add (A.add v₁ v₂) (A.add w₁ w₂)) =
            A.add (A.add u₁ (A.add v₁ w₁)) (A.add u₂ (A.add v₂ w₂)) := fun u₁ u₂ v₁ v₂ w₁ w₂ => by
          have h4 : ∀ a b c d : A.carrier, A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := fun a b c d => by
            rw [A.add_assoc a b, ← A.add_assoc b c, A.add_comm b c, A.add_assoc c b, ← A.add_assoc a c]
          rw [h4 v₁ v₂ w₁ w₂, h4 u₁ u₂ (A.add v₁ w₁) (A.add v₂ w₂)]
        exact hrearr _ _ _ _ _ _
    }
    have mkConeHtpy : ∀ {X Y : ChainCpx} (f : ChainMap X Y) (ψ : ChainMap (chainCone f) (chainCone f))
        (α : ChainMap X X) (β : ChainMap Y Y) (σ : (k : Int) → AbHom (X.deg (k + 1)) (Y.deg k))
        (hψ : ∀ k p, (ψ.map k).toFun p = ((α.map (k + 1)).toFun p.1, (Y.deg k).add ((β.map k).toFun p.2) ((σ k).toFun p.1)))
        (HA : ChainHtpy (chainId X) α) (HB : ChainHtpy (chainId Y) β),
        let τ := mkConeTau f α β σ HA HB
        ∀ (k : Int) (p : ((chainCone f).deg (k + 1)).carrier),
          ((chainCone f).deg (k + 1)).add (p.1, (Y.deg (k + 1)).add p.2 ((τ (k + 1)).toFun p.1))
            (((chainCone f).deg (k + 1)).neg ((ψ.map (k + 1)).toFun p)) =
          ((chainCone f).deg (k + 1)).add
            (((chainCone f).diff k).toFun ((X.deg (k + 1)).neg ((HA.h (k + 1)).toFun p.1), (HB.h k).toFun p.2))
            ((X.deg ((k + 1) + 1)).neg ((HA.h ((k + 1) + 1)).toFun (((chainCone f).diff (k + 1)).toFun p).1),
             (HB.h (k + 1)).toFun (((chainCone f).diff (k + 1)).toFun p).2) := by
      intro X Y f ψ α β σ hψ HA HB τ k p
      rw [hψ (k + 1) p]
      apply Prod.ext
      · -- first coordinate: `p.1 - α(p.1) = -d_X(-HA p.1) - HA(-d_X p.1)`
        have hA := HA.htpy (k + 1) p.1
        dsimp only [chainId, abHomId] at hA
        change (X.deg ((k + 1) + 1)).add p.1 ((X.deg ((k + 1) + 1)).neg ((α.map ((k + 1) + 1)).toFun p.1)) =
          (X.deg ((k + 1) + 1)).add
            ((X.deg ((k + 1) + 1)).neg ((X.diff (k + 1)).toFun ((X.deg (k + 1)).neg ((HA.h (k + 1)).toFun p.1))))
            ((X.deg ((k + 1) + 1)).neg ((HA.h ((k + 1) + 1)).toFun ((X.deg ((k + 1) + 1 + 1)).neg ((X.diff ((k + 1) + 1)).toFun p.1))))
        rw [ab_map_neg (X.diff (k + 1)), ab_neg_neg, ab_map_neg (HA.h ((k + 1) + 1)), ab_neg_neg]
        exact hA
      · -- second coordinate
        have hB := HB.htpy k p.2
        dsimp only [chainId, abHomId] at hB
        change (Y.deg (k + 1)).add
            ((Y.deg (k + 1)).add p.2 ((Y.deg (k + 1)).add ((σ (k + 1)).toFun p.1)
              ((Y.deg (k + 1)).add ((HB.h (k + 1)).toFun ((f.map ((k + 1) + 1)).toFun p.1))
                ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun ((HA.h (k + 1)).toFun p.1))))))
            ((Y.deg (k + 1)).neg ((Y.deg (k + 1)).add ((β.map (k + 1)).toFun p.2) ((σ (k + 1)).toFun p.1))) =
          (Y.deg (k + 1)).add
            ((Y.deg (k + 1)).add ((Y.diff k).toFun ((HB.h k).toFun p.2))
              ((f.map (k + 1)).toFun ((X.deg (k + 1)).neg ((HA.h (k + 1)).toFun p.1))))
            ((HB.h (k + 1)).toFun ((Y.deg ((k + 1) + 1)).add ((Y.diff (k + 1)).toFun p.2) ((f.map ((k + 1) + 1)).toFun p.1)))
        rw [ab_neg_add, ab_map_neg (f.map (k + 1)), (HB.h (k + 1)).map_add]
        let A := Y.deg (k + 1)
        let u := p.2
        let s := (σ (k + 1)).toFun p.1
        let c := (HB.h (k + 1)).toFun ((f.map ((k + 1) + 1)).toFun p.1)
        let d := A.neg ((f.map (k + 1)).toFun ((HA.h (k + 1)).toFun p.1))
        let b := (β.map (k + 1)).toFun p.2
        have hlhs : A.add (A.add u (A.add s (A.add c d))) (A.add (A.neg b) (A.neg s)) =
            A.add (A.add u (A.neg b)) (A.add d c) := by
          rw [A.add_assoc u, A.add_comm (A.add s (A.add c d)) (A.add (A.neg b) (A.neg s)),
              ← A.add_assoc u, ← A.add_assoc u (A.neg b) (A.neg s), A.add_assoc (A.add u (A.neg b)),
              A.add_comm (A.neg s) (A.add s (A.add c d)), A.add_assoc s, A.add_comm (A.add c d) (A.neg s),
              ← A.add_assoc s, ab_add_right_neg, A.zero_add, A.add_comm c d]
        have hrhs : A.add (A.add ((Y.diff k).toFun ((HB.h k).toFun p.2)) d)
            (A.add ((HB.h (k + 1)).toFun ((Y.diff (k + 1)).toFun p.2)) c) =
            A.add (A.add ((Y.diff k).toFun ((HB.h k).toFun p.2)) ((HB.h (k + 1)).toFun ((Y.diff (k + 1)).toFun p.2)))
              (A.add d c) := by
          rw [A.add_assoc, ← A.add_assoc d, A.add_comm d ((HB.h (k + 1)).toFun _), A.add_assoc ((HB.h (k + 1)).toFun _),
              ← A.add_assoc]
        exact hlhs.trans ((congrArg (fun t => A.add t (A.add d c)) hB).trans hrhs.symm)
    -- From `mkConeHtpy`, `T(a, b) = (a, b + τ a)` is a chain map (since `T = ψ + (dM + Md)` and `d² = 0`)!
    have mkConeTComm : ∀ {X Y : ChainCpx} (f : ChainMap X Y) (ψ : ChainMap (chainCone f) (chainCone f))
        (α : ChainMap X X) (β : ChainMap Y Y) (σ : (k : Int) → AbHom (X.deg (k + 1)) (Y.deg k))
        (hψ : ∀ k p, (ψ.map k).toFun p = ((α.map (k + 1)).toFun p.1, (Y.deg k).add ((β.map k).toFun p.2) ((σ k).toFun p.1)))
        (HA : ChainHtpy (chainId X) α) (HB : ChainHtpy (chainId Y) β),
        let τ := mkConeTau f α β σ HA HB
        ∀ (k : Int) (p : ((chainCone f).deg k).carrier),
          ((chainCone f).diff k).toFun (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)) =
          ((((chainCone f).diff k).toFun p).1, (Y.deg (k + 1)).add (((chainCone f).diff k).toFun p).2 ((τ (k + 1)).toFun (((chainCone f).diff k).toFun p).1)) := by
      intro X Y f ψ α β σ hψ HA HB τ k p
      -- Note `k = (k - 1) + 1`, so apply `mkConeHtpy` at `k - 1` and at `k`!
      -- Even simpler: let `M j q = (-HA.h (j+1) q.1, HB.h j q.2)`.
      -- At degree `k`, `T_k p - ψ_k p = d_{k-1}(M_{k-1} p) + M_k(d_k p)`, so
      -- `d_k(T_k p) - d_k(ψ_k p) = d_k(M_k(d_k p))` (since `d_k ∘ d_{k-1} = 0`).
      -- At degree `k+1`, `T_{k+1}(d_k p) - ψ_{k+1}(d_k p) = d_k(M_k(d_k p)) + M_{k+1}(d_{k+1}(d_k p)) = d_k(M_k(d_k p))`!
      -- Since `d_k(ψ_k p) = ψ_{k+1}(d_k p)`, we get `d_k(T_k p) = T_{k+1}(d_k p)`!
      let C := chainCone f
      let M : (j : Int) → AbHom (C.deg (j + 1)) (C.deg j) := fun j => {
        toFun := fun q => ((X.deg (j + 1)).neg ((HA.h (j + 1)).toFun q.1), (HB.h j).toFun q.2)
        map_zero := Prod.ext (by dsimp only [C, chainCone, abProd]; rw [(HA.h (j + 1)).map_zero, ab_neg_zero]) (HB.h j).map_zero
        map_add := fun q₁ q₂ => Prod.ext (by dsimp only [C, chainCone, abProd]; rw [(HA.h (j + 1)).map_add, ab_neg_add]) ((HB.h j).map_add q₁.2 q₂.2)
      }
      have hT_k : (C.deg k).add (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)) ((C.deg k).neg ((ψ.map k).toFun p)) =
          (C.deg k).add
            ((abCast (congrArg C.deg (Int.sub_add_cancel k 1))).toFun
              ((C.diff (k - 1)).toFun ((M (k - 1)).toFun ((abCast (congrArg C.deg (Int.sub_add_cancel k 1).symm)).toFun p))))
            ((M k).toFun ((C.diff k).toFun p)) := by
        have haux : ∀ (j k' : Int) (hjk : j + 1 = k') (q : (C.deg k').carrier),
            (C.deg k').add (q.1, (Y.deg k').add q.2 ((τ k').toFun q.1)) ((C.deg k').neg ((ψ.map k').toFun q)) =
            (C.deg k').add
              ((abCast (congrArg C.deg hjk)).toFun ((C.diff j).toFun ((M j).toFun ((abCast (congrArg C.deg hjk.symm)).toFun q))))
              ((M k').toFun ((C.diff k').toFun q)) := by
          intro j k' hjk q; subst hjk
          exact mkConeHtpy f ψ α β σ hψ HA HB j q
        exact haux (k - 1) k (Int.sub_add_cancel k 1) p
      have hT_k1 := mkConeHtpy f ψ α β σ hψ HA HB k ((C.diff k).toFun p)
      have hdiff_hT_k : (C.deg (k + 1)).add ((C.diff k).toFun (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)))
          ((C.deg (k + 1)).neg ((C.diff k).toFun ((ψ.map k).toFun p))) =
          (C.diff k).toFun ((M k).toFun ((C.diff k).toFun p)) := by
        have hstep1 : (C.deg (k + 1)).add ((C.diff k).toFun (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)))
            ((C.deg (k + 1)).neg ((C.diff k).toFun ((ψ.map k).toFun p))) =
            (C.diff k).toFun ((C.deg k).add (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)) ((C.deg k).neg ((ψ.map k).toFun p))) :=
          (congrArg ((C.deg (k + 1)).add _) (ab_map_neg (C.diff k) ((ψ.map k).toFun p)).symm).trans
            ((C.diff k).map_add _ _).symm
        rw [hstep1, hT_k, (C.diff k).map_add]
        have hsq : ∀ (j k' : Int) (hjk : j + 1 = k') (q : (C.deg j).carrier),
            (C.diff k').toFun ((abCast (congrArg C.deg hjk)).toFun ((C.diff j).toFun q)) = (C.deg (k' + 1)).zero := by
          intro j k' hjk q; subst hjk; exact C.diff_sq j q
        rw [hsq (k - 1) k (Int.sub_add_cancel k 1), (C.deg (k + 1)).zero_add]
      have hT_k1' : (C.deg (k + 1)).add
          ((((C.diff k).toFun p).1, (Y.deg (k + 1)).add (((C.diff k).toFun p).2) ((τ (k + 1)).toFun (((C.diff k).toFun p).1))))
          ((C.deg (k + 1)).neg ((ψ.map (k + 1)).toFun ((C.diff k).toFun p))) =
          (C.diff k).toFun ((M k).toFun ((C.diff k).toFun p)) := by
        refine hT_k1.trans ?_
        have hsq2 : (C.diff (k + 1)).toFun ((C.diff k).toFun p) = (C.deg ((k + 1) + 1)).zero := C.diff_sq k p
        have hM0 : ((X.deg ((k + 1) + 1)).neg ((HA.h ((k + 1) + 1)).toFun ((C.diff (k + 1)).toFun ((C.diff k).toFun p)).1),
            (HB.h (k + 1)).toFun ((C.diff (k + 1)).toFun ((C.diff k).toFun p)).2) = (C.deg (k + 1)).zero := by
          rw [hsq2]; exact Prod.ext (by dsimp only [C, chainCone, abProd]; rw [(HA.h ((k + 1) + 1)).map_zero, ab_neg_zero]) (HB.h (k + 1)).map_zero
        rw [hM0, (C.deg (k + 1)).add_zero]
      have heq : (C.deg (k + 1)).add ((C.diff k).toFun (p.1, (Y.deg k).add p.2 ((τ k).toFun p.1)))
          ((C.deg (k + 1)).neg ((C.diff k).toFun ((ψ.map k).toFun p))) =
          (C.deg (k + 1)).add
            ((((C.diff k).toFun p).1, (Y.deg (k + 1)).add (((C.diff k).toFun p).2) ((τ (k + 1)).toFun (((C.diff k).toFun p).1))))
            ((C.deg (k + 1)).neg ((C.diff k).toFun ((ψ.map k).toFun p))) := by
        rw [hdiff_hT_k, ← hT_k1', ψ.comm k p]
      exact ab_add_left_cancel (C.deg (k + 1))
        (a := (C.deg (k + 1)).neg ((C.diff k).toFun ((ψ.map k).toFun p)))
        (((C.deg (k + 1)).add_comm _ _).trans (heq.trans ((C.deg (k + 1)).add_comm _ _)))
    -- Helper: given `ψ : StarMap (starCone f) (starCone f)` with `ψ(a, b) = (α a, β b + σ a)` and `id ~ α`, `id ~ β`,
    -- `Quot.mk _ ψ` is an isomorphism in `KStarPreCat`!
    have starCone_iso_of_tri : ∀ {X Y : StarCpx} (f : StarMap X Y) (ψ : StarMap (starCone f) (starCone f))
        (α : StarMap X X) (β : StarMap Y Y)
        (σA : (k : Int) → AbHom (X.apex.deg (k + 1)) (Y.apex.deg k))
        (σL : (m : Nat) → (k : Int) → AbHom ((X.leaf m).deg (k + 1)) ((Y.leaf m).deg k))
        (hσ : ∀ m k a, (σL m k).toFun (((X.proj m).map (k + 1)).toFun a) = ((Y.proj m).map k).toFun ((σA k).toFun a))
        (hψA : ∀ k p, (ψ.apexMap.map k).toFun p = ((α.apexMap.map (k + 1)).toFun p.1, (Y.apex.deg k).add ((β.apexMap.map k).toFun p.2) ((σA k).toFun p.1)))
        (hψL : ∀ m k p, ((ψ.leafMap m).map k).toFun p = (((α.leafMap m).map (k + 1)).toFun p.1, ((Y.leaf m).deg k).add (((β.leafMap m).map k).toFun p.2) ((σL m k).toFun p.1)))
        (HA : StarHtpy (starId X) α) (HB : StarHtpy (starId Y) β),
        Nonempty (Iso KStarPreCat (starCone f) (starCone f)) ∧
        ∃ invψ : KStarPreCat.Hom (starCone f) (starCone f),
          KStarPreCat.comp (Quot.mk _ ψ) invψ = KStarPreCat.id (starCone f) ∧
          KStarPreCat.comp invψ (Quot.mk _ ψ) = KStarPreCat.id (starCone f) := by
      intro X Y f ψ α β σA σL hσ hψA hψL HA HB
      let τA := mkConeTau f.apexMap α.apexMap β.apexMap σA HA.apexH HB.apexH
      let τL := fun m => mkConeTau (f.leafMap m) (α.leafMap m) (β.leafMap m) (σL m) (HA.leafH m) (HB.leafH m)
      have hτ_comm : ∀ m k a, (τL m k).toFun (((X.proj m).map (k + 1)).toFun a) = ((Y.proj m).map k).toFun ((τA k).toFun a) := by
        intro m k a
        change ((Y.leaf m).deg k).add ((σL m k).toFun (((X.proj m).map (k + 1)).toFun a))
          (((Y.leaf m).deg k).add (((HB.leafH m).h k).toFun (((f.leafMap m).map (k + 1)).toFun (((X.proj m).map (k + 1)).toFun a)))
            (((Y.leaf m).deg k).neg (((f.leafMap m).map k).toFun (((HA.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun a))))) =
          ((Y.proj m).map k).toFun ((Y.apex.deg k).add ((σA k).toFun a)
            ((Y.apex.deg k).add ((HB.apexH.h k).toFun ((f.apexMap.map (k + 1)).toFun a))
              ((Y.apex.deg k).neg ((f.apexMap.map k).toFun ((HA.apexH.h k).toFun a)))))
        rw [((Y.proj m).map k).map_add, ((Y.proj m).map k).map_add, ab_map_neg ((Y.proj m).map k),
            hσ m k a, f.comm m (k + 1) a, HB.commH m k, HA.commH m k a, f.comm m k]
      let T : StarMap (starCone f) (starCone f) := {
        apexMap := {
          map := fun k => {
            toFun := fun p => (p.1, (Y.apex.deg k).add p.2 ((τA k).toFun p.1))
            map_zero := Prod.ext rfl (by dsimp only [starCone, chainCone, abProd]; rw [(τA k).map_zero, (Y.apex.deg k).add_zero])
            map_add := fun p q => Prod.ext rfl (by
              dsimp only [starCone, chainCone, abProd]
              rw [(τA k).map_add, (Y.apex.deg k).add_assoc, ← (Y.apex.deg k).add_assoc q.2,
                  (Y.apex.deg k).add_comm q.2, (Y.apex.deg k).add_assoc ((τA k).toFun p.1),
                  ← (Y.apex.deg k).add_assoc])
          }
          comm := mkConeTComm f.apexMap ψ.apexMap α.apexMap β.apexMap σA hψA HA.apexH HB.apexH
        }
        leafMap := fun m => {
          map := fun k => {
            toFun := fun p => (p.1, ((Y.leaf m).deg k).add p.2 ((τL m k).toFun p.1))
            map_zero := Prod.ext rfl (by dsimp only [starCone, chainCone, abProd]; rw [(τL m k).map_zero, ((Y.leaf m).deg k).add_zero])
            map_add := fun p q => Prod.ext rfl (by
              dsimp only [starCone, chainCone, abProd]
              rw [(τL m k).map_add, ((Y.leaf m).deg k).add_assoc, ← ((Y.leaf m).deg k).add_assoc q.2,
                  ((Y.leaf m).deg k).add_comm q.2, ((Y.leaf m).deg k).add_assoc ((τL m k).toFun p.1),
                  ← ((Y.leaf m).deg k).add_assoc])
          }
          comm := mkConeTComm (f.leafMap m) (ψ.leafMap m) (α.leafMap m) (β.leafMap m) (σL m) (hψL m) (HA.leafH m) (HB.leafH m)
        }
        comm := fun m k p => Prod.ext rfl (by
          change ((Y.leaf m).deg k).add (((Y.proj m).map k).toFun p.2) ((τL m k).toFun (((X.proj m).map (k + 1)).toFun p.1)) =
            ((Y.proj m).map k).toFun ((Y.apex.deg k).add p.2 ((τA k).toFun p.1))
          rw [((Y.proj m).map k).map_add, hτ_comm m k p.1])
      }
      -- `Tinv(a, b) = (a, b - τ a)` is the literal two-sided inverse of `T`!
      let mkTinv : ∀ {U V : ChainCpx} (g : ChainMap U V) (τ : (k : Int) → AbHom (U.deg (k + 1)) (V.deg k))
          (Tmap : ChainMap (chainCone g) (chainCone g))
          (hTmap : ∀ k p, (Tmap.map k).toFun p = (p.1, (V.deg k).add p.2 ((τ k).toFun p.1))),
          ChainMap (chainCone g) (chainCone g) := fun {U V} g τ Tmap hTmap =>
        let finv : (k : Int) → AbHom ((chainCone g).deg k) ((chainCone g).deg k) := fun k => {
          toFun := fun p => (p.1, (V.deg k).add p.2 ((V.deg k).neg ((τ k).toFun p.1)))
          map_zero := Prod.ext rfl (by dsimp only [chainCone, abProd]; rw [(τ k).map_zero, ab_neg_zero, (V.deg k).add_zero])
          map_add := fun p q => Prod.ext rfl (by
            dsimp only [chainCone, abProd]
            rw [(τ k).map_add, ab_neg_add, (V.deg k).add_assoc, ← (V.deg k).add_assoc q.2,
                (V.deg k).add_comm q.2, (V.deg k).add_assoc ((V.deg k).neg ((τ k).toFun p.1)),
                ← (V.deg k).add_assoc])
        }
        have hLR : ∀ k p, (Tmap.map k).toFun ((finv k).toFun p) = p := fun k p => by
          rw [hTmap k]; refine Prod.ext rfl ?_
          change (V.deg k).add ((V.deg k).add p.2 ((V.deg k).neg ((τ k).toFun p.1))) ((τ k).toFun p.1) = p.2
          rw [(V.deg k).add_assoc, (V.deg k).add_left_neg, (V.deg k).add_zero]
        have hRL : ∀ k p, (finv k).toFun ((Tmap.map k).toFun p) = p := fun k p => by
          rw [hTmap k]; refine Prod.ext rfl ?_
          change (V.deg k).add ((V.deg k).add p.2 ((τ k).toFun p.1)) ((V.deg k).neg ((τ k).toFun p.1)) = p.2
          rw [(V.deg k).add_assoc, ab_add_right_neg, (V.deg k).add_zero]
        {
          map := finv
          comm := fun k p => by
            have h1 := Tmap.comm k ((finv k).toFun p)
            rw [hLR k p] at h1
            exact (hRL (k + 1) _).symm.trans (congrArg (finv (k + 1)).toFun h1.symm)
        }
      let Tinv : StarMap (starCone f) (starCone f) := {
        apexMap := mkTinv f.apexMap τA T.apexMap (fun _ _ => rfl)
        leafMap := fun m => mkTinv (f.leafMap m) (τL m) (T.leafMap m) (fun _ _ => rfl)
        comm := fun m k p => Prod.ext rfl (by
          change ((Y.leaf m).deg k).add (((Y.proj m).map k).toFun p.2)
              (((Y.leaf m).deg k).neg ((τL m k).toFun (((X.proj m).map (k + 1)).toFun p.1))) =
            ((Y.proj m).map k).toFun ((Y.apex.deg k).add p.2 ((Y.apex.deg k).neg ((τA k).toFun p.1)))
          rw [((Y.proj m).map k).map_add, ab_map_neg ((Y.proj m).map k), hτ_comm m k p.1])
      }
      have hT_eq_ψ : Quot.mk StarRel T = Quot.mk StarRel ψ := Quot.sound ⟨{
        apexH := {
          h := fun k => {
            toFun := fun p => ((X.apex.deg (k + 1)).neg ((HA.apexH.h (k + 1)).toFun p.1), (HB.apexH.h k).toFun p.2)
            map_zero := Prod.ext (by dsimp only [starCone, chainCone, abProd]; rw [(HA.apexH.h (k + 1)).map_zero, ab_neg_zero]) (HB.apexH.h k).map_zero
            map_add := fun a b => Prod.ext (by dsimp only [starCone, chainCone, abProd]; rw [(HA.apexH.h (k + 1)).map_add, ab_neg_add]) ((HB.apexH.h k).map_add a.2 b.2)
          }
          htpy := mkConeHtpy f.apexMap ψ.apexMap α.apexMap β.apexMap σA hψA HA.apexH HB.apexH
        }
        leafH := fun m => {
          h := fun k => {
            toFun := fun p => (((X.leaf m).deg (k + 1)).neg (((HA.leafH m).h (k + 1)).toFun p.1), ((HB.leafH m).h k).toFun p.2)
            map_zero := Prod.ext (by dsimp only [starCone, chainCone, abProd]; rw [((HA.leafH m).h (k + 1)).map_zero, ab_neg_zero]) ((HB.leafH m).h k).map_zero
            map_add := fun a b => Prod.ext (by dsimp only [starCone, chainCone, abProd]; rw [((HA.leafH m).h (k + 1)).map_add, ab_neg_add]) (((HB.leafH m).h k).map_add a.2 b.2)
          }
          htpy := mkConeHtpy (f.leafMap m) (ψ.leafMap m) (α.leafMap m) (β.leafMap m) (σL m) (hψL m) (HA.leafH m) (HB.leafH m)
        }
        commH := fun m k p => Prod.ext
          (by
            change ((X.leaf m).deg (k + 1)).neg (((HA.leafH m).h (k + 1)).toFun (((X.proj m).map ((k + 1) + 1)).toFun p.1)) =
              ((X.proj m).map (k + 1)).toFun ((X.apex.deg (k + 1)).neg ((HA.apexH.h (k + 1)).toFun p.1))
            rw [ab_map_neg, HA.commH m (k + 1) p.1])
          (HB.commH m k p.2)
      }⟩
      have hTTinv : starComp T Tinv = starId (starCone f) :=
        starMap_ext
          (chainMap_ext fun k p => Prod.ext rfl (by
            change (Y.apex.deg k).add ((Y.apex.deg k).add p.2 ((τA k).toFun p.1)) ((Y.apex.deg k).neg ((τA k).toFun p.1)) = p.2
            rw [(Y.apex.deg k).add_assoc, ab_add_right_neg, (Y.apex.deg k).add_zero]))
          (fun m => chainMap_ext fun k p => Prod.ext rfl (by
            change ((Y.leaf m).deg k).add (((Y.leaf m).deg k).add p.2 ((τL m k).toFun p.1)) (((Y.leaf m).deg k).neg ((τL m k).toFun p.1)) = p.2
            rw [((Y.leaf m).deg k).add_assoc, ab_add_right_neg, ((Y.leaf m).deg k).add_zero]))
      have hTinvT : starComp Tinv T = starId (starCone f) :=
        starMap_ext
          (chainMap_ext fun k p => Prod.ext rfl (by
            change (Y.apex.deg k).add ((Y.apex.deg k).add p.2 ((Y.apex.deg k).neg ((τA k).toFun p.1))) ((τA k).toFun p.1) = p.2
            rw [(Y.apex.deg k).add_assoc, (Y.apex.deg k).add_left_neg, (Y.apex.deg k).add_zero]))
          (fun m => chainMap_ext fun k p => Prod.ext rfl (by
            change ((Y.leaf m).deg k).add (((Y.leaf m).deg k).add p.2 (((Y.leaf m).deg k).neg ((τL m k).toFun p.1))) ((τL m k).toFun p.1) = p.2
            rw [((Y.leaf m).deg k).add_assoc, ((Y.leaf m).deg k).add_left_neg, ((Y.leaf m).deg k).add_zero]))
      have h1 : KStarPreCat.comp (Quot.mk _ ψ) (Quot.mk _ Tinv) = KStarPreCat.id (starCone f) := by
        rw [← hT_eq_ψ]; exact congrArg (Quot.mk _) hTTinv
      have h2 : KStarPreCat.comp (Quot.mk _ Tinv) (Quot.mk _ ψ) = KStarPreCat.id (starCone f) := by
        rw [← hT_eq_ψ]; exact congrArg (Quot.mk _) hTinvT
      exact ⟨⟨⟨Quot.mk _ ψ, Quot.mk _ Tinv, h1, h2⟩⟩, Quot.mk _ Tinv, h1, h2⟩
    -- Apply `starCone_iso_of_tri` to `γ ≫ δ` and `δ ≫ γ`!
    obtain ⟨HA_l⟩ := (starRel_equiv A A).symm (quot_exact (starRel_equiv A A) (show Quot.mk StarRel (starComp (starProdUnit A) invA) = Quot.mk StarRel (starId A) from by change KStarPreCat.comp (Quot.mk _ (starProdUnit A)) (Quot.mk _ invA) = _; rw [hinvA]; exact rA.hom_inv))
    obtain ⟨HB_l⟩ := (starRel_equiv B B).symm (quot_exact (starRel_equiv B B) (show Quot.mk StarRel (starComp (starProdUnit B) invB) = Quot.mk StarRel (starId B) from by change KStarPreCat.comp (Quot.mk _ (starProdUnit B)) (Quot.mk _ invB) = _; rw [hinvB]; exact rB.hom_inv))
    obtain ⟨HA_r⟩ := (starRel_equiv (starOfLeaves A.leaf) (starOfLeaves A.leaf)).symm
      (quot_exact (starRel_equiv _ _) (show Quot.mk StarRel (starComp invA (starProdUnit A)) = Quot.mk StarRel (starId (starOfLeaves A.leaf)) from by change KStarPreCat.comp (Quot.mk _ invA) (Quot.mk _ (starProdUnit A)) = _; rw [hinvA]; exact rA.inv_hom))
    obtain ⟨HB_r⟩ := (starRel_equiv (starOfLeaves B.leaf) (starOfLeaves B.leaf)).symm
      (quot_exact (starRel_equiv _ _) (show Quot.mk StarRel (starComp invB (starProdUnit B)) = Quot.mk StarRel (starId (starOfLeaves B.leaf)) from by change KStarPreCat.comp (Quot.mk _ invB) (Quot.mk _ (starProdUnit B)) = _; rw [hinvB]; exact rB.inv_hom))
    have hγδ := starCone_iso_of_tri φ (starComp γ δ)
      (starComp (starProdUnit A) invA) (starComp (starProdUnit B) invB)
      (fun k => abHomComp ((starProdUnit A).apexMap.map (k + 1)) (S.apexH.h k))
      (fun m k => abHomComp (((starProdUnit A).leafMap m).map (k + 1)) ((S.leafH m).h k))
      (fun m k a => S.commH m k (((starProdUnit A).apexMap.map (k + 1)).toFun a))
      (fun _ _ => rfl) (fun _ _ _ => rfl) HA_l HB_l
    have hδγ := starCone_iso_of_tri φ' (starComp δ γ)
      (starComp invA (starProdUnit A)) (starComp invB (starProdUnit B))
      (fun k => abHomComp (S.apexH.h k) ((starProdUnit B).apexMap.map k))
      (fun m k => abHomComp ((S.leafH m).h k) (((starProdUnit B).leafMap m).map k))
      (fun m k a => S.commH m k a)
      (fun k p => Prod.ext rfl (((starProdUnit B).apexMap.map k).map_add _ _))
      (fun m k p => Prod.ext rfl ((((starProdUnit B).leafMap m).map k).map_add _ _))
      HA_r HB_r
    obtain ⟨_, invL, hinvL1, _⟩ := hγδ
    obtain ⟨_, invR, _, hinvR2⟩ := hδγ
    -- `γ` has right inverse `δ ≫ invL` and left inverse `invR ≫ δ`, hence `γ` is an isomorphism!
    let γR : KStarPreCat.Hom (starCone φ') (starCone φ) := KStarPreCat.comp (Quot.mk _ δ) invL
    let γL : KStarPreCat.Hom (starCone φ') (starCone φ) := KStarPreCat.comp invR (Quot.mk _ δ)
    have hR : KStarPreCat.comp (Quot.mk _ γ) γR = KStarPreCat.id (starCone φ) :=
      (KStarPreCat.comp_assoc _ _ _).symm.trans hinvL1
    have hL : KStarPreCat.comp γL (Quot.mk _ γ) = KStarPreCat.id (starCone φ') :=
      (KStarPreCat.comp_assoc _ _ _).trans hinvR2
    have hLR_eq : γL = γR :=
      (KStarPreCat.comp_id γL).symm.trans
        ((congrArg (KStarPreCat.comp γL) hR.symm).trans
          ((KStarPreCat.comp_assoc _ _ _).symm.trans
            ((congrArg (fun t => KStarPreCat.comp t γR) hL).trans (KStarPreCat.id_comp γR))))
    let eγ : Iso KStarPreCat (starCone φ) (starCone φ') := {
      hom := Quot.mk _ γ
      inv := γR
      hom_inv := hR
      inv_hom := hLR_eq ▸ hL
    }
    let eCone : Iso KStarPreCat (starCone φ') (starOfLeaves (fun m => chainCone (φ.leafMap m))) := {
      hom := Quot.mk _ isoConeTo
      inv := Quot.mk _ isoConeFrom
      hom_inv := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
      inv_hom := congrArg (Quot.mk _) (starMap_ext (chainMap_ext fun _ _ => rfl) fun _ => chainMap_ext fun _ _ => rfl)
    }
    exact ⟨fun m => chainCone (φ.leafMap m), ⟨isoComp ⟨w.inv, w.hom, w.inv_hom, w.hom_inv⟩ (isoComp eγ eCone)⟩⟩

/-! ### `D₂` is NOT localizing (via Cantor diagonalization: `⊕_ℕ ℤ` is countable, `∏_ℕ ℤ` is not) -/

private def natPair (n : Nat) : Nat × Nat :=
  match n with
  | 0 => (0, 0)
  | m + 1 =>
    let p := natPair m
    if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)

private lemma natPair_surj (a b : Nat) : ∃ n, natPair n = (a, b) := by
  have h : ∀ s a b, a + b = s → ∃ n, natPair n = (a, b) := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; exact ⟨0, rfl⟩
    | succ s ih =>
      intro a b hab
      induction b generalizing a with
      | zero =>
        obtain ⟨n, hn⟩ := ih 0 s (by omega)
        refine ⟨n + 1, ?_⟩
        show (let p := natPair n; if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)) = (a, 0)
        rw [hn]; simp only [ite_true]; exact Prod.ext (by omega) rfl
      | succ b ihb =>
        obtain ⟨n, hn⟩ := ihb (a + 1) (by omega)
        refine ⟨n + 1, ?_⟩
        show (let p := natPair n; if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)) = (a, b + 1)
        rw [hn]; simp only [Nat.add_one_ne_zero, ite_false]; exact Prod.ext (by omega) rfl
  exact h (a + b) a b rfl

private def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

private lemma natToInt_surj (z : Int) : ∃ n, natToInt n = z := by
  cases z with
  | ofNat k =>
    refine ⟨2 * k, ?_⟩
    simp only [natToInt, Nat.mul_mod_right, ite_true]
    congr 1; omega
  | negSucc k =>
    refine ⟨2 * k + 1, ?_⟩
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [natToInt, hmod, ite_false]
    congr 1; omega

private def natToVecInt : (len : Nat) → Nat → List Int
  | 0, _ => []
  | l + 1, n =>
    let p := natPair n
    natToInt p.1 :: natToVecInt l p.2

private lemma natToVecInt_surj : ∀ (l : List Int), ∃ n, natToVecInt l.length n = l
  | [] => ⟨0, rfl⟩
  | x :: xs => by
    obtain ⟨n₁, hn₁⟩ := natToInt_surj x
    obtain ⟨n₂, hn₂⟩ := natToVecInt_surj xs
    obtain ⟨n, hn⟩ := natPair_surj n₁ n₂
    refine ⟨n, ?_⟩
    simp only [List.length, natToVecInt, hn, hn₁, hn₂]

private def listIntToDirectSum (l : List Int) : (abDirectSum (fun _ : Nat => abInt)).carrier :=
  ⟨fun i => l.getD i 0, ⟨l.length, fun i hi => by
    have hnone : l[i]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD, hnone, Option.getD]; rfl⟩⟩

private def enumDirectSumInt (n : Nat) : (abDirectSum (fun _ : Nat => abInt)).carrier :=
  let p := natPair n
  listIntToDirectSum (natToVecInt p.1 p.2)

private lemma enumDirectSumInt_surj (x : (abDirectSum (fun _ : Nat => abInt)).carrier) :
    ∃ n, enumDirectSumInt n = x := by
  obtain ⟨N, hN⟩ := x.2
  let l : List Int := List.ofFn (fun i : Fin N => x.1 i.1)
  have hlen : l.length = N := List.length_ofFn
  obtain ⟨n₂, hn₂⟩ := natToVecInt_surj l
  obtain ⟨n, hn⟩ := natPair_surj l.length n₂
  refine ⟨n, ?_⟩
  apply Subtype.ext; funext i
  simp only [enumDirectSumInt, hn, hn₂, listIntToDirectSum]
  by_cases hi : i < N
  · have hsome : l[i]? = some (x.1 i) := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (List.getElem_ofFn (hlen.symm ▸ hi))
    simp only [List.getD, hsome, Option.getD]
  · have hnone : l[i]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD, hnone, Option.getD]
    exact (hN i (by omega)).symm

private lemma no_surj_directSumInt_to_prodInt (f : (abDirectSum (fun _ : Nat => abInt)).carrier → (Nat → Int)) :
    ¬ Function.Surjective f := by
  intro hsurj
  let diag : Nat → Int := fun n => if f (enumDirectSumInt n) n = 0 then 1 else 0
  obtain ⟨x, hx⟩ := hsurj diag
  obtain ⟨n, hn⟩ := enumDirectSumInt_surj x
  have hval := congrFun (hn ▸ hx) n
  dsimp only [diag] at hval
  by_cases h0 : f (enumDirectSumInt n) n = 0
  · rw [if_pos h0] at hval; rw [h0] at hval; exact absurd hval (by decide)
  · rw [if_neg h0] at hval; exact h0 hval

private def basisStar (k : Nat) : StarCpx :=
  starOfLeaves (fun m => if m = k then chainInt0 else chainZero)

private lemma D2NotLocalizing : ¬ IsLocalizing KStarTriCat D2Subcat Nat := by
  intro hloc
  have hmem_F : ∀ k : Nat, D2Subcat.mem (basisStar k) :=
    fun k => ⟨fun m => if m = k then chainInt0 else chainZero, ⟨isoRefl (C := KStarPreCat) _⟩⟩
  have hcoprod_mem : D2Subcat.mem (starCoprodObj basisStar) :=
    hloc.2 basisStar (KStarCoprod basisStar) hmem_F
  -- Since `starCoprodObj basisStar ∈ D₂`, `D2Reflection.unit` is an isomorphism!
  let invU : KStarPreCat.Hom (starOfLeaves (starCoprodObj basisStar).leaf) (starCoprodObj basisStar) :=
    D2Reflection.extend hcoprod_mem (KStarPreCat.id (starCoprodObj basisStar))
  have hU_inv : KStarPreCat.comp (Quot.mk _ (starProdUnit (starCoprodObj basisStar))) invU =
      KStarPreCat.id (starCoprodObj basisStar) :=
    D2Reflection.extend_fac hcoprod_mem (KStarPreCat.id (starCoprodObj basisStar))
  have hinv_U : KStarPreCat.comp invU (Quot.mk _ (starProdUnit (starCoprodObj basisStar))) =
      KStarPreCat.id (starOfLeaves (starCoprodObj basisStar).leaf) := by
    apply D2Reflection.extend_uniq (D2Reflection.mem_obj (starCoprodObj basisStar))
    exact (KStarPreCat.comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => KStarPreCat.comp t (Quot.mk _ (starProdUnit (starCoprodObj basisStar)))) hU_inv).trans
        ((KStarPreCat.id_comp _).trans (KStarPreCat.comp_id _).symm))
  obtain ⟨g, hg⟩ := Quot.exists_rep invU
  have hcomp : KStarPreCat.comp (Quot.mk _ g) (Quot.mk _ (starProdUnit (starCoprodObj basisStar))) =
      Quot.mk _ (starId (starOfLeaves (starCoprodObj basisStar).leaf)) := by
    rw [hg]; exact hinv_U
  obtain ⟨H⟩ := quot_exact (starRel_equiv _ _) hcomp
  -- In degree 0, all differentials of `starCoprodObj basisStar` and `starOfLeaves ...` are 0!
  -- So `((starProdUnit _).apexMap.map 0) ∘ (g.apexMap.map 0) = id` on `(starOfLeaves (starCoprodObj basisStar).leaf).apex.deg 0`!
  -- Now construct a surjection `(abDirectSum (fun _ : Nat => abInt)).carrier → (Nat → Int)`:
  -- From `x : abDirectSum (fun _ => abInt)`, build an element of `(starCoprodObj basisStar).apex.deg 0`,
  -- apply `(starProdUnit (starCoprodObj basisStar)).apexMap.map 0`, and extract coordinate `m` at `k = m`!
  have hdeg0 : ∀ (m k : Nat), m = k → ((if m = k then chainInt0 else chainZero).deg 0).carrier = Int := by
    intro m k h; subst h; rw [if_pos rfl]; rfl
  let fromDirectSum : (abDirectSum (fun _ : Nat => abInt)).carrier → ((starCoprodObj basisStar).apex.deg 0).carrier :=
    fun x => ⟨fun k m =>
      if h : m = k then cast (hdeg0 m k h).symm (x.1 k)
      else ((if m = k then chainInt0 else chainZero).deg 0).zero, by
      obtain ⟨N, hN⟩ := x.2
      refine ⟨N, fun k hk => funext fun m => ?_⟩
      by_cases h : m = k
      · subst h
        have hx0 : x.1 m = abInt.zero := hN m hk
        change (if h : m = m then cast (hdeg0 m m h).symm (x.1 m) else _) = _
        rw [dif_pos rfl, hx0]
        have hzc' : ∀ (h : Int = ((if m = m then chainInt0 else chainZero).deg 0).carrier),
            cast h abInt.zero = ((if m = m then chainInt0 else chainZero).deg 0).zero := by
          rw [if_pos rfl]; intro _; rfl
        exact hzc' _
      · change (if h' : m = k then cast (hdeg0 m k h').symm (x.1 k) else _) = _
        rw [dif_neg h]; rfl⟩
  let toProdInt : ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg 0).carrier → (Nat → Int) :=
    fun y m => cast (hdeg0 m m rfl) ((y m).1 m)
  let fromProdInt : (Nat → Int) → ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg 0).carrier :=
    fun z m => ⟨fun k =>
      if h : m = k then cast (hdeg0 m k h).symm (z m)
      else ((if m = k then chainInt0 else chainZero).deg 0).zero, ⟨m + 1, fun k hk => by
      have hne : m ≠ k := by omega
      change (if h : m = k then cast (hdeg0 m k h).symm (z m) else _) = _
      rw [dif_neg hne]; rfl⟩⟩
  let Φ : (abDirectSum (fun _ : Nat => abInt)).carrier → (Nat → Int) :=
    fun x => toProdInt (((starProdUnit (starCoprodObj basisStar)).apexMap.map 0).toFun (fromDirectSum x))
  apply no_surj_directSumInt_to_prodInt Φ
  intro z
  let w := (g.apexMap.map 0).toFun (fromProdInt z)
  let x : (abDirectSum (fun _ : Nat => abInt)).carrier :=
    ⟨fun k => cast (hdeg0 k k rfl) (w.1 k k), by
      obtain ⟨N, hN⟩ := w.2
      refine ⟨N, fun k hk => ?_⟩
      have hk0 : w.1 k k = ((if k = k then chainInt0 else chainZero).deg 0).zero := congrFun (hN k hk) k
      have hzc : ∀ (h : ((if k = k then chainInt0 else chainZero).deg 0).carrier = Int),
          cast h ((if k = k then chainInt0 else chainZero).deg 0).zero = (0 : Int) := by
        rw [if_pos rfl]; intro _; rfl
      exact (congrArg (cast (hdeg0 k k rfl)) hk0).trans (hzc (hdeg0 k k rfl))⟩
  refine ⟨x, funext fun m => ?_⟩
  have h0 : (-1 + 1 : Int) = 0 := by decide
  have hhtpy0 : ∀ (j : Int) (hj : (-1 + 1 : Int) = j) (u : ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg j).carrier),
      ((starProdUnit (starCoprodObj basisStar)).apexMap.map j).toFun ((g.apexMap.map j).toFun u) = u := by
    intro j hj u
    subst hj
    have h1 := H.apexH.htpy (-1) u
    have hzero_diff : ∀ (d : Int) (v : ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg d).carrier),
        ((starOfLeaves (starCoprodObj basisStar).leaf).apex.diff d).toFun v =
        ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg (d + 1)).zero := by
      have hite : ∀ (P : Prop) [Decidable P] (d : Int) (y : ((if P then chainInt0 else chainZero).deg d).carrier),
          ((if P then chainInt0 else chainZero).diff d).toFun y =
          ((if P then chainInt0 else chainZero).deg (d + 1)).zero := by
        intro P _ d
        by_cases hP : P
        · rw [if_pos hP]; intro _; rfl
        · rw [if_neg hP]; intro _; rfl
      intro d v; apply funext; intro a; apply Subtype.ext; funext b
      exact hite (a = b) d ((v a).1 b)
    rw [hzero_diff (-1), hzero_diff (-1 + 1), (H.apexH.h (-1 + 1)).map_zero,
        ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg (-1 + 1)).add_zero] at h1
    exact ab_sub_eq_zero ((starOfLeaves (starCoprodObj basisStar).leaf).apex.deg (-1 + 1)) h1
  have heq : ((starProdUnit (starCoprodObj basisStar)).apexMap.map 0).toFun w = fromProdInt z :=
    hhtpy0 0 h0 (fromProdInt z)
  have hwm : ((((starProdUnit (starCoprodObj basisStar)).apexMap.map 0).toFun (fromDirectSum x)) m).1 m =
      ((((starProdUnit (starCoprodObj basisStar)).apexMap.map 0).toFun w) m).1 m := by
    change (if h : m = m then cast (hdeg0 m m h).symm (cast (hdeg0 m m rfl) (w.1 m m)) else _) = w.1 m m
    rw [dif_pos rfl, cast_cast, cast_eq]
  have hzm : ((((starProdUnit (starCoprodObj basisStar)).apexMap.map 0).toFun w) m).1 m = (fromProdInt z m).1 m :=
    congrFun (congrArg Subtype.val (congrFun heq m)) m
  have hcomb := hwm.trans hzm
  dsimp only [Φ, toProdInt]
  rw [hcomb]
  change cast (hdeg0 m m rfl) (if h : m = m then cast (hdeg0 m m h).symm (z m) else _) = z m
  rw [dif_pos rfl, cast_cast, cast_eq]

/-- Part 3: Counterexample 2 in `K(Star(Ab))`. -/
private lemma part3 :
    ∃ (C₂ : TriCat.{1}) (D₂ : FullRepleteSubcat C₂),
      (∃ h : C₂.Obj = StarCpx, ∀ X Y : StarCpx,
        C₂.Hom (h.symm ▸ X) (h.symm ▸ Y) = KStarHom X Y) ∧
      HasCoprods C₂.toPreCat Nat ∧
      HasProds C₂.toPreCat Nat ∧
      IsExactReflective C₂ D₂ ∧
      IsColocalizing C₂ D₂ Nat ∧
      ¬ IsLocalizing C₂ D₂ Nat ∧
      IsLocalizing C₂ (LeftOrthogonal C₂ D₂) Nat := by
  have h1b := part1b KStarTriCat D2Subcat D2Reflection Nat D2IsTri
  exact ⟨KStarTriCat, D2Subcat, ⟨rfl, fun _ _ => rfl⟩, KStarHasCoprods, KStarHasProds,
    ⟨D2IsTri, ⟨D2Reflection⟩⟩, h1b.1, D2NotLocalizing, h1b.2.2⟩

end OMA.S_mo_112433

theorem OMA.solution : type_of% @OMA.S_mo_112433.main :=
  ⟨OMA.S_mo_112433.part1a, OMA.S_mo_112433.part1b, OMA.S_mo_112433.part1c,
   OMA.S_mo_112433.part2, OMA.S_mo_112433.part3⟩
