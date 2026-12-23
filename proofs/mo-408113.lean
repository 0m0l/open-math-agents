import OMAStatements.S_mo_408113

namespace OMA.P_mo_408113

open OMA.S_mo_408113

/-! ### Part 1: Basic Preadditive Lemmas & Opposite Category Duality -/

private theorem add_zero (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero X Y := by
  rw [C.add_comm, C.add_neg]

private theorem sub_eq_zero_iff (C : PreadditiveCat) {X Y : C.Obj} (u v : C.Hom X Y) :
    C.add u (C.neg v) = C.zero X Y ↔ u = v := by
  constructor
  · intro h
    calc u = C.add u (C.zero X Y) := (add_zero C u).symm
      _ = C.add u (C.add (C.neg v) v) := by rw [neg_add]
      _ = C.add (C.add u (C.neg v)) v := (C.add_assoc u (C.neg v) v).symm
      _ = C.add (C.zero X Y) v := by rw [h]
      _ = v := C.zero_add v
  · intro h
    rw [h, C.add_neg]

private theorem comp_neg (C : PreadditiveCat) {X Y Z : C.Obj}
    (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp h (C.neg f) = C.neg (C.comp h f) := by
  have h1 : C.add (C.comp h f) (C.comp h (C.neg f)) = C.zero X Z := by
    rw [← C.comp_add, C.add_neg, C.comp_zero]
  calc C.comp h (C.neg f)
      = C.add (C.zero X Z) (C.comp h (C.neg f)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.comp h f)) (C.comp h f)) (C.comp h (C.neg f)) := by rw [neg_add]
    _ = C.add (C.neg (C.comp h f)) (C.add (C.comp h f) (C.comp h (C.neg f))) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.comp h f)) (C.zero X Z) := by rw [h1]
    _ = C.neg (C.comp h f) := add_zero C _

private theorem neg_comp (C : PreadditiveCat) {X Y Z : C.Obj}
    (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg h) f = C.neg (C.comp h f) := by
  have h1 : C.add (C.comp h f) (C.comp (C.neg h) f) = C.zero X Z := by
    rw [← C.add_comp, C.add_neg, C.zero_comp]
  calc C.comp (C.neg h) f
      = C.add (C.zero X Z) (C.comp (C.neg h) f) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.comp h f)) (C.comp h f)) (C.comp (C.neg h) f) := by rw [neg_add]
    _ = C.add (C.neg (C.comp h f)) (C.add (C.comp h f) (C.comp (C.neg h) f)) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.comp h f)) (C.zero X Z) := by rw [h1]
    _ = C.neg (C.comp h f) := add_zero C _

private theorem isMono_iff_zero (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    IsMono C f ↔ ∀ {W : C.Obj} (u : C.Hom W X), C.comp f u = C.zero W Y → u = C.zero W X := by
  constructor
  · intro hf W u hu
    apply hf u (C.zero W X)
    rw [hu, C.comp_zero]
  · intro h W u v huv
    rw [← sub_eq_zero_iff C u v]
    apply h
    rw [C.comp_add, comp_neg, huv, C.add_neg]

private theorem isEpi_iff_zero (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    IsEpi C f ↔ ∀ {W : C.Obj} (u : C.Hom Y W), C.comp u f = C.zero X W → u = C.zero Y W := by
  constructor
  · intro hf W u hu
    apply hf u (C.zero Y W)
    rw [hu, C.zero_comp]
  · intro h W u v huv
    rw [← sub_eq_zero_iff C u v]
    apply h
    rw [C.add_comp, neg_comp, huv, C.add_neg]

private theorem isKernel_isMono (C : PreadditiveCat) {X Y K : C.Obj}
    {f : C.Hom X Y} {k : C.Hom K X} (hk : IsKernel C f k) : IsMono C k := by
  intro W u v huv
  have h0 : C.comp f (C.comp k u) = C.zero W Y := by
    rw [← C.assoc, hk.1, C.zero_comp]
  rcases hk.2 (C.comp k u) h0 with ⟨w, _, hw⟩
  have hu : u = w := hw u rfl
  have hv : v = w := hw v huv.symm
  rw [hu, hv]

private theorem isCokernel_isEpi (C : PreadditiveCat) {X Y Q : C.Obj}
    {f : C.Hom X Y} {q : C.Hom Y Q} (hq : IsCokernel C f q) : IsEpi C q := by
  intro W u v huv
  have h0 : C.comp (C.comp u q) f = C.zero X W := by
    rw [C.assoc, hq.1, C.comp_zero]
  rcases hq.2 (C.comp u q) h0 with ⟨w, _, hw⟩
  have hu : u = w := hw u rfl
  have hv : v = w := hw v huv.symm
  rw [hu, hv]

private theorem isMono_comp (C : PreadditiveCat) {X Y Z : C.Obj}
    {m : C.Hom Y Z} {j : C.Hom X Y} (hm : IsMono C m) (hj : IsMono C j) :
    IsMono C (C.comp m j) := by
  intro W u v huv
  apply hj
  apply hm
  rw [← C.assoc, ← C.assoc]
  exact huv

private theorem isEpi_comp (C : PreadditiveCat) {X Y Z : C.Obj}
    {g : C.Hom Y Z} {f : C.Hom X Y} (hg : IsEpi C g) (hf : IsEpi C f) :
    IsEpi C (C.comp g f) := by
  intro W u v huv
  apply hg
  apply hf
  rw [C.assoc, C.assoc]
  exact huv

private theorem isIso_isMono (C : PreadditiveCat) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : IsIso C f) : IsMono C f := by
  rcases hf with ⟨g, hgf, _⟩
  intro W u v huv
  calc u = C.comp (C.id X) u := (C.id_comp u).symm
    _ = C.comp (C.comp g f) u := by rw [hgf]
    _ = C.comp g (C.comp f u) := C.assoc g f u
    _ = C.comp g (C.comp f v) := by rw [huv]
    _ = C.comp (C.comp g f) v := (C.assoc g f v).symm
    _ = C.comp (C.id X) v := by rw [hgf]
    _ = v := C.id_comp v

private theorem isIso_isEpi (C : PreadditiveCat) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : IsIso C f) : IsEpi C f := by
  rcases hf with ⟨g, _, hfg⟩
  intro W u v huv
  calc u = C.comp u (C.id Y) := (C.comp_id u).symm
    _ = C.comp u (C.comp f g) := by rw [hfg]
    _ = C.comp (C.comp u f) g := (C.assoc u f g).symm
    _ = C.comp (C.comp v f) g := by rw [huv]
    _ = C.comp v (C.comp f g) := C.assoc v f g
    _ = C.comp v (C.id Y) := by rw [hfg]
    _ = v := C.comp_id v

private abbrev opCat (C : PreadditiveCat) : PreadditiveCat where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id X := C.id X
  comp g f := C.comp f g
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc h g f := (C.assoc f g h).symm
  zero X Y := C.zero Y X
  add f g := C.add f g
  neg f := C.neg f
  add_assoc f g h := C.add_assoc f g h
  add_comm f g := C.add_comm f g
  zero_add f := C.zero_add f
  add_neg f := C.add_neg f
  comp_add h f g := C.add_comp f g h
  add_comp h₁ h₂ f := C.comp_add f h₁ h₂
  comp_zero h := C.zero_comp h
  zero_comp f := C.comp_zero f

private abbrev opAdditive (A : AdditiveCat) : AdditiveCat where
  cat := opCat A.cat
  zeroObj := {
    zeroObj := A.zeroObj.zeroObj
    from_zero := A.zeroObj.to_zero
    to_zero := A.zeroObj.from_zero
  }
  biproducts := {
    biprod := A.biproducts.biprod
    inl := A.biproducts.fst
    inr := A.biproducts.snd
    fst := A.biproducts.inl
    snd := A.biproducts.inr
    fst_inl := A.biproducts.fst_inl
    snd_inr := A.biproducts.snd_inr
    fst_inr := A.biproducts.snd_inl
    snd_inl := A.biproducts.fst_inr
    total := A.biproducts.total
  }

private theorem isAbelian_op (A : AdditiveCat) (hAb : IsAbelian A) :
    IsAbelian (opAdditive A) := by
  exact ⟨hAb.2.1, hAb.1, hAb.2.2.2, hAb.2.2.1⟩

private theorem isRightAbelian_of_leftAbelian_op (A : AdditiveCat)
    (hL : IsLeftAbelian (opAdditive A)) : IsRightAbelian A :=
  ⟨fun f => hL.1 f, fun f q hq => hL.2.1 f q hq,
   fun f q m hq hm h hmh => hL.2.2 f q m hq hm h hmh⟩

/-! ### Part 2: Characterization Theorem (IsAbelian ↔ IsLeftAbelian ∧ IsRightAbelian ∧ IsBalanced) -/

private theorem isAbelian_isLeftAbelian (A : AdditiveCat) (hAb : IsAbelian A) :
    IsLeftAbelian A := by
  refine ⟨hAb.1, fun _ _ _ => hAb.2.1 _, ?_⟩
  intro X Y K Z f k g hk hg h hhg
  rcases hAb.2.1 f with ⟨Q, q, hq⟩
  rcases hAb.1 q with ⟨I, m, hm⟩
  rcases hm.2 f hq.1 with ⟨e, hme, _⟩
  have hm_mono : IsMono A.cat m := isKernel_isMono A.cat hm
  -- Freyd's proof that e : X → I is an epimorphism
  have he_epi : IsEpi A.cat e := by
    rw [isEpi_iff_zero]
    intro W v hve
    rcases hAb.1 v with ⟨J, j, hj⟩
    rcases hj.2 e hve with ⟨e', hje', _⟩
    have hmj_mono : IsMono A.cat (A.cat.comp m j) :=
      isMono_comp A.cat hm_mono (isKernel_isMono A.cat hj)
    rcases hAb.2.2.1 (A.cat.comp m j) hmj_mono with ⟨T, t, ht⟩
    have htf : A.cat.comp t f = A.cat.zero X T := by
      calc A.cat.comp t f = A.cat.comp t (A.cat.comp m e) := by rw [hme]
        _ = A.cat.comp t (A.cat.comp m (A.cat.comp j e')) := by rw [hje']
        _ = A.cat.comp t (A.cat.comp (A.cat.comp m j) e') := by rw [A.cat.assoc]
        _ = A.cat.comp (A.cat.comp t (A.cat.comp m j)) e' := (A.cat.assoc _ _ _).symm
        _ = A.cat.comp (A.cat.zero J T) e' := by rw [ht.1]
        _ = A.cat.zero X T := A.cat.zero_comp _
    rcases hq.2 t htf with ⟨u, huq, _⟩
    have htm : A.cat.comp t m = A.cat.zero I T := by
      calc A.cat.comp t m = A.cat.comp (A.cat.comp u q) m := by rw [huq]
        _ = A.cat.comp u (A.cat.comp q m) := A.cat.assoc _ _ _
        _ = A.cat.comp u (A.cat.zero I Q) := by rw [hm.1]
        _ = A.cat.zero I T := A.cat.comp_zero _
    rcases ht.2 m htm with ⟨s, hmjs, _⟩
    have hjs : A.cat.comp j s = A.cat.id I := by
      apply hm_mono
      rw [← A.cat.assoc, hmjs, A.cat.comp_id]
    calc v = A.cat.comp v (A.cat.id I) := (A.cat.comp_id v).symm
      _ = A.cat.comp v (A.cat.comp j s) := by rw [hjs]
      _ = A.cat.comp (A.cat.comp v j) s := (A.cat.assoc _ _ _).symm
      _ = A.cat.comp (A.cat.zero J W) s := by rw [hj.1]
      _ = A.cat.zero I W := A.cat.zero_comp _
  -- Since e is epi, e is a cokernel of k
  have he_coker : IsCokernel A.cat k e := by
    have hek : A.cat.comp e k = A.cat.zero K I := by
      apply hm_mono
      rw [← A.cat.assoc, hme, hk.1, A.cat.comp_zero]
    refine ⟨hek, ?_⟩
    rcases hAb.2.2.2 e he_epi with ⟨U, w, hw⟩
    intro W r hrk
    have hfw : A.cat.comp f w = A.cat.zero U Y := by
      rw [← hme, A.cat.assoc, hw.1, A.cat.comp_zero]
    rcases hk.2 w hfw with ⟨α, hkα, _⟩
    have hrw : A.cat.comp r w = A.cat.zero U W := by
      rw [← hkα, ← A.cat.assoc, hrk, A.cat.zero_comp]
    exact hw.2 r hrw
  -- Both g and e are cokernels of k, so they differ by an isomorphism φ : Z → I
  rcases hg.2 e he_coker.1 with ⟨φ, hφg, _⟩
  rcases he_coker.2 g hg.1 with ⟨ψ, hψe, _⟩
  have hφ_iso : IsIso A.cat φ := by
    refine ⟨ψ, ?_, ?_⟩
    · apply isCokernel_isEpi A.cat hg
      rw [A.cat.assoc, hφg, hψe, A.cat.id_comp]
    · apply isCokernel_isEpi A.cat he_coker
      rw [A.cat.assoc, hψe, hφg, A.cat.id_comp]
  have hh_eq : h = A.cat.comp m φ := by
    apply isCokernel_isEpi A.cat hg
    rw [hhg, A.cat.assoc, hφg, hme]
  rw [hh_eq]
  exact @isMono_comp A.cat _ _ _ _ _ hm_mono (isIso_isMono A.cat hφ_iso)

private theorem isAbelian_isRightAbelian (A : AdditiveCat) (hAb : IsAbelian A) :
    IsRightAbelian A :=
  isRightAbelian_of_leftAbelian_op A (isAbelian_isLeftAbelian (opAdditive A) (isAbelian_op A hAb))

private theorem isAbelian_isBalanced (A : AdditiveCat) (hAb : IsAbelian A) :
    IsBalanced A := by
  intro X Y f hf_mono hf_epi
  rcases hAb.2.2.1 f hf_mono with ⟨Z, g, hg⟩
  have hg_zero : g = A.cat.zero Y Z := (isEpi_iff_zero A.cat f).mp hf_epi g hg.1
  have hgid : A.cat.comp g (A.cat.id Y) = A.cat.zero Y Z := by
    rw [hg_zero, A.cat.zero_comp]
  rcases hg.2 (A.cat.id Y) hgid with ⟨s, hfs, _⟩
  refine ⟨s, ?_, hfs⟩
  apply hf_mono
  rw [← A.cat.assoc, hfs, A.cat.id_comp, A.cat.comp_id]

private theorem isAbelian_of_left_right_balanced (A : AdditiveCat)
    (hL : IsLeftAbelian A) (hR : IsRightAbelian A) (hB : IsBalanced A) :
    IsAbelian A := by
  refine ⟨hL.1, hR.1, ?_, ?_⟩
  · -- Every mono f is a kernel (of coker f)
    intro X Y f hf_mono
    rcases hR.1 f with ⟨Q, q, hq⟩
    rcases hR.2.1 f q hq with ⟨Z, m, hm⟩
    rcases hm.2 f hq.1 with ⟨h, hmh, _⟩
    have hh_epi : IsEpi A.cat h := hR.2.2 f q m hq hm h hmh
    have hh_mono : IsMono A.cat h := by
      intro W u v huv
      apply hf_mono
      rw [← hmh, A.cat.assoc, A.cat.assoc, huv]
    rcases hB h hh_mono hh_epi with ⟨hinv, hinv_h, hh_inv⟩
    refine ⟨Q, q, hq.1, ?_⟩
    intro W r hqr
    rcases hm.2 r hqr with ⟨u, hmu, _⟩
    refine ⟨A.cat.comp hinv u, ?_, ?_⟩
    · calc A.cat.comp f (A.cat.comp hinv u)
          = A.cat.comp (A.cat.comp m h) (A.cat.comp hinv u) := by rw [hmh]
        _ = A.cat.comp m (A.cat.comp h (A.cat.comp hinv u)) := A.cat.assoc _ _ _
        _ = A.cat.comp m (A.cat.comp (A.cat.comp h hinv) u) := by rw [A.cat.assoc]
        _ = A.cat.comp m (A.cat.comp (A.cat.id Z) u) := by rw [hh_inv]
        _ = A.cat.comp m u := by rw [A.cat.id_comp]
        _ = r := hmu
    · intro v hfv
      apply hf_mono
      rw [hfv]
      symm
      calc A.cat.comp f (A.cat.comp hinv u)
          = A.cat.comp (A.cat.comp m h) (A.cat.comp hinv u) := by rw [hmh]
        _ = A.cat.comp m (A.cat.comp h (A.cat.comp hinv u)) := A.cat.assoc _ _ _
        _ = A.cat.comp m (A.cat.comp (A.cat.comp h hinv) u) := by rw [A.cat.assoc]
        _ = A.cat.comp m (A.cat.comp (A.cat.id Z) u) := by rw [hh_inv]
        _ = A.cat.comp m u := by rw [A.cat.id_comp]
        _ = r := hmu
  · -- Every epi f is a cokernel (of ker f)
    intro X Y f hf_epi
    rcases hL.1 f with ⟨K, k, hk⟩
    rcases hL.2.1 f k hk with ⟨Z, g, hg⟩
    rcases hg.2 f hk.1 with ⟨h, hhg, _⟩
    have hh_mono : IsMono A.cat h := hL.2.2 f k g hk hg h hhg
    have hh_epi : IsEpi A.cat h := by
      intro W u v huv
      apply hf_epi
      rw [← hhg, ← A.cat.assoc, ← A.cat.assoc, huv]
    rcases hB h hh_mono hh_epi with ⟨hinv, hinv_h, hh_inv⟩
    refine ⟨K, k, hk.1, ?_⟩
    intro W r hrk
    rcases hg.2 r hrk with ⟨u, hug, _⟩
    refine ⟨A.cat.comp u hinv, ?_, ?_⟩
    · calc A.cat.comp (A.cat.comp u hinv) f
          = A.cat.comp (A.cat.comp u hinv) (A.cat.comp h g) := by rw [hhg]
        _ = A.cat.comp u (A.cat.comp hinv (A.cat.comp h g)) := A.cat.assoc _ _ _
        _ = A.cat.comp u (A.cat.comp (A.cat.comp hinv h) g) := by rw [A.cat.assoc]
        _ = A.cat.comp u (A.cat.comp (A.cat.id Z) g) := by rw [hinv_h]
        _ = A.cat.comp u g := by rw [A.cat.id_comp]
        _ = r := hug
    · intro v hvf
      apply hf_epi
      rw [hvf]
      symm
      calc A.cat.comp (A.cat.comp u hinv) f
          = A.cat.comp (A.cat.comp u hinv) (A.cat.comp h g) := by rw [hhg]
        _ = A.cat.comp u (A.cat.comp hinv (A.cat.comp h g)) := A.cat.assoc _ _ _
        _ = A.cat.comp u (A.cat.comp (A.cat.comp hinv h) g) := by rw [A.cat.assoc]
        _ = A.cat.comp u (A.cat.comp (A.cat.id Z) g) := by rw [hinv_h]
        _ = A.cat.comp u g := by rw [A.cat.id_comp]
        _ = r := hug

private theorem characterization (A : AdditiveCat) :
    IsAbelian A ↔ IsLeftAbelian A ∧ IsRightAbelian A ∧ IsBalanced A :=
  ⟨fun h => ⟨isAbelian_isLeftAbelian A h, isAbelian_isRightAbelian A h, isAbelian_isBalanced A h⟩,
   fun ⟨hL, hR, hB⟩ => isAbelian_of_left_right_balanced A hL hR hB⟩

/-! ### Part 3: Non-Trivial Abelian Witness (Finite Decidable F2-Vector Spaces) -/

private structure FinVec2Obj where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  decEq : DecidableEq Carrier
  enum : List Carrier
  mem_enum : ∀ x, x ∈ enum

private theorem fv_add_zero (A : FinVec2Obj) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem fv_add_eq_zero_iff (A : FinVec2Obj) (x y : A.Carrier) :
    A.add x y = A.zero ↔ x = y := by
  constructor
  · intro h
    calc x = A.add x A.zero := (fv_add_zero A x).symm
      _ = A.add x (A.add y y) := by rw [A.add_self]
      _ = A.add (A.add x y) y := (A.add_assoc x y y).symm
      _ = A.add A.zero y := by rw [h]
      _ = y := A.zero_add y
  · intro h
    rw [h, A.add_self]

private structure FinVec2Hom (A B : FinVec2Obj) where
  fn : A.Carrier → B.Carrier
  map_zero : fn A.zero = B.zero
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)

private theorem fvHom_ext {A B : FinVec2Obj} {f g : FinVec2Hom A B}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [FinVec2Hom.mk.injEq]; funext x; exact h x

private def fvZeroObj : FinVec2Obj where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_self _ := rfl
  decEq _ _ := isTrue rfl
  enum := [PUnit.unit]
  mem_enum x := by cases x; exact List.mem_cons_self ..

private abbrev fvBoolObj : FinVec2Obj where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  zero_add x := by cases x <;> rfl
  add_self x := by cases x <;> rfl
  decEq := inferInstance
  enum := [false, true]
  mem_enum x := by cases x <;> simp

private def fvBiprod (A B : FinVec2Obj) : FinVec2Obj where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  add_assoc p q r := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  add_comm p q := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  zero_add p := Prod.ext (A.zero_add _) (B.zero_add _)
  add_self p := Prod.ext (A.add_self _) (B.add_self _)
  decEq p q :=
    match A.decEq p.1 q.1, B.decEq p.2 q.2 with
    | isTrue h1, isTrue h2 => isTrue (Prod.ext h1 h2)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
    | _, isFalse h2 => isFalse (fun h => h2 (congrArg Prod.snd h))
  enum := A.enum.flatMap (fun a => B.enum.map (fun b => (a, b)))
  mem_enum p := by
    rw [List.mem_flatMap]
    refine ⟨p.1, A.mem_enum p.1, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, B.mem_enum p.2, rfl⟩

private abbrev fvPreCat : PreadditiveCat where
  Obj := FinVec2Obj
  Hom := FinVec2Hom
  id A := ⟨fun x => x, rfl, fun _ _ => rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x), by rw [f.map_zero, g.map_zero],
    fun x y => by rw [f.map_add, g.map_add]⟩
  id_comp _ := fvHom_ext (fun _ => rfl)
  comp_id _ := fvHom_ext (fun _ => rfl)
  assoc _ _ _ := fvHom_ext (fun _ => rfl)
  zero A B := ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add B.zero).symm⟩
  add {_ B} f g := ⟨fun x => B.add (f.fn x) (g.fn x), by rw [f.map_zero, g.map_zero, B.zero_add],
    fun x y => by
      rw [f.map_add, g.map_add]
      calc B.add (B.add (f.fn x) (f.fn y)) (B.add (g.fn x) (g.fn y))
          = B.add (f.fn x) (B.add (f.fn y) (B.add (g.fn x) (g.fn y))) := B.add_assoc _ _ _
        _ = B.add (f.fn x) (B.add (B.add (f.fn y) (g.fn x)) (g.fn y)) := by rw [B.add_assoc]
        _ = B.add (f.fn x) (B.add (B.add (g.fn x) (f.fn y)) (g.fn y)) := by rw [B.add_comm (f.fn y)]
        _ = B.add (f.fn x) (B.add (g.fn x) (B.add (f.fn y) (g.fn y))) := by rw [B.add_assoc]
        _ = B.add (B.add (f.fn x) (g.fn x)) (B.add (f.fn y) (g.fn y)) := (B.add_assoc _ _ _).symm⟩
  neg f := f
  add_assoc {_ B} _ _ _ := fvHom_ext (fun _ => B.add_assoc _ _ _)
  add_comm {_ B} _ _ := fvHom_ext (fun _ => B.add_comm _ _)
  zero_add {_ B} _ := fvHom_ext (fun _ => B.zero_add _)
  add_neg {_ B} _ := fvHom_ext (fun _ => B.add_self _)
  comp_add h _ _ := fvHom_ext (fun _ => h.map_add _ _)
  add_comp _ _ _ := fvHom_ext (fun _ => rfl)
  comp_zero h := fvHom_ext (fun _ => h.map_zero)
  zero_comp _ := fvHom_ext (fun _ => rfl)

private abbrev fvAddCat : AdditiveCat where
  cat := fvPreCat
  zeroObj := {
    zeroObj := fvZeroObj
    from_zero := fun X f => fvHom_ext (fun x => by cases x; exact f.map_zero)
    to_zero := fun _ _ => fvHom_ext (fun _ => rfl)
  }
  biproducts := {
    biprod := fvBiprod
    inl := fun A B => ⟨fun a => (a, B.zero), rfl, fun _ _ => Prod.ext rfl (B.zero_add _).symm⟩
    inr := fun A B => ⟨fun b => (A.zero, b), rfl, fun _ _ => Prod.ext (A.zero_add _).symm rfl⟩
    fst := fun _ _ => ⟨Prod.fst, rfl, fun _ _ => rfl⟩
    snd := fun _ _ => ⟨Prod.snd, rfl, fun _ _ => rfl⟩
    fst_inl := fun _ _ => fvHom_ext (fun _ => rfl)
    snd_inr := fun _ _ => fvHom_ext (fun _ => rfl)
    fst_inr := fun _ _ => fvHom_ext (fun _ => rfl)
    snd_inl := fun _ _ => fvHom_ext (fun _ => rfl)
    total := fun A B => fvHom_ext (fun p => Prod.ext (fv_add_zero A p.1) (B.zero_add p.2))
  }

-- Constructive kernel in FinVec2
private def fvKerObj {A B : FinVec2Obj} (f : FinVec2Hom A B) : FinVec2Obj where
  Carrier := { x : A.Carrier // f.fn x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add x y := ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_self x := Subtype.ext (A.add_self x.1)
  decEq x y :=
    match A.decEq x.1 y.1 with
    | isTrue h => isTrue (Subtype.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))
  enum := A.enum.filterMap (fun x =>
    match B.decEq (f.fn x) B.zero with
    | isTrue h => some ⟨x, h⟩
    | isFalse _ => none)
  mem_enum x := by
    rw [List.mem_filterMap]
    refine ⟨x.1, A.mem_enum x.1, ?_⟩
    cases h : B.decEq (f.fn x.1) B.zero with
    | isTrue hx => rfl
    | isFalse hx => exact False.elim (hx x.2)

private def fvKerIncl {A B : FinVec2Obj} (f : FinVec2Hom A B) : FinVec2Hom (fvKerObj f) A where
  fn x := x.1
  map_zero := rfl
  map_add _ _ := rfl

private theorem fvKer_isKernel {A B : FinVec2Obj} (f : FinVec2Hom A B) :
    IsKernel fvPreCat f (fvKerIncl f) := by
  refine ⟨fvHom_ext (fun x => x.2), ?_⟩
  intro W g hfg
  have hgx : ∀ w, f.fn (g.fn w) = B.zero := fun w => congrArg (fun φ => φ.fn w) hfg
  refine ⟨⟨fun w => ⟨g.fn w, hgx w⟩, Subtype.ext g.map_zero,
    fun x y => Subtype.ext (g.map_add x y)⟩, fvHom_ext (fun _ => rfl), ?_⟩
  intro u hu
  apply fvHom_ext
  intro w
  exact Subtype.ext (congrArg (fun φ => φ.fn w) hu)

-- Constructive cokernel in FinVec2
private def fvRel {A B : FinVec2Obj} (f : FinVec2Hom A B) (b₁ b₂ : B.Carrier) : Prop :=
  ∃ a : A.Carrier, B.add b₁ b₂ = f.fn a

private theorem fvRel_refl {A B : FinVec2Obj} (f : FinVec2Hom A B) (b : B.Carrier) :
    fvRel f b b :=
  ⟨A.zero, by rw [B.add_self, f.map_zero]⟩

private theorem fvRel_symm {A B : FinVec2Obj} (f : FinVec2Hom A B) {b₁ b₂ : B.Carrier}
    (h : fvRel f b₁ b₂) : fvRel f b₂ b₁ := by
  rcases h with ⟨a, ha⟩
  exact ⟨a, by rw [B.add_comm, ha]⟩

private theorem fvRel_trans {A B : FinVec2Obj} (f : FinVec2Hom A B) {b₁ b₂ b₃ : B.Carrier}
    (h1 : fvRel f b₁ b₂) (h2 : fvRel f b₂ b₃) : fvRel f b₁ b₃ := by
  rcases h1 with ⟨a₁, ha₁⟩
  rcases h2 with ⟨a₂, ha₂⟩
  refine ⟨A.add a₁ a₂, ?_⟩
  rw [f.map_add, ← ha₁, ← ha₂]
  calc B.add b₁ b₃
      = B.add b₁ (B.add B.zero b₃) := by rw [B.zero_add]
    _ = B.add b₁ (B.add (B.add b₂ b₂) b₃) := by rw [B.add_self]
    _ = B.add b₁ (B.add b₂ (B.add b₂ b₃)) := by rw [B.add_assoc]
    _ = B.add (B.add b₁ b₂) (B.add b₂ b₃) := (B.add_assoc _ _ _).symm

private theorem fvRel_add {A B : FinVec2Obj} (f : FinVec2Hom A B)
    {b₁ b₁' b₂ b₂' : B.Carrier} (h1 : fvRel f b₁ b₁') (h2 : fvRel f b₂ b₂') :
    fvRel f (B.add b₁ b₂) (B.add b₁' b₂') := by
  rcases h1 with ⟨a₁, ha₁⟩
  rcases h2 with ⟨a₂, ha₂⟩
  refine ⟨A.add a₁ a₂, ?_⟩
  rw [f.map_add, ← ha₁, ← ha₂]
  calc B.add (B.add b₁ b₂) (B.add b₁' b₂')
      = B.add b₁ (B.add b₂ (B.add b₁' b₂')) := B.add_assoc _ _ _
    _ = B.add b₁ (B.add (B.add b₂ b₁') b₂') := by rw [B.add_assoc]
    _ = B.add b₁ (B.add (B.add b₁' b₂) b₂') := by rw [B.add_comm b₂]
    _ = B.add b₁ (B.add b₁' (B.add b₂ b₂')) := by rw [B.add_assoc]
    _ = B.add (B.add b₁ b₁') (B.add b₂ b₂') := (B.add_assoc _ _ _).symm

private theorem fvQuot_eq_iff {A B : FinVec2Obj} (f : FinVec2Hom A B) (b₁ b₂ : B.Carrier) :
    Quot.mk (fvRel f) b₁ = Quot.mk (fvRel f) b₂ ↔ fvRel f b₁ b₂ := by
  constructor
  · intro heq
    let P : Quot (fvRel f) → Prop :=
      Quot.lift (fun b => fvRel f b₁ b)
        (fun x y hxy => propext ⟨fun h => fvRel_trans f h hxy,
          fun h => fvRel_trans f h (fvRel_symm f hxy)⟩)
    have hP : P (Quot.mk (fvRel f) b₁) := fvRel_refl f b₁
    rw [heq] at hP
    exact hP
  · exact Quot.sound

private def fvFindInList {A B : FinVec2Obj} (f : FinVec2Hom A B) (target : B.Carrier) :
    (l : List A.Carrier) → Decidable (∃ a ∈ l, target = f.fn a)
  | [] => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | a :: t =>
    match B.decEq target (f.fn a) with
    | isTrue h => isTrue ⟨a, List.mem_cons_self .., h⟩
    | isFalse h =>
      match fvFindInList f target t with
      | isTrue ht => isTrue (by rcases ht with ⟨a', ha', h'⟩; exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩)
      | isFalse ht => isFalse (fun ⟨a', ha', h'⟩ => by
          cases ha' with
          | head => exact h h'
          | tail _ hm => exact ht ⟨a', hm, h'⟩)

private def fvRelBool {A B : FinVec2Obj} (f : FinVec2Hom A B) (b₁ b₂ : B.Carrier) : Bool :=
  match fvFindInList f (B.add b₁ b₂) A.enum with
  | isTrue _ => true
  | isFalse _ => false

private theorem fvRelBool_true_iff {A B : FinVec2Obj} (f : FinVec2Hom A B) (b₁ b₂ : B.Carrier) :
    fvRelBool f b₁ b₂ = true ↔ fvRel f b₁ b₂ := by
  unfold fvRelBool
  cases h : fvFindInList f (B.add b₁ b₂) A.enum with
  | isTrue hex =>
    rcases hex with ⟨a, _, ha⟩
    exact ⟨fun _ => ⟨a, ha⟩, fun _ => rfl⟩
  | isFalse hne =>
    constructor
    · intro hEq; cases hEq
    · intro ⟨a, ha⟩
      exact False.elim (hne ⟨a, A.mem_enum a, ha⟩)

private def fvQuotEqBool {A B : FinVec2Obj} (f : FinVec2Hom A B) :
    Quot (fvRel f) → Quot (fvRel f) → Bool :=
  Quot.lift₂ (fvRelBool f)
    (fun b₁ b₂ b₂' h2 => by
      cases hL : fvRelBool f b₁ b₂ <;> cases hR : fvRelBool f b₁ b₂'
      · rfl
      · exfalso
        have hr : fvRel f b₁ b₂' := (fvRelBool_true_iff f b₁ b₂').mp hR
        have hl : fvRel f b₁ b₂ := fvRel_trans f hr (fvRel_symm f h2)
        have ht : fvRelBool f b₁ b₂ = true := (fvRelBool_true_iff f b₁ b₂).mpr hl
        rw [hL] at ht; cases ht
      · exfalso
        have hl : fvRel f b₁ b₂ := (fvRelBool_true_iff f b₁ b₂).mp hL
        have hr : fvRel f b₁ b₂' := fvRel_trans f hl h2
        have ht : fvRelBool f b₁ b₂' = true := (fvRelBool_true_iff f b₁ b₂').mpr hr
        rw [hR] at ht; cases ht
      · rfl)
    (fun b₁ b₁' b₂ h1 => by
      cases hL : fvRelBool f b₁ b₂ <;> cases hR : fvRelBool f b₁' b₂
      · rfl
      · exfalso
        have hr : fvRel f b₁' b₂ := (fvRelBool_true_iff f b₁' b₂).mp hR
        have hl : fvRel f b₁ b₂ := fvRel_trans f h1 hr
        have ht : fvRelBool f b₁ b₂ = true := (fvRelBool_true_iff f b₁ b₂).mpr hl
        rw [hL] at ht; cases ht
      · exfalso
        have hl : fvRel f b₁ b₂ := (fvRelBool_true_iff f b₁ b₂).mp hL
        have hr : fvRel f b₁' b₂ := fvRel_trans f (fvRel_symm f h1) hl
        have ht : fvRelBool f b₁' b₂ = true := (fvRelBool_true_iff f b₁' b₂).mpr hr
        rw [hR] at ht; cases ht
      · rfl)

private theorem fvQuotEqBool_iff {A B : FinVec2Obj} (f : FinVec2Hom A B)
    (x y : Quot (fvRel f)) : fvQuotEqBool f x y = true ↔ x = y := by
  refine Quot.inductionOn x (fun b₁ => Quot.inductionOn y (fun b₂ => ?_))
  change fvRelBool f b₁ b₂ = true ↔ Quot.mk (fvRel f) b₁ = Quot.mk (fvRel f) b₂
  rw [fvRelBool_true_iff, fvQuot_eq_iff]

private def fvCokerObj {A B : FinVec2Obj} (f : FinVec2Hom A B) : FinVec2Obj where
  Carrier := Quot (fvRel f)
  zero := Quot.mk (fvRel f) B.zero
  add := Quot.lift₂ (fun b₁ b₂ => Quot.mk (fvRel f) (B.add b₁ b₂))
    (fun b₁ b₂ b₂' h2 => Quot.sound (fvRel_add f (fvRel_refl f b₁) h2))
    (fun b₁ b₁' b₂ h1 => Quot.sound (fvRel_add f h1 (fvRel_refl f b₂)))
  add_assoc x y z :=
    Quot.inductionOn x (fun b₁ => Quot.inductionOn y (fun b₂ => Quot.inductionOn z (fun b₃ =>
      congrArg (Quot.mk (fvRel f)) (B.add_assoc b₁ b₂ b₃))))
  add_comm x y := Quot.inductionOn x (fun b₁ => Quot.inductionOn y (fun b₂ => congrArg (Quot.mk (fvRel f)) (B.add_comm b₁ b₂)))
  zero_add x := Quot.inductionOn x (fun b => congrArg (Quot.mk (fvRel f)) (B.zero_add b))
  add_self x := Quot.inductionOn x (fun b => congrArg (Quot.mk (fvRel f)) (B.add_self b))
  decEq x y :=
    if h : fvQuotEqBool f x y = true then
      isTrue ((fvQuotEqBool_iff f x y).mp h)
    else
      isFalse (fun heq => h ((fvQuotEqBool_iff f x y).mpr heq))
  enum := B.enum.map (Quot.mk (fvRel f))
  mem_enum x := Quot.inductionOn x (fun b => by
    rw [List.mem_map]
    exact ⟨b, B.mem_enum b, rfl⟩)

private def fvCokerProj {A B : FinVec2Obj} (f : FinVec2Hom A B) : FinVec2Hom B (fvCokerObj f) where
  fn := Quot.mk (fvRel f)
  map_zero := rfl
  map_add _ _ := rfl

private theorem fvCoker_isCokernel {A B : FinVec2Obj} (f : FinVec2Hom A B) :
    IsCokernel fvPreCat f (fvCokerProj f) := by
  refine ⟨fvHom_ext (fun a => Quot.sound ⟨a, fv_add_zero B (f.fn a)⟩), ?_⟩
  intro W g hgf
  have hgfa : ∀ a, g.fn (f.fn a) = W.zero := fun a => congrArg (fun φ => φ.fn a) hgf
  have hresp : ∀ b₁ b₂, fvRel f b₁ b₂ → g.fn b₁ = g.fn b₂ := by
    intro b₁ b₂ ⟨a, ha⟩
    rw [← fv_add_eq_zero_iff W, ← g.map_add, ha, hgfa a]
  refine ⟨⟨Quot.lift g.fn hresp, g.map_zero,
    fun x y => Quot.inductionOn x (fun b₁ => Quot.inductionOn y (fun b₂ => g.map_add b₁ b₂))⟩,
    fvHom_ext (fun _ => rfl), ?_⟩
  intro u hu
  apply fvHom_ext
  intro x
  exact Quot.inductionOn x (fun b => congrArg (fun φ => φ.fn b) hu)

-- Constructive preimage finder (zero Classical.choice)
private def fvFindPreimage {A B : FinVec2Obj} (f : FinVec2Hom A B) (target : B.Carrier) :
    (l : List A.Carrier) → (∃ a ∈ l, f.fn a = target) → { a : A.Carrier // f.fn a = target }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
  | a :: t, h =>
    match B.decEq (f.fn a) target with
    | isTrue heq => ⟨a, heq⟩
    | isFalse hne =>
      fvFindPreimage f target t (by
        rcases h with ⟨a', hm, ha'⟩
        cases hm with
        | head => exact False.elim (hne ha')
        | tail _ hmt => exact ⟨a', hmt, ha'⟩)

private theorem fvMono_injective {A B : FinVec2Obj} (f : FinVec2Hom A B)
    (hf : IsMono fvPreCat f) : ∀ x y : A.Carrier, f.fn x = f.fn y → x = y := by
  intro x y hxy
  let d := A.add x y
  have hfd : f.fn d = B.zero := by
    rw [f.map_add, hxy, B.add_self]
  let u : FinVec2Hom fvBoolObj A := {
    fn := fun b => if b then d else A.zero
    map_zero := rfl
    map_add := fun b₁ b₂ => by
      cases b₁ <;> cases b₂
      · exact (A.zero_add A.zero).symm
      · exact (A.zero_add d).symm
      · exact (fv_add_zero A d).symm
      · exact (A.add_self d).symm
  }
  have hfu : fvPreCat.comp f u = fvPreCat.zero fvBoolObj B := by
    apply fvHom_ext
    intro b
    cases b
    · exact f.map_zero
    · exact hfd
  have hu0 : u = fvPreCat.zero fvBoolObj A := (isMono_iff_zero fvPreCat f).mp hf u hfu
  have hd0 : d = A.zero := congrArg (fun φ => φ.fn true) hu0
  exact (fv_add_eq_zero_iff A x y).mp hd0

private theorem fvAddCat_isAbelian : IsAbelian fvAddCat := by
  refine ⟨fun f => ⟨fvKerObj f, fvKerIncl f, fvKer_isKernel f⟩,
          fun f => ⟨fvCokerObj f, fvCokerProj f, fvCoker_isCokernel f⟩, ?_, ?_⟩
  · -- Every mono f is a kernel of fvCokerProj f
    intro A B f hf_mono
    have hinj := fvMono_injective f hf_mono
    refine ⟨fvCokerObj f, fvCokerProj f, (fvCoker_isCokernel f).1, ?_⟩
    intro W g hqg
    have hex : ∀ w, ∃ a ∈ A.enum, f.fn a = g.fn w := by
      intro w
      have hq0 : Quot.mk (fvRel f) (g.fn w) = Quot.mk (fvRel f) B.zero :=
        congrArg (fun φ => φ.fn w) hqg
      rcases (fvQuot_eq_iff f (g.fn w) B.zero).mp hq0 with ⟨a, ha⟩
      rw [fv_add_zero] at ha
      exact ⟨a, A.mem_enum a, ha.symm⟩
    let ufn : W.Carrier → A.Carrier := fun w => (fvFindPreimage f (g.fn w) A.enum (hex w)).1
    have hufn : ∀ w, f.fn (ufn w) = g.fn w := fun w => (fvFindPreimage f (g.fn w) A.enum (hex w)).2
    let u : FinVec2Hom W A := {
      fn := ufn
      map_zero := hinj _ _ (by rw [hufn, g.map_zero, f.map_zero])
      map_add := fun x y => hinj _ _ (by rw [hufn, g.map_add, f.map_add, hufn, hufn])
    }
    refine ⟨u, fvHom_ext hufn, fun v hv => hf_mono v u (by rw [hv]; exact (fvHom_ext hufn).symm)⟩
  · -- Every epi f is a cokernel of fvKerIncl f
    intro A B f hf_epi
    have hq0 : fvCokerProj f = fvPreCat.zero B (fvCokerObj f) :=
      (isEpi_iff_zero fvPreCat f).mp hf_epi (fvCokerProj f) (fvCoker_isCokernel f).1
    have hsurj : ∀ b : B.Carrier, ∃ a ∈ A.enum, f.fn a = b := by
      intro b
      have hb : Quot.mk (fvRel f) b = Quot.mk (fvRel f) B.zero :=
        congrArg (fun φ => φ.fn b) hq0
      rcases (fvQuot_eq_iff f b B.zero).mp hb with ⟨a, ha⟩
      rw [fv_add_zero] at ha
      exact ⟨a, A.mem_enum a, ha.symm⟩
    refine ⟨fvKerObj f, fvKerIncl f, (fvKer_isKernel f).1, ?_⟩
    intro W g hgk
    have hgker : ∀ a, f.fn a = B.zero → g.fn a = W.zero :=
      fun a ha => congrArg (fun φ => φ.fn ⟨a, ha⟩) hgk
    have hg_eq : ∀ a₁ a₂, f.fn a₁ = f.fn a₂ → g.fn a₁ = g.fn a₂ := by
      intro a₁ a₂ h12
      rw [← fv_add_eq_zero_iff W, ← g.map_add]
      apply hgker
      rw [f.map_add, h12, B.add_self]
    let pre : B.Carrier → A.Carrier := fun b => (fvFindPreimage f b A.enum (hsurj b)).1
    have hpre : ∀ b, f.fn (pre b) = b := fun b => (fvFindPreimage f b A.enum (hsurj b)).2
    let u : FinVec2Hom B W := {
      fn := fun b => g.fn (pre b)
      map_zero := by
        rw [← g.map_zero]
        exact hg_eq _ _ (by rw [hpre, f.map_zero])
      map_add := fun b₁ b₂ => by
        rw [← g.map_add]
        exact hg_eq _ _ (by rw [hpre, f.map_add, hpre, hpre])
    }
    have huf : fvPreCat.comp u f = g :=
      fvHom_ext (fun a => hg_eq (pre (f.fn a)) a (hpre (f.fn a)))
    refine ⟨u, huf, fun v hv => hf_epi v u (by rw [hv, huf])⟩

private theorem fvAddCat_isNonTrivial : IsNonTrivial fvAddCat := by
  refine ⟨fvBoolObj, ?_⟩
  intro h
  have h1 : true = false := congrArg (fun φ => φ.fn true) h
  cases h1

/-! ### Part 4: Counterexample Witness (Torsion-Free Abelian Groups) -/

private def natMul {α : Type 0} (z : α) (add : α → α → α) : Nat → α → α
  | 0, _ => z
  | n + 1, x => add x (natMul z add n x)

private structure TFAbObj where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  torsion_free : ∀ (n : Nat) (x : Carrier), n ≠ 0 → natMul zero add n x = zero → x = zero

private theorem tf_add_zero (G : TFAbObj) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private theorem tf_neg_add (G : TFAbObj) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem tf_sub_eq_zero_iff (G : TFAbObj) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    calc x = G.add x G.zero := (tf_add_zero G x).symm
      _ = G.add x (G.add (G.neg y) y) := by rw [tf_neg_add]
      _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
      _ = G.add G.zero y := by rw [h]
      _ = y := G.zero_add y
  · intro h
    rw [h, G.add_neg]

private theorem tf_neg_zero (G : TFAbObj) : G.neg G.zero = G.zero := by
  calc G.neg G.zero = G.add G.zero (G.neg G.zero) := (G.zero_add _).symm
    _ = G.zero := G.add_neg G.zero

private theorem tf_neg_add_dist (G : TFAbObj) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h1 : G.add (G.add x y) (G.add (G.neg x) (G.neg y)) = G.zero := by
    calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
        = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := G.add_assoc _ _ _
      _ = G.add x (G.add (G.add y (G.neg x)) (G.neg y)) := by rw [G.add_assoc]
      _ = G.add x (G.add (G.add (G.neg x) y) (G.neg y)) := by rw [G.add_comm y]
      _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by rw [G.add_assoc]
      _ = G.add x (G.add (G.neg x) G.zero) := by rw [G.add_neg]
      _ = G.add x (G.neg x) := by rw [tf_add_zero]
      _ = G.zero := G.add_neg x
  calc G.neg (G.add x y)
      = G.add (G.neg (G.add x y)) G.zero := (tf_add_zero G _).symm
    _ = G.add (G.neg (G.add x y)) (G.add (G.add x y) (G.add (G.neg x) (G.neg y))) := by rw [h1]
    _ = G.add (G.add (G.neg (G.add x y)) (G.add x y)) (G.add (G.neg x) (G.neg y)) :=
          (G.add_assoc _ _ _).symm
    _ = G.add G.zero (G.add (G.neg x) (G.neg y)) := by rw [tf_neg_add]
    _ = G.add (G.neg x) (G.neg y) := G.zero_add _

private theorem tf_neg_neg (G : TFAbObj) (x : G.Carrier) : G.neg (G.neg x) = x := by
  calc G.neg (G.neg x) = G.add (G.neg (G.neg x)) G.zero := (tf_add_zero G _).symm
    _ = G.add (G.neg (G.neg x)) (G.add (G.neg x) x) := by rw [tf_neg_add]
    _ = G.add (G.add (G.neg (G.neg x)) (G.neg x)) x := (G.add_assoc _ _ _).symm
    _ = G.add G.zero x := by rw [tf_neg_add]
    _ = x := G.zero_add x

private theorem tf_natMul_zero (G : TFAbObj) (n : Nat) :
    natMul G.zero G.add n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natMul, ih, G.zero_add]

private theorem tf_natMul_add (G : TFAbObj) (n : Nat) (x y : G.Carrier) :
    natMul G.zero G.add n (G.add x y) = G.add (natMul G.zero G.add n x) (natMul G.zero G.add n y) := by
  induction n with
  | zero => exact (G.zero_add G.zero).symm
  | succ k ih =>
    simp only [natMul, ih]
    calc G.add (G.add x y) (G.add (natMul G.zero G.add k x) (natMul G.zero G.add k y))
        = G.add x (G.add y (G.add (natMul G.zero G.add k x) (natMul G.zero G.add k y))) :=
            G.add_assoc _ _ _
      _ = G.add x (G.add (G.add y (natMul G.zero G.add k x)) (natMul G.zero G.add k y)) := by
            rw [G.add_assoc]
      _ = G.add x (G.add (G.add (natMul G.zero G.add k x) y) (natMul G.zero G.add k y)) := by
            rw [G.add_comm y]
      _ = G.add x (G.add (natMul G.zero G.add k x) (G.add y (natMul G.zero G.add k y))) := by
            rw [G.add_assoc]
      _ = G.add (G.add x (natMul G.zero G.add k x)) (G.add y (natMul G.zero G.add k y)) :=
            (G.add_assoc _ _ _).symm

private theorem tf_natMul_neg (G : TFAbObj) (n : Nat) (x : G.Carrier) :
    natMul G.zero G.add n (G.neg x) = G.neg (natMul G.zero G.add n x) := by
  induction n with
  | zero => exact (tf_neg_zero G).symm
  | succ k ih => simp only [natMul, ih, tf_neg_add_dist]

private theorem tf_natMul_add_nat (G : TFAbObj) (m n : Nat) (x : G.Carrier) :
    natMul G.zero G.add (m + n) x = G.add (natMul G.zero G.add m x) (natMul G.zero G.add n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, natMul, G.zero_add]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [natMul, ih, G.add_assoc]

private theorem tf_natMul_mul (G : TFAbObj) (m n : Nat) (x : G.Carrier) :
    natMul G.zero G.add (m * n) x = natMul G.zero G.add m (natMul G.zero G.add n x) := by
  induction m with
  | zero => simp only [Nat.zero_mul, natMul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    simp only [natMul, tf_natMul_add_nat, ih]

private structure TFAbHom (G H : TFAbObj) where
  fn : G.Carrier → H.Carrier
  map_zero : fn G.zero = H.zero
  map_add : ∀ x y, fn (G.add x y) = H.add (fn x) (fn y)

private theorem tfHom_ext {G H : TFAbObj} {f g : TFAbHom G H}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [TFAbHom.mk.injEq]; funext x; exact h x

private theorem tfHom_map_neg {G H : TFAbObj} (f : TFAbHom G H) (x : G.Carrier) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  have h1 : H.add (f.fn x) (f.fn (G.neg x)) = H.zero := by
    rw [← f.map_add, G.add_neg, f.map_zero]
  calc f.fn (G.neg x) = H.add H.zero (f.fn (G.neg x)) := (H.zero_add _).symm
    _ = H.add (H.add (H.neg (f.fn x)) (f.fn x)) (f.fn (G.neg x)) := by rw [tf_neg_add]
    _ = H.add (H.neg (f.fn x)) (H.add (f.fn x) (f.fn (G.neg x))) := H.add_assoc _ _ _
    _ = H.add (H.neg (f.fn x)) H.zero := by rw [h1]
    _ = H.neg (f.fn x) := tf_add_zero H _

private theorem tfHom_map_natMul {G H : TFAbObj} (f : TFAbHom G H) (n : Nat) (x : G.Carrier) :
    f.fn (natMul G.zero G.add n x) = natMul H.zero H.add n (f.fn x) := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih => simp only [natMul, f.map_add, ih]

private def tfZeroObj : TFAbObj where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  torsion_free _ _ _ _ := rfl

private theorem int_natMul (n : Nat) (x : Int) :
    natMul (0 : Int) (· + ·) n x = (n : Int) * x := by
  induction n with
  | zero => exact (Int.zero_mul x).symm
  | succ k ih =>
    simp only [natMul, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

private abbrev tfIntObj : TFAbObj where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc x y z := by omega
  add_comm x y := by omega
  zero_add x := by omega
  add_neg x := by omega
  torsion_free n x hn hnx := by
    rw [int_natMul] at hnx
    rcases Int.mul_eq_zero.mp hnx with h1 | h2
    · exfalso; omega
    · exact h2

private theorem prod_natMul (G H : TFAbObj) (n : Nat) (p : G.Carrier × H.Carrier) :
    natMul (G.zero, H.zero) (fun a b => (G.add a.1 b.1, H.add a.2 b.2)) n p =
      (natMul G.zero G.add n p.1, natMul H.zero H.add n p.2) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natMul, ih]

private def tfBiprod (G H : TFAbObj) : TFAbObj where
  Carrier := G.Carrier × H.Carrier
  zero := (G.zero, H.zero)
  add p q := (G.add p.1 q.1, H.add p.2 q.2)
  neg p := (G.neg p.1, H.neg p.2)
  add_assoc p q r := Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  add_comm p q := Prod.ext (G.add_comm _ _) (H.add_comm _ _)
  zero_add p := Prod.ext (G.zero_add _) (H.zero_add _)
  add_neg p := Prod.ext (G.add_neg _) (H.add_neg _)
  torsion_free n p hn hnp := by
    rw [prod_natMul] at hnp
    exact Prod.ext
      (G.torsion_free n p.1 hn (congrArg Prod.fst hnp))
      (H.torsion_free n p.2 hn (congrArg Prod.snd hnp))

private abbrev tfPreCat : PreadditiveCat where
  Obj := TFAbObj
  Hom := TFAbHom
  id G := ⟨fun x => x, rfl, fun _ _ => rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x), by rw [f.map_zero, g.map_zero],
    fun x y => by rw [f.map_add, g.map_add]⟩
  id_comp _ := tfHom_ext (fun _ => rfl)
  comp_id _ := tfHom_ext (fun _ => rfl)
  assoc _ _ _ := tfHom_ext (fun _ => rfl)
  zero G H := ⟨fun _ => H.zero, rfl, fun _ _ => (H.zero_add H.zero).symm⟩
  add {_ H} f g := ⟨fun x => H.add (f.fn x) (g.fn x), by rw [f.map_zero, g.map_zero, H.zero_add],
    fun x y => by
      rw [f.map_add, g.map_add]
      calc H.add (H.add (f.fn x) (f.fn y)) (H.add (g.fn x) (g.fn y))
          = H.add (f.fn x) (H.add (f.fn y) (H.add (g.fn x) (g.fn y))) := H.add_assoc _ _ _
        _ = H.add (f.fn x) (H.add (H.add (f.fn y) (g.fn x)) (g.fn y)) := by rw [H.add_assoc]
        _ = H.add (f.fn x) (H.add (H.add (g.fn x) (f.fn y)) (g.fn y)) := by rw [H.add_comm (f.fn y)]
        _ = H.add (f.fn x) (H.add (g.fn x) (H.add (f.fn y) (g.fn y))) := by rw [H.add_assoc]
        _ = H.add (H.add (f.fn x) (g.fn x)) (H.add (f.fn y) (g.fn y)) := (H.add_assoc _ _ _).symm⟩
  neg {_ H} f := ⟨fun x => H.neg (f.fn x), by rw [f.map_zero, tf_neg_zero],
    fun x y => by rw [f.map_add, tf_neg_add_dist]⟩
  add_assoc {_ H} _ _ _ := tfHom_ext (fun _ => H.add_assoc _ _ _)
  add_comm {_ H} _ _ := tfHom_ext (fun _ => H.add_comm _ _)
  zero_add {_ H} _ := tfHom_ext (fun _ => H.zero_add _)
  add_neg {_ H} _ := tfHom_ext (fun _ => H.add_neg _)
  comp_add h _ _ := tfHom_ext (fun _ => h.map_add _ _)
  add_comp _ _ _ := tfHom_ext (fun _ => rfl)
  comp_zero h := tfHom_ext (fun _ => h.map_zero)
  zero_comp _ := tfHom_ext (fun _ => rfl)

private abbrev tfAddCat : AdditiveCat where
  cat := tfPreCat
  zeroObj := {
    zeroObj := tfZeroObj
    from_zero := fun _ f => tfHom_ext (fun x => by cases x; exact f.map_zero)
    to_zero := fun _ _ => tfHom_ext (fun _ => rfl)
  }
  biproducts := {
    biprod := tfBiprod
    inl := fun G H => ⟨fun g => (g, H.zero), rfl, fun _ _ => Prod.ext rfl (H.zero_add _).symm⟩
    inr := fun G H => ⟨fun h => (G.zero, h), rfl, fun _ _ => Prod.ext (G.zero_add _).symm rfl⟩
    fst := fun _ _ => ⟨Prod.fst, rfl, fun _ _ => rfl⟩
    snd := fun _ _ => ⟨Prod.snd, rfl, fun _ _ => rfl⟩
    fst_inl := fun _ _ => tfHom_ext (fun _ => rfl)
    snd_inr := fun _ _ => tfHom_ext (fun _ => rfl)
    fst_inr := fun _ _ => tfHom_ext (fun _ => rfl)
    snd_inl := fun _ _ => tfHom_ext (fun _ => rfl)
    total := fun G H => tfHom_ext (fun p => Prod.ext (tf_add_zero G p.1) (H.zero_add p.2))
  }

-- Kernel in TFAb
private theorem tfKer_natMul {G H : TFAbObj} (f : TFAbHom G H) (n : Nat)
    (x : { x : G.Carrier // f.fn x = H.zero }) :
    (natMul (⟨G.zero, f.map_zero⟩ : { x : G.Carrier // f.fn x = H.zero })
      (fun a b => ⟨G.add a.1 b.1, by rw [f.map_add, a.2, b.2, H.zero_add]⟩) n x).1 =
      natMul G.zero G.add n x.1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natMul, ih]

private def tfKerObj {G H : TFAbObj} (f : TFAbHom G H) : TFAbObj where
  Carrier := { x : G.Carrier // f.fn x = H.zero }
  zero := ⟨G.zero, f.map_zero⟩
  add x y := ⟨G.add x.1 y.1, by rw [f.map_add, x.2, y.2, H.zero_add]⟩
  neg x := ⟨G.neg x.1, by rw [tfHom_map_neg, x.2, tf_neg_zero]⟩
  add_assoc x y z := Subtype.ext (G.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (G.add_comm x.1 y.1)
  zero_add x := Subtype.ext (G.zero_add x.1)
  add_neg x := Subtype.ext (G.add_neg x.1)
  torsion_free n x hn hnx := by
    apply Subtype.ext
    apply G.torsion_free n x.1 hn
    rw [← tfKer_natMul f n x]
    exact congrArg Subtype.val hnx

private def tfKerIncl {G H : TFAbObj} (f : TFAbHom G H) : TFAbHom (tfKerObj f) G where
  fn x := x.1
  map_zero := rfl
  map_add _ _ := rfl

private theorem tfKer_isKernel {G H : TFAbObj} (f : TFAbHom G H) :
    IsKernel tfPreCat f (tfKerIncl f) := by
  refine ⟨tfHom_ext (fun x => x.2), ?_⟩
  intro W g hfg
  have hgx : ∀ w, f.fn (g.fn w) = H.zero := fun w => congrArg (fun φ => φ.fn w) hfg
  refine ⟨⟨fun w => ⟨g.fn w, hgx w⟩, Subtype.ext g.map_zero,
    fun x y => Subtype.ext (g.map_add x y)⟩, tfHom_ext (fun _ => rfl), ?_⟩
  intro u hu
  exact tfHom_ext (fun w => Subtype.ext (congrArg (fun φ => φ.fn w) hu))

-- Cokernel (quotient by saturated image) in TFAb
private def satRel {G H : TFAbObj} (f : TFAbHom G H) (y₁ y₂ : H.Carrier) : Prop :=
  ∃ (n : Nat) (x : G.Carrier), n ≠ 0 ∧ natMul H.zero H.add n (H.add y₁ (H.neg y₂)) = f.fn x

private theorem satRel_refl {G H : TFAbObj} (f : TFAbHom G H) (y : H.Carrier) :
    satRel f y y :=
  ⟨1, G.zero, Nat.one_ne_zero, by simp only [natMul, H.add_neg, H.zero_add, f.map_zero]⟩

private theorem satRel_symm {G H : TFAbObj} (f : TFAbHom G H) {y₁ y₂ : H.Carrier}
    (h : satRel f y₁ y₂) : satRel f y₂ y₁ := by
  rcases h with ⟨n, x, hn, hnx⟩
  refine ⟨n, G.neg x, hn, ?_⟩
  have hsub : H.add y₂ (H.neg y₁) = H.neg (H.add y₁ (H.neg y₂)) := by
    rw [tf_neg_add_dist, tf_neg_neg, H.add_comm]
  rw [hsub, tf_natMul_neg, hnx, tfHom_map_neg]

private theorem satRel_trans {G H : TFAbObj} (f : TFAbHom G H) {y₁ y₂ y₃ : H.Carrier}
    (h1 : satRel f y₁ y₂) (h2 : satRel f y₂ y₃) : satRel f y₁ y₃ := by
  rcases h1 with ⟨n₁, x₁, hn₁, hnx₁⟩
  rcases h2 with ⟨n₂, x₂, hn₂, hnx₂⟩
  refine ⟨n₁ * n₂, G.add (natMul G.zero G.add n₂ x₁) (natMul G.zero G.add n₁ x₂),
    Nat.mul_ne_zero hn₁ hn₂, ?_⟩
  have hsplit : H.add y₁ (H.neg y₃) = H.add (H.add y₁ (H.neg y₂)) (H.add y₂ (H.neg y₃)) := by
    calc H.add y₁ (H.neg y₃)
        = H.add y₁ (H.add H.zero (H.neg y₃)) := by rw [H.zero_add]
      _ = H.add y₁ (H.add (H.add (H.neg y₂) y₂) (H.neg y₃)) := by rw [tf_neg_add]
      _ = H.add y₁ (H.add (H.neg y₂) (H.add y₂ (H.neg y₃))) := by rw [H.add_assoc]
      _ = H.add (H.add y₁ (H.neg y₂)) (H.add y₂ (H.neg y₃)) := (H.add_assoc _ _ _).symm
  rw [hsplit, tf_natMul_add, f.map_add, tfHom_map_natMul, tfHom_map_natMul]
  have hL : natMul H.zero H.add (n₁ * n₂) (H.add y₁ (H.neg y₂)) =
      natMul H.zero H.add n₂ (f.fn x₁) := by
    rw [Nat.mul_comm, tf_natMul_mul, hnx₁]
  have hR : natMul H.zero H.add (n₁ * n₂) (H.add y₂ (H.neg y₃)) =
      natMul H.zero H.add n₁ (f.fn x₂) := by
    rw [tf_natMul_mul, hnx₂]
  rw [hL, hR]

private theorem satRel_add {G H : TFAbObj} (f : TFAbHom G H)
    {a₁ a₂ b₁ b₂ : H.Carrier} (ha : satRel f a₁ a₂) (hb : satRel f b₁ b₂) :
    satRel f (H.add a₁ b₁) (H.add a₂ b₂) := by
  rcases ha with ⟨n₁, x₁, hn₁, hnx₁⟩
  rcases hb with ⟨n₂, x₂, hn₂, hnx₂⟩
  refine ⟨n₁ * n₂, G.add (natMul G.zero G.add n₂ x₁) (natMul G.zero G.add n₁ x₂),
    Nat.mul_ne_zero hn₁ hn₂, ?_⟩
  have hsplit : H.add (H.add a₁ b₁) (H.neg (H.add a₂ b₂)) =
      H.add (H.add a₁ (H.neg a₂)) (H.add b₁ (H.neg b₂)) := by
    rw [tf_neg_add_dist]
    calc H.add (H.add a₁ b₁) (H.add (H.neg a₂) (H.neg b₂))
        = H.add a₁ (H.add b₁ (H.add (H.neg a₂) (H.neg b₂))) := H.add_assoc _ _ _
      _ = H.add a₁ (H.add (H.add b₁ (H.neg a₂)) (H.neg b₂)) := by rw [H.add_assoc]
      _ = H.add a₁ (H.add (H.add (H.neg a₂) b₁) (H.neg b₂)) := by rw [H.add_comm b₁]
      _ = H.add a₁ (H.add (H.neg a₂) (H.add b₁ (H.neg b₂))) := by rw [H.add_assoc]
      _ = H.add (H.add a₁ (H.neg a₂)) (H.add b₁ (H.neg b₂)) := (H.add_assoc _ _ _).symm
  rw [hsplit, tf_natMul_add, f.map_add, tfHom_map_natMul, tfHom_map_natMul]
  have hL : natMul H.zero H.add (n₁ * n₂) (H.add a₁ (H.neg a₂)) =
      natMul H.zero H.add n₂ (f.fn x₁) := by
    rw [Nat.mul_comm, tf_natMul_mul, hnx₁]
  have hR : natMul H.zero H.add (n₁ * n₂) (H.add b₁ (H.neg b₂)) =
      natMul H.zero H.add n₁ (f.fn x₂) := by
    rw [tf_natMul_mul, hnx₂]
  rw [hL, hR]

private theorem satRel_neg {G H : TFAbObj} (f : TFAbHom G H) {y₁ y₂ : H.Carrier}
    (h : satRel f y₁ y₂) : satRel f (H.neg y₁) (H.neg y₂) := by
  rcases h with ⟨n, x, hn, hnx⟩
  refine ⟨n, G.neg x, hn, ?_⟩
  have hsub : H.add (H.neg y₁) (H.neg (H.neg y₂)) = H.neg (H.add y₁ (H.neg y₂)) := by
    rw [tf_neg_add_dist]
  rw [hsub, tf_natMul_neg, hnx, tfHom_map_neg]

private theorem satQuot_eq_iff {G H : TFAbObj} (f : TFAbHom G H) (y₁ y₂ : H.Carrier) :
    Quot.mk (satRel f) y₁ = Quot.mk (satRel f) y₂ ↔ satRel f y₁ y₂ := by
  constructor
  · intro heq
    let P : Quot (satRel f) → Prop :=
      Quot.lift (fun y => satRel f y₁ y)
        (fun a b hab => propext ⟨fun h => satRel_trans f h hab,
          fun h => satRel_trans f h (satRel_symm f hab)⟩)
    have hP : P (Quot.mk (satRel f) y₁) := satRel_refl f y₁
    rw [heq] at hP
    exact hP
  · exact Quot.sound

private def tfCokerAdd {G H : TFAbObj} (f : TFAbHom G H) :
    Quot (satRel f) → Quot (satRel f) → Quot (satRel f) :=
  Quot.lift₂ (fun y₁ y₂ => Quot.mk (satRel f) (H.add y₁ y₂))
    (fun y₁ _ _ h2 => Quot.sound (satRel_add f (satRel_refl f y₁) h2))
    (fun _ _ y₂ h1 => Quot.sound (satRel_add f h1 (satRel_refl f y₂)))

private theorem tfCoker_natMul {G H : TFAbObj} (f : TFAbHom G H) (n : Nat) (y : H.Carrier) :
    natMul (Quot.mk (satRel f) H.zero) (tfCokerAdd f) n (Quot.mk (satRel f) y) =
      Quot.mk (satRel f) (natMul H.zero H.add n y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natMul, ih]
    rfl

private def tfCokerObj {G H : TFAbObj} (f : TFAbHom G H) : TFAbObj where
  Carrier := Quot (satRel f)
  zero := Quot.mk (satRel f) H.zero
  add := tfCokerAdd f
  neg := Quot.lift (fun y => Quot.mk (satRel f) (H.neg y))
    (fun _ _ h => Quot.sound (satRel_neg f h))
  add_assoc x y z :=
    Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c =>
      congrArg (Quot.mk (satRel f)) (H.add_assoc a b c))))
  add_comm x y := Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => congrArg (Quot.mk (satRel f)) (H.add_comm a b)))
  zero_add x := Quot.inductionOn x (fun a => congrArg (Quot.mk (satRel f)) (H.zero_add a))
  add_neg x := Quot.inductionOn x (fun a => congrArg (Quot.mk (satRel f)) (H.add_neg a))
  torsion_free m x hm hmx :=
    Quot.inductionOn x (fun y hmy => by
      rw [tfCoker_natMul] at hmy
      rcases (satQuot_eq_iff f _ _).mp hmy with ⟨n, a, hn, hna⟩
      rw [tf_neg_zero, tf_add_zero, ← tf_natMul_mul] at hna
      apply Quot.sound
      refine ⟨n * m, a, Nat.mul_ne_zero hn hm, ?_⟩
      rw [tf_neg_zero, tf_add_zero]
      exact hna) hmx

private def tfCokerProj {G H : TFAbObj} (f : TFAbHom G H) : TFAbHom H (tfCokerObj f) where
  fn := Quot.mk (satRel f)
  map_zero := rfl
  map_add _ _ := rfl

private theorem tfCoker_isCokernel {G H : TFAbObj} (f : TFAbHom G H) :
    IsCokernel tfPreCat f (tfCokerProj f) := by
  refine ⟨tfHom_ext (fun a => Quot.sound ⟨1, a, Nat.one_ne_zero, by
    simp only [natMul, tf_neg_zero, tf_add_zero]⟩), ?_⟩
  intro W g hgf
  have hgfa : ∀ a, g.fn (f.fn a) = W.zero := fun a => congrArg (fun φ => φ.fn a) hgf
  have hresp : ∀ y₁ y₂, satRel f y₁ y₂ → g.fn y₁ = g.fn y₂ := by
    intro y₁ y₂ ⟨n, a, hn, hna⟩
    rw [← tf_sub_eq_zero_iff W]
    apply W.torsion_free n _ hn
    rw [← tfHom_map_neg, ← g.map_add, ← tfHom_map_natMul, hna, hgfa a]
  refine ⟨⟨Quot.lift g.fn hresp, g.map_zero,
    fun x y => Quot.inductionOn x (fun y₁ => Quot.inductionOn y (fun y₂ => g.map_add y₁ y₂))⟩,
    tfHom_ext (fun _ => rfl), ?_⟩
  intro u hu
  apply tfHom_ext
  intro x
  exact Quot.inductionOn x (fun y => congrArg (fun φ => φ.fn y) hu)

private theorem tfAddCat_isLeftAbelian : IsLeftAbelian tfAddCat := by
  refine ⟨fun f => ⟨tfKerObj f, tfKerIncl f, tfKer_isKernel f⟩,
          fun _ _ _ => ⟨tfCokerObj _, tfCokerProj _, tfCoker_isCokernel _⟩, ?_⟩
  intro (G : TFAbObj) (H : TFAbObj) (K : TFAbObj) (Z : TFAbObj)
    (f : TFAbHom G H) (k : TFAbHom K G) (g : TFAbHom G Z)
    (hk : IsKernel tfPreCat f k) (hg : IsCokernel tfPreCat k g)
    (h : TFAbHom Z H) (hhg : tfPreCat.comp h g = f)
  change IsMono tfPreCat h
  let k0 := tfKerIncl f
  let q0 := tfCokerProj k0
  have hk0 : IsKernel tfPreCat f k0 := tfKer_isKernel f
  have hq0 : IsCokernel tfPreCat k0 q0 := tfCoker_isCokernel k0
  rcases hk.2 k0 hk0.1 with ⟨α, hkα, _⟩
  rcases hk0.2 k hk.1 with ⟨β, hk0β, _⟩
  have hg_coker0 : IsCokernel tfPreCat k0 g := by
    refine ⟨by rw [← hkα, ← tfPreCat.assoc, hg.1, tfPreCat.zero_comp], ?_⟩
    intro W r hr0
    have hrk : tfPreCat.comp r k = tfPreCat.zero K W := by
      rw [← hk0β, ← tfPreCat.assoc, hr0, tfPreCat.zero_comp]
    exact hg.2 r hrk
  rcases hq0.2 g hg_coker0.1 with ⟨φ, hφq0, _⟩
  rcases hg_coker0.2 q0 hq0.1 with ⟨ψ, hψg, _⟩
  have hψφ : tfPreCat.comp ψ φ = tfPreCat.id (tfCokerObj k0) := by
    apply isCokernel_isEpi tfPreCat hq0
    rw [tfPreCat.assoc, hφq0, hψg, tfPreCat.id_comp]
  have hφψ : tfPreCat.comp φ ψ = tfPreCat.id Z := by
    apply isCokernel_isEpi tfPreCat hg_coker0
    rw [tfPreCat.assoc, hψg, hφq0, tfPreCat.id_comp]
  have hh0_mono : IsMono tfPreCat (tfPreCat.comp h φ) := by
    intro W u v huv
    apply tfHom_ext
    intro w
    have hEq : (tfPreCat.comp h φ).fn (u.fn w) = (tfPreCat.comp h φ).fn (v.fn w) :=
      congrArg (fun φ' => φ'.fn w) huv
    refine Quot.inductionOn (u.fn w) (fun x₁ => Quot.inductionOn (v.fn w) (fun x₂ h12 => ?_)) hEq
    have hf12 : f.fn x₁ = f.fn x₂ := by
      have hcomp : tfPreCat.comp (tfPreCat.comp h φ) q0 = f := by
        rw [tfPreCat.assoc, hφq0, hhg]
      have h1 : (tfPreCat.comp h φ).fn (q0.fn x₁) = f.fn x₁ := congrArg (fun φ' => φ'.fn x₁) hcomp
      have h2 : (tfPreCat.comp h φ).fn (q0.fn x₂) = f.fn x₂ := congrArg (fun φ' => φ'.fn x₂) hcomp
      rw [← h1, ← h2]
      exact h12
    have hdiff : f.fn (G.add x₁ (G.neg x₂)) = H.zero := by
      rw [f.map_add, tfHom_map_neg, hf12, H.add_neg]
    apply Quot.sound
    refine ⟨1, ⟨G.add x₁ (G.neg x₂), hdiff⟩, Nat.one_ne_zero, ?_⟩
    simp only [natMul, tf_add_zero]
    rfl
  have hh_eq : h = tfPreCat.comp (tfPreCat.comp h φ) ψ := by
    rw [tfPreCat.assoc, hφψ, tfPreCat.comp_id]
  rw [hh_eq]
  exact @isMono_comp tfPreCat _ _ _ _ _ hh0_mono (isIso_isMono tfPreCat ⟨φ, hφψ, hψφ⟩)

private theorem tfAddCat_isRightAbelian : IsRightAbelian tfAddCat := by
  refine ⟨fun f => ⟨tfCokerObj f, tfCokerProj f, tfCoker_isCokernel f⟩,
          fun _ _ _ => ⟨tfKerObj _, tfKerIncl _, tfKer_isKernel _⟩, ?_⟩
  intro (G : TFAbObj) (H : TFAbObj) (Q : TFAbObj) (Z : TFAbObj)
    (f : TFAbHom G H) (q : TFAbHom H Q) (m : TFAbHom Z H)
    (hq : IsCokernel tfPreCat f q) (hm : IsKernel tfPreCat q m)
    (h : TFAbHom G Z) (hmh : tfPreCat.comp m h = f)
  change IsEpi tfPreCat h
  let q0 := tfCokerProj f
  let m0 := tfKerIncl q0
  have hq0 : IsCokernel tfPreCat f q0 := tfCoker_isCokernel f
  have hm0 : IsKernel tfPreCat q0 m0 := tfKer_isKernel q0
  -- q and q0 are isomorphic cokernels of f, so m is also a kernel of q0
  rcases hq.2 q0 hq0.1 with ⟨α, hαq, _⟩
  rcases hq0.2 q hq.1 with ⟨β, hβq0, _⟩
  have hm_ker0 : IsKernel tfPreCat q0 m := by
    refine ⟨by rw [← hαq, tfPreCat.assoc, hm.1, tfPreCat.comp_zero], ?_⟩
    intro W r hr0
    have hrq : tfPreCat.comp q r = tfPreCat.zero W Q := by
      rw [← hβq0, tfPreCat.assoc, hr0, tfPreCat.comp_zero]
    exact hm.2 r hrq
  -- Thus m and m0 differ by an isomorphism φ : tfKerObj q0 → Z with m ∘ φ = m0
  rcases hm_ker0.2 m0 hm0.1 with ⟨φ, hmφ, _⟩
  rcases hm0.2 m hm_ker0.1 with ⟨ψ, hm0ψ, _⟩
  have hψφ : tfPreCat.comp ψ φ = tfPreCat.id (tfKerObj q0) := by
    apply isKernel_isMono tfPreCat hm0
    rw [← tfPreCat.assoc, hm0ψ, hmφ, tfPreCat.comp_id]
  have hφψ : tfPreCat.comp φ ψ = tfPreCat.id Z := by
    apply isKernel_isMono tfPreCat hm_ker0
    rw [← tfPreCat.assoc, hmφ, hm0ψ, tfPreCat.comp_id]
  -- Canonical factorization h0 = ψ ∘ h : G → tfKerObj q0 satisfies m0 ∘ h0 = f and is epi
  have hh0_epi : IsEpi tfPreCat (tfPreCat.comp ψ h) := by
    rw [isEpi_iff_zero]
    intro W v hvh0
    apply tfHom_ext
    intro y
    have hy0 : Quot.mk (satRel f) y.1 = Quot.mk (satRel f) H.zero := y.2
    rcases (satQuot_eq_iff f y.1 H.zero).mp hy0 with ⟨n, x, hn, hnx⟩
    rw [tf_neg_zero, tf_add_zero] at hnx
    have hny_eq : natMul (tfKerObj q0).zero (tfKerObj q0).add n y = (tfPreCat.comp ψ h).fn x := by
      apply Subtype.ext
      change (natMul (⟨H.zero, q0.map_zero⟩ : { y : H.Carrier // q0.fn y = (tfCokerObj f).zero })
        (fun a b => ⟨H.add a.1 b.1, by rw [q0.map_add, a.2, b.2, (tfCokerObj f).zero_add]⟩) n y).1 = _
      rw [tfKer_natMul q0 n y, hnx]
      have hm0h0 : tfPreCat.comp m0 (tfPreCat.comp ψ h) = f := by
        rw [← tfPreCat.assoc, hm0ψ, hmh]
      exact (congrArg (fun φ' => φ'.fn x) hm0h0).symm
    apply W.torsion_free n (v.fn y) hn
    rw [← tfHom_map_natMul, hny_eq]
    exact congrArg (fun φ' => φ'.fn x) hvh0
  -- Since h = φ ∘ (ψ ∘ h) and φ is iso, h is epi
  have hh_eq : h = tfPreCat.comp φ (tfPreCat.comp ψ h) := by
    rw [← tfPreCat.assoc, hφψ, tfPreCat.id_comp]
  rw [hh_eq]
  exact @isEpi_comp tfPreCat _ _ _ _ _ (isIso_isEpi tfPreCat ⟨ψ, hψφ, hφψ⟩) hh0_epi

private theorem tfAddCat_not_isAbelian : ¬ IsAbelian tfAddCat := by
  intro hAb
  have hBal : IsBalanced tfAddCat := isAbelian_isBalanced tfAddCat hAb
  let mul2 : TFAbHom tfIntObj tfIntObj := {
    fn := fun (x : Int) => x + x
    map_zero := rfl
    map_add := fun (x y : Int) => by
      change (x + y) + (x + y) = (x + x) + (y + y)
      omega
  }
  have hmono : IsMono tfPreCat mul2 := by
    intro W u v huv
    apply tfHom_ext
    intro w
    let a : Int := u.fn w
    let b : Int := v.fn w
    have h : a + a = b + b := congrArg (fun φ => φ.fn w) huv
    change a = b
    omega
  have hepi : IsEpi tfPreCat mul2 := by
    rw [isEpi_iff_zero]
    intro W v hv
    apply tfHom_ext
    intro (x : Int)
    apply W.torsion_free 2 (v.fn x) (by decide)
    have h2 : natMul W.zero W.add 2 (v.fn x) = v.fn (x + x) := by
      simp only [natMul, tf_add_zero]
      exact (v.map_add x x).symm
    rw [h2]
    exact congrArg (fun φ => φ.fn x) hv
  rcases hBal mul2 hmono hepi with ⟨g, _, hmul2g⟩
  let a : Int := g.fn (1 : Int)
  have h1 : a + a = 1 := congrArg (fun φ => φ.fn (1 : Int)) hmul2g
  omega

end OMA.P_mo_408113

theorem OMA.solution : type_of% @OMA.S_mo_408113.main :=
  ⟨OMA.P_mo_408113.characterization,
   ⟨OMA.P_mo_408113.fvAddCat, OMA.P_mo_408113.fvAddCat_isAbelian, OMA.P_mo_408113.fvAddCat_isNonTrivial⟩,
   ⟨OMA.P_mo_408113.tfAddCat, OMA.P_mo_408113.tfAddCat_isLeftAbelian, OMA.P_mo_408113.tfAddCat_isRightAbelian,
    OMA.P_mo_408113.tfAddCat_not_isAbelian⟩⟩
