import OMAStatements.S_mo_512737

open OMA.S_mo_512737

namespace OMA.P_mo_512737

/-! ### Part 1: Basic Groupoid Structure of Pi1 -/

lemma zzComp_nil_right {C : SmallCat} {X Y : C.Obj} (p : ZigZag C X Y) :
    zzComp p (ZigZag.nil X) = p := by
  induction p with
  | nil => rfl
  | fwd f p0 ih => simp [zzComp, ih]
  | bwd f p0 ih => simp [zzComp, ih]

lemma zzComp_assoc {C : SmallCat} {W X Y Z : C.Obj}
    (r : ZigZag C Y Z) (q : ZigZag C X Y) (p : ZigZag C W X) :
    zzComp (zzComp r q) p = zzComp r (zzComp q p) := by
  induction r with
  | nil => rfl
  | fwd f r0 ih => simp [zzComp, ih]
  | bwd f r0 ih => simp [zzComp, ih]

lemma pi1Rel_zzComp_left {C : SmallCat} {X Y Z : C.Obj}
    {q1 q2 : ZigZag C Y Z} (hq : Pi1Rel C q1 q2) (p : ZigZag C X Y) :
    Pi1Rel C (zzComp q1 p) (zzComp q2 p) := by
  induction hq with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => simpa [zzComp] using Pi1Rel.congrFwd f ih
  | congrBwd f _ ih => simpa [zzComp] using Pi1Rel.congrBwd f ih
  | id_elim r => simpa [zzComp] using Pi1Rel.id_elim (zzComp r p)
  | comp_law g f r => simpa [zzComp] using Pi1Rel.comp_law g f (zzComp r p)
  | invL f r => simpa [zzComp] using Pi1Rel.invL f (zzComp r p)
  | invR f r => simpa [zzComp] using Pi1Rel.invR f (zzComp r p)

lemma pi1Rel_zzComp_right {C : SmallCat} {X Y Z : C.Obj}
    (q : ZigZag C Y Z) {p1 p2 : ZigZag C X Y} (hp : Pi1Rel C p1 p2) :
    Pi1Rel C (zzComp q p1) (zzComp q p2) := by
  induction q with
  | nil => simpa [zzComp] using hp
  | fwd f q0 ih => simpa [zzComp] using Pi1Rel.congrFwd f ih
  | bwd f q0 ih => simpa [zzComp] using Pi1Rel.congrBwd f ih

lemma pi1Comp_assoc {C : SmallCat} {W X Y Z : C.Obj}
    (r : Pi1 C Y Z) (q : Pi1 C X Y) (p : Pi1 C W X) :
    pi1Comp (pi1Comp r q) p = pi1Comp r (pi1Comp q p) := by
  induction r using Quot.ind with
  | _ r' =>
    induction q using Quot.ind with
    | _ q' =>
      induction p using Quot.ind with
      | _ p' => exact Quot.sound (by rw [zzComp_assoc]; exact Pi1Rel.refl _)

lemma pi1Comp_id_left {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) :
    pi1Comp (pi1Id C Y) p = p := by
  induction p using Quot.ind with
  | _ p' => rfl

lemma pi1Comp_id_right {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) :
    pi1Comp p (pi1Id C X) = p := by
  induction p using Quot.ind with
  | _ p' => exact Quot.sound (by rw [zzComp_nil_right]; exact Pi1Rel.refl _)

lemma pi1OfHom_id (C : SmallCat) (X : C.Obj) :
    pi1OfHom (C.id X) = pi1Id C X :=
  Quot.sound (Pi1Rel.id_elim (ZigZag.nil X))

lemma pi1OfHom_comp {C : SmallCat} {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    pi1OfHom (C.comp g f) = pi1Comp (pi1OfHom g) (pi1OfHom f) :=
  Quot.sound (Pi1Rel.comp_law g f (ZigZag.nil X))

lemma pi1Rel_inv_left {C : SmallCat} {X Y : C.Obj} (p : ZigZag C X Y) :
    Pi1Rel C (zzComp (zzInv p) p) (ZigZag.nil X) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    dsimp [zzInv]
    rw [zzComp_assoc]
    dsimp [zzComp]
    exact Pi1Rel.trans (pi1Rel_zzComp_right (zzInv p0) (Pi1Rel.invL f p0)) ih
  | bwd f p0 ih =>
    dsimp [zzInv]
    rw [zzComp_assoc]
    dsimp [zzComp]
    exact Pi1Rel.trans (pi1Rel_zzComp_right (zzInv p0) (Pi1Rel.invR f p0)) ih

lemma pi1Rel_inv_right {C : SmallCat} {X Y : C.Obj} (p : ZigZag C X Y) :
    Pi1Rel C (zzComp p (zzInv p)) (ZigZag.nil Y) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    dsimp [zzInv, zzComp]
    rw [← zzComp_assoc]
    exact Pi1Rel.trans
      (Pi1Rel.congrFwd f (pi1Rel_zzComp_left ih (ZigZag.bwd f (ZigZag.nil _))))
      (Pi1Rel.invR f (ZigZag.nil _))
  | bwd f p0 ih =>
    dsimp [zzInv, zzComp]
    rw [← zzComp_assoc]
    exact Pi1Rel.trans
      (Pi1Rel.congrBwd f (pi1Rel_zzComp_left ih (ZigZag.fwd f (ZigZag.nil _))))
      (Pi1Rel.invL f (ZigZag.nil _))

lemma pi1Comp_inv_left {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) :
    pi1Comp (pi1Inv p) p = pi1Id C X := by
  induction p using Quot.ind with
  | _ p' => exact Quot.sound (pi1Rel_inv_left p')

lemma pi1Comp_inv_right {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) :
    pi1Comp p (pi1Inv p) = pi1Id C Y := by
  induction p using Quot.ind with
  | _ p' => exact Quot.sound (pi1Rel_inv_right p')

lemma pi1_eq_inv_of_comp_eq_id {C : SmallCat} {X Y : C.Obj}
    {p : Pi1 C X Y} {q : Pi1 C Y X} (h : pi1Comp q p = pi1Id C X) :
    q = pi1Inv p := by
  calc q = pi1Comp q (pi1Id C Y) := (pi1Comp_id_right q).symm
    _ = pi1Comp q (pi1Comp p (pi1Inv p)) := by rw [pi1Comp_inv_right]
    _ = pi1Comp (pi1Comp q p) (pi1Inv p) := (pi1Comp_assoc q p (pi1Inv p)).symm
    _ = pi1Comp (pi1Id C X) (pi1Inv p) := by rw [h]
    _ = pi1Inv p := pi1Comp_id_left (pi1Inv p)

lemma pi1Inv_id {C : SmallCat} (X : C.Obj) :
    pi1Inv (pi1Id C X) = pi1Id C X :=
  (pi1_eq_inv_of_comp_eq_id (pi1Comp_id_left (pi1Id C X))).symm

lemma pi1Inv_inv {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) :
    pi1Inv (pi1Inv p) = p :=
  (pi1_eq_inv_of_comp_eq_id (pi1Comp_inv_right p)).symm

lemma pi1Inv_comp {C : SmallCat} {X Y Z : C.Obj} (q : Pi1 C Y Z) (p : Pi1 C X Y) :
    pi1Inv (pi1Comp q p) = pi1Comp (pi1Inv p) (pi1Inv q) := by
  apply Eq.symm
  apply pi1_eq_inv_of_comp_eq_id
  calc pi1Comp (pi1Comp (pi1Inv p) (pi1Inv q)) (pi1Comp q p)
      = pi1Comp (pi1Inv p) (pi1Comp (pi1Inv q) (pi1Comp q p)) := pi1Comp_assoc _ _ _
    _ = pi1Comp (pi1Inv p) (pi1Comp (pi1Comp (pi1Inv q) q) p) := by rw [pi1Comp_assoc]
    _ = pi1Comp (pi1Inv p) (pi1Comp (pi1Id C Y) p) := by rw [pi1Comp_inv_left]
    _ = pi1Comp (pi1Inv p) p := by rw [pi1Comp_id_left]
    _ = pi1Id C X := pi1Comp_inv_left p

lemma pi1_comp_eq_id_comm {C : SmallCat} {X Y : C.Obj}
    {p : Pi1 C X Y} {q : Pi1 C Y X} (h : pi1Comp q p = pi1Id C X) :
    pi1Comp p q = pi1Id C Y := by
  have hq := pi1_eq_inv_of_comp_eq_id h
  rw [hq]
  exact pi1Comp_inv_right p

def pi1Cast {C : SmallCat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (p : Pi1 C A B) : Pi1 C A' B' :=
  hA ▸ hB ▸ p

lemma pi1Cast_ofHom {C : SmallCat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom A B) :
    pi1Cast hA hB (pi1OfHom f) = pi1OfHom (C.homCast hA hB f) := by
  cases hA; cases hB; rfl

lemma pi1Cast_id {C : SmallCat} {A A' : C.Obj} (hA : A = A') :
    pi1Cast hA hA (pi1Id C A) = pi1Id C A' := by
  cases hA; rfl

lemma pi1Cast_comp {C : SmallCat} {A B D A' B' D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (q : Pi1 C B D) (p : Pi1 C A B) :
    pi1Cast hA hD (pi1Comp q p) = pi1Comp (pi1Cast hB hD q) (pi1Cast hA hB p) := by
  cases hA; cases hB; cases hD; rfl

lemma pi1Cast_inv {C : SmallCat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (p : Pi1 C A B) :
    pi1Cast hB hA (pi1Inv p) = pi1Inv (pi1Cast hA hB p) := by
  cases hA; cases hB; rfl

/-! ### Part 2: Monoidal Structure on Pi1 and Eckmann-Hilton -/

def zzTensorLeft (C : StrictMonCat) (X : C.Obj) {Y Z : C.Obj}
    (q : ZigZag C.toSmallCat Y Z) : ZigZag C.toSmallCat (C.tensorObj X Y) (C.tensorObj X Z) :=
  match q with
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f q0 => ZigZag.fwd (C.tensorHom (C.id X) f) (zzTensorLeft C X q0)
  | ZigZag.bwd f q0 => ZigZag.bwd (C.tensorHom (C.id X) f) (zzTensorLeft C X q0)

def zzTensorRight (C : StrictMonCat) (Y : C.Obj) {X Z : C.Obj}
    (p : ZigZag C.toSmallCat X Z) : ZigZag C.toSmallCat (C.tensorObj X Y) (C.tensorObj Z Y) :=
  match p with
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f p0 => ZigZag.fwd (C.tensorHom f (C.id Y)) (zzTensorRight C Y p0)
  | ZigZag.bwd f p0 => ZigZag.bwd (C.tensorHom f (C.id Y)) (zzTensorRight C Y p0)

lemma zzTensorLeft_respects {C : StrictMonCat} (X : C.Obj) {Y Z : C.Obj}
    {q1 q2 : ZigZag C.toSmallCat Y Z} (hq : Pi1Rel C.toSmallCat q1 q2) :
    Pi1Rel C.toSmallCat (zzTensorLeft C X q1) (zzTensorLeft C X q2) := by
  induction hq with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => simpa [zzTensorLeft] using Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => simpa [zzTensorLeft] using Pi1Rel.congrBwd _ ih
  | id_elim r =>
    dsimp [zzTensorLeft]
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    dsimp [zzTensorLeft]
    have hc : C.tensorHom (C.id X) (C.comp g f) =
        C.comp (C.tensorHom (C.id X) g) (C.tensorHom (C.id X) f) := by
      rw [← C.tensor_comp, C.id_comp]
    rw [hc]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => simpa [zzTensorLeft] using Pi1Rel.invL _ _
  | invR f r => simpa [zzTensorLeft] using Pi1Rel.invR _ _

lemma zzTensorRight_respects {C : StrictMonCat} (Y : C.Obj) {X Z : C.Obj}
    {p1 p2 : ZigZag C.toSmallCat X Z} (hp : Pi1Rel C.toSmallCat p1 p2) :
    Pi1Rel C.toSmallCat (zzTensorRight C Y p1) (zzTensorRight C Y p2) := by
  induction hp with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => simpa [zzTensorRight] using Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => simpa [zzTensorRight] using Pi1Rel.congrBwd _ ih
  | id_elim r =>
    dsimp [zzTensorRight]
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    dsimp [zzTensorRight]
    have hc : C.tensorHom (C.comp g f) (C.id Y) =
        C.comp (C.tensorHom g (C.id Y)) (C.tensorHom f (C.id Y)) := by
      rw [← C.tensor_comp, C.id_comp]
    rw [hc]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => simpa [zzTensorRight] using Pi1Rel.invL _ _
  | invR f r => simpa [zzTensorRight] using Pi1Rel.invR _ _

def pi1TensorLeft (C : StrictMonCat) (X : C.Obj) {Y Z : C.Obj}
    (q : Pi1 C.toSmallCat Y Z) : Pi1 C.toSmallCat (C.tensorObj X Y) (C.tensorObj X Z) :=
  Quot.lift (fun q' => Quot.mk _ (zzTensorLeft C X q'))
    (fun _ _ hq => Quot.sound (zzTensorLeft_respects X hq)) q

def pi1TensorRight (C : StrictMonCat) (Y : C.Obj) {X Z : C.Obj}
    (p : Pi1 C.toSmallCat X Z) : Pi1 C.toSmallCat (C.tensorObj X Y) (C.tensorObj Z Y) :=
  Quot.lift (fun p' => Quot.mk _ (zzTensorRight C Y p'))
    (fun _ _ hp => Quot.sound (zzTensorRight_respects Y hp)) p

lemma pi1TensorLeft_comp (C : StrictMonCat) (X : C.Obj) {A B D : C.Obj}
    (q2 : Pi1 C.toSmallCat B D) (q1 : Pi1 C.toSmallCat A B) :
    pi1TensorLeft C X (pi1Comp q2 q1) =
      pi1Comp (pi1TensorLeft C X q2) (pi1TensorLeft C X q1) := by
  induction q2 using Quot.ind with
  | _ q2' =>
    induction q1 using Quot.ind with
    | _ q1' =>
      apply Quot.sound
      induction q2' with
      | nil => simpa [zzComp, zzTensorLeft] using Pi1Rel.refl _
      | fwd f q0 ih => simpa [zzComp, zzTensorLeft] using Pi1Rel.congrFwd _ ih
      | bwd f q0 ih => simpa [zzComp, zzTensorLeft] using Pi1Rel.congrBwd _ ih

lemma pi1TensorRight_comp (C : StrictMonCat) (Y : C.Obj) {A B D : C.Obj}
    (p2 : Pi1 C.toSmallCat B D) (p1 : Pi1 C.toSmallCat A B) :
    pi1TensorRight C Y (pi1Comp p2 p1) =
      pi1Comp (pi1TensorRight C Y p2) (pi1TensorRight C Y p1) := by
  induction p2 using Quot.ind with
  | _ p2' =>
    induction p1 using Quot.ind with
    | _ p1' =>
      apply Quot.sound
      induction p2' with
      | nil => simpa [zzComp, zzTensorRight] using Pi1Rel.refl _
      | fwd f p0 ih => simpa [zzComp, zzTensorRight] using Pi1Rel.congrFwd _ ih
      | bwd f p0 ih => simpa [zzComp, zzTensorRight] using Pi1Rel.congrBwd _ ih

lemma pi1_eq_id_of_idem {C : SmallCat} {A : C.Obj} (e : Pi1 C A A)
    (he : pi1Comp e e = e) : e = pi1Id C A := by
  calc e = pi1Comp (pi1Id C A) e := (pi1Comp_id_left e).symm
    _ = pi1Comp (pi1Comp (pi1Inv e) e) e := by rw [pi1Comp_inv_left]
    _ = pi1Comp (pi1Inv e) (pi1Comp e e) := pi1Comp_assoc _ _ _
    _ = pi1Comp (pi1Inv e) e := by rw [he]
    _ = pi1Id C A := pi1Comp_inv_left e

lemma pi1TensorLeft_id (C : StrictMonCat) (X Y : C.Obj) :
    pi1TensorLeft C X (pi1Id C.toSmallCat Y) = pi1Id C.toSmallCat (C.tensorObj X Y) := by
  apply pi1_eq_id_of_idem
  rw [← pi1TensorLeft_comp, pi1Comp_id_left]

lemma pi1TensorRight_id (C : StrictMonCat) (Y X : C.Obj) :
    pi1TensorRight C Y (pi1Id C.toSmallCat X) = pi1Id C.toSmallCat (C.tensorObj X Y) := by
  apply pi1_eq_id_of_idem
  rw [← pi1TensorRight_comp, pi1Comp_id_left]

lemma pi1TensorLeft_inv (C : StrictMonCat) (X : C.Obj) {A B : C.Obj}
    (q : Pi1 C.toSmallCat A B) :
    pi1TensorLeft C X (pi1Inv q) = pi1Inv (pi1TensorLeft C X q) := by
  apply pi1_eq_inv_of_comp_eq_id
  rw [← pi1TensorLeft_comp, pi1Comp_inv_left]
  exact pi1TensorLeft_id C X A

lemma pi1TensorRight_inv (C : StrictMonCat) (Y : C.Obj) {A B : C.Obj}
    (p : Pi1 C.toSmallCat A B) :
    pi1TensorRight C Y (pi1Inv p) = pi1Inv (pi1TensorRight C Y p) := by
  apply pi1_eq_inv_of_comp_eq_id
  rw [← pi1TensorRight_comp, pi1Comp_inv_left]
  exact pi1TensorRight_id C Y A

def pi1Tensor {C : StrictMonCat} {A B D E : C.Obj}
    (p : Pi1 C.toSmallCat A B) (q : Pi1 C.toSmallCat D E) :
    Pi1 C.toSmallCat (C.tensorObj A D) (C.tensorObj B E) :=
  pi1Comp (pi1TensorLeft C B q) (pi1TensorRight C D p)

lemma pi1TensorLeft_ofHom {C : StrictMonCat} (X : C.Obj) {Y Z : C.Obj} (f : C.Hom Y Z) :
    pi1TensorLeft C X (pi1OfHom f) = pi1OfHom (C.tensorHom (C.id X) f) := rfl

lemma pi1TensorRight_ofHom {C : StrictMonCat} (Y : C.Obj) {X Z : C.Obj} (f : C.Hom X Z) :
    pi1TensorRight C Y (pi1OfHom f) = pi1OfHom (C.tensorHom f (C.id Y)) := rfl

lemma pi1Tensor_swap_hom_hom {C : StrictMonCat} {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) :
    pi1Comp (pi1TensorLeft C B (pi1OfHom g)) (pi1TensorRight C D (pi1OfHom f)) =
      pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorLeft C A (pi1OfHom g)) := by
  rw [pi1TensorLeft_ofHom, pi1TensorRight_ofHom, pi1TensorRight_ofHom, pi1TensorLeft_ofHom]
  rw [← pi1OfHom_comp, ← pi1OfHom_comp, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]

def pi1OfZZ {C : SmallCat} {X Y : C.Obj} (p : ZigZag C X Y) : Pi1 C X Y :=
  Quot.mk _ p

lemma pi1OfZZ_fwd {C : SmallCat} {X Y Z : C.Obj} (f : C.Hom Y Z) (p : ZigZag C X Y) :
    pi1OfZZ (ZigZag.fwd f p) = pi1Comp (pi1OfHom f) (pi1OfZZ p) := by
  apply Quot.sound; simp [zzComp, zzOfHom]; exact Pi1Rel.refl _

lemma pi1OfZZ_bwd {C : SmallCat} {X Y Z : C.Obj} (f : C.Hom Z Y) (p : ZigZag C X Y) :
    pi1OfZZ (ZigZag.bwd f p) = pi1Comp (pi1Inv (pi1OfHom f)) (pi1OfZZ p) := by
  apply Quot.sound; simp [zzInv, zzComp, zzOfHom]; exact Pi1Rel.refl _

lemma pi1Tensor_swap_hom_zz {C : StrictMonCat} {A B D E : C.Obj}
    (f : C.Hom A B) (q : ZigZag C.toSmallCat D E) :
    pi1Comp (pi1TensorLeft C B (pi1OfZZ q)) (pi1TensorRight C D (pi1OfHom f)) =
      pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorLeft C A (pi1OfZZ q)) := by
  induction q with
  | nil =>
    change pi1Comp (pi1TensorLeft C B (pi1Id C.toSmallCat D)) (pi1TensorRight C D (pi1OfHom f)) =
      pi1Comp (pi1TensorRight C D (pi1OfHom f)) (pi1TensorLeft C A (pi1Id C.toSmallCat D))
    rw [pi1TensorLeft_id, pi1TensorLeft_id, pi1Comp_id_left, pi1Comp_id_right]
  | fwd g q0 ih =>
    rw [pi1OfZZ_fwd, pi1TensorLeft_comp, pi1TensorLeft_comp]
    calc pi1Comp (pi1Comp (pi1TensorLeft C B (pi1OfHom g)) (pi1TensorLeft C B (pi1OfZZ q0)))
          (pi1TensorRight C D (pi1OfHom f))
        = pi1Comp (pi1TensorLeft C B (pi1OfHom g))
            (pi1Comp (pi1TensorLeft C B (pi1OfZZ q0)) (pi1TensorRight C D (pi1OfHom f))) :=
          pi1Comp_assoc _ _ _
      _ = pi1Comp (pi1TensorLeft C B (pi1OfHom g))
            (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1OfZZ q0))) := by
          rw [ih]
      _ = pi1Comp (pi1Comp (pi1TensorLeft C B (pi1OfHom g)) (pi1TensorRight C _ (pi1OfHom f)))
            (pi1TensorLeft C A (pi1OfZZ q0)) := (pi1Comp_assoc _ _ _).symm
      _ = pi1Comp (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1OfHom g)))
            (pi1TensorLeft C A (pi1OfZZ q0)) := by
          rw [pi1Tensor_swap_hom_hom]
      _ = pi1Comp (pi1TensorRight C _ (pi1OfHom f))
            (pi1Comp (pi1TensorLeft C A (pi1OfHom g)) (pi1TensorLeft C A (pi1OfZZ q0))) :=
          pi1Comp_assoc _ _ _
  | bwd g q0 ih =>
    have hswap_inv :
        pi1Comp (pi1TensorLeft C B (pi1Inv (pi1OfHom g))) (pi1TensorRight C _ (pi1OfHom f)) =
          pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1Inv (pi1OfHom g))) := by
      rw [pi1TensorLeft_inv, pi1TensorLeft_inv]
      have hg := pi1Tensor_swap_hom_hom f g
      calc pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g))) (pi1TensorRight C _ (pi1OfHom f))
          = pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g)))
              (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1Id C.toSmallCat _)) := by
            rw [pi1Comp_id_right]
        _ = pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g)))
              (pi1Comp (pi1TensorRight C _ (pi1OfHom f))
                (pi1Comp (pi1TensorLeft C A (pi1OfHom g)) (pi1Inv (pi1TensorLeft C A (pi1OfHom g))))) := by
            rw [pi1Comp_inv_right]
        _ = pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g)))
              (pi1Comp (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1OfHom g)))
                (pi1Inv (pi1TensorLeft C A (pi1OfHom g)))) :=
            congrArg (pi1Comp _) (pi1Comp_assoc _ _ _).symm
        _ = pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g)))
              (pi1Comp (pi1Comp (pi1TensorLeft C B (pi1OfHom g)) (pi1TensorRight C _ (pi1OfHom f)))
                (pi1Inv (pi1TensorLeft C A (pi1OfHom g)))) := by
            rw [hg]
        _ = pi1Comp (pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g)))
              (pi1Comp (pi1TensorLeft C B (pi1OfHom g)) (pi1TensorRight C _ (pi1OfHom f))))
              (pi1Inv (pi1TensorLeft C A (pi1OfHom g))) := (pi1Comp_assoc _ _ _).symm
        _ = pi1Comp (pi1Comp (pi1Comp (pi1Inv (pi1TensorLeft C B (pi1OfHom g))) (pi1TensorLeft C B (pi1OfHom g)))
              (pi1TensorRight C _ (pi1OfHom f)))
              (pi1Inv (pi1TensorLeft C A (pi1OfHom g))) :=
            congrArg (fun x => pi1Comp x _) (pi1Comp_assoc _ _ _).symm
        _ = pi1Comp (pi1TensorRight C _ (pi1OfHom f))
              (pi1Inv (pi1TensorLeft C A (pi1OfHom g))) := by
            rw [pi1Comp_inv_left, pi1Comp_id_left]
    rw [pi1OfZZ_bwd, pi1TensorLeft_comp, pi1TensorLeft_comp]
    calc pi1Comp (pi1Comp (pi1TensorLeft C B (pi1Inv (pi1OfHom g))) (pi1TensorLeft C B (pi1OfZZ q0)))
          (pi1TensorRight C D (pi1OfHom f))
        = pi1Comp (pi1TensorLeft C B (pi1Inv (pi1OfHom g)))
            (pi1Comp (pi1TensorLeft C B (pi1OfZZ q0)) (pi1TensorRight C D (pi1OfHom f))) :=
          pi1Comp_assoc _ _ _
      _ = pi1Comp (pi1TensorLeft C B (pi1Inv (pi1OfHom g)))
            (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1OfZZ q0))) := by
          rw [ih]
      _ = pi1Comp (pi1Comp (pi1TensorLeft C B (pi1Inv (pi1OfHom g))) (pi1TensorRight C _ (pi1OfHom f)))
            (pi1TensorLeft C A (pi1OfZZ q0)) := (pi1Comp_assoc _ _ _).symm
      _ = pi1Comp (pi1Comp (pi1TensorRight C _ (pi1OfHom f)) (pi1TensorLeft C A (pi1Inv (pi1OfHom g))))
            (pi1TensorLeft C A (pi1OfZZ q0)) := by
          rw [hswap_inv]
      _ = pi1Comp (pi1TensorRight C _ (pi1OfHom f))
            (pi1Comp (pi1TensorLeft C A (pi1Inv (pi1OfHom g))) (pi1TensorLeft C A (pi1OfZZ q0))) :=
          pi1Comp_assoc _ _ _

lemma pi1Tensor_swap_hom {C : StrictMonCat} {A B D E : C.Obj}
    (f : C.Hom A B) (q : Pi1 C.toSmallCat D E) :
    pi1Comp (pi1TensorLeft C B q) (pi1TensorRight C D (pi1OfHom f)) =
      pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorLeft C A q) := by
  induction q using Quot.ind with
  | _ q' => exact pi1Tensor_swap_hom_zz f q'

lemma pi1Tensor_swap_zz {C : StrictMonCat} {A B D E : C.Obj}
    (p' : ZigZag C.toSmallCat A B) (q : Pi1 C.toSmallCat D E) :
    pi1Comp (pi1TensorLeft C B q) (pi1TensorRight C D (pi1OfZZ p')) =
      pi1Comp (pi1TensorRight C E (pi1OfZZ p')) (pi1TensorLeft C A q) := by
  induction p' with
  | nil =>
    change pi1Comp (pi1TensorLeft C A q) (pi1TensorRight C D (pi1Id C.toSmallCat A)) =
      pi1Comp (pi1TensorRight C E (pi1Id C.toSmallCat A)) (pi1TensorLeft C A q)
    rw [pi1TensorRight_id, pi1TensorRight_id, pi1Comp_id_left, pi1Comp_id_right]
  | fwd f p0 ih =>
    rw [pi1OfZZ_fwd, pi1TensorRight_comp, pi1TensorRight_comp]
    calc pi1Comp (pi1TensorLeft C _ q)
          (pi1Comp (pi1TensorRight C D (pi1OfHom f)) (pi1TensorRight C D (pi1OfZZ p0)))
        = pi1Comp (pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1OfHom f)))
            (pi1TensorRight C D (pi1OfZZ p0)) := (pi1Comp_assoc _ _ _).symm
      _ = pi1Comp (pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorLeft C _ q))
            (pi1TensorRight C D (pi1OfZZ p0)) := by rw [pi1Tensor_swap_hom]
      _ = pi1Comp (pi1TensorRight C E (pi1OfHom f))
            (pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1OfZZ p0))) :=
          pi1Comp_assoc _ _ _
      _ = pi1Comp (pi1TensorRight C E (pi1OfHom f))
            (pi1Comp (pi1TensorRight C E (pi1OfZZ p0)) (pi1TensorLeft C A q)) := by
          rw [ih]
      _ = pi1Comp (pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorRight C E (pi1OfZZ p0)))
            (pi1TensorLeft C A q) := (pi1Comp_assoc _ _ _).symm
  | bwd f p0 ih =>
    have hswap_inv :
        pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1Inv (pi1OfHom f))) =
          pi1Comp (pi1TensorRight C E (pi1Inv (pi1OfHom f))) (pi1TensorLeft C _ q) := by
      rw [pi1TensorRight_inv, pi1TensorRight_inv]
      have hf := pi1Tensor_swap_hom f q
      calc pi1Comp (pi1TensorLeft C _ q) (pi1Inv (pi1TensorRight C D (pi1OfHom f)))
          = pi1Comp (pi1Id C.toSmallCat _)
              (pi1Comp (pi1TensorLeft C _ q) (pi1Inv (pi1TensorRight C D (pi1OfHom f)))) :=
            (pi1Comp_id_left _).symm
        _ = pi1Comp (pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f))) (pi1TensorRight C E (pi1OfHom f)))
              (pi1Comp (pi1TensorLeft C _ q) (pi1Inv (pi1TensorRight C D (pi1OfHom f)))) := by
            rw [pi1Comp_inv_left]
        _ = pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f)))
              (pi1Comp (pi1TensorRight C E (pi1OfHom f))
                (pi1Comp (pi1TensorLeft C _ q) (pi1Inv (pi1TensorRight C D (pi1OfHom f))))) :=
            pi1Comp_assoc _ _ _
        _ = pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f)))
              (pi1Comp (pi1Comp (pi1TensorRight C E (pi1OfHom f)) (pi1TensorLeft C _ q))
                (pi1Inv (pi1TensorRight C D (pi1OfHom f)))) := by
            congr 1; exact (pi1Comp_assoc _ _ _).symm
        _ = pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f)))
              (pi1Comp (pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1OfHom f)))
                (pi1Inv (pi1TensorRight C D (pi1OfHom f)))) := by
            rw [← hf]
        _ = pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f)))
              (pi1Comp (pi1TensorLeft C _ q)
                (pi1Comp (pi1TensorRight C D (pi1OfHom f)) (pi1Inv (pi1TensorRight C D (pi1OfHom f))))) := by
            rw [pi1Comp_assoc]
        _ = pi1Comp (pi1Inv (pi1TensorRight C E (pi1OfHom f))) (pi1TensorLeft C _ q) := by
            rw [pi1Comp_inv_right, pi1Comp_id_right]
    rw [pi1OfZZ_bwd, pi1TensorRight_comp, pi1TensorRight_comp]
    calc pi1Comp (pi1TensorLeft C _ q)
          (pi1Comp (pi1TensorRight C D (pi1Inv (pi1OfHom f))) (pi1TensorRight C D (pi1OfZZ p0)))
        = pi1Comp (pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1Inv (pi1OfHom f))))
            (pi1TensorRight C D (pi1OfZZ p0)) := (pi1Comp_assoc _ _ _).symm
      _ = pi1Comp (pi1Comp (pi1TensorRight C E (pi1Inv (pi1OfHom f))) (pi1TensorLeft C _ q))
            (pi1TensorRight C D (pi1OfZZ p0)) := by rw [hswap_inv]
      _ = pi1Comp (pi1TensorRight C E (pi1Inv (pi1OfHom f)))
            (pi1Comp (pi1TensorLeft C _ q) (pi1TensorRight C D (pi1OfZZ p0))) :=
          pi1Comp_assoc _ _ _
      _ = pi1Comp (pi1TensorRight C E (pi1Inv (pi1OfHom f)))
            (pi1Comp (pi1TensorRight C E (pi1OfZZ p0)) (pi1TensorLeft C A q)) := by
          rw [ih]
      _ = pi1Comp (pi1Comp (pi1TensorRight C E (pi1Inv (pi1OfHom f))) (pi1TensorRight C E (pi1OfZZ p0)))
            (pi1TensorLeft C A q) := (pi1Comp_assoc _ _ _).symm

lemma pi1Tensor_swap {C : StrictMonCat} {A B D E : C.Obj}
    (p : Pi1 C.toSmallCat A B) (q : Pi1 C.toSmallCat D E) :
    pi1Comp (pi1TensorLeft C B q) (pi1TensorRight C D p) =
      pi1Comp (pi1TensorRight C E p) (pi1TensorLeft C A q) := by
  induction p using Quot.ind with
  | _ p' => exact pi1Tensor_swap_zz p' q

lemma pi1Tensor_comp {C : StrictMonCat} {A B D E F G : C.Obj}
    (p2 : Pi1 C.toSmallCat B D) (p1 : Pi1 C.toSmallCat A B)
    (q2 : Pi1 C.toSmallCat F G) (q1 : Pi1 C.toSmallCat E F) :
    pi1Tensor (pi1Comp p2 p1) (pi1Comp q2 q1) =
      pi1Comp (pi1Tensor p2 q2) (pi1Tensor p1 q1) := by
  dsimp [pi1Tensor]
  rw [pi1TensorLeft_comp, pi1TensorRight_comp]
  calc pi1Comp (pi1Comp (pi1TensorLeft C D q2) (pi1TensorLeft C D q1))
        (pi1Comp (pi1TensorRight C E p2) (pi1TensorRight C E p1))
      = pi1Comp (pi1TensorLeft C D q2)
          (pi1Comp (pi1Comp (pi1TensorLeft C D q1) (pi1TensorRight C E p2))
            (pi1TensorRight C E p1)) := by rw [pi1Comp_assoc, pi1Comp_assoc]
    _ = pi1Comp (pi1TensorLeft C D q2)
          (pi1Comp (pi1Comp (pi1TensorRight C F p2) (pi1TensorLeft C B q1))
            (pi1TensorRight C E p1)) := by rw [← pi1Tensor_swap]
    _ = pi1Comp (pi1Comp (pi1TensorLeft C D q2) (pi1TensorRight C F p2))
          (pi1Comp (pi1TensorLeft C B q1) (pi1TensorRight C E p1)) := by
        rw [pi1Comp_assoc, pi1Comp_assoc]

lemma pi1Tensor_id {C : StrictMonCat} (A D : C.Obj) :
    pi1Tensor (pi1Id C.toSmallCat A) (pi1Id C.toSmallCat D) =
      pi1Id C.toSmallCat (C.tensorObj A D) := by
  dsimp [pi1Tensor]
  rw [pi1TensorLeft_id, pi1TensorRight_id, pi1Comp_id_left]

lemma pi1Tensor_inv {C : StrictMonCat} {A B D E : C.Obj}
    (p : Pi1 C.toSmallCat A B) (q : Pi1 C.toSmallCat D E) :
    pi1Tensor (pi1Inv p) (pi1Inv q) = pi1Inv (pi1Tensor p q) := by
  apply pi1_eq_inv_of_comp_eq_id
  rw [← pi1Tensor_comp, pi1Comp_inv_left, pi1Comp_inv_left, pi1Tensor_id]

lemma pi1Tensor_ofHom {C : StrictMonCat} {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) :
    pi1Tensor (pi1OfHom f) (pi1OfHom g) = pi1OfHom (C.tensorHom f g) := by
  dsimp [pi1Tensor]
  rw [pi1TensorLeft_ofHom, pi1TensorRight_ofHom, ← pi1OfHom_comp, ← C.tensor_comp, C.id_comp, C.comp_id]

lemma pi1Cast_unit_tensor_zz {C : StrictMonCat} {A B : C.Obj} (p' : ZigZag C.toSmallCat A B) :
    pi1Cast (C.unit_tensor A) (C.unit_tensor B)
      (pi1TensorLeft C C.unit (pi1OfZZ p')) = pi1OfZZ p' := by
  induction p' with
  | nil =>
    change pi1Cast (C.unit_tensor A) (C.unit_tensor A)
      (pi1TensorLeft C C.unit (pi1Id C.toSmallCat A)) = pi1Id C.toSmallCat A
    rw [pi1TensorLeft_id, pi1Cast_id]
  | fwd f p0 ih =>
    rw [pi1OfZZ_fwd, pi1TensorLeft_comp, pi1Cast_comp (C.unit_tensor A) (C.unit_tensor _) (C.unit_tensor _)]
    rw [ih]
    have hf : pi1Cast (C.unit_tensor _) (C.unit_tensor _) (pi1TensorLeft C C.unit (pi1OfHom f)) =
        pi1OfHom f := by
      rw [pi1TensorLeft_ofHom, pi1Cast_ofHom, C.unit_tensor_hom]
    rw [hf]
  | bwd f p0 ih =>
    rw [pi1OfZZ_bwd, pi1TensorLeft_comp, pi1Cast_comp (C.unit_tensor A) (C.unit_tensor _) (C.unit_tensor _)]
    rw [ih]
    have hf : pi1Cast (C.unit_tensor _) (C.unit_tensor _)
        (pi1TensorLeft C C.unit (pi1Inv (pi1OfHom f))) = pi1Inv (pi1OfHom f) := by
      rw [pi1TensorLeft_inv, pi1Cast_inv]
      congr 1
      rw [pi1TensorLeft_ofHom, pi1Cast_ofHom, C.unit_tensor_hom]
    rw [hf]

lemma pi1Cast_unit_tensor {C : StrictMonCat} {A B : C.Obj} (p : Pi1 C.toSmallCat A B) :
    pi1Cast (C.unit_tensor A) (C.unit_tensor B) (pi1Tensor (pi1Id C.toSmallCat C.unit) p) = p := by
  dsimp [pi1Tensor]
  rw [pi1TensorRight_id, pi1Comp_id_right]
  induction p using Quot.ind with
  | _ p' => exact pi1Cast_unit_tensor_zz p'

lemma pi1Cast_tensor_unit_zz {C : StrictMonCat} {A B : C.Obj} (p' : ZigZag C.toSmallCat A B) :
    pi1Cast (C.tensor_unit A) (C.tensor_unit B)
      (pi1TensorRight C C.unit (pi1OfZZ p')) = pi1OfZZ p' := by
  induction p' with
  | nil =>
    change pi1Cast (C.tensor_unit A) (C.tensor_unit A)
      (pi1TensorRight C C.unit (pi1Id C.toSmallCat A)) = pi1Id C.toSmallCat A
    rw [pi1TensorRight_id, pi1Cast_id]
  | fwd f p0 ih =>
    rw [pi1OfZZ_fwd, pi1TensorRight_comp, pi1Cast_comp (C.tensor_unit A) (C.tensor_unit _) (C.tensor_unit _)]
    rw [ih]
    have hf : pi1Cast (C.tensor_unit _) (C.tensor_unit _) (pi1TensorRight C C.unit (pi1OfHom f)) =
        pi1OfHom f := by
      rw [pi1TensorRight_ofHom, pi1Cast_ofHom, C.tensor_unit_hom]
    rw [hf]
  | bwd f p0 ih =>
    rw [pi1OfZZ_bwd, pi1TensorRight_comp, pi1Cast_comp (C.tensor_unit A) (C.tensor_unit _) (C.tensor_unit _)]
    rw [ih]
    have hf : pi1Cast (C.tensor_unit _) (C.tensor_unit _)
        (pi1TensorRight C C.unit (pi1Inv (pi1OfHom f))) = pi1Inv (pi1OfHom f) := by
      rw [pi1TensorRight_inv, pi1Cast_inv]
      congr 1
      rw [pi1TensorRight_ofHom, pi1Cast_ofHom, C.tensor_unit_hom]
    rw [hf]

lemma pi1Cast_tensor_unit {C : StrictMonCat} {A B : C.Obj} (p : Pi1 C.toSmallCat A B) :
    pi1Cast (C.tensor_unit A) (C.tensor_unit B) (pi1Tensor p (pi1Id C.toSmallCat C.unit)) = p := by
  dsimp [pi1Tensor]
  rw [pi1TensorLeft_id, pi1Comp_id_left]
  induction p using Quot.ind with
  | _ p' => exact pi1Cast_tensor_unit_zz p'

lemma pi1_unit_comp_eq_tensor (C : StrictMonCat)
    (α β : Pi1 C.toSmallCat C.unit C.unit) :
    pi1Comp α β =
      pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α β) := by
  let e := pi1Id C.toSmallCat C.unit
  have h1 : pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α e) = α :=
    pi1Cast_tensor_unit α
  have h2 : pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor e β) = β :=
    pi1Cast_unit_tensor β
  calc pi1Comp α β
      = pi1Comp
          (pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α e))
          (pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor e β)) := by
        rw [h1, h2]
    _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
          (pi1Comp (pi1Tensor α e) (pi1Tensor e β)) :=
        (pi1Cast_comp (C.unit_tensor C.unit) (C.unit_tensor C.unit) (C.unit_tensor C.unit) _ _).symm
    _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
          (pi1Tensor (pi1Comp α e) (pi1Comp e β)) := by rw [pi1Tensor_comp]
    _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α β) := by
        rw [pi1Comp_id_right α, pi1Comp_id_left β]

lemma pi1_unit_comm (C : StrictMonCat)
    (α β : Pi1 C.toSmallCat C.unit C.unit) :
    pi1Comp α β = pi1Comp β α := by
  let e := pi1Id C.toSmallCat C.unit
  have h1 : pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α e) = α :=
    pi1Cast_tensor_unit α
  have h2 : pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor e β) = β :=
    pi1Cast_unit_tensor β
  have hA : pi1Comp α β = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α β) :=
    pi1_unit_comp_eq_tensor C α β
  have hB : pi1Comp β α = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α β) := by
    calc pi1Comp β α
        = pi1Comp
            (pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor e β))
            (pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α e)) := by
          rw [h1, h2]
      _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
            (pi1Comp (pi1Tensor e β) (pi1Tensor α e)) :=
          (pi1Cast_comp (C.unit_tensor C.unit) (C.unit_tensor C.unit) (C.unit_tensor C.unit) _ _).symm
      _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
            (pi1Tensor (pi1Comp e α) (pi1Comp β e)) := by rw [pi1Tensor_comp]
      _ = pi1Cast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (pi1Tensor α β) := by
          rw [pi1Comp_id_left α, pi1Comp_id_right β]
  exact hA.trans hB.symm

lemma part1_eckmann_hilton (C : StrictMonCat) :
    (∀ (α β : Pi1 C.toSmallCat C.unit C.unit), pi1Comp α β = pi1Comp β α) ∧
    (∀ (W1 W2 : C.Hom C.unit C.unit),
      pi1OfHom (C.comp W1 W2) =
        pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
          (C.tensorHom W1 W2))) := by
  refine ⟨pi1_unit_comm C, ?_⟩
  intro W1 W2
  rw [pi1OfHom_comp, pi1_unit_comp_eq_tensor C, pi1Tensor_ofHom, pi1Cast_ofHom]

/-! ### Part 3: Dagger Elimination -/

lemma dagger_zz_decomp (C : StrictMonCat)
    (dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A)
    {X : C.Obj} (p : ZigZag C.toSmallCat C.unit X) :
    ∃ (u : C.Hom C.unit X) (Wp Wm : C.Hom C.unit C.unit),
      Quot.mk (@Pi1Rel C.toSmallCat C.unit X) p =
        pi1Comp (pi1OfHom u) (pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) := by
  induction p with
  | nil =>
    refine ⟨C.id C.unit, C.id C.unit, C.id C.unit, ?_⟩
    rw [pi1OfHom_id, pi1Inv_id, pi1Comp_id_left, pi1Comp_id_left]
    rfl
  | fwd f p0 ih =>
    rcases ih with ⟨u, Wp, Wm, hp0⟩
    refine ⟨C.comp f u, Wp, Wm, ?_⟩
    have hstep : Quot.mk (@Pi1Rel C.toSmallCat C.unit _) (ZigZag.fwd f p0) =
        pi1Comp (pi1OfHom f) (Quot.mk _ p0) := by
      apply Quot.sound; simp [zzComp, zzOfHom]; exact Pi1Rel.refl _
    rw [hstep, hp0, pi1OfHom_comp, pi1Comp_assoc]
  | bwd f p0 ih =>
    rcases ih with ⟨u, Wp, Wm, hp0⟩
    let u' : C.Hom C.unit _ := C.comp (dagger f) u
    let d : C.Hom _ C.unit := dagger u
    let Wp' : C.Hom C.unit C.unit := C.comp (C.comp d u) Wp
    let Wm' : C.Hom C.unit C.unit := C.comp Wm (C.comp d (C.comp f u'))
    refine ⟨u', Wp', Wm', ?_⟩
    have hstep : Quot.mk (@Pi1Rel C.toSmallCat C.unit _) (ZigZag.bwd f p0) =
        pi1Comp (pi1Inv (pi1OfHom f)) (Quot.mk _ p0) := by
      apply Quot.sound; simp [zzInv, zzComp, zzOfHom]; exact Pi1Rel.refl _
    have h_mid : pi1Comp (pi1OfHom u') (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) =
        pi1Comp (pi1Inv (pi1OfHom f)) (pi1Inv (pi1OfHom d)) := by
      rw [pi1OfHom_comp d (C.comp f u'), pi1OfHom_comp f u', pi1Inv_comp, pi1Inv_comp]
      calc pi1Comp (pi1OfHom u')
            (pi1Comp (pi1Inv (pi1OfHom u')) (pi1Comp (pi1Inv (pi1OfHom f)) (pi1Inv (pi1OfHom d))))
          = pi1Comp (pi1Comp (pi1OfHom u') (pi1Inv (pi1OfHom u')))
              (pi1Comp (pi1Inv (pi1OfHom f)) (pi1Inv (pi1OfHom d))) := (pi1Comp_assoc _ _ _).symm
        _ = pi1Comp (pi1Inv (pi1OfHom f)) (pi1Inv (pi1OfHom d)) := by
            rw [pi1Comp_inv_right, pi1Comp_id_left]
    have h_cancel : pi1Comp (pi1OfHom u')
        (pi1Comp (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) (pi1OfHom (C.comp d u))) =
        pi1Comp (pi1Inv (pi1OfHom f)) (pi1OfHom u) := by
      rw [← pi1Comp_assoc, h_mid, pi1OfHom_comp]
      calc pi1Comp (pi1Comp (pi1Inv (pi1OfHom f)) (pi1Inv (pi1OfHom d)))
            (pi1Comp (pi1OfHom d) (pi1OfHom u))
          = pi1Comp (pi1Inv (pi1OfHom f))
              (pi1Comp (pi1Comp (pi1Inv (pi1OfHom d)) (pi1OfHom d)) (pi1OfHom u)) := by
            rw [pi1Comp_assoc, pi1Comp_assoc]
        _ = pi1Comp (pi1Inv (pi1OfHom f)) (pi1OfHom u) := by
            rw [pi1Comp_inv_left, pi1Comp_id_left]
    have h_comm : pi1Comp (pi1OfHom Wp') (pi1Inv (pi1OfHom Wm')) =
        pi1Comp (pi1Comp (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) (pi1OfHom (C.comp d u)))
          (pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) := by
      dsimp [Wp', Wm']
      rw [pi1OfHom_comp (C.comp d u) Wp, pi1OfHom_comp Wm (C.comp d (C.comp f u')), pi1Inv_comp]
      rw [pi1_unit_comm C (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) (pi1OfHom (C.comp d u))]
      calc pi1Comp (pi1Comp (pi1OfHom (C.comp d u)) (pi1OfHom Wp))
            (pi1Comp (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) (pi1Inv (pi1OfHom Wm)))
          = pi1Comp (pi1OfHom (C.comp d u))
              (pi1Comp (pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))))
                (pi1Inv (pi1OfHom Wm))) := by rw [pi1Comp_assoc, pi1Comp_assoc]
        _ = pi1Comp (pi1OfHom (C.comp d u))
              (pi1Comp (pi1Comp (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))) (pi1OfHom Wp))
                (pi1Inv (pi1OfHom Wm))) := by
            rw [pi1_unit_comm C (pi1OfHom Wp) (pi1Inv (pi1OfHom (C.comp d (C.comp f u'))))]
        _ = pi1Comp (pi1Comp (pi1OfHom (C.comp d u)) (pi1Inv (pi1OfHom (C.comp d (C.comp f u')))))
              (pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) := by
            rw [pi1Comp_assoc, pi1Comp_assoc]
    rw [hstep, hp0, h_comm, ← pi1Comp_assoc, ← h_cancel, pi1Comp_assoc]

lemma part2_dagger_elim (C : StrictMonCat)
    (dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A) :
    (∀ γ : Pi1 C.toSmallCat C.unit C.unit,
      ∃ Wp Wm : C.Hom C.unit C.unit,
        γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) ∧
    ((∀ W : C.Hom C.unit C.unit,
        ∃ W' : C.Hom C.unit C.unit,
          pi1Comp (pi1OfHom W) (pi1OfHom W') = pi1Id C.toSmallCat C.unit) →
      ∀ γ : Pi1 C.toSmallCat C.unit C.unit,
        ∃ W : C.Hom C.unit C.unit, γ = pi1OfHom W) := by
  have h1 : ∀ γ : Pi1 C.toSmallCat C.unit C.unit,
      ∃ Wp Wm : C.Hom C.unit C.unit,
        γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
    intro γ
    induction γ using Quot.ind with
    | _ p =>
      rcases dagger_zz_decomp C dagger p with ⟨u, Wp, Wm, hp⟩
      refine ⟨C.comp u Wp, Wm, ?_⟩
      rw [hp, pi1OfHom_comp, pi1Comp_assoc]
  refine ⟨h1, ?_⟩
  intro hinv γ
  rcases h1 γ with ⟨Wp, Wm, rfl⟩
  rcases hinv Wm with ⟨W', hW'⟩
  have hinvW : pi1Inv (pi1OfHom Wm) = pi1OfHom W' := by
    apply Eq.symm
    apply pi1_eq_inv_of_comp_eq_id
    rw [pi1_unit_comm C]
    exact hW'
  refine ⟨C.comp Wp W', ?_⟩
  rw [hinvW, pi1OfHom_comp]

/-! ### Part 4: Integer Powers and Cob2 Analysis -/

def pi1NPow {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) : Nat → Pi1 C X X
  | 0 => pi1Id C X
  | n + 1 => pi1Comp α (pi1NPow α n)

def pi1ZPow {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) : Int → Pi1 C X X
  | Int.ofNat n => pi1NPow α n
  | Int.negSucc n => pi1Inv (pi1NPow α (n + 1))

lemma pi1NPow_comm {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) (n : Nat) :
    pi1Comp α (pi1NPow α n) = pi1Comp (pi1NPow α n) α := by
  induction n with
  | zero => rw [pi1NPow, pi1Comp_id_right, pi1Comp_id_left]
  | succ n ih =>
    dsimp [pi1NPow]
    rw [pi1Comp_assoc, ← ih]

lemma pi1ZPow_succ {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) (k : Int) :
    pi1ZPow α (k + 1) = pi1Comp α (pi1ZPow α k) := by
  cases k with
  | ofNat n =>
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : pi1ZPow α (Int.negSucc 0 + 1) = pi1Id C X := rfl
      have hm1 : pi1ZPow α (Int.negSucc 0) = pi1Inv α := by
        change pi1Inv (pi1Comp α (pi1Id C X)) = pi1Inv α
        rw [pi1Comp_id_right]
      rw [h0, hm1, pi1Comp_inv_right]
    | succ m =>
      have hneg : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      have h1 : pi1ZPow α (Int.negSucc m) = pi1Inv (pi1NPow α (m + 1)) := rfl
      have h2 : pi1ZPow α (Int.negSucc (m + 1)) = pi1Inv (pi1NPow α (m + 2)) := rfl
      have h3 : pi1NPow α (m + 2) = pi1Comp α (pi1NPow α (m + 1)) := rfl
      rw [hneg, h1, h2, h3, pi1NPow_comm α (m + 1), pi1Inv_comp, ← pi1Comp_assoc,
        pi1Comp_inv_right, pi1Comp_id_left]

lemma pi1ZPow_pred {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) (k : Int) :
    pi1ZPow α (k - 1) = pi1Comp (pi1Inv α) (pi1ZPow α k) := by
  have hk := pi1ZPow_succ α (k - 1)
  have hkk : (k - 1) + 1 = k := Int.sub_add_cancel k 1
  rw [hkk] at hk
  calc pi1ZPow α (k - 1)
      = pi1Comp (pi1Id C X) (pi1ZPow α (k - 1)) := (pi1Comp_id_left _).symm
    _ = pi1Comp (pi1Comp (pi1Inv α) α) (pi1ZPow α (k - 1)) := by rw [pi1Comp_inv_left]
    _ = pi1Comp (pi1Inv α) (pi1Comp α (pi1ZPow α (k - 1))) := pi1Comp_assoc _ _ _
    _ = pi1Comp (pi1Inv α) (pi1ZPow α k) := by rw [← hk]

lemma pi1ZPow_add {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) (k m : Int) :
    pi1ZPow α (k + m) = pi1Comp (pi1ZPow α k) (pi1ZPow α m) := by
  cases m with
  | ofNat n =>
    induction n generalizing k with
    | zero =>
      have h0 : k + Int.ofNat 0 = k := Int.add_zero k
      rw [h0]
      dsimp [pi1ZPow, pi1NPow]
      rw [pi1Comp_id_right]
    | succ n ih =>
      have h1 : k + Int.ofNat (n + 1) = (k + Int.ofNat n) + 1 := by
        have hs : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        rw [hs]; omega
      have h2 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1, h2, pi1ZPow_succ, pi1ZPow_succ, ih, ← pi1Comp_assoc]
      have hcomm : pi1Comp α (pi1ZPow α k) = pi1Comp (pi1ZPow α k) α := by
        cases k with
        | ofNat j => exact pi1NPow_comm α j
        | negSucc j =>
          dsimp [pi1ZPow]
          calc pi1Comp α (pi1Inv (pi1NPow α (j + 1)))
              = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1NPow α (j + 1)) (pi1Comp α (pi1Inv (pi1NPow α (j + 1))))) := by
                rw [← pi1Comp_assoc, pi1Comp_inv_left, pi1Comp_id_left]
            _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1Comp α (pi1NPow α (j + 1))) (pi1Inv (pi1NPow α (j + 1)))) := by
                rw [pi1NPow_comm α (j + 1), pi1Comp_assoc]
            _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) α := by
                rw [pi1Comp_assoc, pi1Comp_inv_right, pi1Comp_id_right]
      rw [hcomm, pi1Comp_assoc]
  | negSucc n =>
    induction n generalizing k with
    | zero =>
      have h1 : k + Int.negSucc 0 = k - 1 := by omega
      have hm1 : pi1ZPow α (Int.negSucc 0) = pi1Inv α := by
        change pi1Inv (pi1Comp α (pi1Id C X)) = pi1Inv α
        rw [pi1Comp_id_right]
      rw [h1, pi1ZPow_pred, hm1]
      have hcomm : pi1Comp (pi1Inv α) (pi1ZPow α k) = pi1Comp (pi1ZPow α k) (pi1Inv α) := by
        have hk1 := pi1ZPow_succ α k
        have h_swap : pi1Comp α (pi1ZPow α k) = pi1Comp (pi1ZPow α k) α := by
          cases k with
          | ofNat j => exact pi1NPow_comm α j
          | negSucc j =>
            dsimp [pi1ZPow]
            calc pi1Comp α (pi1Inv (pi1NPow α (j + 1)))
                = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1NPow α (j + 1)) (pi1Comp α (pi1Inv (pi1NPow α (j + 1))))) := by
                  rw [← pi1Comp_assoc, pi1Comp_inv_left, pi1Comp_id_left]
              _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1Comp α (pi1NPow α (j + 1))) (pi1Inv (pi1NPow α (j + 1)))) := by
                  rw [pi1NPow_comm α (j + 1), pi1Comp_assoc]
              _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) α := by
                  rw [pi1Comp_assoc, pi1Comp_inv_right, pi1Comp_id_right]
        calc pi1Comp (pi1Inv α) (pi1ZPow α k)
            = pi1Comp (pi1Inv α) (pi1Comp (pi1ZPow α k) (pi1Comp α (pi1Inv α))) := by
              rw [pi1Comp_inv_right, pi1Comp_id_right]
          _ = pi1Comp (pi1Inv α) (pi1Comp (pi1Comp (pi1ZPow α k) α) (pi1Inv α)) := by
              rw [pi1Comp_assoc]
          _ = pi1Comp (pi1Inv α) (pi1Comp (pi1Comp α (pi1ZPow α k)) (pi1Inv α)) := by
              rw [h_swap]
          _ = pi1Comp (pi1ZPow α k) (pi1Inv α) := by
              rw [← pi1Comp_assoc, ← pi1Comp_assoc, pi1Comp_inv_left, pi1Comp_id_left]
      exact hcomm
    | succ n ih =>
      have h1 : k + Int.negSucc (n + 1) = (k + Int.negSucc n) - 1 := by omega
      have h2 : Int.negSucc (n + 1) = Int.negSucc n - 1 := by omega
      rw [h1, h2, pi1ZPow_pred, pi1ZPow_pred, ih]
      have hcomm : pi1Comp (pi1Inv α) (pi1ZPow α k) = pi1Comp (pi1ZPow α k) (pi1Inv α) := by
        have h_swap : pi1Comp α (pi1ZPow α k) = pi1Comp (pi1ZPow α k) α := by
          cases k with
          | ofNat j => exact pi1NPow_comm α j
          | negSucc j =>
            dsimp [pi1ZPow]
            calc pi1Comp α (pi1Inv (pi1NPow α (j + 1)))
                = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1NPow α (j + 1)) (pi1Comp α (pi1Inv (pi1NPow α (j + 1))))) := by
                  rw [← pi1Comp_assoc, pi1Comp_inv_left, pi1Comp_id_left]
              _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) (pi1Comp (pi1Comp α (pi1NPow α (j + 1))) (pi1Inv (pi1NPow α (j + 1)))) := by
                  rw [pi1NPow_comm α (j + 1), pi1Comp_assoc]
              _ = pi1Comp (pi1Inv (pi1NPow α (j + 1))) α := by
                  rw [pi1Comp_assoc, pi1Comp_inv_right, pi1Comp_id_right]
        calc pi1Comp (pi1Inv α) (pi1ZPow α k)
            = pi1Comp (pi1Inv α) (pi1Comp (pi1ZPow α k) (pi1Comp α (pi1Inv α))) := by
              rw [pi1Comp_inv_right, pi1Comp_id_right]
          _ = pi1Comp (pi1Inv α) (pi1Comp (pi1Comp (pi1ZPow α k) α) (pi1Inv α)) := by
              rw [pi1Comp_assoc]
          _ = pi1Comp (pi1Inv α) (pi1Comp (pi1Comp α (pi1ZPow α k)) (pi1Inv α)) := by
              rw [h_swap]
          _ = pi1Comp (pi1ZPow α k) (pi1Inv α) := by
              rw [← pi1Comp_assoc, ← pi1Comp_assoc, pi1Comp_inv_left, pi1Comp_id_left]
      rw [← pi1Comp_assoc, hcomm, pi1Comp_assoc]

lemma cob2_homCast_mk {a b a' b' : Nat} (ha : a = a') (hb : b = b') (e : Cob2Expr a b) :
    cob2Cat.toSmallCat.homCast ha hb (Quot.mk (@Cob2Rel a b) e) =
      Quot.mk (@Cob2Rel a' b') (Cob2Expr.cast ha hb e) := by
  cases ha; cases hb; rfl

lemma cob2_tensor_assoc {a b c d e f : Nat}
    (x : cob2Cat.Hom a b) (y : cob2Cat.Hom c d) (z : cob2Cat.Hom e f) :
    cob2Cat.toSmallCat.homCast (Nat.add_assoc a c e) (Nat.add_assoc b d f)
        (cob2Cat.tensorHom (cob2Cat.tensorHom x y) z) =
      cob2Cat.tensorHom x (cob2Cat.tensorHom y z) := by
  induction x using Quot.ind with
  | _ x' =>
    induction y using Quot.ind with
    | _ y' =>
      induction z using Quot.ind with
      | _ z' =>
        exact Eq.trans (cob2_homCast_mk (Nat.add_assoc a c e) (Nat.add_assoc b d f)
          (Cob2Expr.tensor (Cob2Expr.tensor x' y') z')) (Quot.sound (Cob2Rel.tensor_assoc x' y' z'))

abbrev cob2SmallCat : SmallCat where
  Obj := Nat
  Hom := Cob2Hom
  id := fun n => Quot.mk (@Cob2Rel n n) (Cob2Expr.id n)
  comp := cob2Cat.comp
  id_comp := cob2Cat.id_comp
  comp_id := cob2Cat.comp_id
  comp_assoc := cob2Cat.comp_assoc

abbrev cob2MonCat : StrictMonCat where
  toSmallCat := cob2SmallCat
  unit := 0
  tensorObj := fun a b => a + b
  tensorHom := cob2Cat.tensorHom
  unit_tensor := cob2Cat.unit_tensor
  tensor_unit := cob2Cat.tensor_unit
  tensor_id := cob2Cat.tensor_id
  tensor_comp := cob2Cat.tensor_comp
  unit_tensor_hom := cob2Cat.unit_tensor_hom
  tensor_unit_hom := cob2Cat.tensor_unit_hom

def cob2Mk {a b : Nat} (e : Cob2Expr a b) : Cob2Hom a b :=
  Quot.mk (@Cob2Rel a b) e

def s2Hom : Cob2Hom 0 0 :=
  cob2Mk (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)

def cupsExpr : (n : Nat) → Cob2Expr 0 n
  | 0 => Cob2Expr.id 0
  | n + 1 => Cob2Expr.tensor (cupsExpr n) Cob2Expr.cup

def cupsS (n : Nat) : Cob2Hom 0 n :=
  cob2Mk (cupsExpr n)

lemma cupsS_zero : cupsS 0 = cob2SmallCat.id 0 := rfl

lemma cupsS_one : cupsS 1 = cob2Mk Cob2Expr.cup :=
  Quot.sound (Cob2Rel.unit_tensor_hom Cob2Expr.cup)

lemma cupsS_two : cupsS 2 = cob2MonCat.tensorHom (cob2Mk Cob2Expr.cup) (cob2Mk Cob2Expr.cup) := by
  have h1 := cupsS_one
  change cob2MonCat.tensorHom (cupsS 1) (cob2Mk Cob2Expr.cup) =
    cob2MonCat.tensorHom (cob2Mk Cob2Expr.cup) (cob2Mk Cob2Expr.cup)
  rw [h1]

lemma cupsS_add (a b : Nat) :
    cupsS (a + b) =
      cob2SmallCat.homCast (Nat.zero_add 0) rfl (cob2MonCat.tensorHom (cupsS a) (cupsS b)) := by
  induction b with
  | zero =>
    have hu := cob2MonCat.tensor_unit_hom (cupsS a)
    exact hu.symm
  | succ b ih =>
    have hs : cupsS (a + (b + 1)) =
        cob2MonCat.tensorHom (cupsS (a + b)) (cob2Mk Cob2Expr.cup) := rfl
    have hsb : cupsS (b + 1) =
        cob2MonCat.tensorHom (cupsS b) (cob2Mk Cob2Expr.cup) := rfl
    rw [hs, hsb, ih]
    exact cob2_tensor_assoc (cupsS a) (cupsS b) (cob2Mk Cob2Expr.cup)

lemma pair_cupsS_two :
    cob2SmallCat.comp (cob2Mk Cob2Expr.pair) (cupsS 2) = cupsS 1 := by
  rw [cupsS_two, cupsS_one]
  let cupH : Cob2Hom 0 1 := cob2Mk Cob2Expr.cup
  let pairH : Cob2Hom 2 1 := cob2Mk Cob2Expr.pair
  have hcup_id : cob2MonCat.tensorHom cupH cupH =
      cob2SmallCat.comp (cob2MonCat.tensorHom cupH (cob2SmallCat.id 1))
        (cob2MonCat.tensorHom (cob2SmallCat.id 0) cupH) := by
    rw [← cob2MonCat.tensor_comp, cob2SmallCat.comp_id, cob2SmallCat.id_comp]
  have hu : cob2MonCat.tensorHom (cob2SmallCat.id 0) cupH = cupH := cob2MonCat.unit_tensor_hom cupH
  have hul : cob2SmallCat.comp pairH (cob2MonCat.tensorHom cupH (cob2SmallCat.id 1)) =
      cob2SmallCat.id 1 :=
    Quot.sound Cob2Rel.unit_law
  change cob2SmallCat.comp pairH (cob2MonCat.tensorHom cupH cupH) = cupH
  rw [hcup_id, hu, ← cob2SmallCat.comp_assoc, hul, cob2SmallCat.id_comp]

lemma cap1_cupsS_two :
    cob2SmallCat.comp (cob2Mk (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1))) (cupsS 2) =
      cob2SmallCat.comp (cupsS 1) s2Hom := by
  rw [cupsS_two, cupsS_one]
  let cupH : Cob2Hom 0 1 := cob2Mk Cob2Expr.cup
  let capH : Cob2Hom 1 0 := cob2Mk Cob2Expr.cap
  have h1 : cob2SmallCat.comp (cob2MonCat.tensorHom capH (cob2SmallCat.id 1))
      (cob2MonCat.tensorHom cupH cupH) =
      cob2MonCat.tensorHom (cob2SmallCat.comp capH cupH)
        (cob2SmallCat.comp (cob2SmallCat.id 1) cupH) :=
    (cob2MonCat.tensor_comp capH cupH (cob2SmallCat.id 1) cupH).symm
  have h2 : cob2MonCat.tensorHom s2Hom cupH =
      cob2SmallCat.comp (cob2MonCat.tensorHom (cob2SmallCat.id 0) cupH)
        (cob2MonCat.tensorHom s2Hom (cob2SmallCat.id 0)) := by
    rw [← cob2MonCat.tensor_comp, cob2SmallCat.id_comp, cob2SmallCat.comp_id]
  have hu1 : cob2MonCat.tensorHom (cob2SmallCat.id 0) cupH = cupH := cob2MonCat.unit_tensor_hom cupH
  have hu2 : cob2MonCat.tensorHom s2Hom (cob2SmallCat.id 0) = s2Hom := cob2MonCat.tensor_unit_hom s2Hom
  change cob2SmallCat.comp (cob2MonCat.tensorHom capH (cob2SmallCat.id 1))
    (cob2MonCat.tensorHom cupH cupH) = cob2SmallCat.comp cupH s2Hom
  rw [h1, cob2SmallCat.id_comp]
  change cob2MonCat.tensorHom s2Hom cupH = cob2SmallCat.comp cupH s2Hom
  rw [h2, hu1, hu2]

lemma chiExpr_parity {a b : Nat} (e : Cob2Expr a b) :
    (chiExpr e + (a : Int) + (b : Int)) % 2 = 0 := by
  induction e with
  | id n => dsimp [chiExpr]; omega
  | comp g f ihg ihf => dsimp [chiExpr] at *; omega
  | tensor f g ihf ihg => dsimp [chiExpr] at *; omega
  | cup => dsimp [chiExpr]
  | cap => dsimp [chiExpr]
  | pair => dsimp [chiExpr]
  | copair => dsimp [chiExpr]

lemma chiExpr_cast {x y x' y' : Nat} (hx : x = x') (hy : y = y') (u : Cob2Expr x y) :
    chiExpr (Cob2Expr.cast hx hy u) = chiExpr u := by
  cases hx; cases hy; rfl

lemma cob2Rel_chiExpr {a b : Nat} {e1 e2 : Cob2Expr a b} (h : Cob2Rel e1 e2) :
    chiExpr e1 = chiExpr e2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrComp _ _ ihg ihf => dsimp [chiExpr]; omega
  | congrTensor _ _ ihf ihg => dsimp [chiExpr]; omega
  | id_comp f => dsimp [chiExpr]; omega
  | comp_id f => dsimp [chiExpr]; omega
  | comp_assoc h g f => dsimp [chiExpr]; omega
  | tensor_id a b => dsimp [chiExpr]
  | tensor_comp g1 f1 g2 f2 => dsimp [chiExpr]; omega
  | unit_tensor_hom f => rw [chiExpr_cast]; dsimp [chiExpr]; omega
  | tensor_unit_hom f => rw [chiExpr_cast]; dsimp [chiExpr]; omega
  | tensor_assoc x y z => rw [chiExpr_cast]; dsimp [chiExpr]; omega
  | unit_law => dsimp [chiExpr]; rw [chiExpr_cast]; dsimp [chiExpr]
  | counit_law => dsimp [chiExpr]; rw [chiExpr_cast]; dsimp [chiExpr]

def chiHom {a b : cob2Cat.Obj} (f : cob2Cat.Hom a b) : Int :=
  Quot.lift (fun e => chiExpr e) (fun _ _ h => cob2Rel_chiExpr h) f

def chiZZ {a b : cob2Cat.Obj} : ZigZag cob2Cat.toSmallCat a b → Int
  | ZigZag.nil _ => 0
  | ZigZag.fwd f p => chiHom f + chiZZ p
  | ZigZag.bwd f p => -chiHom f + chiZZ p

lemma pi1Rel_chiZZ {a b : cob2Cat.Obj} {p q : ZigZag cob2Cat.toSmallCat a b}
    (h : Pi1Rel cob2Cat.toSmallCat p q) : chiZZ p = chiZZ q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrFwd f _ ih => dsimp [chiZZ]; omega
  | congrBwd f _ ih => dsimp [chiZZ]; omega
  | id_elim p =>
    dsimp [chiZZ]
    have h0 : ∀ x : cob2Cat.Obj, chiHom (cob2Cat.id x) = 0 := fun _ => rfl
    rw [h0]; omega
  | comp_law g f p =>
    dsimp [chiZZ]
    have hc : ∀ {x y z : cob2Cat.Obj} (g' : cob2Cat.Hom y z) (f' : cob2Cat.Hom x y),
        chiHom (cob2Cat.comp g' f') = chiHom g' + chiHom f' := by
      intro x y z g' f'
      induction g' using Quot.ind with
      | _ g'' =>
        induction f' using Quot.ind with
        | _ f'' => rfl
    rw [hc]; omega
  | invL f p => dsimp [chiZZ]; omega
  | invR f p => dsimp [chiZZ]; omega

def chiPi1 {a b : cob2Cat.Obj} (p : Pi1 cob2Cat.toSmallCat a b) : Int :=
  Quot.lift chiZZ (fun _ _ h => pi1Rel_chiZZ h) p

lemma chiZZ_comp {a b c : cob2Cat.Obj}
    (q' : ZigZag cob2Cat.toSmallCat b c) (p' : ZigZag cob2Cat.toSmallCat a b) :
    chiZZ (zzComp q' p') = chiZZ q' + chiZZ p' := by
  induction q' with
  | nil => dsimp [zzComp, chiZZ]; omega
  | fwd f q0 ih => dsimp [zzComp, chiZZ] at *; omega
  | bwd f q0 ih => dsimp [zzComp, chiZZ] at *; omega

lemma chiPi1_comp {a b c : cob2Cat.Obj}
    (q : Pi1 cob2Cat.toSmallCat b c) (p : Pi1 cob2Cat.toSmallCat a b) :
    chiPi1 (pi1Comp q p) = chiPi1 q + chiPi1 p := by
  induction q using Quot.ind with
  | _ q' =>
    induction p using Quot.ind with
    | _ p' =>
      have h : chiPi1 (pi1Comp (Quot.mk _ q') (Quot.mk _ p')) = chiZZ (zzComp q' p') := rfl
      have hq : chiPi1 (Quot.mk _ q') = chiZZ q' := rfl
      have hp : chiPi1 (Quot.mk _ p') = chiZZ p' := rfl
      rw [h, hq, hp]
      exact chiZZ_comp q' p'

lemma chiPi1_zpow_s2 (k : Int) :
    chiPi1 (pi1ZPow (pi1OfHom s2Cob) k) = 2 * k := by
  have hs2 : chiPi1 (pi1OfHom s2Cob) = 2 := by
    dsimp [chiPi1, pi1OfHom, zzOfHom, chiZZ, chiHom, s2Cob, chiExpr]
  cases k with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [pi1ZPow, pi1NPow] at *
      rw [chiPi1_comp, hs2, ih]
      omega
  | negSucc n =>
    dsimp [pi1ZPow]
    have hinv : chiPi1 (pi1Inv (pi1NPow (pi1OfHom s2Cob) (n + 1))) =
        -chiPi1 (pi1NPow (pi1OfHom s2Cob) (n + 1)) := by
      have h0 : chiPi1 (pi1Comp (pi1Inv (pi1NPow (pi1OfHom s2Cob) (n + 1)))
          (pi1NPow (pi1OfHom s2Cob) (n + 1))) = 0 := by
        rw [pi1Comp_inv_left]; rfl
      rw [chiPi1_comp] at h0
      omega
    have hpos : chiPi1 (pi1NPow (pi1OfHom s2Cob) (n + 1)) = 2 * ((n : Int) + 1) := by
      have hs : ∀ m : Nat, chiPi1 (pi1NPow (pi1OfHom s2Cob) m) = 2 * (m : Int) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          dsimp [pi1NPow]
          rw [chiPi1_comp, hs2, ihm]
          omega
      rw [hs (n + 1)]
      omega
    have hns : Int.negSucc n = -((n : Int) + 1) := rfl
    rw [hinv, hpos, hns]
    omega

lemma pi1ZPow_zero {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) :
    pi1ZPow α 0 = pi1Id C X := rfl

lemma pi1ZPow_one {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) :
    pi1ZPow α 1 = α := pi1Comp_id_right α

lemma pi1ZPow_neg_one {C : SmallCat} {X : C.Obj} (α : Pi1 C X X) :
    pi1ZPow α (-1) = pi1Inv α := by
  change pi1Inv (pi1Comp α (pi1Id C X)) = pi1Inv α
  rw [pi1Comp_id_right]

/-! ### Cob2 Expr Decomposition via cob2SmallCat -/

lemma cob2Expr_in_pi1_cup :
    pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cup) =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 1))
        (pi1Comp (C := cob2SmallCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr Cob2Expr.cup + (0 : Int) - (1 : Int)) / 2))
          (pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 0)))) := by
  have hk : (chiExpr Cob2Expr.cup + (0 : Int) - (1 : Int)) / 2 = 0 := by dsimp [chiExpr]
  have h0 : pi1OfHom (C := cob2SmallCat) (cupsS 0) = pi1Id cob2SmallCat 0 := by
    rw [cupsS_zero]
    exact pi1OfHom_id cob2SmallCat 0
  rw [hk, pi1ZPow_zero, h0, pi1Inv_id, pi1Comp_id_right, pi1Comp_id_right, cupsS_one]

lemma cob2Expr_in_pi1_cap :
    pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap) =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 0))
        (pi1Comp (C := cob2SmallCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr Cob2Expr.cap + (1 : Int) - (0 : Int)) / 2))
          (pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 1)))) := by
  have hk : (chiExpr Cob2Expr.cap + (1 : Int) - (0 : Int)) / 2 = 1 := by dsimp [chiExpr]
  have h0 : pi1OfHom (C := cob2SmallCat) (cupsS 0) = pi1Id cob2SmallCat 0 := by
    rw [cupsS_zero]
    exact pi1OfHom_id cob2SmallCat 0
  have hs2 : pi1OfHom (C := cob2SmallCat) s2Hom =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap))
        (pi1OfHom (C := cob2SmallCat) (cupsS 1)) := by
    rw [cupsS_one]
    exact pi1OfHom_comp (C := cob2SmallCat) (cob2Mk Cob2Expr.cap) (cob2Mk Cob2Expr.cup)
  rw [hk, pi1ZPow_one, h0, pi1Comp_id_left]
  calc pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap)
      = pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap)) (pi1Id cob2SmallCat 1) :=
        (pi1Comp_id_right _).symm
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap))
          (pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 1))
            (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 1)))) := by rw [pi1Comp_inv_right]
    _ = pi1Comp
          (pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.cap))
            (pi1OfHom (C := cob2SmallCat) (cupsS 1)))
          (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 1))) := (pi1Comp_assoc _ _ _).symm
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) s2Hom)
          (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 1))) := by rw [hs2]

lemma cob2Expr_in_pi1_pair :
    pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair) =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 1))
        (pi1Comp (C := cob2SmallCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr Cob2Expr.pair + (2 : Int) - (1 : Int)) / 2))
          (pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 2)))) := by
  have hk : (chiExpr Cob2Expr.pair + (2 : Int) - (1 : Int)) / 2 = 0 := by dsimp [chiExpr]
  rw [hk, pi1ZPow_zero, pi1Comp_id_left]
  have hp : pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair))
      (pi1OfHom (C := cob2SmallCat) (cupsS 2)) = pi1OfHom (C := cob2SmallCat) (cupsS 1) := by
    rw [← pi1OfHom_comp (C := cob2SmallCat)]
    exact congrArg (pi1OfHom (C := cob2SmallCat)) pair_cupsS_two
  calc pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair)
      = pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair)) (pi1Id cob2SmallCat 2) :=
        (pi1Comp_id_right _).symm
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair))
          (pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
            (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 2)))) := by rw [pi1Comp_inv_right]
    _ = pi1Comp
          (pi1Comp (pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.pair))
            (pi1OfHom (C := cob2SmallCat) (cupsS 2)))
          (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 2))) := (pi1Comp_assoc _ _ _).symm
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 1))
          (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 2))) := by rw [hp]

lemma cob2Expr_in_pi1_copair :
    pi1OfHom (C := cob2SmallCat) (cob2Mk Cob2Expr.copair) =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 2))
        (pi1Comp (C := cob2SmallCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr Cob2Expr.copair + (1 : Int) - (2 : Int)) / 2))
          (pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS 1)))) := by
  have hk : (chiExpr Cob2Expr.copair + (1 : Int) - (2 : Int)) / 2 = -1 := by dsimp [chiExpr]
  rw [hk, pi1ZPow_neg_one]
  let cap1H : Cob2Hom 2 1 := cob2Mk (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1))
  let copairH : Cob2Hom 1 2 := cob2Mk Cob2Expr.copair
  have hco : pi1Comp (pi1OfHom (C := cob2SmallCat) cap1H)
      (pi1OfHom (C := cob2SmallCat) copairH) = pi1Id cob2SmallCat 1 := by
    rw [← pi1OfHom_comp (C := cob2SmallCat)]
    have hc : cob2SmallCat.comp cap1H copairH = cob2SmallCat.id 1 :=
      Quot.sound Cob2Rel.counit_law
    rw [hc, pi1OfHom_id]
  have hco_inv : pi1OfHom (C := cob2SmallCat) copairH =
      pi1Inv (pi1OfHom (C := cob2SmallCat) cap1H) :=
    pi1_eq_inv_of_comp_eq_id (pi1_comp_eq_id_comm hco)
  have hcap1 : pi1Comp (pi1OfHom (C := cob2SmallCat) cap1H)
      (pi1OfHom (C := cob2SmallCat) (cupsS 2)) =
      pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 1))
        (pi1OfHom (C := cob2SmallCat) s2Hom) := by
    rw [← pi1OfHom_comp (C := cob2SmallCat), ← pi1OfHom_comp (C := cob2SmallCat)]
    exact congrArg (pi1OfHom (C := cob2SmallCat)) cap1_cupsS_two
  calc pi1OfHom (C := cob2SmallCat) copairH
      = pi1Comp (pi1Id cob2SmallCat 2) (pi1OfHom (C := cob2SmallCat) copairH) :=
        (pi1Comp_id_left _).symm
    _ = pi1Comp (pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
          (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 2))))
          (pi1OfHom (C := cob2SmallCat) copairH) := by rw [pi1Comp_inv_right]
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
          (pi1Comp (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 2)))
            (pi1Inv (pi1OfHom (C := cob2SmallCat) cap1H))) := by rw [hco_inv, pi1Comp_assoc]
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
          (pi1Inv (pi1Comp (pi1OfHom (C := cob2SmallCat) cap1H)
            (pi1OfHom (C := cob2SmallCat) (cupsS 2)))) := by rw [pi1Inv_comp]
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
          (pi1Inv (pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 1))
            (pi1OfHom (C := cob2SmallCat) s2Hom))) := by rw [hcap1]
    _ = pi1Comp (pi1OfHom (C := cob2SmallCat) (cupsS 2))
          (pi1Comp (pi1Inv (pi1OfHom (C := cob2SmallCat) s2Hom))
            (pi1Inv (pi1OfHom (C := cob2SmallCat) (cupsS 1)))) := by rw [pi1Inv_comp]

lemma pi1_comp_cancel_mid {C : SmallCat} {U A B D : C.Obj}
    (cA : Pi1 C U A) (cB : Pi1 C U B) (cD : Pi1 C U D)
    (x y : Pi1 C U U) :
    pi1Comp (pi1Comp cD (pi1Comp x (pi1Inv cB))) (pi1Comp cB (pi1Comp y (pi1Inv cA))) =
      pi1Comp cD (pi1Comp (pi1Comp x y) (pi1Inv cA)) := by
  rw [pi1Comp_assoc cD, pi1Comp_assoc x, ← pi1Comp_assoc (pi1Inv cB) cB,
    pi1Comp_inv_left, pi1Comp_id_left, ← pi1Comp_assoc x y]

lemma cob2Expr_in_pi1_aux {a b : Nat} (e : Cob2Expr a b) :
    pi1OfHom (C := cob2SmallCat) (cob2Mk e) =
      pi1Comp (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS b))
        (pi1Comp (C := cob2SmallCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr e + (a : Int) - (b : Int)) / 2))
          (pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS a)))) := by
  induction e with
  | id n =>
    have hk : (chiExpr (Cob2Expr.id n) + (n : Int) - (n : Int)) / 2 = 0 := by
      dsimp [chiExpr]; omega
    rw [hk, pi1ZPow_zero, pi1Comp_id_left, pi1Comp_inv_right]
    exact pi1OfHom_id cob2SmallCat n
  | @comp a1 b1 c1 g f ihg ihf =>
    have hg_par := chiExpr_parity g
    have hf_par := chiExpr_parity f
    have hk : (chiExpr (Cob2Expr.comp g f) + (a1 : Int) - (c1 : Int)) / 2 =
        (chiExpr g + (b1 : Int) - (c1 : Int)) / 2 +
        (chiExpr f + (a1 : Int) - (b1 : Int)) / 2 := by
      dsimp [chiExpr]; omega
    have hc : cob2Mk (Cob2Expr.comp g f) = cob2SmallCat.comp (cob2Mk g) (cob2Mk f) := rfl
    rw [hc, pi1OfHom_comp (C := cob2SmallCat), ihg, ihf, hk, pi1ZPow_add]
    exact pi1_comp_cancel_mid (pi1OfHom (C := cob2SmallCat) (cupsS a1))
      (pi1OfHom (C := cob2SmallCat) (cupsS b1))
      (pi1OfHom (C := cob2SmallCat) (cupsS c1)) _ _
  | @tensor a1 b1 c1 d1 f g ihf ihg =>
    have hf_par := chiExpr_parity f
    have hg_par := chiExpr_parity g
    have hk : (chiExpr (Cob2Expr.tensor f g) + ((a1 + c1 : Nat) : Int) - ((b1 + d1 : Nat) : Int)) / 2 =
        (chiExpr f + (a1 : Int) - (b1 : Int)) / 2 +
        (chiExpr g + (c1 : Int) - (d1 : Int)) / 2 := by
      dsimp [chiExpr]; omega
    have ht : cob2Mk (Cob2Expr.tensor f g) = cob2MonCat.tensorHom (cob2Mk f) (cob2Mk g) := rfl
    have hcups_b : pi1Cast (C := cob2SmallCat) (Nat.zero_add 0) rfl
        (pi1Tensor (C := cob2MonCat)
          (pi1OfHom (C := cob2SmallCat) (cupsS b1))
          (pi1OfHom (C := cob2SmallCat) (cupsS d1))) =
        pi1OfHom (C := cob2SmallCat) (cupsS (b1 + d1)) := by
      rw [pi1Tensor_ofHom (C := cob2MonCat), pi1Cast_ofHom (C := cob2SmallCat), ← cupsS_add]
    have hcups_a : pi1Cast (C := cob2SmallCat) rfl (Nat.zero_add 0)
        (pi1Inv (C := cob2SmallCat)
          (pi1Tensor (C := cob2MonCat)
            (pi1OfHom (C := cob2SmallCat) (cupsS a1))
            (pi1OfHom (C := cob2SmallCat) (cupsS c1)))) =
        pi1Inv (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) (cupsS (a1 + c1))) := by
      rw [pi1Cast_inv (C := cob2SmallCat), pi1Tensor_ofHom (C := cob2MonCat),
        pi1Cast_ofHom (C := cob2SmallCat), ← cupsS_add]
    have hs2 : pi1Cast (C := cob2SmallCat) (Nat.zero_add 0) (Nat.zero_add 0)
        (pi1Tensor (C := cob2MonCat)
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr f + (a1 : Int) - (b1 : Int)) / 2))
          (pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
            ((chiExpr g + (c1 : Int) - (d1 : Int)) / 2))) =
        pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom)
          ((chiExpr (Cob2Expr.tensor f g) + ((a1 + c1 : Nat) : Int) - ((b1 + d1 : Nat) : Int)) / 2) := by
      rw [hk, pi1ZPow_add]
      exact (pi1_unit_comp_eq_tensor cob2MonCat _ _).symm
    rw [ht, ← pi1Tensor_ofHom (C := cob2MonCat), ihf, ihg,
      pi1Tensor_comp (C := cob2MonCat), pi1Tensor_comp (C := cob2MonCat),
      pi1Tensor_inv (C := cob2MonCat)]
    have hcast_id : ∀ {x y : Nat} (p : Pi1 cob2SmallCat x y),
        pi1Cast (C := cob2SmallCat) rfl rfl p = p := fun _ => rfl
    rw [← hcast_id (pi1Comp (C := cob2SmallCat)
      (pi1Tensor (C := cob2MonCat) (pi1OfHom (C := cob2SmallCat) (cupsS b1))
        (pi1OfHom (C := cob2SmallCat) (cupsS d1))) _)]
    rw [pi1Cast_comp (C := cob2SmallCat) rfl (Nat.zero_add 0) rfl, hcups_b,
      pi1Cast_comp (C := cob2SmallCat) rfl (Nat.zero_add 0) (Nat.zero_add 0), hs2, hcups_a]
  | cup => exact cob2Expr_in_pi1_cup
  | cap => exact cob2Expr_in_pi1_cap
  | pair => exact cob2Expr_in_pi1_pair
  | copair => exact cob2Expr_in_pi1_copair

lemma cob2Expr0_in_pi1_aux (e : Cob2Expr 0 0) :
    pi1OfHom (C := cob2SmallCat) (cob2Mk e) =
      pi1ZPow (C := cob2SmallCat) (pi1OfHom (C := cob2SmallCat) s2Hom) (chiExpr e / 2) := by
  have h := cob2Expr_in_pi1_aux e
  have hk : (chiExpr e + ((0 : Nat) : Int) - ((0 : Nat) : Int)) / 2 = chiExpr e / 2 := by omega
  have h0 : pi1OfHom (C := cob2SmallCat) (cupsS 0) = pi1Id cob2SmallCat 0 := by
    rw [cupsS_zero]
    exact pi1OfHom_id cob2SmallCat 0
  rw [hk, h0, pi1Inv_id, pi1Comp_id_left, pi1Comp_id_right] at h
  exact h

lemma cob2Expr0_in_pi1 (e : Cob2Expr 0 0) :
    pi1OfHom (Quot.mk (@Cob2Rel 0 0) e) = pi1ZPow (pi1OfHom s2Cob) (chiExpr e / 2) :=
  cob2Expr0_in_pi1_aux e

lemma cob2Hom0_in_pi1 (W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit) :
    ∃ k : Int, pi1OfHom W = pi1ZPow (pi1OfHom s2Cob) k := by
  induction W using Quot.ind with
  | _ e => exact ⟨chiExpr e / 2, cob2Expr0_in_pi1 e⟩

lemma genusSurf_chi (g : Nat) :
    chiExpr (Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow g) Cob2Expr.cup)) =
      2 * (1 - Int.ofNat g) := by
  have hhp : ∀ n : Nat, chiExpr (handlePow n) = -2 * Int.ofNat n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (-1 + -1) + chiExpr (handlePow n) = -2 * Int.ofNat (n + 1)
      have hs : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [ih, hs]
      omega
  change 1 + (chiExpr (handlePow g) + 1) = 2 * (1 - Int.ofNat g)
  rw [hhp g]
  omega

lemma genusSurf_in_pi1 (g : Nat) :
    pi1OfHom (genusSurf g) = pi1ZPow (pi1OfHom s2Cob) (1 - Int.ofNat g) := by
  have h := cob2Expr0_in_pi1 (Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow g) Cob2Expr.cup))
  rw [genusSurf_chi g] at h
  have hk : 2 * (1 - Int.ofNat g) / 2 = 1 - Int.ofNat g := by omega
  rw [hk] at h
  exact h

def cob2ExprDagger : {a b : Nat} → Cob2Expr a b → Cob2Expr b a
  | _, _, Cob2Expr.id n => Cob2Expr.id n
  | _, _, Cob2Expr.comp g f => Cob2Expr.comp (cob2ExprDagger f) (cob2ExprDagger g)
  | _, _, Cob2Expr.tensor f g => Cob2Expr.tensor (cob2ExprDagger f) (cob2ExprDagger g)
  | _, _, Cob2Expr.cup => Cob2Expr.cap
  | _, _, Cob2Expr.cap => Cob2Expr.cup
  | _, _, Cob2Expr.pair => Cob2Expr.copair
  | _, _, Cob2Expr.copair => Cob2Expr.pair

def s2PowHom : Nat → cob2Cat.Hom cob2Cat.unit cob2Cat.unit
  | 0 => cob2Cat.id cob2Cat.unit
  | n + 1 => cob2Cat.comp s2Cob (s2PowHom n)

lemma s2PowHom_in_pi1 (n : Nat) :
    pi1OfHom (s2PowHom n) = pi1ZPow (pi1OfHom s2Cob) (Int.ofNat n) := by
  induction n with
  | zero => exact pi1OfHom_id cob2Cat.toSmallCat cob2Cat.unit
  | succ n ih =>
    dsimp [s2PowHom]
    rw [pi1OfHom_comp, ih]
    rfl

lemma cob2_has_inv_rep (W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit) :
    ∃ W' : cob2Cat.Hom cob2Cat.unit cob2Cat.unit,
      pi1Comp (pi1OfHom W) (pi1OfHom W') = pi1Id cob2Cat.toSmallCat cob2Cat.unit := by
  rcases cob2Hom0_in_pi1 W with ⟨k, hk⟩
  by_cases hnonpos : k ≤ 0
  · refine ⟨s2PowHom (-k).toNat, ?_⟩
    rw [hk, s2PowHom_in_pi1, ← pi1ZPow_add]
    have hsum : k + Int.ofNat (-k).toNat = 0 := by
      have hneg : Int.ofNat (-k).toNat = -k := Int.toNat_of_nonneg (Int.neg_nonneg.mpr hnonpos)
      rw [hneg]
      omega
    rw [hsum]
    rfl
  · refine ⟨genusSurf (k.toNat + 1), ?_⟩
    rw [hk, genusSurf_in_pi1, ← pi1ZPow_add]
    have hsum : k + (1 - Int.ofNat (k.toNat + 1)) = 0 := by
      have hpos : Int.ofNat k.toNat = k :=
        Int.toNat_of_nonneg (Int.le_of_lt (Int.lt_of_not_ge hnonpos))
      have hs : Int.ofNat (k.toNat + 1) = Int.ofNat k.toNat + 1 := rfl
      rw [hs, hpos]
      omega
    rw [hsum]
    rfl

lemma cob2_surj (γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit) :
    ∃ W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit, γ = pi1OfHom W := by
  let dagger : ∀ {a b : cob2Cat.Obj}, cob2Cat.Hom a b → cob2Cat.Hom b a :=
    fun f => Quot.mk (@Cob2Rel _ _) (cob2ExprDagger (Classical.choose (Quot.exists_rep f)))
  exact (part2_dagger_elim cob2Cat dagger).2 cob2_has_inv_rep γ

lemma cob2_zpow_rep (γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit) :
    ∃ k : Int, γ = pi1ZPow (pi1OfHom s2Cob) k := by
  rcases cob2_surj γ with ⟨W, rfl⟩
  exact cob2Hom0_in_pi1 W

def cob2Phi (γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit) : Int :=
  chiPi1 γ / 2

lemma cob2Phi_zpow (k : Int) : cob2Phi (pi1ZPow (pi1OfHom s2Cob) k) = k := by
  dsimp [cob2Phi]
  rw [chiPi1_zpow_s2]
  omega

lemma part3_cob2 :
    (pi1OfHom (genusSurf 1) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     (∀ γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit,
       ∃ W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit, γ = pi1OfHom W) ∧
     ∃ φ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit → Int,
       (∀ α β, φ (pi1Comp α β) = φ α + φ β) ∧
       (∀ α β, φ α = φ β → α = β) ∧
       (∀ k : Int, ∃ α, φ α = k) ∧
       φ (pi1OfHom s2Cob) = 1 ∧
       φ (pi1OfHom (genusSurf 1)) = 0 ∧
       (∀ g : Nat, φ (pi1OfHom (genusSurf g)) = 1 - Int.ofNat g) ∧
       (∀ e : Cob2Expr 0 0, 2 * φ (pi1OfHom (Quot.mk (@Cob2Rel 0 0) e)) = chiExpr e)) := by
  refine ⟨?_, ?_, cob2_surj, cob2Phi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [genusSurf_in_pi1 1]
    have h0 : (1 - Int.ofNat 1 : Int) = 0 := rfl
    rw [h0]; rfl
  · have h1 : pi1OfHom s2Cob = pi1ZPow (pi1OfHom s2Cob) 1 := (pi1Comp_id_right _).symm
    calc pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob)
        = pi1Comp (pi1ZPow (pi1OfHom s2Cob) (1 - Int.ofNat 2)) (pi1OfHom s2Cob) := by
          rw [genusSurf_in_pi1 2]
      _ = pi1Comp (pi1ZPow (pi1OfHom s2Cob) (1 - Int.ofNat 2)) (pi1ZPow (pi1OfHom s2Cob) 1) :=
          congrArg (pi1Comp (pi1ZPow (pi1OfHom s2Cob) (1 - Int.ofNat 2))) h1
      _ = pi1ZPow (pi1OfHom s2Cob) ((1 - Int.ofNat 2) + 1) := (pi1ZPow_add _ _ _).symm
      _ = pi1ZPow (pi1OfHom s2Cob) 0 := by
          have h0 : (1 - Int.ofNat 2 : Int) + 1 = 0 := rfl
          rw [h0]
      _ = pi1Id cob2Cat.toSmallCat cob2Cat.unit := rfl
  · intro α β
    rcases cob2_zpow_rep α with ⟨k, rfl⟩
    rcases cob2_zpow_rep β with ⟨m, rfl⟩
    rw [← pi1ZPow_add, cob2Phi_zpow, cob2Phi_zpow, cob2Phi_zpow]
  · intro α β h
    rcases cob2_zpow_rep α with ⟨k, rfl⟩
    rcases cob2_zpow_rep β with ⟨m, rfl⟩
    rw [cob2Phi_zpow, cob2Phi_zpow] at h
    rw [h]
  · intro k
    exact ⟨pi1ZPow (pi1OfHom s2Cob) k, cob2Phi_zpow k⟩
  · have h1 : pi1OfHom s2Cob = pi1ZPow (pi1OfHom s2Cob) 1 := (pi1Comp_id_right _).symm
    calc cob2Phi (pi1OfHom s2Cob)
        = cob2Phi (pi1ZPow (pi1OfHom s2Cob) 1) := congrArg cob2Phi h1
      _ = 1 := cob2Phi_zpow 1
  · rw [genusSurf_in_pi1 1, cob2Phi_zpow]
    rfl
  · intro g
    rw [genusSurf_in_pi1 g, cob2Phi_zpow]
  · intro e
    rw [cob2Expr0_in_pi1 e, cob2Phi_zpow]
    have hpar := chiExpr_parity e
    omega

end OMA.P_mo_512737

theorem OMA.solution : type_of% @OMA.S_mo_512737.main :=
  ⟨OMA.P_mo_512737.part1_eckmann_hilton,
   OMA.P_mo_512737.part2_dagger_elim,
   OMA.P_mo_512737.part3_cob2⟩
