import OMAStatements.S_mo_109309

open OMA.S_mo_109309

namespace OMA.P_mo_109309

/-! ## Section 1: Homotopy Category Lemmas -/

lemma hcat_equiv_dom {H : HCat} {X Y : H.Obj} (e : HomotopyEquiv H X Y) :
    Nonempty (DominatedBy H X Y) ∧ Nonempty (DominatedBy H Y X) :=
  ⟨⟨{ sect := e.toFun, retr := e.invFun, retr_sect := e.left_inv }⟩,
   ⟨{ sect := e.invFun, retr := e.toFun, retr_sect := e.right_inv }⟩⟩

lemma hcat_dom_refl (H : HCat) (X : H.Obj) : Nonempty (DominatedBy H X X) :=
  ⟨{ sect := H.id X, retr := H.id X, retr_sect := H.id_comp (H.id X) }⟩

lemma hcat_dom_trans {H : HCat} {X Y Z : H.Obj}
    (d1 : DominatedBy H X Y) (d2 : DominatedBy H Y Z) : Nonempty (DominatedBy H X Z) :=
  ⟨{ sect := H.comp d2.sect d1.sect
     retr := H.comp d1.retr d2.retr
     retr_sect := by
       calc H.comp (H.comp d1.retr d2.retr) (H.comp d2.sect d1.sect)
           = H.comp (H.comp (H.comp d1.retr d2.retr) d2.sect) d1.sect := H.comp_assoc _ _ _
         _ = H.comp (H.comp d1.retr (H.comp d2.retr d2.sect)) d1.sect := by
             rw [← H.comp_assoc d1.retr d2.retr d2.sect]
         _ = H.comp (H.comp d1.retr (H.id Y)) d1.sect := by rw [d2.retr_sect]
         _ = H.comp d1.retr d1.sect := by rw [H.comp_id]
         _ = H.id X := d1.retr_sect }⟩

lemma hcat_dom_idem {H : HCat} {X K : H.Obj} (d : DominatedBy H X K) :
    ∃ e : Idempotent H K, e.endo = H.comp d.sect d.retr :=
  ⟨{ endo := H.comp d.sect d.retr
     idem := by
       calc H.comp (H.comp d.sect d.retr) (H.comp d.sect d.retr)
           = H.comp (H.comp (H.comp d.sect d.retr) d.sect) d.retr := H.comp_assoc _ _ _
         _ = H.comp (H.comp d.sect (H.comp d.retr d.sect)) d.retr := by
             rw [← H.comp_assoc d.sect d.retr d.sect]
         _ = H.comp (H.comp d.sect (H.id X)) d.retr := by rw [d.retr_sect]
         _ = H.comp d.sect d.retr := by rw [H.comp_id] }, rfl⟩

lemma hcat_splitting_equiv {H : HCat} {K X₁ X₂ : H.Obj} {e : Idempotent H K}
    (s₁ : Splitting e X₁) (s₂ : Splitting e X₂) : Nonempty (HomotopyEquiv H X₁ X₂) :=
  ⟨{ toFun := H.comp s₂.retr s₁.sect
     invFun := H.comp s₁.retr s₂.sect
     left_inv := by
       calc H.comp (H.comp s₁.retr s₂.sect) (H.comp s₂.retr s₁.sect)
           = H.comp (H.comp (H.comp s₁.retr s₂.sect) s₂.retr) s₁.sect := H.comp_assoc _ _ _
         _ = H.comp (H.comp s₁.retr (H.comp s₂.sect s₂.retr)) s₁.sect := by
             rw [← H.comp_assoc s₁.retr s₂.sect s₂.retr]
         _ = H.comp (H.comp s₁.retr e.endo) s₁.sect := by rw [s₂.sect_retr]
         _ = H.comp (H.comp s₁.retr (H.comp s₁.sect s₁.retr)) s₁.sect := by rw [← s₁.sect_retr]
         _ = H.comp (H.comp (H.comp s₁.retr s₁.sect) s₁.retr) s₁.sect := by
             rw [H.comp_assoc s₁.retr s₁.sect s₁.retr]
         _ = H.comp (H.comp (H.id X₁) s₁.retr) s₁.sect := by rw [s₁.retr_sect]
         _ = H.comp s₁.retr s₁.sect := by rw [H.id_comp]
         _ = H.id X₁ := s₁.retr_sect
     right_inv := by
       calc H.comp (H.comp s₂.retr s₁.sect) (H.comp s₁.retr s₂.sect)
           = H.comp (H.comp (H.comp s₂.retr s₁.sect) s₁.retr) s₂.sect := H.comp_assoc _ _ _
         _ = H.comp (H.comp s₂.retr (H.comp s₁.sect s₁.retr)) s₂.sect := by
             rw [← H.comp_assoc s₂.retr s₁.sect s₁.retr]
         _ = H.comp (H.comp s₂.retr e.endo) s₂.sect := by rw [s₁.sect_retr]
         _ = H.comp (H.comp s₂.retr (H.comp s₂.sect s₂.retr)) s₂.sect := by rw [← s₂.sect_retr]
         _ = H.comp (H.comp (H.comp s₂.retr s₂.sect) s₂.retr) s₂.sect := by
             rw [H.comp_assoc s₂.retr s₂.sect s₂.retr]
         _ = H.comp (H.comp (H.id X₂) s₂.retr) s₂.sect := by rw [s₂.retr_sect]
         _ = H.comp s₂.retr s₂.sect := by rw [H.id_comp]
         _ = H.id X₂ := s₂.retr_sect }⟩

/-! ## Section 2: RingData & Vector Algebra Helpers -/

lemma r_add_zero (R : RingData) (a : R.A) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma r_add_right_neg (R : RingData) (a : R.A) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

lemma r_neg_zero (R : RingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [r_add_zero] at h
  exact h

lemma r_neg_add (R : RingData) (a b : R.A) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have hsum : R.add (R.add (R.neg a) (R.neg b)) (R.add a b) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
      R.add_assoc a (R.neg b) b, R.add_left_neg, r_add_zero, R.add_left_neg]
  have h2 := congrArg (fun z => R.add z (R.neg (R.add a b))) hsum
  rw [R.add_assoc, r_add_right_neg, r_add_zero, R.zero_add] at h2
  exact h2.symm

lemma r_mul_zero (R : RingData) (r : R.A) : R.mul r R.zero = R.zero := by
  have h : R.add (R.mul r R.zero) (R.mul r R.zero) = R.add (R.mul r R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

lemma r_zero_mul (R : RingData) (r : R.A) : R.mul R.zero r = R.zero := by
  have h : R.add (R.mul R.zero r) (R.mul R.zero r) = R.add (R.mul R.zero r) R.zero := by
    rw [← R.right_distrib, R.zero_add, r_add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul R.zero r))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

lemma r_mul_neg (R : RingData) (r a : R.A) : R.mul r (R.neg a) = R.neg (R.mul r a) := by
  have hsum : R.add (R.mul r (R.neg a)) (R.mul r a) = R.zero := by
    rw [← R.left_distrib, R.add_left_neg, r_mul_zero]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul r a))) hsum
  rw [R.add_assoc, r_add_right_neg, r_add_zero, R.zero_add] at h2
  exact h2

lemma vecAdd_comm (R : RingData) {n : Nat} (x y : Fin n → R.A) :
    vecAdd R x y = vecAdd R y x := by
  funext i; exact R.add_comm (x i) (y i)

lemma vecAdd_assoc (R : RingData) {n : Nat} (x y z : Fin n → R.A) :
    vecAdd R (vecAdd R x y) z = vecAdd R x (vecAdd R y z) := by
  funext i; exact R.add_assoc (x i) (y i) (z i)

lemma vecAdd_zero (R : RingData) {n : Nat} (x : Fin n → R.A) :
    vecAdd R x (vecZero R n) = x := by
  funext i; exact r_add_zero R (x i)

lemma vecZero_add (R : RingData) {n : Nat} (x : Fin n → R.A) :
    vecAdd R (vecZero R n) x = x := by
  funext i; exact R.zero_add (x i)

lemma vecAdd_left_neg (R : RingData) {n : Nat} (x : Fin n → R.A) :
    vecAdd R (vecNeg R x) x = vecZero R n := by
  funext i; exact R.add_left_neg (x i)

lemma vecAdd_right_neg (R : RingData) {n : Nat} (x : Fin n → R.A) :
    vecAdd R x (vecNeg R x) = vecZero R n := by
  funext i; exact r_add_right_neg R (x i)

lemma vecSmul_add (R : RingData) {n : Nat} (r : R.A) (x y : Fin n → R.A) :
    vecSmul R r (vecAdd R x y) = vecAdd R (vecSmul R r x) (vecSmul R r y) := by
  funext i; exact R.left_distrib r (x i) (y i)

lemma vecSmul_assoc (R : RingData) {n : Nat} (r s : R.A) (x : Fin n → R.A) :
    vecSmul R r (vecSmul R s x) = vecSmul R (R.mul r s) x := by
  funext i; exact (R.mul_assoc r s (x i)).symm

lemma vecSmul_zero (R : RingData) {n : Nat} (r : R.A) :
    vecSmul R r (vecZero R n) = vecZero R n := by
  funext i; exact r_mul_zero R r

lemma fgProj_p_zero {R : RingData} (P : FGProj R) :
    P.p (vecZero R P.n) = vecZero R P.n := by
  have h := P.p_add (vecZero R P.n) (vecZero R P.n)
  rw [vecZero_add] at h
  funext j
  have hj := congrFun h j
  dsimp [vecAdd, vecZero] at hj
  have h2 := congrArg (R.add (R.neg (P.p (vecZero R P.n) j))) hj
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

lemma fgProj_p_neg {R : RingData} (P : FGProj R) (x : Fin P.n → R.A) :
    P.p (vecNeg R x) = vecNeg R (P.p x) := by
  have hsum : vecAdd R (P.p (vecNeg R x)) (P.p x) = vecZero R P.n := by
    rw [← P.p_add, vecAdd_left_neg, fgProj_p_zero]
  funext j
  have hj := congrFun hsum j
  dsimp [vecAdd, vecZero, vecNeg] at hj ⊢
  have h2 := congrArg (fun z => R.add z (R.neg (P.p x j))) hj
  rw [R.add_assoc, r_add_right_neg, r_add_zero, R.zero_add] at h2
  exact h2

lemma vecLeft_vecConcat {α : Type 0} {m n : Nat} (x : Fin m → α) (y : Fin n → α) :
    vecLeft (vecConcat x y) = x := by
  funext i
  dsimp [vecLeft, vecConcat]
  simp [i.isLt]

lemma vecRight_vecConcat {α : Type 0} {m n : Nat} (x : Fin m → α) (y : Fin n → α) :
    vecRight (vecConcat x y) = y := by
  funext j
  dsimp [vecRight, vecConcat]
  have hnot : ¬ (m + j.val < m) := by omega
  simp [hnot]

lemma vecConcat_vecLeft_vecRight {α : Type 0} {m n : Nat} (v : Fin (m + n) → α) :
    vecConcat (vecLeft v) (vecRight v) = v := by
  funext k
  dsimp [vecConcat, vecLeft, vecRight]
  split
  · rfl
  · next h =>
    have hvk := k.isLt
    exact congrArg v (Fin.ext (by dsimp; omega))

lemma vecLeft_add (R : RingData) {m n : Nat} (x y : Fin (m + n) → R.A) :
    vecLeft (vecAdd R x y) = vecAdd R (vecLeft x) (vecLeft y) := rfl

lemma vecRight_add (R : RingData) {m n : Nat} (x y : Fin (m + n) → R.A) :
    vecRight (vecAdd R x y) = vecAdd R (vecRight x) (vecRight y) := rfl

lemma vecLeft_smul (R : RingData) {m n : Nat} (r : R.A) (x : Fin (m + n) → R.A) :
    vecLeft (vecSmul R r x) = vecSmul R r (vecLeft x) := rfl

lemma vecRight_smul (R : RingData) {m n : Nat} (r : R.A) (x : Fin (m + n) → R.A) :
    vecRight (vecSmul R r x) = vecSmul R r (vecRight x) := rfl

lemma vecConcat_add (R : RingData) {m n : Nat} (x₁ x₂ : Fin m → R.A) (y₁ y₂ : Fin n → R.A) :
    vecConcat (vecAdd R x₁ x₂) (vecAdd R y₁ y₂) =
      vecAdd R (vecConcat x₁ y₁) (vecConcat x₂ y₂) := by
  funext k
  dsimp [vecConcat, vecAdd]
  split <;> rfl

lemma vecConcat_smul (R : RingData) {m n : Nat} (r : R.A) (x : Fin m → R.A) (y : Fin n → R.A) :
    vecConcat (vecSmul R r x) (vecSmul R r y) = vecSmul R r (vecConcat x y) := by
  funext k
  dsimp [vecConcat, vecSmul]
  split <;> rfl

/-! ## Section 3: FGProjIso Combinators -/

def isoRefl {R : RingData} (P : FGProj R) : FGProjIso R P P where
  toFun := fun x => x
  invFun := fun x => x
  to_add := fun _ _ => rfl
  to_smul := fun _ _ => rfl
  inv_add := fun _ _ => rfl
  inv_smul := fun _ _ => rfl
  to_im := fun x => P.p_idem x
  inv_im := fun y => P.p_idem y
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def isoSymm {R : RingData} {P Q : FGProj R} (f : FGProjIso R P Q) : FGProjIso R Q P where
  toFun := f.invFun
  invFun := f.toFun
  to_add := f.inv_add
  to_smul := f.inv_smul
  inv_add := f.to_add
  inv_smul := f.to_smul
  to_im := f.inv_im
  inv_im := f.to_im
  left_inv := f.right_inv
  right_inv := f.left_inv

def isoTrans {R : RingData} {P Q S : FGProj R}
    (f : FGProjIso R P Q) (g : FGProjIso R Q S) : FGProjIso R P S where
  toFun := fun x => g.toFun (f.toFun x)
  invFun := fun z => f.invFun (g.invFun z)
  to_add := fun x y => by rw [f.to_add, g.to_add]
  to_smul := fun r x => by rw [f.to_smul, g.to_smul]
  inv_add := fun x y => by rw [g.inv_add, f.inv_add]
  inv_smul := fun r x => by rw [g.inv_smul, f.inv_smul]
  to_im := fun x => by
    calc S.p (g.toFun (f.toFun (P.p x)))
        = S.p (g.toFun (Q.p (f.toFun (P.p x)))) := by rw [f.to_im]
      _ = g.toFun (Q.p (f.toFun (P.p x))) := g.to_im _
      _ = g.toFun (f.toFun (P.p x)) := by rw [f.to_im]
  inv_im := fun z => by
    calc P.p (f.invFun (g.invFun (S.p z)))
        = P.p (f.invFun (Q.p (g.invFun (S.p z)))) := by rw [g.inv_im]
      _ = f.invFun (Q.p (g.invFun (S.p z))) := f.inv_im _
      _ = f.invFun (g.invFun (S.p z)) := by rw [g.inv_im]
  left_inv := fun x => by
    calc f.invFun (g.invFun (g.toFun (f.toFun (P.p x))))
        = f.invFun (g.invFun (g.toFun (Q.p (f.toFun (P.p x))))) := by rw [f.to_im]
      _ = f.invFun (Q.p (f.toFun (P.p x))) := by rw [g.left_inv]
      _ = f.invFun (f.toFun (P.p x)) := by rw [f.to_im]
      _ = P.p x := f.left_inv x
  right_inv := fun z => by
    calc g.toFun (f.toFun (f.invFun (g.invFun (S.p z))))
        = g.toFun (f.toFun (f.invFun (Q.p (g.invFun (S.p z))))) := by rw [g.inv_im]
      _ = g.toFun (Q.p (g.invFun (S.p z))) := by rw [f.right_inv]
      _ = g.toFun (g.invFun (S.p z)) := by rw [g.inv_im]
      _ = S.p z := g.right_inv z

def isoOplusCongr {R : RingData} {P₁ P₂ Q₁ Q₂ : FGProj R}
    (f : FGProjIso R P₁ Q₁) (g : FGProjIso R P₂ Q₂) :
    FGProjIso R (P₁.oplus P₂) (Q₁.oplus Q₂) where
  toFun := fun v => vecConcat (f.toFun (vecLeft v)) (g.toFun (vecRight v))
  invFun := fun w => vecConcat (f.invFun (vecLeft w)) (g.invFun (vecRight w))
  to_add := fun x y => by
    erw [vecLeft_add, vecRight_add, f.to_add, g.to_add, vecConcat_add]; try rfl
  to_smul := fun r x => by
    erw [vecLeft_smul, vecRight_smul, f.to_smul, g.to_smul, vecConcat_smul]; try rfl
  inv_add := fun x y => by
    erw [vecLeft_add, vecRight_add, f.inv_add, g.inv_add, vecConcat_add]; try rfl
  inv_smul := fun r x => by
    erw [vecLeft_smul, vecRight_smul, f.inv_smul, g.inv_smul, vecConcat_smul]; try rfl
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      f.to_im, g.to_im]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      f.inv_im, g.inv_im]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      f.left_inv, g.left_inv]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      f.right_inv, g.right_inv]

def isoOplusComm {R : RingData} (P Q : FGProj R) : FGProjIso R (P.oplus Q) (Q.oplus P) where
  toFun := fun v => vecConcat (vecRight v) (vecLeft v)
  invFun := fun w => vecConcat (vecRight w) (vecLeft w)
  to_add := fun x y => vecConcat_add R _ _ _ _
  to_smul := fun r x => vecConcat_smul R r _ _
  inv_add := fun x y => vecConcat_add R _ _ _ _
  inv_smul := fun r x => vecConcat_smul R r _ _
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      Q.p_idem, P.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      P.p_idem, Q.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat]

def isoOplusAssoc {R : RingData} (P Q S : FGProj R) :
    FGProjIso R ((P.oplus Q).oplus S) (P.oplus (Q.oplus S)) where
  toFun := fun v => vecConcat (vecLeft (vecLeft v)) (vecConcat (vecRight (vecLeft v)) (vecRight v))
  invFun := fun w => vecConcat (vecConcat (vecLeft w) (vecLeft (vecRight w))) (vecRight (vecRight w))
  to_add := fun x y => by
    let x' : Fin ((P.n + Q.n) + S.n) → R.A := x
    let y' : Fin ((P.n + Q.n) + S.n) → R.A := y
    change vecConcat (vecLeft (vecLeft (vecAdd R x' y')))
        (vecConcat (vecRight (vecLeft (vecAdd R x' y'))) (vecRight (vecAdd R x' y'))) =
      vecAdd R (vecConcat (vecLeft (vecLeft x')) (vecConcat (vecRight (vecLeft x')) (vecRight x')))
        (vecConcat (vecLeft (vecLeft y')) (vecConcat (vecRight (vecLeft y')) (vecRight y')))
    rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecConcat_add, vecConcat_add]
  to_smul := fun r x => by
    let x' : Fin ((P.n + Q.n) + S.n) → R.A := x
    change vecConcat (vecLeft (vecLeft (vecSmul R r x')))
        (vecConcat (vecRight (vecLeft (vecSmul R r x'))) (vecRight (vecSmul R r x'))) =
      vecSmul R r (vecConcat (vecLeft (vecLeft x')) (vecConcat (vecRight (vecLeft x')) (vecRight x')))
    rw [vecLeft_smul, vecRight_smul, vecLeft_smul, vecRight_smul, vecConcat_smul, vecConcat_smul]
  inv_add := fun x y => by
    erw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecConcat_add, vecConcat_add]; try rfl
  inv_smul := fun r x => by
    erw [vecLeft_smul, vecRight_smul, vecLeft_smul, vecRight_smul, vecConcat_smul, vecConcat_smul]; try rfl
  to_im := fun x => by
    dsimp [FGProj.oplus]
    erw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      P.p_idem, Q.p_idem, S.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    erw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      P.p_idem, Q.p_idem, S.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    erw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    erw [vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat,
      vecLeft_vecConcat, vecRight_vecConcat, vecLeft_vecConcat, vecRight_vecConcat]

def isoOplusZeroRight {R : RingData} (P : FGProj R) :
    FGProjIso R (P.oplus (fgFree R 0)) P where
  toFun := vecLeft
  invFun := fun x => vecConcat x (fun i => i.elim0)
  to_add := fun _ _ => rfl
  to_smul := fun _ _ => rfl
  inv_add := fun x y => by
    erw [← vecConcat_add]
    congr 1
    funext i; exact Fin.elim0 ⟨i.val, i.isLt⟩
  inv_smul := fun r x => by
    erw [← vecConcat_smul]
    congr 1
    funext i; exact Fin.elim0 ⟨i.val, i.isLt⟩
  to_im := fun x => by
    dsimp [FGProj.oplus]
    erw [vecLeft_vecConcat, P.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus, fgFree]
    erw [vecLeft_vecConcat, vecRight_vecConcat, P.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus, fgFree]
    erw [vecLeft_vecConcat]
    have hr : vecRight x = (fun i : Fin 0 => i.elim0) := by
      funext i; exact i.elim0
    erw [hr]
  right_inv := fun y => by
    dsimp [fgFree]
    erw [vecLeft_vecConcat]

def isoOplusZeroLeft {R : RingData} (P : FGProj R) :
    FGProjIso R ((fgFree R 0).oplus P) P :=
  isoTrans (isoOplusComm (fgFree R 0) P) (isoOplusZeroRight P)

def isoFreeAdd {R : RingData} (m n : Nat) :
    FGProjIso R ((fgFree R m).oplus (fgFree R n)) (fgFree R (m + n)) where
  toFun := fun x => x
  invFun := fun y => y
  to_add := fun _ _ => rfl
  to_smul := fun _ _ => rfl
  inv_add := fun _ _ => rfl
  inv_smul := fun _ _ => rfl
  to_im := fun _ => rfl
  inv_im := fun y => by
    dsimp [FGProj.oplus, fgFree]
    exact vecConcat_vecLeft_vecRight y
  left_inv := fun x => by
    dsimp [FGProj.oplus, fgFree]
  right_inv := fun _ => rfl

def isoFreeEq {R : RingData} {m n : Nat} (h : m = n) :
    FGProjIso R (fgFree R m) (fgFree R n) := by
  subst h
  exact isoRefl (fgFree R m)

/-! ## Section 4: Part 3b (Complement & Eilenberg Swindle Exactness) -/

def projComplIso (R : RingData) (P : FGProj R) :
    FGProjIso R (P.oplus P.compl) (fgFree R P.n) where
  toFun := fun v => vecAdd R (vecLeft v) (vecRight v)
  invFun := fun y => vecConcat (P.p y) (P.compl.p y)
  to_add := fun x y => by
    erw [vecLeft_add, vecRight_add]
    funext i
    dsimp [vecAdd]
    erw [R.add_assoc, ← R.add_assoc (vecLeft y i) (vecRight x i) (vecRight y i),
      R.add_comm (vecLeft y i) (vecRight x i), R.add_assoc, ← R.add_assoc (vecLeft x i)]
    rfl
  to_smul := fun r x => by
    erw [vecLeft_smul, vecRight_smul]
    exact (vecSmul_add R r (vecLeft x) (vecRight x)).symm
  inv_add := fun x y => by
    let x' : Fin P.n → R.A := x
    let y' : Fin P.n → R.A := y
    change vecConcat (P.p (vecAdd R x' y')) (P.compl.p (vecAdd R x' y')) =
      vecAdd R (vecConcat (P.p x') (P.compl.p x')) (vecConcat (P.p y') (P.compl.p y'))
    erw [P.p_add, P.compl.p_add, vecConcat_add]
  inv_smul := fun r x => by
    let x' : Fin P.n → R.A := x
    change vecConcat (P.p (vecSmul R r x')) (P.compl.p (vecSmul R r x')) =
      vecSmul R r (vecConcat (P.p x') (P.compl.p x'))
    erw [P.p_smul, P.compl.p_smul, vecConcat_smul]
  to_im := fun _ => rfl
  inv_im := fun y => by
    let y' : Fin P.n → R.A := y
    change vecConcat (P.p (vecLeft (vecConcat (P.p y') (P.compl.p y'))))
        (P.compl.p (vecRight (vecConcat (P.p y') (P.compl.p y')))) =
      vecConcat (P.p y') (P.compl.p y')
    erw [vecLeft_vecConcat, vecRight_vecConcat, P.p_idem, P.compl.p_idem]
  left_inv := fun x => by
    let xL : Fin P.n → R.A := vecLeft x
    let xR : Fin P.n → R.A := vecRight x
    change vecConcat
        (P.p (vecAdd R (vecLeft (vecConcat (P.p xL) (P.compl.p xR)))
          (vecRight (vecConcat (P.p xL) (P.compl.p xR)))))
        (P.compl.p (vecAdd R (vecLeft (vecConcat (P.p xL) (P.compl.p xR)))
          (vecRight (vecConcat (P.p xL) (P.compl.p xR))))) =
      vecConcat (P.p xL) (P.compl.p xR)
    erw [vecLeft_vecConcat, vecRight_vecConcat]
    have hp : P.p (vecAdd R (P.p xL) (P.compl.p xR)) = P.p xL := by
      erw [P.p_add, P.p_idem]
      have hpc : P.p (P.compl.p xR) = vecZero R P.n := by
        dsimp [FGProj.compl]
        erw [P.p_add, fgProj_p_neg, P.p_idem, vecAdd_right_neg]
      erw [hpc, vecAdd_zero]
    have hpc : P.compl.p (vecAdd R (P.p xL) (P.compl.p xR)) = P.compl.p xR := by
      erw [P.compl.p_add, P.compl.p_idem]
      have hcp : P.compl.p (P.p xL) = vecZero R P.n := by
        dsimp [FGProj.compl]
        erw [P.p_idem, vecAdd_right_neg]
      erw [hcp, vecZero_add]
    erw [hp, hpc]
  right_inv := fun y => by
    let y' : Fin P.n → R.A := y
    change vecAdd R (vecLeft (vecConcat (P.p y') (P.compl.p y')))
        (vecRight (vecConcat (P.p y') (P.compl.p y'))) = y'
    erw [vecLeft_vecConcat, vecRight_vecConcat]
    funext i
    dsimp [FGProj.compl, vecAdd, vecNeg]
    rw [R.add_comm (P.p y' i), R.add_assoc, R.add_left_neg, r_add_zero]

lemma proj_comp_compl (R : RingData) (P : FGProj R) (x : Fin P.n → R.A) :
    P.p (P.compl.p x) = vecZero R P.n := by
  dsimp [FGProj.compl]
  rw [P.p_add, fgProj_p_neg, P.p_idem, vecAdd_right_neg]

lemma compl_comp_proj (R : RingData) (P : FGProj R) (x : Fin P.n → R.A) :
    P.compl.p (P.p x) = vecZero R P.n := by
  dsimp [FGProj.compl]
  rw [P.p_idem, vecAdd_right_neg]

lemma ker_proj_iff_im_compl (R : RingData) (P : FGProj R) (x : Fin P.n → R.A) :
    P.p x = vecZero R P.n ↔ ∃ y, P.compl.p y = x := by
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    dsimp [FGProj.compl]
    rw [hx, show vecNeg R (vecZero R P.n) = vecZero R P.n from by
      funext i; exact r_neg_zero R, vecAdd_zero]
  · rintro ⟨y, rfl⟩
    exact proj_comp_compl R P y

lemma ker_compl_iff_im_proj (R : RingData) (P : FGProj R) (x : Fin P.n → R.A) :
    P.compl.p x = vecZero R P.n ↔ ∃ y, P.p y = x := by
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    dsimp [FGProj.compl] at hx
    funext i
    have hi := congrFun hx i
    dsimp [vecAdd, vecNeg, vecZero] at hi
    have h2 := congrArg (fun z => R.add z (P.p x i)) hi
    rw [R.add_assoc, R.add_left_neg, r_add_zero, R.zero_add] at h2
    exact h2.symm
  · rintro ⟨y, rfl⟩
    exact compl_comp_proj R P y

/-! ## Section 5: Part 2, Part 3a, Part 4 (K₀, K̃₀, Wall Obstruction, Mather) -/

lemma k0TildeRel_refl (R : RingData) (P : FGProj R) : K0TildeRel R P P :=
  ⟨0, 0, ⟨isoRefl _⟩⟩

lemma k0TildeRel_symm {R : RingData} {P Q : FGProj R} (h : K0TildeRel R P Q) :
    K0TildeRel R Q P := by
  rcases h with ⟨m, n, ⟨f⟩⟩
  exact ⟨n, m, ⟨isoSymm f⟩⟩

lemma k0TildeRel_trans {R : RingData} {P Q S : FGProj R}
    (h1 : K0TildeRel R P Q) (h2 : K0TildeRel R Q S) : K0TildeRel R P S := by
  rcases h1 with ⟨m₁, n₁, ⟨f⟩⟩
  rcases h2 with ⟨m₂, n₂, ⟨g⟩⟩
  refine ⟨m₁ + m₂, n₂ + n₁, ⟨?_⟩⟩
  have a1 : FGProjIso R (P.oplus (fgFree R (m₁ + m₂)))
      ((P.oplus (fgFree R m₁)).oplus (fgFree R m₂)) :=
    isoTrans (isoOplusCongr (isoRefl P) (isoSymm (isoFreeAdd m₁ m₂)))
      (isoSymm (isoOplusAssoc P (fgFree R m₁) (fgFree R m₂)))
  have a2 : FGProjIso R ((P.oplus (fgFree R m₁)).oplus (fgFree R m₂))
      ((Q.oplus (fgFree R n₁)).oplus (fgFree R m₂)) :=
    isoOplusCongr f (isoRefl _)
  have a3 : FGProjIso R ((Q.oplus (fgFree R n₁)).oplus (fgFree R m₂))
      ((Q.oplus (fgFree R m₂)).oplus (fgFree R n₁)) :=
    isoTrans (isoOplusAssoc _ _ _)
      (isoTrans (isoOplusCongr (isoRefl Q) (isoOplusComm _ _))
        (isoSymm (isoOplusAssoc _ _ _)))
  have a4 : FGProjIso R ((Q.oplus (fgFree R m₂)).oplus (fgFree R n₁))
      ((S.oplus (fgFree R n₂)).oplus (fgFree R n₁)) :=
    isoOplusCongr g (isoRefl _)
  have a5 : FGProjIso R ((S.oplus (fgFree R n₂)).oplus (fgFree R n₁))
      (S.oplus (fgFree R (n₂ + n₁))) :=
    isoTrans (isoOplusAssoc _ _ _) (isoOplusCongr (isoRefl S) (isoFreeAdd n₂ n₁))
  exact isoTrans a1 (isoTrans a2 (isoTrans a3 (isoTrans a4 a5)))

lemma k0Tilde_exact {R : RingData} {P Q : FGProj R}
    (h : k0TildeClass R P = k0TildeClass R Q) : K0TildeRel R P Q := by
  let f : K0Tilde R → Prop := Quot.lift (fun X => K0TildeRel R P X)
    (fun X Y hXY => propext ⟨fun hPX => k0TildeRel_trans hPX hXY,
      fun hPY => k0TildeRel_trans hPY (k0TildeRel_symm hXY)⟩)
  have h1 : f (k0TildeClass R P) := k0TildeRel_refl R P
  rw [h] at h1
  exact h1

lemma k0Tilde_criterion (R : RingData) (P : FGProj R) :
    k0TildeClass R P = k0TildeZero R ↔
      ∃ m n : Nat, Nonempty (FGProjIso R (P.oplus (fgFree R m)) (fgFree R n)) := by
  constructor
  · intro h
    have hr := k0Tilde_exact h
    rcases hr with ⟨m, n, ⟨f⟩⟩
    exact ⟨m, n, ⟨isoTrans f (isoOplusZeroLeft (fgFree R n))⟩⟩
  · rintro ⟨m, n, ⟨f⟩⟩
    apply Quot.sound
    exact ⟨m, n, ⟨isoTrans f (isoSymm (isoOplusZeroLeft (fgFree R n)))⟩⟩

lemma altPair_free {R : RingData} :
    ∀ ts : List (FGProj R), (∀ P ∈ ts, P = fgFree R P.n) →
      (∃ a, Nonempty (FGProjIso R (altPair ts).1 (fgFree R a))) ∧
      (∃ b, Nonempty (FGProjIso R (altPair ts).2 (fgFree R b)))
  | [], _ => ⟨⟨0, ⟨isoRefl _⟩⟩, ⟨0, ⟨isoRefl _⟩⟩⟩
  | P :: Ps, hfree => by
    have hP : P = fgFree R P.n := hfree P (List.Mem.head _)
    have ih := altPair_free Ps (fun Q hQ => hfree Q (List.Mem.tail _ hQ))
    rcases ih with ⟨⟨a, ⟨fa⟩⟩, ⟨b, ⟨fb⟩⟩⟩
    dsimp [altPair]
    constructor
    · refine ⟨P.n + b, ⟨?_⟩⟩
      rw [hP]
      exact isoTrans (isoOplusCongr (isoRefl _) fb) (isoFreeAdd P.n b)
    · exact ⟨a, ⟨fa⟩⟩

lemma wall_free_vanishes (R : RingData) (C : ProjComplex R) (hfree : IsFreeComplex C) :
    wallObstructionTilde C.terms = k0TildeZero R := by
  dsimp [wallObstructionTilde]
  have hf := altPair_free C.terms hfree
  rcases hf with ⟨⟨a, ⟨fa⟩⟩, ⟨b, ⟨fb⟩⟩⟩
  let ev := (altPair C.terms).1
  let od := (altPair C.terms).2
  change k0TildeClass R (ev.oplus od.compl) = k0TildeZero R
  rw [k0Tilde_criterion]
  refine ⟨b, a + od.n, ⟨?_⟩⟩
  have s1 : FGProjIso R ((ev.oplus od.compl).oplus (fgFree R b))
      (ev.oplus (od.compl.oplus (fgFree R b))) :=
    isoOplusAssoc _ _ _
  have s2 : FGProjIso R (ev.oplus (od.compl.oplus (fgFree R b)))
      ((fgFree R a).oplus (od.oplus od.compl)) :=
    isoOplusCongr fa (isoTrans (isoOplusComm _ _) (isoOplusCongr (isoSymm fb) (isoRefl _)))
  have s3 : FGProjIso R ((fgFree R a).oplus (od.oplus od.compl))
      (fgFree R (a + od.n)) :=
    isoTrans (isoOplusCongr (isoRefl _) (projComplIso R od)) (isoFreeAdd a od.n)
  exact isoTrans s1 (isoTrans s2 s3)

lemma altPair_oplusTerms {R : RingData} :
    ∀ (ts₁ ts₂ : List (FGProj R)),
      Nonempty (FGProjIso R (altPair (oplusTerms ts₁ ts₂)).1
        ((altPair ts₁).1.oplus (altPair ts₂).1)) ∧
      Nonempty (FGProjIso R (altPair (oplusTerms ts₁ ts₂)).2
        ((altPair ts₁).2.oplus (altPair ts₂).2))
  | [], ys => by
    dsimp [oplusTerms, altPair]
    exact ⟨⟨isoSymm (isoOplusZeroLeft _)⟩, ⟨isoSymm (isoOplusZeroLeft _)⟩⟩
  | x :: xs, [] => by
    dsimp [oplusTerms, altPair]
    exact ⟨⟨isoSymm (isoOplusZeroRight _)⟩, ⟨isoSymm (isoOplusZeroRight _)⟩⟩
  | x :: xs, y :: ys => by
    dsimp [oplusTerms, altPair]
    have ih := altPair_oplusTerms xs ys
    rcases ih with ⟨⟨f1⟩, ⟨f2⟩⟩
    constructor
    · refine ⟨?_⟩
      have s1 : FGProjIso R ((x.oplus y).oplus (altPair (oplusTerms xs ys)).2)
          ((x.oplus y).oplus ((altPair xs).2.oplus (altPair ys).2)) :=
        isoOplusCongr (isoRefl _) f2
      have s2 : FGProjIso R ((x.oplus y).oplus ((altPair xs).2.oplus (altPair ys).2))
          ((x.oplus (altPair xs).2).oplus (y.oplus (altPair ys).2)) :=
        isoTrans (isoOplusAssoc _ _ _)
          (isoTrans (isoOplusCongr (isoRefl x)
            (isoTrans (isoSymm (isoOplusAssoc _ _ _))
              (isoTrans (isoOplusCongr (isoOplusComm y _) (isoRefl _))
                (isoOplusAssoc _ _ _))))
            (isoSymm (isoOplusAssoc _ _ _)))
      exact isoTrans s1 s2
    · exact ⟨f1⟩

lemma wallObstruction_oplus (R : RingData) (ts₁ ts₂ : List (FGProj R)) :
    wallObstruction (oplusTerms ts₁ ts₂) =
      Quot.mk (K0Rel R)
        ((altPair ts₁).1.oplus (altPair ts₂).1, (altPair ts₁).2.oplus (altPair ts₂).2) := by
  apply Quot.sound
  rcases altPair_oplusTerms ts₁ ts₂ with ⟨⟨f1⟩, ⟨f2⟩⟩
  refine ⟨0, ⟨?_⟩⟩
  exact isoOplusCongr (isoOplusCongr f1 (isoSymm f2)) (isoRefl _)

lemma wallObstruction_shift_cancel (R : RingData) (ts : List (FGProj R)) :
    Quot.mk (K0Rel R)
      ((altPair ts).1.oplus (altPair (shiftTerms ts)).1,
       (altPair ts).2.oplus (altPair (shiftTerms ts)).2) = k0Zero R := by
  apply Quot.sound
  dsimp [shiftTerms, altPair]
  refine ⟨0, ⟨?_⟩⟩
  have s1 : FGProjIso R
      ((((altPair ts).1.oplus ((fgFree R 0).oplus (altPair ts).2)).oplus (fgFree R 0)).oplus
        (fgFree R 0))
      ((altPair ts).1.oplus (altPair ts).2) :=
    isoTrans (isoOplusZeroRight _)
      (isoTrans (isoOplusZeroRight _)
        (isoOplusCongr (isoRefl _) (isoOplusZeroLeft _)))
  have s2 : FGProjIso R ((altPair ts).1.oplus (altPair ts).2)
      ((altPair ts).2.oplus (altPair ts).1) :=
    isoOplusComm _ _
  have s3 : FGProjIso R ((altPair ts).2.oplus (altPair ts).1)
      (((fgFree R 0).oplus ((altPair ts).2.oplus (altPair ts).1)).oplus (fgFree R 0)) :=
    isoSymm (isoTrans (isoOplusZeroRight _) (isoOplusZeroLeft _))
  exact isoTrans s1 (isoTrans s2 s3)

lemma mather_s1 (R : RingData) (C : ProjComplex R) :
    wallObstruction (tensorS1Terms C.terms) = k0Zero R ∧
    wallObstructionTilde (tensorS1Terms C.terms) = k0TildeZero R := by
  constructor
  · dsimp [tensorS1Terms]
    rw [wallObstruction_oplus, wallObstruction_shift_cancel]
  · dsimp [wallObstructionTilde, tensorS1Terms]
    rcases altPair_oplusTerms C.terms (shiftTerms C.terms) with ⟨⟨f1⟩, ⟨f2⟩⟩
    dsimp [shiftTerms, altPair] at f1 f2
    let ev := (altPair C.terms).1
    let od := (altPair C.terms).2
    let ev' := (altPair (oplusTerms C.terms (fgFree R 0 :: C.terms))).1
    let od' := (altPair (oplusTerms C.terms (fgFree R 0 :: C.terms))).2
    have h_ev_od : FGProjIso R ev' od' :=
      isoTrans f1 (isoTrans (isoOplusCongr (isoRefl ev) (isoOplusZeroLeft od))
        (isoTrans (isoOplusComm ev od) (isoSymm f2)))
    change k0TildeClass R (ev'.oplus od'.compl) = k0TildeZero R
    rw [k0Tilde_criterion]
    refine ⟨0, od'.n, ⟨?_⟩⟩
    exact isoTrans (isoOplusZeroRight _) (isoTrans (isoOplusCongr h_ev_od (isoRefl _)) (projComplIso R od'))

/-! ## Section 6: Part 5a (Every f.g. projective module over 𝔽₂ is free) -/

def zBasis (n : Nat) (j : Fin n) : Fin n → Fin 2 :=
  fun i => if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩

def zTrunc (n k : Nat) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i.val < k then x i else ⟨0, by decide⟩

lemma zTrunc_zero (n : Nat) (x : Fin n → Fin 2) :
    zTrunc n 0 x = vecZero ringZ2 n := by
  funext i
  dsimp [zTrunc, vecZero, ringZ2]

lemma zTrunc_full (n : Nat) (x : Fin n → Fin 2) :
    zTrunc n n x = x := by
  funext i
  dsimp [zTrunc]
  simp [i.isLt]

lemma zTrunc_succ (n k : Nat) (hk : k < n) (x : Fin n → Fin 2) :
    zTrunc n (k + 1) x =
      vecAdd ringZ2 (zTrunc n k x) (vecSmul ringZ2 (x ⟨k, hk⟩) (zBasis n ⟨k, hk⟩)) := by
  funext i
  apply Fin.ext
  dsimp [zTrunc, vecAdd, vecSmul, zBasis, ringZ2]
  by_cases hi : i.val < k
  · have hi1 : i.val < k + 1 := by omega
    have hne : i ≠ ⟨k, hk⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    simp [hi, hi1, hne]
    exact (Nat.mod_eq_of_lt (x i).isLt).symm
  · by_cases heq : i.val = k
    · have hi1 : i.val < k + 1 := by omega
      have hieq : i = ⟨k, hk⟩ := Fin.ext heq
      simp [hi, hi1, hieq]
      exact (Nat.mod_eq_of_lt (x ⟨k, hk⟩).isLt).symm
    · have hi1 : ¬ (i.val < k + 1) := by omega
      have hne : i ≠ ⟨k, hk⟩ := by
        intro heq2; apply heq; exact congrArg Fin.val heq2
      simp [hi, hi1, hne]

lemma z2_basis_zero_all {n : Nat} (p : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → Fin 2))
    (p_add : ∀ x y, p (vecAdd ringZ2 x y) = vecAdd ringZ2 (p x) (p y))
    (p_smul : ∀ r x, p (vecSmul ringZ2 r x) = vecSmul ringZ2 r (p x))
    (hb : ∀ j : Fin (n + 1), (p (zBasis (n + 1) j)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩) :
    ∀ x : Fin (n + 1) → Fin 2, (p x) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := by
  have hp0 : p (vecZero ringZ2 (n + 1)) = vecZero ringZ2 (n + 1) := by
    have h := p_smul ⟨0, by decide⟩ (vecZero ringZ2 (n + 1))
    have hz : vecSmul ringZ2 ⟨0, by decide⟩ (vecZero ringZ2 (n + 1)) = vecZero ringZ2 (n + 1) := by
      funext i; apply Fin.ext; dsimp [vecSmul, vecZero, ringZ2]
    rw [hz] at h
    rw [h]
    funext i
    apply Fin.ext
    dsimp [vecSmul, vecZero, ringZ2]
    rw [Nat.zero_mul]
  have hk_lem : ∀ k ≤ n + 1, ∀ x : Fin (n + 1) → Fin 2,
      (p (zTrunc (n + 1) k x)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := by
    intro k hk x
    induction k with
    | zero =>
      rw [zTrunc_zero, hp0]
      rfl
    | succ k ih =>
      have hk' : k < n + 1 := by omega
      erw [zTrunc_succ (n + 1) k hk' x, p_add, p_smul]
      apply Fin.ext
      have h1v : (p (zTrunc (n + 1) k x) ⟨0, Nat.zero_lt_succ n⟩).val = 0 :=
        congrArg Fin.val (ih (by omega))
      have h2v : (p (zBasis (n + 1) ⟨k, hk'⟩) ⟨0, Nat.zero_lt_succ n⟩).val = 0 :=
        congrArg Fin.val (hb ⟨k, hk'⟩)
      dsimp [vecAdd, vecSmul, ringZ2]
      change ((p (zTrunc (n + 1) k x) ⟨0, Nat.zero_lt_succ n⟩).val +
          ((x ⟨k, hk'⟩).val * (p (zBasis (n + 1) ⟨k, hk'⟩) ⟨0, Nat.zero_lt_succ n⟩).val) % 2) % 2 = 0
      rw [h1v, h2v]
      have h2 : ∀ a : Fin 2, (0 + (a.val * 0) % 2) % 2 = 0 := by decide
      exact h2 (x ⟨k, hk'⟩)
  intro x
  rw [← zTrunc_full (n + 1) x]
  exact hk_lem (n + 1) (Nat.le_refl _) x

lemma z2_find_pivot {n : Nat} (p : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → Fin 2)) :
    (∃ j : Fin (n + 1), (p (zBasis (n + 1) j)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨1, by decide⟩) ∨
    (∀ j : Fin (n + 1), (p (zBasis (n + 1) j)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩) := by
  have hprefix : ∀ k ≤ n + 1,
      (∃ j : Fin (n + 1), j.val < k ∧
        (p (zBasis (n + 1) j)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨1, by decide⟩) ∨
      (∀ j : Fin (n + 1), j.val < k →
        (p (zBasis (n + 1) j)) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩) := by
    intro k hk
    induction k with
    | zero =>
      right; intro j hj; omega
    | succ k ih =>
      rcases ih (by omega) with ⟨j, hj1, hj2⟩ | hall
      · left; exact ⟨j, by omega, hj2⟩
      · have hk' : k < n + 1 := by omega
        let val := (p (zBasis (n + 1) ⟨k, hk'⟩)) ⟨0, Nat.zero_lt_succ n⟩
        have h01_lem : ∀ v : Fin 2, v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ := by decide
        rcases h01_lem val with h0 | h1
        · right
          intro j hj
          by_cases hjk : j.val < k
          · exact hall j hjk
          · have heq : j = ⟨k, hk'⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact h0
        · left
          exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, h1⟩
  rcases hprefix (n + 1) (Nat.le_refl _) with ⟨j, _, hj⟩ | hall
  · left; exact ⟨j, hj⟩
  · right; intro j; exact hall j j.isLt

def zTail {n : Nat} (v : Fin (n + 1) → Fin 2) : Fin n → Fin 2 :=
  fun i => v ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩

def zCons0 {n : Nat} (w : Fin n → Fin 2) : Fin (n + 1) → Fin 2 :=
  fun i => if h : i.val = 0 then ⟨0, by decide⟩ else w ⟨i.val - 1, by omega⟩

lemma zTail_zCons0 {n : Nat} (w : Fin n → Fin 2) : zTail (zCons0 w) = w := by
  funext i
  dsimp [zTail, zCons0]

lemma zCons0_zTail {n : Nat} (v : Fin (n + 1) → Fin 2)
    (hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩) :
    zCons0 (zTail v) = v := by
  funext i
  dsimp [zCons0, zTail]
  split
  · next h =>
    have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
    rw [hi, hv0]
    rfl
  · next h =>
    have his := i.isLt
    exact congrArg v (Fin.ext (by dsimp; omega))

lemma zTail_add {n : Nat} (x y : Fin (n + 1) → Fin 2) :
    zTail (vecAdd ringZ2 x y) = vecAdd ringZ2 (zTail x) (zTail y) := rfl

lemma zTail_smul {n : Nat} (r : Fin 2) (x : Fin (n + 1) → Fin 2) :
    zTail (vecSmul ringZ2 r x) = vecSmul ringZ2 r (zTail x) := rfl

lemma zCons0_add {n : Nat} (x y : Fin n → Fin 2) :
    zCons0 (vecAdd ringZ2 x y) = vecAdd ringZ2 (zCons0 x) (zCons0 y) := by
  funext i
  dsimp [zCons0, vecAdd, ringZ2]
  split
  · rfl
  · rfl

lemma zCons0_smul {n : Nat} (r : Fin 2) (x : Fin n → Fin 2) :
    zCons0 (vecSmul ringZ2 r x) = vecSmul ringZ2 r (zCons0 x) := by
  funext i
  dsimp [zCons0, vecSmul, ringZ2]
  split
  · apply Fin.ext; dsimp
  · rfl

lemma z2_proj_free_aux :
    ∀ k : Nat, ∀ P : FGProj ringZ2, P.n = k →
      ∃ r : Nat, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r))
  | 0, P, hn => by
    rcases P with ⟨pn, p, padd, psmul, pidem⟩
    dsimp at hn
    subst hn
    refine ⟨0, ⟨{
      toFun := fun x => x
      invFun := fun y => y
      to_add := fun _ _ => rfl
      to_smul := fun _ _ => rfl
      inv_add := fun _ _ => rfl
      inv_smul := fun _ _ => rfl
      to_im := fun _ => rfl
      inv_im := fun y => by funext i; exact i.elim0
      left_inv := fun x => by funext i; exact i.elim0
      right_inv := fun y => by funext i; exact i.elim0
    }⟩⟩
  | n + 1, P, hn => by
    rcases P with ⟨pn, p, padd, psmul, pidem⟩
    dsimp at hn
    subst hn
    let P0 : FGProj ringZ2 := ⟨n + 1, p, padd, psmul, pidem⟩
    rcases z2_find_pivot p with ⟨j, hj⟩ | hall
    · let e : Fin (n + 1) → Fin 2 := p (zBasis (n + 1) j)
      have he_im : p e = e := pidem _
      have he0 : e ⟨0, Nat.zero_lt_succ n⟩ = ⟨1, by decide⟩ := hj
      let pi0 : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → Fin 2) :=
        fun v => vecAdd ringZ2 v (vecSmul ringZ2 (v ⟨0, Nat.zero_lt_succ n⟩) e)
      have hpi0_add : ∀ x y, pi0 (vecAdd ringZ2 x y) = vecAdd ringZ2 (pi0 x) (pi0 y) := by
        intro x y; funext i
        dsimp [pi0, vecAdd, vecSmul, ringZ2]
        have h2 : ∀ a b c d f : Fin 2,
            (((a.val + b.val) % 2) + (((c.val + d.val) % 2 * f.val) % 2)) % 2 =
            (((a.val + (c.val * f.val) % 2) % 2) + ((b.val + (d.val * f.val) % 2) % 2)) % 2 := by
          decide
        exact Fin.ext (h2 (x i) (y i) (x ⟨0, Nat.zero_lt_succ n⟩)
          (y ⟨0, Nat.zero_lt_succ n⟩) (e i))
      have hpi0_smul : ∀ r x, pi0 (vecSmul ringZ2 r x) = vecSmul ringZ2 r (pi0 x) := by
        intro r x; funext i
        dsimp [pi0, vecAdd, vecSmul, ringZ2]
        have h2 : ∀ r a b f : Fin 2,
            ((r.val * a.val) % 2 + (((r.val * b.val) % 2 * f.val) % 2)) % 2 =
            (r.val * ((a.val + (b.val * f.val) % 2) % 2)) % 2 := by decide
        exact Fin.ext (h2 r (x i) (x ⟨0, Nat.zero_lt_succ n⟩) (e i))
      have hpi0_zero : ∀ v, (pi0 v) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := by
        intro v
        apply Fin.ext
        have he0v : (e ⟨0, Nat.zero_lt_succ n⟩).val = 1 := congrArg Fin.val he0
        dsimp [pi0, vecAdd, vecSmul, ringZ2]
        change ((v ⟨0, Nat.zero_lt_succ n⟩).val +
            ((v ⟨0, Nat.zero_lt_succ n⟩).val * (e ⟨0, Nat.zero_lt_succ n⟩).val) % 2) % 2 = 0
        rw [he0v]
        have h2 : ∀ a : Fin 2, (a.val + (a.val * 1) % 2) % 2 = 0 := by decide
        exact h2 (v ⟨0, Nat.zero_lt_succ n⟩)
      have hpi0_fix : ∀ v, v ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ → pi0 v = v := by
        intro v hv0
        funext i
        apply Fin.ext
        have hv0v : (v ⟨0, Nat.zero_lt_succ n⟩).val = 0 := congrArg Fin.val hv0
        dsimp [pi0, vecAdd, vecSmul, ringZ2]
        change ((v i).val + ((v ⟨0, Nat.zero_lt_succ n⟩).val * (e i).val) % 2) % 2 = (v i).val
        rw [hv0v]
        have h2 : ∀ a b : Fin 2, (a.val + (0 * b.val) % 2) % 2 = a.val := by decide
        exact h2 (v i) (e i)
      have hpi0_im : ∀ v, p v = v → p (pi0 v) = pi0 v := by
        intro v hv
        dsimp [pi0]
        rw [padd, hv, psmul, he_im]
      let q : (Fin n → Fin 2) → (Fin n → Fin 2) := fun w => zTail (pi0 (p (zCons0 w)))
      have hq_add : ∀ x y, q (vecAdd ringZ2 x y) = vecAdd ringZ2 (q x) (q y) := by
        intro x y; dsimp [q]; erw [zCons0_add, padd, hpi0_add, zTail_add]
      have hq_smul : ∀ r x, q (vecSmul ringZ2 r x) = vecSmul ringZ2 r (q x) := by
        intro r x; dsimp [q]; erw [zCons0_smul, psmul, hpi0_smul, zTail_smul]
      have hq_cons : ∀ w, zCons0 (q w) = pi0 (p (zCons0 w)) := by
        intro w; dsimp [q]; exact zCons0_zTail _ (hpi0_zero _)
      have hq_idem : ∀ w, q (q w) = q w := by
        intro w
        dsimp [q]
        rw [hq_cons w]
        have hp1 : p (pi0 (p (zCons0 w))) = pi0 (p (zCons0 w)) := hpi0_im _ (pidem _)
        erw [hp1, hpi0_fix _ (hpi0_zero _)]
      let Q : FGProj ringZ2 := ⟨n, q, hq_add, hq_smul, hq_idem⟩
      have hisoP : FGProjIso ringZ2 P0 ((fgFree ringZ2 1).oplus Q) := {
        toFun := fun v => vecConcat (fun _ => v ⟨0, Nat.zero_lt_succ n⟩) (zTail (pi0 v))
        invFun := fun u =>
          vecAdd ringZ2 (vecSmul ringZ2 (vecLeft u ⟨0, by decide⟩) e) (zCons0 (vecRight u))
        to_add := fun x y => by
          funext k
          dsimp [vecConcat, zTail, vecAdd]
          by_cases hk : k.val < (fgFree ringZ2 1).n
          · simp [hk]
          · simp [hk]
            exact congrFun (hpi0_add x y) _
        to_smul := fun r x => by
          funext k
          dsimp [vecConcat, zTail, vecSmul]
          by_cases hk : k.val < (fgFree ringZ2 1).n
          · simp [hk]
          · simp [hk]
            exact congrFun (hpi0_smul r x) _
        inv_add := fun x y => by
          funext i
          apply Fin.ext
          dsimp [vecLeft, vecRight, vecAdd, vecSmul, zCons0, ringZ2]
          by_cases hi : i.val = 0
          · simp [hi, Nat.add_mul]
          · simp [hi, Nat.add_mul]
            congr 1
            omega
        inv_smul := fun r x => by
          funext i
          apply Fin.ext
          dsimp [vecLeft, vecRight, vecAdd, vecSmul, zCons0, ringZ2]
          by_cases hi : i.val = 0
          · simp [hi, Nat.mul_assoc]
          · simp [hi, Nat.mul_add, Nat.mul_assoc]
        to_im := fun x => by
          dsimp [FGProj.oplus, fgFree, P0]
          erw [vecLeft_vecConcat, vecRight_vecConcat]
          have h_c : zCons0 (zTail (pi0 (p x))) = pi0 (p x) :=
            zCons0_zTail _ (hpi0_zero _)
          have hq_fix : Q.p (zTail (pi0 (p x))) = zTail (pi0 (p x)) := by
            dsimp [Q, q]
            erw [h_c, hpi0_im _ (pidem _), hpi0_fix _ (hpi0_zero _)]
          erw [hq_fix]
        inv_im := fun y => by
          dsimp [FGProj.oplus, fgFree, P0, Q]
          erw [vecLeft_vecConcat, vecRight_vecConcat]
          erw [padd, psmul, he_im, hq_cons, hpi0_im _ (pidem _)]
        left_inv := fun x => by
          dsimp [P0]
          erw [vecLeft_vecConcat, vecRight_vecConcat, zCons0_zTail _ (hpi0_zero _)]
          funext i
          dsimp [pi0, vecAdd, vecSmul, ringZ2]
          have h2 : ∀ a f v : Fin 2,
              (((a.val * f.val) % 2) + ((v.val + (a.val * f.val) % 2) % 2)) % 2 = v.val := by
            decide
          exact Fin.ext (h2 ((p x) ⟨0, Nat.zero_lt_succ n⟩) (e i) ((p x) i))
        right_inv := fun y => by
          dsimp [FGProj.oplus, fgFree, Q]
          erw [vecLeft_vecConcat, vecRight_vecConcat]
          have h0 : (vecAdd ringZ2 (vecSmul ringZ2 (vecLeft y ⟨0, by decide⟩) e)
              (zCons0 (q (vecRight y)))) ⟨0, Nat.zero_lt_succ n⟩ =
              vecLeft y ⟨0, by decide⟩ := by
            apply Fin.ext
            dsimp [vecAdd, vecSmul, zCons0, ringZ2]
            have he0v : (e ⟨0, Nat.zero_lt_succ n⟩).val = 1 := congrArg Fin.val he0
            change ((vecLeft y ⟨0, by decide⟩).val * (e ⟨0, Nat.zero_lt_succ n⟩).val % 2 + 0) % 2 =
              (vecLeft y ⟨0, by decide⟩).val
            rw [he0v]
            have h2 : ∀ a : Fin 2, ((a.val * 1) % 2 + 0) % 2 = a.val := by decide
            exact h2 (vecLeft y ⟨0, by decide⟩)
          have hpi_e : pi0 e = vecZero ringZ2 (n + 1) := by
            funext i
            dsimp [pi0]
            erw [he0]
            dsimp [vecAdd, vecSmul, vecZero, ringZ2]
            have h2 : ∀ f : Fin 2, (f.val + (1 * f.val) % 2) % 2 = 0 := by decide
            exact Fin.ext (h2 (e i))
          have hpi : pi0 (vecAdd ringZ2 (vecSmul ringZ2 (vecLeft y ⟨0, by decide⟩) e)
              (zCons0 (q (vecRight y)))) = zCons0 (q (vecRight y)) := by
            erw [hpi0_add, hpi0_smul, hpi_e, hpi0_fix _ rfl]
            funext i
            dsimp [vecAdd, vecSmul, vecZero, ringZ2]
            have h2 : ∀ a c : Fin 2, ((a.val * 0) % 2 + c.val) % 2 = c.val := by decide
            exact Fin.ext (h2 (vecLeft y ⟨0, by decide⟩) (zCons0 (q (vecRight y)) i))
          erw [hpi, zTail_zCons0]
          have hL : (fun _ : Fin 1 => (vecAdd ringZ2 (vecSmul ringZ2 (vecLeft y ⟨0, by decide⟩) e)
              (zCons0 (q (vecRight y)))) ⟨0, Nat.zero_lt_succ n⟩) = vecLeft y := by
            funext i
            erw [h0]
            have hi1 : i.val < 1 := i.isLt
            exact congrArg (vecLeft y) (Fin.ext (by dsimp; omega))
          erw [hL]
          rfl
      }
      rcases z2_proj_free_aux n Q rfl with ⟨r, ⟨fr⟩⟩
      exact ⟨1 + r, ⟨isoTrans hisoP (isoTrans (isoOplusCongr (isoRefl _) fr) (isoFreeAdd 1 r))⟩⟩
    · have hz0 := z2_basis_zero_all p padd psmul hall
      let q : (Fin n → Fin 2) → (Fin n → Fin 2) := fun w => zTail (p (zCons0 w))
      have hq_add : ∀ x y, q (vecAdd ringZ2 x y) = vecAdd ringZ2 (q x) (q y) := by
        intro x y; dsimp [q]
        let x' : Fin n → Fin 2 := x
        let y' : Fin n → Fin 2 := y
        exact congrArg zTail ((congrArg p (zCons0_add x' y')).trans (padd (zCons0 x') (zCons0 y')))
      have hq_smul : ∀ r x, q (vecSmul ringZ2 r x) = vecSmul ringZ2 r (q x) := by
        intro r x; dsimp [q]
        let r' : Fin 2 := r
        let x' : Fin n → Fin 2 := x
        exact congrArg zTail ((congrArg p (zCons0_smul r' x')).trans (psmul r' (zCons0 x')))
      have hq_idem : ∀ w, q (q w) = q w := by
        intro w; dsimp [q]
        let pw : Fin (n + 1) → Fin 2 := p (zCons0 w)
        have h1 : zCons0 (zTail pw) = pw := zCons0_zTail pw (hz0 (zCons0 w))
        exact congrArg zTail ((congrArg p h1).trans (pidem (zCons0 w)))
      let Q : FGProj ringZ2 := ⟨n, q, hq_add, hq_smul, hq_idem⟩
      have hisoP : FGProjIso ringZ2 P0 Q := {
        toFun := zTail
        invFun := zCons0
        to_add := fun x y => zTail_add x y
        to_smul := fun r x => zTail_smul r x
        inv_add := fun x y => zCons0_add x y
        inv_smul := fun r x => zCons0_smul r x
        to_im := fun x => by
          dsimp [P0, Q, q]
          let px : Fin (n + 1) → Fin 2 := p x
          have h1 : zCons0 (zTail px) = px := zCons0_zTail px (hz0 x)
          exact congrArg zTail ((congrArg p h1).trans (pidem x))
        inv_im := fun y => by
          dsimp [P0, Q, q]
          let y' : Fin n → Fin 2 := y
          let py : Fin (n + 1) → Fin 2 := p (zCons0 y')
          have h1 : zCons0 (zTail py) = py := zCons0_zTail py (hz0 (zCons0 y'))
          exact (congrArg p h1).trans ((pidem (zCons0 y')).trans h1.symm)
        left_inv := fun x => by
          dsimp [P0]
          exact zCons0_zTail _ (hz0 _)
        right_inv := fun y => by
          dsimp [Q, q]
          exact zTail_zCons0 _
      }
      rcases z2_proj_free_aux n Q rfl with ⟨r, ⟨fr⟩⟩
      exact ⟨r, ⟨isoTrans hisoP fr⟩⟩

lemma z2_all_free (P : FGProj ringZ2) :
    ∃ r : Nat, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r)) :=
  z2_proj_free_aux P.n P rfl

lemma z2_k0Tilde_zero (x : K0Tilde ringZ2) : x = k0TildeZero ringZ2 := by
  exact Quot.ind (β := fun q : K0Tilde ringZ2 => q = k0TildeZero ringZ2) (fun P => by
    rcases z2_all_free P with ⟨r, ⟨f⟩⟩
    change k0TildeClass ringZ2 P = k0TildeZero ringZ2
    rw [k0Tilde_criterion]
    exact ⟨0, r, ⟨isoTrans (isoOplusZeroRight P) f⟩⟩) x

/-! ## Section 7: Part 5b (K̃₀(ℤ/6ℤ) ≠ 0 via finite counting) -/

lemma div6_lt {k : Nat} (c : Fin (6 ^ (k + 1))) : c.val / 6 < 6 ^ k := by
  have hc : c.val < 6 * 6 ^ k :=
    Nat.lt_of_lt_of_eq c.isLt (by rw [Nat.pow_succ, Nat.mul_comm])
  exact Nat.div_lt_of_lt_mul hc

def encodeVec6 : ∀ n : Nat, (Fin n → Fin 6) → Fin (6 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, v =>
    ⟨(encodeVec6 k (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val * 6 +
        (v ⟨k, Nat.lt_succ_self k⟩).val, by
      have ha := (encodeVec6 k (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
      have hb := (v ⟨k, Nat.lt_succ_self k⟩).isLt
      rw [Nat.pow_succ]
      omega⟩

def decodeVec6 : ∀ n : Nat, Fin (6 ^ n) → (Fin n → Fin 6)
  | 0, _ => fun i => i.elim0
  | k + 1, c => fun i =>
    if hi : i.val < k then
      decodeVec6 k ⟨c.val / 6, div6_lt c⟩ ⟨i.val, hi⟩
    else
      ⟨c.val % 6, Nat.mod_lt _ (by decide)⟩

lemma decodeVec6_encodeVec6 : ∀ (n : Nat) (v : Fin n → Fin 6),
    decodeVec6 n (encodeVec6 n v) = v
  | 0, v => by funext i; exact i.elim0
  | k + 1, v => by
    funext i
    dsimp [decodeVec6, encodeVec6]
    split
    · next hi =>
      have hdiv : ((encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * 6 +
          (v ⟨k, Nat.lt_succ_self k⟩).val) / 6 =
          (encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
        have hb := (v ⟨k, Nat.lt_succ_self k⟩).isLt
        omega
      have hisLt : ((encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * 6 +
          (v ⟨k, Nat.lt_succ_self k⟩).val) / 6 < 6 ^ k := by
        rw [hdiv]
        exact (encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).isLt
      have hsub : (⟨((encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * 6 +
          (v ⟨k, Nat.lt_succ_self k⟩).val) / 6, hisLt⟩ : Fin (6 ^ k)) =
          encodeVec6 k (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := Fin.ext hdiv
      rw [hsub, decodeVec6_encodeVec6 k]
    · next hi =>
      have hb := (v ⟨k, Nat.lt_succ_self k⟩).isLt
      have hik_lt := i.isLt
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
      rw [hik]
      apply Fin.ext
      dsimp
      omega

lemma encodeVec6_decodeVec6 : ∀ (n : Nat) (c : Fin (6 ^ n)),
    encodeVec6 n (decodeVec6 n c) = c
  | 0, c => by
    apply Fin.ext
    have hc := c.isLt
    change c.val < 1 at hc
    dsimp [encodeVec6]
    omega
  | k + 1, c => by
    apply Fin.ext
    dsimp [encodeVec6, decodeVec6]
    have hnot : ¬ (k < k) := by omega
    have hfun : (fun i : Fin k =>
        (if hi : i.val < k then
          decodeVec6 k ⟨c.val / 6, div6_lt c⟩ ⟨i.val, hi⟩
        else ⟨c.val % 6, Nat.mod_lt _ (by decide)⟩)) =
        decodeVec6 k ⟨c.val / 6, div6_lt c⟩ := by
      funext i
      simp [i.isLt]
    dsimp at hfun ⊢
    rw [hfun, encodeVec6_decodeVec6 k]
    simp [hnot]
    omega

def encodeP6 (m : Nat) (v : Fin (1 + m) → Fin 6) : Fin (2 * 6 ^ m) :=
  ⟨(if (v ⟨0, by omega⟩).val = 0 then 0 else 1) * 6 ^ m +
      (encodeVec6 m (vecRight v)).val, by
    have hv := (encodeVec6 m (vecRight v)).isLt
    split <;> omega⟩

def decodeP6 (m : Nat) (c : Fin (2 * 6 ^ m)) : Fin (1 + m) → Fin 6 :=
  vecConcat (fun _ => if c.val < 6 ^ m then ⟨0, by decide⟩ else ⟨3, by decide⟩)
    (decodeVec6 m ⟨c.val % 6 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

lemma decodeP6_in_im (m : Nat) (c : Fin (2 * 6 ^ m)) :
    (projZ6_3.oplus (fgFree ringZ6 m)).p (decodeP6 m c) = decodeP6 m c := by
  dsimp [FGProj.oplus, decodeP6, projZ6_3, fgFree, ringZ6]
  rw [vecLeft_vecConcat, vecRight_vecConcat]
  congr 1
  funext i
  split <;> rfl

lemma encodeP6_decodeP6 (m : Nat) (c : Fin (2 * 6 ^ m)) :
    encodeP6 m (decodeP6 m c) = c := by
  apply Fin.ext
  dsimp [encodeP6]
  have h0 : (decodeP6 m c) ⟨0, by omega⟩ =
      if c.val < 6 ^ m then ⟨0, by decide⟩ else ⟨3, by decide⟩ := by
    dsimp [decodeP6, vecConcat]
  have hright : vecRight (decodeP6 m c) =
      decodeVec6 m ⟨c.val % 6 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    vecRight_vecConcat _ _
  rw [h0, hright, encodeVec6_decodeVec6]
  have hc := c.isLt
  by_cases hlt : c.val < 6 ^ m
  · simp [hlt]
    exact Nat.mod_eq_of_lt hlt
  · simp [hlt]
    have hmod : c.val % 6 ^ m = c.val - 6 ^ m := by
      have hge : 6 ^ m ≤ c.val := by omega
      have hlt2 : c.val - 6 ^ m < 6 ^ m := by omega
      calc c.val % 6 ^ m
          = (c.val - 6 ^ m + 6 ^ m) % 6 ^ m := by rw [Nat.sub_add_cancel hge]
        _ = (c.val - 6 ^ m) % 6 ^ m := Nat.add_mod_right _ _
        _ = c.val - 6 ^ m := Nat.mod_eq_of_lt hlt2
    omega

lemma decodeP6_encodeP6 (m : Nat) (v : Fin (1 + m) → Fin 6)
    (hv : (projZ6_3.oplus (fgFree ringZ6 m)).p v = v) :
    decodeP6 m (encodeP6 m v) = v := by
  have hv0 : (3 * (v ⟨0, by omega⟩).val) % 6 = (v ⟨0, by omega⟩).val := by
    have h0 := congrFun hv ⟨0, by dsimp [FGProj.oplus, projZ6_3, fgFree]; omega⟩
    dsimp [FGProj.oplus, vecConcat, vecLeft, projZ6_3, ringZ6] at h0
    exact congrArg Fin.val h0
  have h0_cases : (v ⟨0, by omega⟩).val = 0 ∨ (v ⟨0, by omega⟩).val = 3 := by
    have hfin : ∀ a : Fin 6, (3 * a.val) % 6 = a.val → a.val = 0 ∨ a.val = 3 := by decide
    exact hfin (v ⟨0, by omega⟩) hv0
  have henc := (encodeVec6 m (vecRight v)).isLt
  dsimp [decodeP6]
  have hmod : (encodeP6 m v).val % 6 ^ m = (encodeVec6 m (vecRight v)).val := by
    dsimp [encodeP6]
    by_cases hz : (v ⟨0, by omega⟩).val = 0
    · simp [hz]; exact Nat.mod_eq_of_lt henc
    · simp [hz]; exact Nat.mod_eq_of_lt henc
  have hsub : (⟨(encodeP6 m v).val % 6 ^ m,
      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (6 ^ m)) =
      encodeVec6 m (vecRight v) := Fin.ext hmod
  rw [hsub, decodeVec6_encodeVec6]
  rcases h0_cases with hz | h3
  · have hlt : (encodeP6 m v).val < 6 ^ m := by
      dsimp [encodeP6]; simp [hz]
    simp [hlt]
    funext k
    dsimp [vecConcat, vecRight]
    split
    · next hk =>
      have hk0 : k = ⟨0, Nat.add_pos_left Nat.zero_lt_one m⟩ := Fin.ext (by dsimp; omega)
      rw [hk0]; exact Fin.ext hz.symm
    · next hk =>
      have hkis := k.isLt
      apply congrArg v; apply Fin.ext; dsimp; omega
  · have hnlt : ¬ ((encodeP6 m v).val < 6 ^ m) := by
      dsimp [encodeP6]; simp [h3]
    simp [hnlt]
    funext k
    dsimp [vecConcat, vecRight]
    split
    · next hk =>
      have hk0 : k = ⟨0, Nat.add_pos_left Nat.zero_lt_one m⟩ := Fin.ext (by dsimp; omega)
      rw [hk0]; exact Fin.ext h3.symm
    · next hk =>
      have hkis := k.isLt
      apply congrArg v; apply Fin.ext; dsimp; omega

lemma fin_inj_le : ∀ a b : Nat,
    (∃ f : Fin a → Fin b, ∀ x y : Fin a, f x = f y → x = y) → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, ⟨f, _⟩ => by
    have := f ⟨a, Nat.lt_succ_self a⟩
    exact absurd this.isLt (by omega)
  | a + 1, b + 1, ⟨f, hinj⟩ => by
    let z := (f ⟨a, Nat.lt_succ_self a⟩).val
    let g : Fin a → Fin b := fun i =>
      let v := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
      if h : v < z then ⟨v, by
        have hz : z ≤ b := Nat.lt_succ_iff.mp (f ⟨a, Nat.lt_succ_self a⟩).isLt
        omega⟩
      else ⟨v - 1, by
        have hv : v ≤ b := Nat.lt_succ_iff.mp (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne : v ≠ z := by
          intro heq
          have heq' := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨a, Nat.lt_succ_self a⟩ (Fin.ext heq)
          have hval := congrArg Fin.val heq'
          dsimp at hval
          omega
        omega⟩
    have hginj : ∀ x y : Fin a, g x = g y → x = y := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [g] at hval
      have hnx : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ z := by
        intro heq
        have heq' := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨a, Nat.lt_succ_self a⟩ (Fin.ext heq)
        have hv := congrArg Fin.val heq'; dsimp at hv; omega
      have hny : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≠ z := by
        intro heq
        have heq' := hinj ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ ⟨a, Nat.lt_succ_self a⟩ (Fin.ext heq)
        have hv := congrArg Fin.val heq'; dsimp at hv; omega
      have hfeq : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := by
        apply Fin.ext
        by_cases hx : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < z <;>
        by_cases hy : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < z <;>
        simp [hx, hy] at hval <;> omega
      have hxy' := hinj _ _ hfeq
      have hxyv := congrArg Fin.val hxy'
      dsimp at hxyv
      exact Fin.ext hxyv
    have ih := fin_inj_le a b ⟨g, hginj⟩
    omega

lemma two_mul_pow6_ne : ∀ m n : Nat, 2 * 6 ^ m ≠ 6 ^ n
  | 0, 0 => by decide
  | 0, n + 1 => by
    have h1 : 6 ^ n ≥ 1 := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  | m + 1, 0 => by
    have h1 : 6 ^ m ≥ 1 := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  | m + 1, n + 1 => by
    intro h
    rw [Nat.pow_succ, Nat.pow_succ] at h
    exact two_mul_pow6_ne m n (by omega)

lemma z6_not_stably_free : k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6 := by
  intro h
  rw [k0Tilde_criterion] at h
  rcases h with ⟨m, n, ⟨f⟩⟩
  let phi : Fin (2 * 6 ^ m) → Fin (6 ^ n) :=
    fun c => encodeVec6 n (f.toFun (decodeP6 m c))
  let psi : Fin (6 ^ n) → Fin (2 * 6 ^ m) :=
    fun d => encodeP6 m (f.invFun (decodeVec6 n d))
  have hpsi_phi : ∀ c, psi (phi c) = c := by
    intro c
    dsimp [phi, psi]
    have hdec : decodeVec6 n (encodeVec6 n (f.toFun (decodeP6 m c))) = f.toFun (decodeP6 m c) :=
      decodeVec6_encodeVec6 n _
    rw [hdec]
    have him : (projZ6_3.oplus (fgFree ringZ6 m)).p (decodeP6 m c) = decodeP6 m c :=
      decodeP6_in_im m c
    have hinv : f.invFun (f.toFun (decodeP6 m c)) = decodeP6 m c := by
      have h1 : f.invFun (f.toFun ((projZ6_3.oplus (fgFree ringZ6 m)).p (decodeP6 m c))) =
          (projZ6_3.oplus (fgFree ringZ6 m)).p (decodeP6 m c) :=
        f.left_inv (decodeP6 m c)
      rw [him] at h1
      exact h1
    rw [hinv, encodeP6_decodeP6]
  have hphi_psi : ∀ d, phi (psi d) = d := by
    intro d
    dsimp [phi, psi]
    let y : Fin n → Fin 6 := decodeVec6 n d
    have hy : (fgFree ringZ6 n).p y = y := rfl
    have hinv_im : (projZ6_3.oplus (fgFree ringZ6 m)).p (f.invFun y) = f.invFun y := by
      have h1 := f.inv_im y
      change (projZ6_3.oplus (fgFree ringZ6 m)).p (f.invFun ((fgFree ringZ6 n).p y)) =
        f.invFun ((fgFree ringZ6 n).p y) at h1
      rw [hy] at h1
      exact h1
    have hdec : decodeP6 m (encodeP6 m (f.invFun y)) = f.invFun y :=
      decodeP6_encodeP6 m _ hinv_im
    rw [hdec]
    have hfwd : f.toFun (f.invFun y) = y := by
      have h1 : f.toFun (f.invFun ((fgFree ringZ6 n).p y)) = (fgFree ringZ6 n).p y :=
        f.right_inv y
      rw [hy] at h1
      exact h1
    rw [hfwd, encodeVec6_decodeVec6]
  have hphi_inj : ∀ x y, phi x = phi y → x = y := by
    intro x y hxy
    have := congrArg psi hxy
    rw [hpsi_phi, hpsi_phi] at this
    exact this
  have hpsi_inj : ∀ x y, psi x = psi y → x = y := by
    intro x y hxy
    have := congrArg phi hxy
    rw [hphi_psi, hphi_psi] at this
    exact this
  have hle1 := fin_inj_le (2 * 6 ^ m) (6 ^ n) ⟨phi, hphi_inj⟩
  have hle2 := fin_inj_le (6 ^ n) (2 * 6 ^ m) ⟨psi, hpsi_inj⟩
  exact two_mul_pow6_ne m n (by omega)

end OMA.P_mo_109309

theorem OMA.solution : type_of% @OMA.S_mo_109309.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro H X Y e; exact OMA.P_mo_109309.hcat_equiv_dom e
  · intro H X; exact OMA.P_mo_109309.hcat_dom_refl H X
  · intro H X Y Z d1 d2; exact OMA.P_mo_109309.hcat_dom_trans d1 d2
  · intro H X K d; exact OMA.P_mo_109309.hcat_dom_idem d
  · intro H K X₁ X₂ e s1 s2; exact OMA.P_mo_109309.hcat_splitting_equiv s1 s2
  · intro R C hc; exact OMA.P_mo_109309.wall_free_vanishes R C hc
  · intro R ts₁ ts₂; exact OMA.P_mo_109309.wallObstruction_oplus R ts₁ ts₂
  · intro R ts; exact OMA.P_mo_109309.wallObstruction_shift_cancel R ts
  · intro R C; exact OMA.P_mo_109309.mather_s1 R C
  · intro R P
    exact ⟨⟨OMA.P_mo_109309.projComplIso R P⟩,
      OMA.P_mo_109309.proj_comp_compl R P,
      OMA.P_mo_109309.compl_comp_proj R P,
      OMA.P_mo_109309.ker_proj_iff_im_compl R P,
      OMA.P_mo_109309.ker_compl_iff_im_proj R P⟩
  · intro R P; exact OMA.P_mo_109309.k0Tilde_criterion R P
  · intro P; exact OMA.P_mo_109309.z2_all_free P
  · intro x; exact OMA.P_mo_109309.z2_k0Tilde_zero x
  · exact OMA.P_mo_109309.z6_not_stably_free
