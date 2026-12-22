import OMAStatements.S_mo_79272

open OMA.S_mo_79272

namespace OMA.P_mo_79272

/-! ## Section 1: Part A — General Ribbon Category Theorems -/

private theorem scalarAct_id_comp {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) (s1 s2 : Hom C.unitObj C.unitObj) :
    C.comp (scalarAct C V s1 (C.id V)) (scalarAct C V s2 (C.id V)) =
      scalarAct C V (C.comp s1 s2) (C.id V) := by
  unfold scalarAct
  rw [C.assoc (C.leftUnitor V).hom]
  rw [C.assoc (C.tensorHom s1 (C.id V))]
  rw [← C.assoc (C.leftUnitor V).inv, (C.leftUnitor V).inv_hom, C.id_comp]
  rw [← C.assoc (C.tensorHom s1 (C.id V)), ← C.tensor_comp, C.id_comp]

private theorem leftUnitor_unit_inv {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) :
    (C.leftUnitor C.unitObj).inv = (C.rightUnitor C.unitObj).inv := by
  have h1 : C.comp (C.leftUnitor C.unitObj).inv (C.leftUnitor C.unitObj).hom =
      C.id (C.tensorObj C.unitObj C.unitObj) := (C.leftUnitor C.unitObj).inv_hom
  calc (C.leftUnitor C.unitObj).inv
      = C.comp (C.leftUnitor C.unitObj).inv (C.id C.unitObj) := (C.comp_id _).symm
    _ = C.comp (C.leftUnitor C.unitObj).inv
          (C.comp (C.rightUnitor C.unitObj).hom (C.rightUnitor C.unitObj).inv) := by
            rw [(C.rightUnitor C.unitObj).hom_inv]
    _ = C.comp (C.comp (C.leftUnitor C.unitObj).inv (C.leftUnitor C.unitObj).hom)
          (C.rightUnitor C.unitObj).inv := by
            rw [← C.leftUnitor_unit, C.assoc]
    _ = (C.rightUnitor C.unitObj).inv := by rw [h1, C.id_comp]

private theorem leftUnitor_nat_inv {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) {X Y : Obj} (f : Hom X Y) :
    C.comp (C.leftUnitor Y).inv f = C.comp (C.tensorHom (C.id C.unitObj) f) (C.leftUnitor X).inv := by
  calc C.comp (C.leftUnitor Y).inv f
      = C.comp (C.leftUnitor Y).inv (C.comp f (C.id X)) := by rw [C.comp_id]
    _ = C.comp (C.leftUnitor Y).inv
          (C.comp f (C.comp (C.leftUnitor X).hom (C.leftUnitor X).inv)) := by
            rw [(C.leftUnitor X).hom_inv]
    _ = C.comp (C.leftUnitor Y).inv
          (C.comp (C.comp f (C.leftUnitor X).hom) (C.leftUnitor X).inv) := by
            rw [C.assoc]
    _ = C.comp (C.leftUnitor Y).inv
          (C.comp (C.comp (C.leftUnitor Y).hom (C.tensorHom (C.id C.unitObj) f)) (C.leftUnitor X).inv) := by
            rw [← C.leftUnitor_nat]
    _ = C.comp (C.leftUnitor Y).inv
          (C.comp (C.leftUnitor Y).hom (C.comp (C.tensorHom (C.id C.unitObj) f) (C.leftUnitor X).inv)) := by
            rw [C.assoc]
    _ = C.comp (C.comp (C.leftUnitor Y).inv (C.leftUnitor Y).hom)
          (C.comp (C.tensorHom (C.id C.unitObj) f) (C.leftUnitor X).inv) := by
            rw [C.assoc]
    _ = C.comp (C.tensorHom (C.id C.unitObj) f) (C.leftUnitor X).inv := by
            rw [(C.leftUnitor Y).inv_hom, C.id_comp]

private theorem leftUnitor_tensor_inv {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (X Y : Obj) :
    C.tensorHom (C.leftUnitor X).inv (C.id Y) =
      C.comp (C.assocIso C.unitObj X Y).inv (C.leftUnitor (C.tensorObj X Y)).inv := by
  have hL := C.leftUnitor_tensor X Y
  calc C.tensorHom (C.leftUnitor X).inv (C.id Y)
      = C.comp (C.id _) (C.tensorHom (C.leftUnitor X).inv (C.id Y)) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.assocIso C.unitObj X Y).inv (C.assocIso C.unitObj X Y).hom)
          (C.tensorHom (C.leftUnitor X).inv (C.id Y)) := by
            rw [(C.assocIso C.unitObj X Y).inv_hom]
    _ = C.comp (C.assocIso C.unitObj X Y).inv
          (C.comp (C.id _) (C.comp (C.assocIso C.unitObj X Y).hom (C.tensorHom (C.leftUnitor X).inv (C.id Y)))) := by
            rw [C.id_comp, C.assoc]
    _ = C.comp (C.assocIso C.unitObj X Y).inv
          (C.comp (C.comp (C.leftUnitor (C.tensorObj X Y)).inv (C.leftUnitor (C.tensorObj X Y)).hom)
            (C.comp (C.assocIso C.unitObj X Y).hom (C.tensorHom (C.leftUnitor X).inv (C.id Y)))) := by
            rw [(C.leftUnitor (C.tensorObj X Y)).inv_hom]
    _ = C.comp (C.assocIso C.unitObj X Y).inv
          (C.comp (C.leftUnitor (C.tensorObj X Y)).inv
            (C.comp (C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assocIso C.unitObj X Y).hom)
              (C.tensorHom (C.leftUnitor X).inv (C.id Y)))) := by
            rw [C.assoc (C.leftUnitor (C.tensorObj X Y)).inv,
                ← C.assoc (C.leftUnitor (C.tensorObj X Y)).hom]
    _ = C.comp (C.assocIso C.unitObj X Y).inv
          (C.comp (C.leftUnitor (C.tensorObj X Y)).inv
            (C.comp (C.tensorHom (C.leftUnitor X).hom (C.id Y))
              (C.tensorHom (C.leftUnitor X).inv (C.id Y)))) := by
            rw [hL]
    _ = C.comp (C.assocIso C.unitObj X Y).inv (C.leftUnitor (C.tensorObj X Y)).inv := by
            rw [← C.tensor_comp, (C.leftUnitor X).hom_inv, C.id_comp, C.tensor_id, C.comp_id]

private theorem qtr_scalarAct {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) (s : Hom C.unitObj C.unitObj) :
    qtr C V (scalarAct C V s (C.id V)) = C.comp s (qdim C V) := by
  unfold qtr qdim scalarAct
  have hten :
      C.tensorHom (C.comp (C.leftUnitor V).hom (C.comp (C.tensorHom s (C.id V)) (C.leftUnitor V).inv))
        (C.id (C.dual V)) =
      C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).hom
        (C.comp (C.tensorHom s (C.id (C.tensorObj V (C.dual V))))
          (C.leftUnitor (C.tensorObj V (C.dual V))).inv) := by
    have h1 :
        C.tensorHom (C.comp (C.leftUnitor V).hom (C.comp (C.tensorHom s (C.id V)) (C.leftUnitor V).inv))
          (C.id (C.dual V)) =
        C.comp (C.tensorHom (C.leftUnitor V).hom (C.id (C.dual V)))
          (C.comp (C.tensorHom (C.tensorHom s (C.id V)) (C.id (C.dual V)))
            (C.tensorHom (C.leftUnitor V).inv (C.id (C.dual V)))) := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
    rw [h1, ← C.leftUnitor_tensor, leftUnitor_tensor_inv]
    rw [C.assoc (C.leftUnitor (C.tensorObj V (C.dual V))).hom,
        ← C.assoc (C.assocIso C.unitObj V (C.dual V)).hom,
        C.assoc_nat,
        C.assoc (C.tensorHom s (C.tensorHom (C.id V) (C.id (C.dual V)))),
        ← C.assoc (C.assocIso C.unitObj V (C.dual V)).hom,
        (C.assocIso C.unitObj V (C.dual V)).hom_inv, C.id_comp, C.tensor_id]
  rw [hten]
  rw [C.assoc (C.leftUnitor (C.tensorObj V (C.dual V))).hom, ← C.assoc (rightEv C V), ← C.leftUnitor_nat (rightEv C V)]
  rw [C.assoc, C.assoc, leftUnitor_nat_inv C (C.coev V)]
  rw [← C.assoc (C.tensorHom (C.id C.unitObj) (rightEv C V)),
      ← C.tensor_comp, C.id_comp, C.comp_id]
  rw [← C.assoc (C.tensorHom s (rightEv C V)), ← C.tensor_comp, C.comp_id]
  have hsplit : C.tensorHom s (C.comp (rightEv C V) (C.coev V)) =
      C.comp (C.tensorHom s (C.id C.unitObj))
        (C.tensorHom (C.id C.unitObj) (C.comp (rightEv C V) (C.coev V))) := by
    rw [← C.tensor_comp, C.comp_id, C.id_comp]
  rw [hsplit]
  have hq : C.comp (rightEv C V) (C.coev V) = qtr C V (C.id V) := by
    unfold qtr; rw [C.tensor_id, C.id_comp]
  have hstep1 :
      C.comp (C.leftUnitor C.unitObj).hom
        (C.comp (C.comp (C.tensorHom s (C.id C.unitObj))
          (C.tensorHom (C.id C.unitObj) (C.comp (rightEv C V) (C.coev V))))
          (C.leftUnitor C.unitObj).inv) =
      C.comp (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom s (C.id C.unitObj)) (C.leftUnitor C.unitObj).inv))
        (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom (C.id C.unitObj) (C.comp (rightEv C V) (C.coev V)))
            (C.leftUnitor C.unitObj).inv)) := by
    symm
    rw [C.assoc (C.leftUnitor C.unitObj).hom,
        C.assoc (C.tensorHom s (C.id C.unitObj)),
        ← C.assoc (C.leftUnitor C.unitObj).inv,
        (C.leftUnitor C.unitObj).inv_hom, C.id_comp,
        ← C.assoc (C.tensorHom s (C.id C.unitObj))]
  rw [hstep1]
  have hleft :
      C.comp (C.leftUnitor C.unitObj).hom
        (C.comp (C.tensorHom s (C.id C.unitObj)) (C.leftUnitor C.unitObj).inv) = s := by
    rw [C.leftUnitor_unit, leftUnitor_unit_inv, ← C.assoc, C.rightUnitor_nat,
        C.assoc, (C.rightUnitor C.unitObj).hom_inv, C.comp_id]
  have hright :
      C.comp (C.leftUnitor C.unitObj).hom
        (C.comp (C.tensorHom (C.id C.unitObj) (C.comp (rightEv C V) (C.coev V)))
          (C.leftUnitor C.unitObj).inv) = C.comp (rightEv C V) (C.coev V) := by
    rw [← C.assoc, C.leftUnitor_nat, C.assoc, (C.leftUnitor C.unitObj).hom_inv, C.comp_id]
  rw [hleft, hright, hq]

private theorem part_A {Obj : Type} {Hom : Obj → Obj → Type}
    (C : RibbonCat Obj Hom) (V : Obj) :
    (∀ K1 K2 : Tangle11,
      evalTangle11 C V (Tangle11.connSum K1 K2) =
        C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)) ∧
    (∀ K : Tangle11,
      evalLink C V (ClosedLink.closure K) = qtr C V (evalTangle11 C V K)) ∧
    (IsSchurSimple C V →
      ∃ lam : Hom V V → Hom C.unitObj C.unitObj,
        (∀ f : Hom V V, scalarAct C V (lam f) (C.id V) = f) ∧
        (∀ K1 K2 : Tangle11,
          lam (evalTangle11 C V (Tangle11.connSum K1 K2)) =
            C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2))) ∧
        (∀ K : Tangle11,
          evalLink C V (ClosedLink.closure K) =
            C.comp (lam (evalTangle11 C V K)) (qdim C V))) ∧
    (IsSchurSimple C V → IsUnitScalar C (qdim C V) →
      ∀ K1 K2 : Tangle11,
        evalLink C V (ClosedLink.closure K1) = evalLink C V (ClosedLink.closure K2) ↔
          evalTangle11 C V K1 = evalTangle11 C V K2) ∧
    (IsSchurSimple C V → IsZeroScalar C (qdim C V) →
      ∀ K : Tangle11,
        evalLink C V (ClosedLink.closure K) = qdim C V) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro ⟨lam, hsec, hret⟩
    refine ⟨lam, hsec, ?_, ?_⟩
    · intro K1 K2
      change lam (C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)) = _
      have h1 := hsec (evalTangle11 C V K1)
      have h2 := hsec (evalTangle11 C V K2)
      calc lam (C.comp (evalTangle11 C V K1) (evalTangle11 C V K2))
          = lam (C.comp (scalarAct C V (lam (evalTangle11 C V K1)) (C.id V))
                        (scalarAct C V (lam (evalTangle11 C V K2)) (C.id V))) := by rw [h1, h2]
        _ = lam (scalarAct C V (C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2))) (C.id V)) := by
              rw [scalarAct_id_comp]
        _ = C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2)) := hret _
    · intro K
      change qtr C V (evalTangle11 C V K) = _
      calc qtr C V (evalTangle11 C V K)
          = qtr C V (scalarAct C V (lam (evalTangle11 C V K)) (C.id V)) := by rw [hsec]
        _ = C.comp (lam (evalTangle11 C V K)) (qdim C V) := qtr_scalarAct C V _
  · rintro ⟨lam, hsec, _⟩ ⟨dInv, hdR, _⟩ K1 K2
    constructor
    · intro hcl
      change qtr C V (evalTangle11 C V K1) = qtr C V (evalTangle11 C V K2) at hcl
      have hq1 : qtr C V (evalTangle11 C V K1) = C.comp (lam (evalTangle11 C V K1)) (qdim C V) := by
        calc qtr C V (evalTangle11 C V K1)
            = qtr C V (scalarAct C V (lam (evalTangle11 C V K1)) (C.id V)) := by rw [hsec]
          _ = C.comp (lam (evalTangle11 C V K1)) (qdim C V) := qtr_scalarAct C V _
      have hq2 : qtr C V (evalTangle11 C V K2) = C.comp (lam (evalTangle11 C V K2)) (qdim C V) := by
        calc qtr C V (evalTangle11 C V K2)
            = qtr C V (scalarAct C V (lam (evalTangle11 C V K2)) (C.id V)) := by rw [hsec]
          _ = C.comp (lam (evalTangle11 C V K2)) (qdim C V) := qtr_scalarAct C V _
      rw [hq1, hq2] at hcl
      have hlam : lam (evalTangle11 C V K1) = lam (evalTangle11 C V K2) := by
        calc lam (evalTangle11 C V K1)
            = C.comp (lam (evalTangle11 C V K1)) (C.id C.unitObj) := (C.comp_id _).symm
          _ = C.comp (lam (evalTangle11 C V K1)) (C.comp (qdim C V) dInv) := by rw [hdR]
          _ = C.comp (C.comp (lam (evalTangle11 C V K1)) (qdim C V)) dInv := (C.assoc _ _ _).symm
          _ = C.comp (C.comp (lam (evalTangle11 C V K2)) (qdim C V)) dInv := by rw [hcl]
          _ = C.comp (lam (evalTangle11 C V K2)) (C.comp (qdim C V) dInv) := C.assoc _ _ _
          _ = lam (evalTangle11 C V K2) := by rw [hdR, C.comp_id]
      rw [← hsec (evalTangle11 C V K1), ← hsec (evalTangle11 C V K2), hlam]
    · intro hopen
      change qtr C V (evalTangle11 C V K1) = qtr C V (evalTangle11 C V K2)
      rw [hopen]
  · rintro ⟨lam, hsec, _⟩ hzero K
    change qtr C V (evalTangle11 C V K) = qdim C V
    calc qtr C V (evalTangle11 C V K)
        = qtr C V (scalarAct C V (lam (evalTangle11 C V K)) (C.id V)) := by rw [hsec]
      _ = C.comp (lam (evalTangle11 C V K)) (qdim C V) := qtr_scalarAct C V _
      _ = qdim C V := (hzero _).1

/-! ## Section 2: Fast `F_17` Field Algebra, Sums, and Matrix Algebra -/

private theorem f17Add_comm (x y : F17) : f17Add x y = f17Add y x := by
  apply Fin.ext; change (x.val + y.val) % 17 = (y.val + x.val) % 17; rw [Nat.add_comm]

private theorem f17Add_assoc (x y z : F17) : f17Add (f17Add x y) z = f17Add x (f17Add y z) := by
  apply Fin.ext
  change ((x.val + y.val) % 17 + z.val) % 17 = (x.val + (y.val + z.val) % 17) % 17
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem f17Add_zero (x : F17) : f17Add x ⟨0, by decide⟩ = x := by
  apply Fin.ext; change (x.val + 0) % 17 = x.val; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem f17Zero_add (x : F17) : f17Add ⟨0, by decide⟩ x = x := by
  rw [f17Add_comm, f17Add_zero]

private theorem f17Mul_comm (x y : F17) : f17Mul x y = f17Mul y x := by
  apply Fin.ext; change (x.val * y.val) % 17 = (y.val * x.val) % 17; rw [Nat.mul_comm]

private theorem f17Mul_assoc (x y z : F17) : f17Mul (f17Mul x y) z = f17Mul x (f17Mul y z) := by
  apply Fin.ext
  change ((x.val * y.val) % 17 * z.val) % 17 = (x.val * ((y.val * z.val) % 17)) % 17
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem f17Mul_one (x : F17) : f17Mul x ⟨1, by decide⟩ = x := by
  apply Fin.ext; change (x.val * 1) % 17 = x.val; rw [Nat.mul_one, Nat.mod_eq_of_lt x.isLt]

private theorem f17One_mul (x : F17) : f17Mul ⟨1, by decide⟩ x = x := by
  rw [f17Mul_comm, f17Mul_one]

private theorem f17Mul_zero (x : F17) : f17Mul x ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  apply Fin.ext; change (x.val * 0) % 17 = 0; simp

private theorem f17Zero_mul (x : F17) : f17Mul ⟨0, by decide⟩ x = ⟨0, by decide⟩ := by
  rw [f17Mul_comm, f17Mul_zero]

private theorem f17Mul_add (x y z : F17) : f17Mul x (f17Add y z) = f17Add (f17Mul x y) (f17Mul x z) := by
  apply Fin.ext
  change (x.val * ((y.val + z.val) % 17)) % 17 = ((x.val * y.val) % 17 + (x.val * z.val) % 17) % 17
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem f17Add_mul (x y z : F17) : f17Mul (f17Add x y) z = f17Add (f17Mul x z) (f17Mul y z) := by
  rw [f17Mul_comm, f17Mul_add, f17Mul_comm z x, f17Mul_comm z y]

private theorem f17Add_neg (x : F17) : f17Add x (f17Mul ⟨16, by decide⟩ x) = ⟨0, by decide⟩ := by
  revert x; decide

private theorem f17Sub_eq (x y : F17) : f17Sub x y = f17Add x (f17Mul ⟨16, by decide⟩ y) := by
  revert x y; decide

private theorem f17Pow_add (x : F17) (a b : Nat) : f17Pow x (a + b) = f17Mul (f17Pow x a) (f17Pow x b) := by
  induction b with
  | zero => exact (f17Mul_one _).symm
  | succ k ih =>
    change f17Mul (f17Pow x (a + k)) x = f17Mul (f17Pow x a) (f17Mul (f17Pow x k) x)
    rw [ih, f17Mul_assoc]

private theorem f17Sum_congr {n : Nat} {f g : Fin n → F17} (h : ∀ i, f i = g i) :
    f17Sum f = f17Sum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [f17Sum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem f17Sum_zero (n : Nat) : f17Sum (fun _ : Fin n => (⟨0, by decide⟩ : F17)) = ⟨0, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [f17Sum]; rw [ih, f17Add_zero]

private theorem f17Sum_add {n : Nat} (f g : Fin n → F17) :
    f17Sum (fun i => f17Add (f i) (g i)) = f17Add (f17Sum f) (f17Sum g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [f17Sum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [f17Add_assoc, f17Add_assoc]
    congr 1
    rw [← f17Add_assoc, f17Add_comm (f17Sum (fun i => g i.castSucc)), f17Add_assoc]

private theorem f17Sum_mul_left {n : Nat} (c : F17) (f : Fin n → F17) :
    f17Sum (fun i => f17Mul c (f i)) = f17Mul c (f17Sum f) := by
  induction n with
  | zero => exact (f17Mul_zero c).symm
  | succ k ih =>
    simp only [f17Sum]
    rw [ih (fun i => f i.castSucc), f17Mul_add]

private theorem f17Sum_mul_right {n : Nat} (f : Fin n → F17) (c : F17) :
    f17Sum (fun i => f17Mul (f i) c) = f17Mul (f17Sum f) c := by
  induction n with
  | zero => exact (f17Zero_mul c).symm
  | succ k ih =>
    simp only [f17Sum]
    rw [ih (fun i => f i.castSucc), f17Add_mul]

private theorem f17Sum_swap {m n : Nat} (f : Fin m → Fin n → F17) :
    f17Sum (fun i => f17Sum (fun j => f i j)) = f17Sum (fun j => f17Sum (fun i => f i j)) := by
  induction m with
  | zero => exact (f17Sum_zero n).symm
  | succ k ih =>
    simp only [f17Sum]
    rw [ih (fun i j => f i.castSucc j), ← f17Sum_add]

private theorem f17Sum_single {n : Nat} (k : Fin n) (v : F17) :
    f17Sum (fun i : Fin n => if i = k then v else ⟨0, by decide⟩) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ k.isLt)
  | succ m ih =>
    simp only [f17Sum]
    by_cases hk : k.val = m
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hkeq
      have h0 : f17Sum (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else ⟨0, by decide⟩) =
          ⟨0, by decide⟩ := by
        rw [f17Sum_congr (g := fun _ => ⟨0, by decide⟩)]
        · exact f17Sum_zero m
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          rw [if_neg hne]
      rw [h0, if_pos rfl, f17Zero_add]
    · have hlt : k.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin m := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [hkeq]
      have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k'.castSucc := fun h =>
        Nat.ne_of_lt hlt (congrArg Fin.val h).symm
      have h1 : f17Sum (fun i : Fin m => if i.castSucc = k'.castSucc then v else ⟨0, by decide⟩) = v := by
        rw [f17Sum_congr (g := fun i : Fin m => if i = k' then v else ⟨0, by decide⟩)]
        · exact ih k'
        · intro i
          by_cases he : i = k'
          · subst he; rw [if_pos rfl, if_pos rfl]
          · have hne : i.castSucc ≠ k'.castSucc := fun h =>
              he (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h))
            rw [if_neg hne, if_neg he]
      rw [h1, if_neg hlast, f17Add_zero]

private def finPair {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    have h3 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le h3 h2⟩

private theorem finDiv_finPair {m n : Nat} (i : Fin m) (j : Fin n) :
    finDiv (finPair i j) = i := by
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem finMod_finPair {m n : Nat} (i : Fin m) (j : Fin n) :
    finMod (finPair i j) = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem finPair_div_mod {m n : Nat} (k : Fin (m * n)) :
    finPair (finDiv k) (finMod k) = k := by
  apply Fin.ext
  change (k.val / n) * n + k.val % n = k.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem f17Sum_cast {m n : Nat} (h : m = n) (f : Fin m → F17) :
    f17Sum f = f17Sum (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩) := by
  subst h; rfl

private theorem f17Sum_add_split {a b : Nat} (f : Fin (a + b) → F17) :
    f17Sum f =
      f17Add
        (f17Sum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
        (f17Sum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    rw [f17Sum, f17Add_zero]
    exact f17Sum_congr (fun i => by congr 1)
  | succ k ih =>
    change f17Add (f17Sum (fun t : Fin (a + k) => f t.castSucc)) (f ⟨a + k, Nat.lt_succ_self (a + k)⟩) = _
    rw [ih (fun t => f t.castSucc)]
    simp only [f17Sum]
    rw [f17Add_assoc]
    rfl

private theorem f17Sum_prod {m n : Nat} (f : Fin (m * n) → F17) :
    f17Sum f = f17Sum (fun i : Fin m => f17Sum (fun j : Fin n => f (finPair i j))) := by
  induction m with
  | zero =>
    rw [f17Sum_cast (Nat.zero_mul n)]
    rfl
  | succ k ih =>
    have hm : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [f17Sum_cast hm, f17Sum_add_split, ih]
    simp only [f17Sum]
    congr 1

private theorem f17Sum_fin_bij {m n : Nat} (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (he1 : ∀ i, eInv (e i) = i) (he2 : ∀ j, e (eInv j) = j) (f : Fin n → F17) :
    f17Sum (fun i => f (e i)) = f17Sum f := by
  calc f17Sum (fun i => f (e i))
      = f17Sum (fun i => f17Sum (fun j => if j = e i then f j else ⟨0, by decide⟩)) := by
          apply f17Sum_congr; intro i
          rw [f17Sum_congr (g := fun j => if j = e i then f (e i) else ⟨0, by decide⟩)]
          · exact (f17Sum_single (e i) (f (e i))).symm
          · intro j
            by_cases h : j = e i
            · subst h; rw [if_pos rfl]
            · rw [if_neg h, if_neg h]
    _ = f17Sum (fun j => f17Sum (fun i => if j = e i then f j else ⟨0, by decide⟩)) := f17Sum_swap _
    _ = f17Sum f := by
          apply f17Sum_congr; intro j
          rw [f17Sum_congr (g := fun i => if i = eInv j then f j else ⟨0, by decide⟩)]
          · exact f17Sum_single (eInv j) (f j)
          · intro i
            by_cases h : i = eInv j
            · subst h; rw [he2, if_pos rfl, if_pos rfl]
            · have hne : j ≠ e i := fun hj => h (by rw [hj, he1])
              rw [if_neg hne, if_neg h]

/-! ### Matrix Algebra Lemmas -/

private theorem matAdd_comm {m n : Nat} (A B : Mat m n) : matAdd A B = matAdd B A := by
  funext i j; exact f17Add_comm _ _

private theorem matAdd_assoc {m n : Nat} (A B C : Mat m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact f17Add_assoc _ _ _

private theorem matAdd_zero {m n : Nat} (A : Mat m n) : matAdd A (matZero m n) = A := by
  funext i j; exact f17Add_zero _

private theorem matZero_add {m n : Nat} (A : Mat m n) : matAdd (matZero m n) A = A := by
  funext i j; exact f17Zero_add _

private theorem matSub_eq {m n : Nat} (A B : Mat m n) :
    matSub A B = matAdd A (matSmul ⟨16, by decide⟩ B) := by
  funext i j; exact f17Sub_eq _ _

private theorem matSmul_one {m n : Nat} (A : Mat m n) : matSmul ⟨1, by decide⟩ A = A := by
  funext i j; exact f17One_mul _

private theorem matSmul_zero {m n : Nat} (A : Mat m n) : matSmul ⟨0, by decide⟩ A = matZero m n := by
  funext i j; exact f17Zero_mul _

private theorem matSmul_matZero {m n : Nat} (c : F17) : matSmul c (matZero m n) = matZero m n := by
  funext i j; exact f17Mul_zero _

private theorem matSmul_add {m n : Nat} (c : F17) (A B : Mat m n) :
    matSmul c (matAdd A B) = matAdd (matSmul c A) (matSmul c B) := by
  funext i j; exact f17Mul_add _ _ _

private theorem matAdd_smul {m n : Nat} (c d : F17) (A : Mat m n) :
    matSmul (f17Add c d) A = matAdd (matSmul c A) (matSmul d A) := by
  funext i j; exact f17Add_mul _ _ _

private theorem matSmul_smul {m n : Nat} (c d : F17) (A : Mat m n) :
    matSmul c (matSmul d A) = matSmul (f17Mul c d) A := by
  funext i j; exact (f17Mul_assoc _ _ _).symm

private theorem matAdd_neg_cancel {m n : Nat} (A : Mat m n) :
    matAdd A (matSmul ⟨16, by decide⟩ A) = matZero m n := by
  funext i j; exact f17Add_neg _

private theorem matAdd_neg_cancel' {m n : Nat} (A : Mat m n) :
    matAdd (matSmul ⟨16, by decide⟩ A) A = matZero m n := by
  rw [matAdd_comm, matAdd_neg_cancel]

private theorem matMul_assoc {m k l n : Nat} (A : Mat m k) (B : Mat k l) (C : Mat l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc f17Sum (fun t => f17Mul (f17Sum (fun s => f17Mul (A i s) (B s t))) (C t j))
      = f17Sum (fun t => f17Sum (fun s => f17Mul (f17Mul (A i s) (B s t)) (C t j))) := by
          apply f17Sum_congr; intro t; exact (f17Sum_mul_right _ _).symm
    _ = f17Sum (fun s => f17Sum (fun t => f17Mul (A i s) (f17Mul (B s t) (C t j)))) := by
          rw [f17Sum_swap]
          apply f17Sum_congr; intro s; apply f17Sum_congr; intro t; exact f17Mul_assoc _ _ _
    _ = f17Sum (fun s => f17Mul (A i s) (f17Sum (fun t => f17Mul (B s t) (C t j)))) := by
          apply f17Sum_congr; intro s; exact f17Sum_mul_left _ _

private theorem matId_mul {m n : Nat} (A : Mat m n) : matMul (matId m) A = A := by
  funext i j
  unfold matMul matId
  rw [f17Sum_congr (g := fun t => if t = i then A i j else ⟨0, by decide⟩)]
  · exact f17Sum_single i (A i j)
  · intro t
    by_cases h : t = i
    · subst h; rw [if_pos rfl, if_pos rfl, f17One_mul]
    · rw [if_neg (Ne.symm h), if_neg h, f17Zero_mul]

private theorem matMul_id {m n : Nat} (A : Mat m n) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  rw [f17Sum_congr (g := fun t => if t = j then A i j else ⟨0, by decide⟩)]
  · exact f17Sum_single j (A i j)
  · intro t
    by_cases h : t = j
    · subst h; rw [if_pos rfl, if_pos rfl, f17Mul_one]
    · rw [if_neg h, if_neg h, f17Mul_zero]

private theorem matZero_mul {m k n : Nat} (A : Mat k n) : matMul (matZero m k) A = matZero m n := by
  funext i j
  unfold matMul matZero
  rw [f17Sum_congr (g := fun _ => ⟨0, by decide⟩)]
  · exact f17Sum_zero k
  · intro t; exact f17Zero_mul _

private theorem matMul_zero {m k n : Nat} (A : Mat m k) : matMul A (matZero k n) = matZero m n := by
  funext i j
  unfold matMul matZero
  rw [f17Sum_congr (g := fun _ => ⟨0, by decide⟩)]
  · exact f17Sum_zero k
  · intro t; exact f17Mul_zero _

private theorem matMul_add {m k n : Nat} (A : Mat m k) (B C : Mat k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [f17Sum_congr (g := fun t => f17Add (f17Mul (A i t) (B t j)) (f17Mul (A i t) (C t j)))]
  · exact f17Sum_add _ _
  · intro t; exact f17Mul_add _ _ _

private theorem matAdd_mul {m k n : Nat} (A B : Mat m k) (C : Mat k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [f17Sum_congr (g := fun t => f17Add (f17Mul (A i t) (C t j)) (f17Mul (B i t) (C t j)))]
  · exact f17Sum_add _ _
  · intro t; exact f17Add_mul _ _ _

private theorem matSmul_mul_left {m k n : Nat} (c : F17) (A : Mat m k) (B : Mat k n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [f17Sum_congr (g := fun t => f17Mul c (f17Mul (A i t) (B t j)))]
  · exact f17Sum_mul_left _ _
  · intro t; exact f17Mul_assoc _ _ _

private theorem matSmul_mul_right {m k n : Nat} (c : F17) (A : Mat m k) (B : Mat k n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [f17Sum_congr (g := fun t => f17Mul c (f17Mul (A i t) (B t j)))]
  · exact f17Sum_mul_left _ _
  · intro t
    rw [← f17Mul_assoc, f17Mul_comm (A i t) c, f17Mul_assoc]

private theorem matPow_add {n : Nat} (A : Mat n n) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction b with
  | zero => exact (matMul_id _).symm
  | succ k ih =>
    change matMul (matPow A (a + k)) A = matMul (matPow A a) (matMul (matPow A k) A)
    rw [ih, matMul_assoc]

private theorem matPow_mul_pow {n : Nat} (A : Mat n n) (a b : Nat) :
    matPow (matPow A a) b = matPow A (a * b) := by
  induction b with
  | zero => rfl
  | succ r ih =>
    change matMul (matPow (matPow A a) r) (matPow A a) = matPow A (a * r + a)
    rw [ih, matPow_add]

private def matTrans {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i

private theorem matTrans_id (n : Nat) : matTrans (matId n) = matId n := by
  funext i j; unfold matTrans matId
  by_cases h : j = i
  · subst h; rw [if_pos rfl]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem matTrans_zero (m n : Nat) : matTrans (matZero m n) = matZero n m := rfl
private theorem matTrans_sub {m n : Nat} (A B : Mat m n) :
    matTrans (matSub A B) = matSub (matTrans A) (matTrans B) := rfl
private theorem matTrans_smul {m n : Nat} (c : F17) (A : Mat m n) :
    matTrans (matSmul c A) = matSmul c (matTrans A) := rfl

private theorem matTrans_mul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  apply f17Sum_congr; intro t; exact f17Mul_comm _ _

private theorem matTrans_pow {n : Nat} (A : Mat n n) (k : Nat) :
    matTrans (matPow A k) = matPow (matTrans A) k := by
  induction k with
  | zero => exact matTrans_id n
  | succ r ih =>
    change matTrans (matMul (matPow A r) A) = matMul (matPow (matTrans A) r) (matTrans A)
    rw [matTrans_mul, ih]
    have h1 : matTrans A = matPow (matTrans A) 1 := (matId_mul _).symm
    have hL : matMul (matTrans A) (matPow (matTrans A) r) =
        matMul (matPow (matTrans A) 1) (matPow (matTrans A) r) := congrArg (fun X => matMul X _) h1
    have hR : matMul (matPow (matTrans A) r) (matPow (matTrans A) 1) =
        matMul (matPow (matTrans A) r) (matTrans A) := congrArg (matMul _) h1.symm
    calc matMul (matTrans A) (matPow (matTrans A) r)
        = matMul (matPow (matTrans A) 1) (matPow (matTrans A) r) := hL
      _ = matPow (matTrans A) (1 + r) := (matPow_add _ 1 r).symm
      _ = matPow (matTrans A) (r + 1) := by rw [Nat.add_comm]
      _ = matMul (matPow (matTrans A) r) (matPow (matTrans A) 1) := matPow_add _ r 1
      _ = matMul (matPow (matTrans A) r) (matTrans A) := hR

private theorem matKron_id (m n : Nat) : matKron (matId m) (matId n) = matId (m * n) := by
  funext i j
  unfold matKron matId
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, if_pos rfl, f17Mul_one]
  · rw [if_neg h]
    by_cases hd : finDiv i = finDiv j
    · have hm : finMod i ≠ finMod j := fun hm =>
        h (by rw [← finPair_div_mod i, ← finPair_div_mod j, hd, hm])
      rw [if_pos hd, if_neg hm, f17Mul_zero]
    · rw [if_neg hd, f17Zero_mul]

private theorem matKron_mul {m1 k1 n1 m2 k2 n2 : Nat}
    (A1 : Mat m1 k1) (B1 : Mat k1 n1) (A2 : Mat m2 k2) (B2 : Mat k2 n2) :
    matKron (matMul A1 B1) (matMul A2 B2) = matMul (matKron A1 A2) (matKron B1 B2) := by
  funext i j
  unfold matKron matMul
  rw [f17Sum_prod]
  calc f17Mul (f17Sum (fun t1 => f17Mul (A1 (finDiv i) t1) (B1 t1 (finDiv j))))
              (f17Sum (fun t2 => f17Mul (A2 (finMod i) t2) (B2 t2 (finMod j))))
      = f17Sum (fun t1 => f17Mul (f17Mul (A1 (finDiv i) t1) (B1 t1 (finDiv j)))
          (f17Sum (fun t2 => f17Mul (A2 (finMod i) t2) (B2 t2 (finMod j))))) :=
          (f17Sum_mul_right _ _).symm
    _ = f17Sum (fun t1 => f17Sum (fun t2 =>
          f17Mul (f17Mul (A1 (finDiv i) t1) (B1 t1 (finDiv j)))
                 (f17Mul (A2 (finMod i) t2) (B2 t2 (finMod j))))) := by
          apply f17Sum_congr; intro t1; exact (f17Sum_mul_left _ _).symm
    _ = f17Sum (fun t1 => f17Sum (fun t2 =>
          f17Mul (f17Mul (A1 (finDiv i) (finDiv (finPair t1 t2))) (A2 (finMod i) (finMod (finPair t1 t2))))
                 (f17Mul (B1 (finDiv (finPair t1 t2)) (finDiv j)) (B2 (finMod (finPair t1 t2)) (finMod j))))) := by
          apply f17Sum_congr; intro t1; apply f17Sum_congr; intro t2
          rw [finDiv_finPair, finMod_finPair]
          rw [f17Mul_assoc, ← f17Mul_assoc (B1 t1 (finDiv j)),
              f17Mul_comm (B1 t1 (finDiv j)) (A2 (finMod i) t2),
              f17Mul_assoc, ← f17Mul_assoc]

private theorem matKron_pow {m n : Nat} (A : Mat m m) (B : Mat n n) (k : Nat) :
    matPow (matKron A B) k = matKron (matPow A k) (matPow B k) := by
  induction k with
  | zero => exact (matKron_id m n).symm
  | succ r ih =>
    change matMul (matPow (matKron A B) r) (matKron A B) =
      matKron (matMul (matPow A r) A) (matMul (matPow B r) B)
    rw [ih, matKron_mul]

private theorem matKron_add_left {m1 n1 m2 n2 : Nat} (A B : Mat m1 n1) (C : Mat m2 n2) :
    matKron (matAdd A B) C = matAdd (matKron A C) (matKron B C) := by
  funext i j; exact f17Add_mul _ _ _

private theorem matKron_add_right {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B C : Mat m2 n2) :
    matKron A (matAdd B C) = matAdd (matKron A B) (matKron A C) := by
  funext i j; exact f17Mul_add _ _ _

private theorem matKron_smul_left {m1 n1 m2 n2 : Nat} (c : F17) (A : Mat m1 n1) (B : Mat m2 n2) :
    matKron (matSmul c A) B = matSmul c (matKron A B) := by
  funext i j; exact f17Mul_assoc _ _ _

private theorem matKron_smul_right {m1 n1 m2 n2 : Nat} (c : F17) (A : Mat m1 n1) (B : Mat m2 n2) :
    matKron A (matSmul c B) = matSmul c (matKron A B) := by
  funext i j
  unfold matKron matSmul
  rw [← f17Mul_assoc, f17Mul_comm _ c, f17Mul_assoc]

private theorem matKron_zero_left {m1 n1 m2 n2 : Nat} (B : Mat m2 n2) :
    matKron (matZero m1 n1) B = matZero (m1 * m2) (n1 * n2) := by
  funext i j; exact f17Zero_mul _

private theorem matKron_zero_right {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) :
    matKron A (matZero m2 n2) = matZero (m1 * m2) (n1 * n2) := by
  funext i j; exact f17Mul_zero _

private theorem matSwap_mul_left {m n k : Nat} (A : Mat (m * n) k) (i : Fin (n * m)) (j : Fin k) :
    matMul (matSwap m n) A i j = A (finPair (finMod i) (finDiv i)) j := by
  unfold matMul matSwap
  rw [f17Sum_congr (g := fun t => if t = finPair (finMod i) (finDiv i) then A (finPair (finMod i) (finDiv i)) j else ⟨0, by decide⟩)]
  · exact f17Sum_single _ _
  · intro t
    by_cases h : t = finPair (finMod i) (finDiv i)
    · subst h
      rw [finDiv_finPair, finMod_finPair, if_pos ⟨rfl, rfl⟩, if_pos rfl, f17One_mul]
    · have hcond : ¬((finDiv i).val = (finMod t).val ∧ (finMod i).val = (finDiv t).val) := by
        rintro ⟨h1, h2⟩
        apply h
        rw [← finPair_div_mod t]
        congr 1 <;> exact Fin.ext (by omega)
      rw [if_neg hcond, if_neg h, f17Zero_mul]

private theorem matSwap_mul_right {m n k : Nat} (A : Mat k (n * m)) (i : Fin k) (j : Fin (m * n)) :
    matMul A (matSwap m n) i j = A i (finPair (finMod j) (finDiv j)) := by
  unfold matMul matSwap
  rw [f17Sum_congr (g := fun t => if t = finPair (finMod j) (finDiv j) then A i (finPair (finMod j) (finDiv j)) else ⟨0, by decide⟩)]
  · exact f17Sum_single _ _
  · intro t
    by_cases h : t = finPair (finMod j) (finDiv j)
    · subst h
      rw [finDiv_finPair, finMod_finPair, if_pos ⟨rfl, rfl⟩, if_pos rfl, f17Mul_one]
    · have hcond : ¬((finDiv t).val = (finMod j).val ∧ (finMod t).val = (finDiv j).val) := by
        rintro ⟨h1, h2⟩
        apply h
        rw [← finPair_div_mod t]
        congr 1 <;> exact Fin.ext (by omega)
      rw [if_neg hcond, if_neg h, f17Mul_zero]

private theorem matSwap_inv (m n : Nat) :
    matMul (matSwap n m) (matSwap m n) = matId (m * n) := by
  funext i j
  rw [matSwap_mul_left]
  unfold matSwap matId
  rw [finDiv_finPair, finMod_finPair]
  by_cases h : i = j
  · subst h; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
  · have hcond : ¬((finMod i).val = (finMod j).val ∧ (finDiv i).val = (finDiv j).val) := by
      rintro ⟨h1, h2⟩
      apply h
      rw [← finPair_div_mod i, ← finPair_div_mod j]
      congr 1 <;> exact Fin.ext (by omega)
    rw [if_neg hcond, if_neg h]

private theorem matSwap_kron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) :
    matMul (matSwap m1 m2) (matKron A B) = matMul (matKron B A) (matSwap n1 n2) := by
  funext i j
  rw [matSwap_mul_left, matSwap_mul_right]
  unfold matKron
  rw [finDiv_finPair, finMod_finPair, finDiv_finPair, finMod_finPair]
  exact f17Mul_comm _ _

private def matCast {m n : Nat} (_ : m = n) : Mat n m :=
  fun i j => if i.val = j.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem matCast_mul_left {m n k : Nat} (h : m = n) (A : Mat m k) (i : Fin n) (j : Fin k) :
    matMul (matCast h) A i j = A ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩ j := by
  unfold matMul matCast
  let i' : Fin m := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩
  rw [f17Sum_congr (g := fun t : Fin m => if t = i' then A i' j else ⟨0, by decide⟩)]
  · exact f17Sum_single i' (A i' j)
  · intro t
    by_cases ht : t = i'
    · subst ht; rw [if_pos rfl, if_pos rfl, f17One_mul]
    · have hne : i.val ≠ t.val := fun hv => ht (Fin.ext hv.symm)
      rw [if_neg hne, if_neg ht, f17Zero_mul]

private theorem matCast_mul_right {k m n : Nat} (h : m = n) (A : Mat k n) (i : Fin k) (j : Fin m) :
    matMul A (matCast h) i j = A i ⟨j.val, Nat.lt_of_lt_of_eq j.isLt h⟩ := by
  unfold matMul matCast
  let j' : Fin n := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt h⟩
  rw [f17Sum_congr (g := fun t : Fin n => if t = j' then A i j' else ⟨0, by decide⟩)]
  · exact f17Sum_single j' (A i j')
  · intro t
    by_cases ht : t = j'
    · subst ht; rw [if_pos rfl, if_pos rfl, f17Mul_one]
    · have hne : t.val ≠ j.val := fun hv => ht (Fin.ext hv)
      rw [if_neg hne, if_neg ht, f17Mul_zero]

private theorem matCast_comp {a b c : Nat} (h1 : b = c) (h2 : a = b) :
    matMul (matCast h1) (matCast h2) = matCast (h2.trans h1) := by
  funext i j
  rw [matCast_mul_left]
  rfl

private theorem matCast_refl (n : Nat) : matCast (rfl : n = n) = matId n := by
  funext i j
  unfold matCast matId
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl]
  · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    rw [if_neg hne, if_neg h]

private theorem nat_div_mod_aux (x b c : Nat) (hb : 0 < b) (hc : 0 < c) :
    (x / c) % b = (x % (b * c)) / c := by
  have hdiv : x = (x / (b * c)) * (b * c) + x % (b * c) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h1 : x / c = (x / (b * c)) * b + (x % (b * c)) / c := by
    calc x / c = ((x / (b * c)) * (b * c) + x % (b * c)) / c := by rw [← hdiv]
      _ = (c * ((x / (b * c)) * b) + x % (b * c)) / c := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((x / (b * c)) * b) c]
      _ = (x / (b * c)) * b + (x % (b * c)) / c := Nat.mul_add_div hc _ _
  rw [h1, Nat.mul_comm _ b, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt
    (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hb hc)) (Nat.mul_comm b c)))

private theorem matAssoc_kron {a1 a2 b1 b2 c1 c2 : Nat}
    (A : Mat a2 a1) (B : Mat b2 b1) (C : Mat c2 c1) :
    matMul (matCast (Nat.mul_assoc a2 b2 c2)) (matKron (matKron A B) C) =
      matMul (matKron A (matKron B C)) (matCast (Nat.mul_assoc a1 b1 c1)) := by
  funext i j
  rw [matCast_mul_left, matCast_mul_right]
  unfold matKron
  have hdiv1 : finDiv (finDiv (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc a2 b2 c2).symm⟩ : Fin ((a2 * b2) * c2))) = finDiv i := by
    apply Fin.ext
    change (i.val / c2) / b2 = i.val / (b2 * c2)
    rw [Nat.div_div_eq_div_mul]; congr 1; exact Nat.mul_comm c2 b2
  have hmod1 : finMod (finDiv (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc a2 b2 c2).symm⟩ : Fin ((a2 * b2) * c2))) = finDiv (finMod i) := by
    apply Fin.ext
    change (i.val / c2) % b2 = (i.val % (b2 * c2)) / c2
    have hc : 0 < c2 := by
      cases c2 with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_zero, Nat.mul_zero])))
      | succ k => exact Nat.succ_pos k
    have hb : 0 < b2 := by
      cases b2 with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.zero_mul, Nat.mul_zero])))
      | succ k => exact Nat.succ_pos k
    exact nat_div_mod_aux i.val b2 c2 hb hc
  have hmod2 : finMod (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc a2 b2 c2).symm⟩ : Fin ((a2 * b2) * c2)) = finMod (finMod i) := by
    apply Fin.ext
    change i.val % c2 = (i.val % (b2 * c2)) % c2
    exact (Nat.mod_mul_left_mod i.val b2 c2).symm
  have hdiv1' : finDiv (finDiv j) = finDiv (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_assoc a1 b1 c1)⟩ : Fin (a1 * (b1 * c1))) := by
    apply Fin.ext
    change (j.val / c1) / b1 = j.val / (b1 * c1)
    rw [Nat.div_div_eq_div_mul]; congr 1; exact Nat.mul_comm c1 b1
  have hmod1' : finMod (finDiv j) = finDiv (finMod (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_assoc a1 b1 c1)⟩ : Fin (a1 * (b1 * c1)))) := by
    apply Fin.ext
    change (j.val / c1) % b1 = (j.val % (b1 * c1)) / c1
    have hc : 0 < c1 := by
      cases c1 with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_zero _)))
      | succ k => exact Nat.succ_pos k
    have hb : 0 < b1 := by
      cases b1 with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt (by rw [Nat.mul_zero, Nat.zero_mul])))
      | succ k => exact Nat.succ_pos k
    exact nat_div_mod_aux j.val b1 c1 hb hc
  have hmod2' : finMod j = finMod (finMod (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_assoc a1 b1 c1)⟩ : Fin (a1 * (b1 * c1)))) := by
    apply Fin.ext
    change j.val % c1 = (j.val % (b1 * c1)) % c1
    exact (Nat.mod_mul_left_mod j.val b1 c1).symm
  rw [hdiv1, hmod1, hmod2, hdiv1', hmod1', hmod2', f17Mul_assoc]

private theorem matAssoc_kron_symm {a1 a2 b1 b2 c1 c2 : Nat}
    (A : Mat a2 a1) (B : Mat b2 b1) (C : Mat c2 c1) :
    matMul (matCast (Nat.mul_assoc a2 b2 c2).symm) (matKron A (matKron B C)) =
      matMul (matKron (matKron A B) C) (matCast (Nat.mul_assoc a1 b1 c1).symm) := by
  have h := matAssoc_kron A B C
  have hL : matMul (matCast (Nat.mul_assoc a2 b2 c2).symm)
      (matMul (matCast (Nat.mul_assoc a2 b2 c2)) (matKron (matKron A B) C)) =
      matKron (matKron A B) C := by
    rw [← matMul_assoc, matCast_comp, matCast_refl, matId_mul]
  have h1 := congrArg (fun M => matMul (matCast (Nat.mul_assoc a2 b2 c2).symm)
      (matMul M (matCast (Nat.mul_assoc a1 b1 c1).symm))) h
  rw [← matMul_assoc, hL,
      matMul_assoc (matKron A (matKron B C)),
      matCast_comp, matCast_refl, matMul_id] at h1
  exact h1.symm

private theorem matLeftUnit_kron {m n : Nat} (A : Mat m n) :
    matMul (matCast (Nat.one_mul m)) (matKron (matId 1) A) = matMul A (matCast (Nat.one_mul n)) := by
  funext i j
  rw [matCast_mul_left, matCast_mul_right]
  unfold matKron matId
  have h1 : finDiv (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.one_mul m).symm⟩ : Fin (1 * m)) = ⟨0, by decide⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (finDiv _).isLt)
  have h2 : finDiv j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (finDiv j).isLt)
  have hm1 : finMod (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.one_mul m).symm⟩ : Fin (1 * m)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hm2 : finMod j = ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul n)⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul n)))
  rw [h1, h2, hm1, hm2, if_pos rfl, f17One_mul]

private theorem matRightUnit_kron {m n : Nat} (A : Mat m n) :
    matMul (matCast (Nat.mul_one m)) (matKron A (matId 1)) = matMul A (matCast (Nat.mul_one n)) := by
  funext i j
  rw [matCast_mul_left, matCast_mul_right]
  unfold matKron matId
  have h1 : finMod (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one m).symm⟩ : Fin (m * 1)) = ⟨0, by decide⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (finMod _).isLt)
  have h2 : finMod j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (finMod j).isLt)
  have hd1 : finDiv (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one m).symm⟩ : Fin (m * 1)) = i :=
    Fin.ext (Nat.div_one i.val)
  have hd2 : finDiv j = ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one n)⟩ :=
    Fin.ext (Nat.div_one j.val)
  rw [h1, h2, hd1, hd2, if_pos rfl, f17Mul_one]

/-! ## Section 3: Concrete Ribbon Category `u4sl2RibbonCat` on `U4Sl2Mod` -/

private theorem u4sl2Hom_ext {M N : U4Sl2Mod} {f g : U4Sl2Hom M N} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

private theorem u4sl2_K_pow_E (M : U4Sl2Mod) (k : Nat) :
    matMul (matPow M.actK k) M.actE = matSmul (f17Pow ⟨4, by decide⟩ k) (matMul M.actE (matPow M.actK k)) := by
  induction k with
  | zero => rw [matPow, f17Pow, matId_mul, matMul_id, matSmul_one]
  | succ r ih =>
    change matMul (matMul (matPow M.actK r) M.actK) M.actE =
      matSmul (f17Mul (f17Pow ⟨4, by decide⟩ r) ⟨4, by decide⟩)
        (matMul M.actE (matMul (matPow M.actK r) M.actK))
    rw [matMul_assoc, M.rel_KE, matSmul_mul_right, ← matMul_assoc, ih,
        matSmul_mul_left, matSmul_smul, f17Mul_comm, matMul_assoc]

private theorem u4sl2_K_pow_F (M : U4Sl2Mod) (k : Nat) :
    matMul (matPow M.actK k) M.actF = matSmul (f17Pow ⟨13, by decide⟩ k) (matMul M.actF (matPow M.actK k)) := by
  induction k with
  | zero => rw [matPow, f17Pow, matId_mul, matMul_id, matSmul_one]
  | succ r ih =>
    change matMul (matMul (matPow M.actK r) M.actK) M.actF =
      matSmul (f17Mul (f17Pow ⟨13, by decide⟩ r) ⟨13, by decide⟩)
        (matMul M.actF (matMul (matPow M.actK r) M.actK))
    rw [matMul_assoc, M.rel_KF, matSmul_mul_right, ← matMul_assoc, ih,
        matSmul_mul_left, matSmul_smul, f17Mul_comm, matMul_assoc]

private theorem u4sl2_K_pow_mod8 (M : U4Sl2Mod) (k : Nat) :
    matPow M.actK k = matPow M.actK (k % 8) := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  have h8 : ∀ q, matPow M.actK (8 * q) = matId M.dim := by
    intro q
    induction q with
    | zero => rfl
    | succ r ih =>
      rw [Nat.mul_succ, matPow_add, ih, M.rel_K8, matId_mul]
  calc matPow M.actK k
      = matPow M.actK (8 * (k / 8) + k % 8) := by rw [← hdiv]
    _ = matMul (matPow M.actK (8 * (k / 8))) (matPow M.actK (k % 8)) := matPow_add _ _ _
    _ = matPow M.actK (k % 8) := by rw [h8, matId_mul]

private theorem u4sl2_K2_E (M : U4Sl2Mod) :
    matMul (matPow M.actK 2) M.actE = matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 2)) :=
  u4sl2_K_pow_E M 2

private theorem u4sl2_K6_E (M : U4Sl2Mod) :
    matMul (matPow M.actK 6) M.actE = matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 6)) :=
  u4sl2_K_pow_E M 6

private theorem u4sl2_K2_F (M : U4Sl2Mod) :
    matMul (matPow M.actK 2) M.actF = matSmul ⟨16, by decide⟩ (matMul M.actF (matPow M.actK 2)) :=
  u4sl2_K_pow_F M 2

private theorem u4sl2_K6_F (M : U4Sl2Mod) :
    matMul (matPow M.actK 6) M.actF = matSmul ⟨16, by decide⟩ (matMul M.actF (matPow M.actK 6)) :=
  u4sl2_K_pow_F M 6

private theorem u4sl2_hom_commK_pow {M N : U4Sl2Mod} (f : U4Sl2Hom M N) (k : Nat) :
    matMul f.mat (matPow M.actK k) = matMul (matPow N.actK k) f.mat := by
  induction k with
  | zero => rw [matPow, matPow, matMul_id, matId_mul]
  | succ r ih =>
    change matMul f.mat (matMul (matPow M.actK r) M.actK) =
      matMul (matMul (matPow N.actK r) N.actK) f.mat
    rw [← matMul_assoc, ih, matMul_assoc, f.commK, ← matMul_assoc]

private def u4sl2Id (M : U4Sl2Mod) : U4Sl2Hom M M where
  mat := matId M.dim
  commK := by rw [matId_mul, matMul_id]
  commE := by rw [matId_mul, matMul_id]
  commF := by rw [matId_mul, matMul_id]

private def u4sl2Comp {M N P : U4Sl2Mod} (g : U4Sl2Hom N P) (f : U4Sl2Hom M N) : U4Sl2Hom M P where
  mat := matMul g.mat f.mat
  commK := by rw [matMul_assoc, f.commK, ← matMul_assoc, g.commK, matMul_assoc]
  commE := by rw [matMul_assoc, f.commE, ← matMul_assoc, g.commE, matMul_assoc]
  commF := by rw [matMul_assoc, f.commF, ← matMul_assoc, g.commF, matMul_assoc]

/-- Tensor product of `u_4(sl_2)`-modules. -/
private def u4sl2Tensor (M N : U4Sl2Mod) : U4Sl2Mod where
  dim := M.dim * N.dim
  actK := matKron M.actK N.actK
  actE := matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE)
  actF := matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF)
  rel_K8 := by rw [matKron_pow, M.rel_K8, N.rel_K8, matKron_id]
  rel_E2 := by
    rw [matAdd_mul, matMul_add, matMul_add]
    rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [M.rel_E2, N.rel_E2, matKron_zero_left, matKron_zero_right, matZero_add, matAdd_zero]
    rw [matMul_id, matId_mul, u4sl2_K2_E N, matKron_smul_right, matAdd_neg_cancel']
  rel_F2 := by
    rw [matAdd_mul, matMul_add, matMul_add]
    rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [M.rel_F2, N.rel_F2, matKron_zero_left, matKron_zero_right, matZero_add, matAdd_zero]
    rw [matMul_id, matId_mul, u4sl2_K6_F M, matKron_smul_left, matAdd_neg_cancel]
  rel_KE := by
    rw [matMul_add, matAdd_mul, matSmul_add]
    rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [M.rel_KE, N.rel_KE, matMul_id, matId_mul]
    have hK1 : matPow N.actK 1 = N.actK := matId_mul N.actK
    have hKcomm : matMul N.actK (matPow N.actK 2) = matMul (matPow N.actK 2) N.actK := by
      calc matMul N.actK (matPow N.actK 2)
          = matMul (matPow N.actK 1) (matPow N.actK 2) := by rw [hK1]
        _ = matPow N.actK 3 := (matPow_add N.actK 1 2).symm
        _ = matMul (matPow N.actK 2) (matPow N.actK 1) := matPow_add N.actK 2 1
        _ = matMul (matPow N.actK 2) N.actK := by rw [hK1]
    rw [hKcomm, matKron_smul_left, matKron_smul_right]
  rel_KF := by
    rw [matMul_add, matAdd_mul, matSmul_add]
    rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [M.rel_KF, N.rel_KF, matMul_id, matId_mul]
    have hK1 : matPow M.actK 1 = M.actK := matId_mul M.actK
    have hKcomm : matMul M.actK (matPow M.actK 6) = matMul (matPow M.actK 6) M.actK := by
      calc matMul M.actK (matPow M.actK 6)
          = matMul (matPow M.actK 1) (matPow M.actK 6) := by rw [hK1]
        _ = matPow M.actK 7 := (matPow_add M.actK 1 6).symm
        _ = matMul (matPow M.actK 6) (matPow M.actK 1) := matPow_add M.actK 6 1
        _ = matMul (matPow M.actK 6) M.actK := by rw [hK1]
    rw [hKcomm, matKron_smul_left, matKron_smul_right]
  rel_EF := by
    rw [matSub_eq, matSub_eq, matKron_pow, matKron_pow]
    rw [matAdd_mul, matMul_add, matMul_add, matAdd_mul, matMul_add, matMul_add]
    rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul,
        ← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [matMul_id, matId_mul, matMul_id, matId_mul, matMul_id, matId_mul, matMul_id, matId_mul]
    rw [u4sl2_K6_E M, u4sl2_K2_F N, matKron_smul_left, matKron_smul_right]
    have hMEF := M.rel_EF
    have hNEF := N.rel_EF
    rw [matSub_eq, matSub_eq] at hMEF hNEF
    have hcancel_alg : ∀ {r s : Nat} (X1 X2 Y1 Y2 Z1 Z2 : Mat r s),
        matAdd (matAdd (matAdd X1 Z1) (matAdd Z2 Y1))
               (matSmul ⟨16, by decide⟩ (matAdd (matAdd X2 Z2) (matAdd Z1 Y2))) =
        matAdd (matAdd X1 (matSmul ⟨16, by decide⟩ X2))
               (matAdd Y1 (matSmul ⟨16, by decide⟩ Y2)) := by
      intro r s X1 X2 Y1 Y2 Z1 Z2
      funext i j; unfold matAdd matSmul
      have hA : ∀ a b c d : F17, f17Add (f17Add a b) (f17Add c d) = f17Add (f17Add a c) (f17Add b d) := by
        intro a b c d
        rw [f17Add_assoc, f17Add_assoc]; congr 1
        rw [← f17Add_assoc b c d, f17Add_comm b c, f17Add_assoc]
      rw [f17Mul_add, f17Mul_add, f17Mul_add]
      calc f17Add (f17Add (f17Add (X1 i j) (Z1 i j)) (f17Add (Z2 i j) (Y1 i j)))
                  (f17Add (f17Add (f17Mul ⟨16, by decide⟩ (X2 i j)) (f17Mul ⟨16, by decide⟩ (Z2 i j)))
                          (f17Add (f17Mul ⟨16, by decide⟩ (Z1 i j)) (f17Mul ⟨16, by decide⟩ (Y2 i j))))
          = f17Add (f17Add (f17Add (X1 i j) (f17Mul ⟨16, by decide⟩ (X2 i j)))
                           (f17Add (Z1 i j) (f17Mul ⟨16, by decide⟩ (Z2 i j))))
                   (f17Add (f17Add (Z2 i j) (f17Mul ⟨16, by decide⟩ (Z1 i j)))
                           (f17Add (Y1 i j) (f17Mul ⟨16, by decide⟩ (Y2 i j)))) := by
              rw [hA, hA (X1 i j), hA (Z2 i j)]
        _ = f17Add (f17Add (f17Add (X1 i j) (f17Mul ⟨16, by decide⟩ (X2 i j)))
                           (f17Add (Y1 i j) (f17Mul ⟨16, by decide⟩ (Y2 i j))))
                   (f17Add (f17Add (Z1 i j) (f17Mul ⟨16, by decide⟩ (Z2 i j)))
                           (f17Add (Z2 i j) (f17Mul ⟨16, by decide⟩ (Z1 i j)))) := by
              rw [f17Add_comm (f17Add (Z2 i j) _) (f17Add (Y1 i j) _), hA]
        _ = f17Add (f17Add (X1 i j) (f17Mul ⟨16, by decide⟩ (X2 i j)))
                   (f17Add (Y1 i j) (f17Mul ⟨16, by decide⟩ (Y2 i j))) := by
              have hz : f17Add (f17Add (Z1 i j) (f17Mul ⟨16, by decide⟩ (Z2 i j)))
                               (f17Add (Z2 i j) (f17Mul ⟨16, by decide⟩ (Z1 i j))) = ⟨0, by decide⟩ := by
                rw [f17Add_comm (Z2 i j), hA, f17Add_neg, f17Add_comm (f17Mul ⟨16, by decide⟩ (Z2 i j)),
                    f17Add_neg, f17Add_zero]
              rw [hz, f17Add_zero]
    rw [hcancel_alg, ← matKron_smul_left, ← matKron_add_left,
        ← matKron_smul_right, ← matKron_add_right, hMEF, hNEF]
    rw [matKron_smul_left, matKron_smul_right, ← matSmul_add]
    congr 1
    rw [matKron_add_left, matKron_add_right, matKron_smul_left, matKron_smul_right]
    rw [matAdd_assoc, ← matAdd_assoc (matSmul ⟨16, by decide⟩ _), matAdd_neg_cancel', matZero_add]

/-- Tensor product of intertwiners. -/
private def u4sl2TensorHom {M1 M2 N1 N2 : U4Sl2Mod}
    (f : U4Sl2Hom M1 N1) (g : U4Sl2Hom M2 N2) :
    U4Sl2Hom (u4sl2Tensor M1 M2) (u4sl2Tensor N1 N2) where
  mat := matKron f.mat g.mat
  commK := by
    change matMul (matKron f.mat g.mat) (matKron M1.actK M2.actK) =
      matMul (matKron N1.actK N2.actK) (matKron f.mat g.mat)
    rw [← matKron_mul, ← matKron_mul, f.commK, g.commK]
  commE := by
    change matMul (matKron f.mat g.mat) (matAdd (matKron M1.actE (matPow M2.actK 2)) (matKron (matId M1.dim) M2.actE)) =
      matMul (matAdd (matKron N1.actE (matPow N2.actK 2)) (matKron (matId N1.dim) N2.actE)) (matKron f.mat g.mat)
    rw [matMul_add, matAdd_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [f.commE, u4sl2_hom_commK_pow g 2, matMul_id, matId_mul, g.commE]
  commF := by
    change matMul (matKron f.mat g.mat) (matAdd (matKron M1.actF (matId M2.dim)) (matKron (matPow M1.actK 6) M2.actF)) =
      matMul (matAdd (matKron N1.actF (matId N2.dim)) (matKron (matPow N1.actK 6) N2.actF)) (matKron f.mat g.mat)
    rw [matMul_add, matAdd_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
    rw [f.commF, matMul_id, matId_mul, u4sl2_hom_commK_pow f 6, g.commF]

/-- Left dual `M*` of a `u_4(sl_2)`-module `M`. -/
private def u4sl2Dual (M : U4Sl2Mod) : U4Sl2Mod where
  dim := M.dim
  actK := matTrans (matPow M.actK 7)
  actE := matTrans (matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 6)))
  actF := matTrans (matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) M.actF))
  rel_K8 := by
    rw [← matTrans_pow, matPow_mul_pow, u4sl2_K_pow_mod8 M 56]
    exact matTrans_id M.dim
  rel_E2 := by
    rw [← matTrans_mul, matSmul_mul_left, matSmul_mul_right, matSmul_smul]
    rw [matMul_assoc, ← matMul_assoc (matPow M.actK 6), u4sl2_K6_E M,
        matSmul_mul_left, matSmul_mul_right, matSmul_smul,
        ← matMul_assoc M.actE (matMul M.actE (matPow M.actK 6)), ← matMul_assoc M.actE M.actE (matPow M.actK 6), M.rel_E2, matZero_mul, matZero_mul, matSmul_matZero, matTrans_zero]
  rel_F2 := by
    rw [← matTrans_mul, matSmul_mul_left, matSmul_mul_right, matSmul_smul]
    have hFK2 : matMul M.actF (matPow M.actK 2) = matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) M.actF) := by
      rw [u4sl2_K2_F M, matSmul_smul]
      have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
      rw [h16, matSmul_one]
    rw [matMul_assoc, ← matMul_assoc M.actF, hFK2,
        matSmul_mul_left, matSmul_mul_right, matSmul_smul,
        matMul_assoc (matPow M.actK 2) M.actF M.actF, M.rel_F2, matMul_zero, matMul_zero,
        matSmul_matZero, matTrans_zero]
  rel_KE := by
    rw [← matTrans_mul, ← matTrans_mul, ← matTrans_smul]
    congr 1
    rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul]
    rw [matMul_assoc, ← matPow_add, u4sl2_K_pow_mod8 M 13]
    rw [← matMul_assoc, u4sl2_K_pow_E M 7, matSmul_mul_left, matSmul_smul,
        matMul_assoc, ← matPow_add, u4sl2_K_pow_mod8 M 13]
    have hc : f17Mul (f17Mul ⟨4, by decide⟩ ⟨16, by decide⟩) (f17Pow ⟨4, by decide⟩ 7) = ⟨16, by decide⟩ := by decide
    rw [hc]
  rel_KF := by
    rw [← matTrans_mul, ← matTrans_mul, ← matTrans_smul]
    congr 1
    rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul]
    have hFK7 : matMul M.actF (matPow M.actK 7) =
        matSmul ⟨13, by decide⟩ (matMul (matPow M.actK 7) M.actF) := by
      have h := congrArg (matSmul ⟨13, by decide⟩) (u4sl2_K_pow_F M 7)
      rw [matSmul_smul] at h
      have hc : f17Mul ⟨13, by decide⟩ (f17Pow ⟨13, by decide⟩ 7) = ⟨1, by decide⟩ := by decide
      rw [hc, matSmul_one] at h
      exact h.symm
    rw [← matMul_assoc (matPow M.actK 7), ← matPow_add, u4sl2_K_pow_mod8 M 9]
    rw [matMul_assoc (matPow M.actK 2), hFK7, matSmul_mul_right, matSmul_smul,
        ← matMul_assoc, ← matPow_add, u4sl2_K_pow_mod8 M 9]
    have hc : f17Mul ⟨16, by decide⟩ ⟨13, by decide⟩ = f17Mul ⟨13, by decide⟩ ⟨16, by decide⟩ := by decide
    rw [hc]
  rel_EF := by
    rw [← matTrans_mul, ← matTrans_mul, ← matTrans_sub, ← matTrans_pow, ← matTrans_pow,
        ← matTrans_sub, ← matTrans_smul]
    congr 1
    rw [matPow_mul_pow, matPow_mul_pow, u4sl2_K_pow_mod8 M 14, u4sl2_K_pow_mod8 M 42]
    rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul,
        matSmul_mul_left, matSmul_mul_right, matSmul_smul]
    have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
    rw [h16, matSmul_one, matSmul_one]
    rw [matMul_assoc M.actE (matPow M.actK 6), ← matMul_assoc (matPow M.actK 6) (matPow M.actK 2),
        ← matPow_add, M.rel_K8, matId_mul]
    have hK2FE : matMul (matMul (matPow M.actK 2) M.actF) (matMul M.actE (matPow M.actK 6)) =
        matMul M.actF M.actE := by
      rw [u4sl2_K2_F M, matSmul_mul_left, matMul_assoc M.actF, ← matMul_assoc (matPow M.actK 2),
          u4sl2_K2_E M, matSmul_mul_left, matSmul_mul_right, matSmul_smul, h16, matSmul_one,
          matMul_assoc M.actE, ← matPow_add, M.rel_K8, matMul_id]
    rw [hK2FE]
    have hneg := congrArg (matSmul ⟨16, by decide⟩) M.rel_EF
    rw [matSub_eq, matSub_eq] at hneg ⊢
    rw [matSmul_add, matSmul_smul, h16, matSmul_one, matAdd_comm] at hneg
    rw [matSmul_smul] at hneg
    have hnegR : matSmul (f17Mul ⟨16, by decide⟩ ⟨15, by decide⟩) (matAdd (matPow M.actK 2) (matSmul ⟨16, by decide⟩ (matPow M.actK 6))) =
        matSmul ⟨15, by decide⟩ (matAdd (matPow M.actK 6) (matSmul ⟨16, by decide⟩ (matPow M.actK 2))) := by
      rw [matSmul_add, matSmul_add, matSmul_smul, matSmul_smul, matAdd_comm]
      have c1 : f17Mul (f17Mul ⟨16, by decide⟩ ⟨15, by decide⟩) ⟨16, by decide⟩ = ⟨15, by decide⟩ := by decide
      have c2 : f17Mul ⟨16, by decide⟩ ⟨15, by decide⟩ = f17Mul ⟨15, by decide⟩ ⟨16, by decide⟩ := by decide
      rw [c1, c2]
    exact hneg.trans hnegR

/-! ### Monoidal Structure Isomorphisms (`assocIso`, `leftUnitor`, `rightUnitor`) -/

private def u4sl2AssocIso (M N P : U4Sl2Mod) :
    CatIso U4Sl2Hom u4sl2Id u4sl2Comp
      (u4sl2Tensor (u4sl2Tensor M N) P) (u4sl2Tensor M (u4sl2Tensor N P)) where
  hom :=
    { mat := matCast (Nat.mul_assoc M.dim N.dim P.dim)
      commK := matAssoc_kron M.actK N.actK P.actK
      commE := by
        change matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim))
          (matAdd (matKron (matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE)) (matPow P.actK 2))
                  (matKron (matId (M.dim * N.dim)) P.actE)) =
          matMul (matAdd (matKron M.actE (matPow (matKron N.actK P.actK) 2))
                         (matKron (matId M.dim) (matAdd (matKron N.actE (matPow P.actK 2)) (matKron (matId N.dim) P.actE))))
            (matCast (Nat.mul_assoc M.dim N.dim P.dim))
        rw [matKron_add_left, matKron_add_right, matKron_pow, ← matKron_id M.dim N.dim]
        rw [matMul_add, matMul_add, matAdd_mul, matAdd_mul, matAdd_assoc]
        rw [matAssoc_kron, matAssoc_kron, matAssoc_kron]
      commF := by
        change matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim))
          (matAdd (matKron (matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF)) (matId P.dim))
                  (matKron (matPow (matKron M.actK N.actK) 6) P.actF)) =
          matMul (matAdd (matKron M.actF (matId (N.dim * P.dim)))
                         (matKron (matPow M.actK 6) (matAdd (matKron N.actF (matId P.dim)) (matKron (matPow N.actK 6) P.actF))))
            (matCast (Nat.mul_assoc M.dim N.dim P.dim))
        rw [matKron_add_left, matKron_add_right, matKron_pow, ← matKron_id N.dim P.dim]
        rw [matMul_add, matMul_add, matAdd_mul, matAdd_mul, matAdd_assoc]
        rw [matAssoc_kron, matAssoc_kron, matAssoc_kron] }
  inv :=
    { mat := matCast (Nat.mul_assoc M.dim N.dim P.dim).symm
      commK := by
        have h := matAssoc_kron M.actK N.actK P.actK
        have hL := congrArg (fun X => matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm) (matMul X (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm))) h
        simp only [← matMul_assoc] at hL
        rw [matCast_comp, matCast_refl, matId_mul, matMul_assoc, matCast_comp, matCast_refl, matMul_id] at hL
        exact hL.symm
      commE := by
        have h := (matAssoc_kron M.actE (matPow N.actK 2) (matPow P.actK 2))
        have h2 := (matAssoc_kron (matId M.dim) N.actE (matPow P.actK 2))
        have h3 := (matAssoc_kron (matId M.dim) (matId N.dim) P.actE)
        have hsum :
            matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim)) (u4sl2Tensor (u4sl2Tensor M N) P).actE =
            matMul (u4sl2Tensor M (u4sl2Tensor N P)).actE (matCast (Nat.mul_assoc M.dim N.dim P.dim)) := by
          change matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim))
            (matAdd (matKron (matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE)) (matPow P.actK 2))
                    (matKron (matId (M.dim * N.dim)) P.actE)) = _
          rw [matKron_add_left, ← matKron_id M.dim N.dim, matMul_add, matMul_add, h, h2, h3]
          change _ = matMul (matAdd (matKron M.actE (matPow (matKron N.actK P.actK) 2))
                           (matKron (matId M.dim) (matAdd (matKron N.actE (matPow P.actK 2)) (matKron (matId N.dim) P.actE)))) _
          dsimp only [u4sl2Tensor]
          rw [matKron_pow, matKron_add_right, matAdd_mul, matAdd_mul, matAdd_assoc]
        dsimp only [u4sl2Tensor] at hsum ⊢
        have hL := congrArg (fun X => matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm) (matMul X (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm))) hsum
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at hL
        exact hL.symm
      commF := by
        have h := (matAssoc_kron M.actF (matId N.dim) (matId P.dim))
        have h2 := (matAssoc_kron (matPow M.actK 6) N.actF (matId P.dim))
        have h3 := (matAssoc_kron (matPow M.actK 6) (matPow N.actK 6) P.actF)
        have hsum :
            matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim)) (u4sl2Tensor (u4sl2Tensor M N) P).actF =
            matMul (u4sl2Tensor M (u4sl2Tensor N P)).actF (matCast (Nat.mul_assoc M.dim N.dim P.dim)) := by
          change matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim))
            (matAdd (matKron (matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF)) (matId P.dim))
                    (matKron (matPow (matKron M.actK N.actK) 6) P.actF)) = _
          rw [matKron_add_left, matKron_pow, matMul_add, matMul_add, h, h2, h3]
          change _ = matMul (matAdd (matKron M.actF (matId (N.dim * P.dim)))
                           (matKron (matPow M.actK 6) (matAdd (matKron N.actF (matId P.dim)) (matKron (matPow N.actK 6) P.actF)))) _
          dsimp only [u4sl2Tensor]
          rw [← matKron_id N.dim P.dim, matKron_add_right, matAdd_mul, matAdd_mul, matAdd_assoc]
        dsimp only [u4sl2Tensor] at hsum ⊢
        have hL := congrArg (fun X => matMul (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm) (matMul X (matCast (Nat.mul_assoc M.dim N.dim P.dim).symm))) hsum
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at hL
        exact hL.symm }
  hom_inv := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor]; rw [matCast_comp, matCast_refl])
  inv_hom := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor]; rw [matCast_comp, matCast_refl])

private def u4sl2LeftUnitor (M : U4Sl2Mod) :
    CatIso U4Sl2Hom u4sl2Id u4sl2Comp (u4sl2Tensor trivMod M) M where
  hom :=
    { mat := matCast (Nat.one_mul M.dim)
      commK := matLeftUnit_kron M.actK
      commE := by
        change matMul (matCast (Nat.one_mul M.dim))
          (matAdd (matKron (matZero 1 1) (matPow M.actK 2)) (matKron (matId 1) M.actE)) = _
        rw [matKron_zero_left, matZero_add]
        exact matLeftUnit_kron M.actE
      commF := by
        change matMul (matCast (Nat.one_mul M.dim))
          (matAdd (matKron (matZero 1 1) (matId M.dim)) (matKron (matPow (matId 1) 6) M.actF)) = _
        have hp : matPow (matId 1) 6 = matId 1 := by funext i j; revert i j; decide
        rw [matKron_zero_left, matZero_add, hp]
        exact matLeftUnit_kron M.actF }
  inv :=
    { mat := matCast (Nat.one_mul M.dim).symm
      commK := by
        have h := congrArg (fun X => matMul (matCast (Nat.one_mul M.dim).symm) (matMul X (matCast (Nat.one_mul M.dim).symm))) (matLeftUnit_kron M.actK)
        simp only [← matMul_assoc] at h
        rw [matCast_comp, matCast_refl, matId_mul, matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm
      commE := by
        have hE : matMul (matCast (Nat.one_mul M.dim)) (u4sl2Tensor trivMod M).actE =
            matMul M.actE (matCast (Nat.one_mul M.dim)) := by
          change matMul (matCast (Nat.one_mul M.dim))
            (matAdd (matKron (matZero 1 1) (matPow M.actK 2)) (matKron (matId 1) M.actE)) = _
          rw [matKron_zero_left, matZero_add]; exact matLeftUnit_kron M.actE
        dsimp only [u4sl2Tensor, trivMod] at hE ⊢
        have h := congrArg (fun X => matMul (matCast (Nat.one_mul M.dim).symm) (matMul X (matCast (Nat.one_mul M.dim).symm))) hE
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm
      commF := by
        have hF : matMul (matCast (Nat.one_mul M.dim)) (u4sl2Tensor trivMod M).actF =
            matMul M.actF (matCast (Nat.one_mul M.dim)) := by
          change matMul (matCast (Nat.one_mul M.dim))
            (matAdd (matKron (matZero 1 1) (matId M.dim)) (matKron (matPow (matId 1) 6) M.actF)) = _
          have hp : matPow (matId 1) 6 = matId 1 := by funext i j; revert i j; decide
          rw [matKron_zero_left, matZero_add, hp]; exact matLeftUnit_kron M.actF
        dsimp only [u4sl2Tensor, trivMod] at hF ⊢
        have h := congrArg (fun X => matMul (matCast (Nat.one_mul M.dim).symm) (matMul X (matCast (Nat.one_mul M.dim).symm))) hF
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm }
  hom_inv := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor, trivMod]; rw [matCast_comp, matCast_refl])
  inv_hom := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor, trivMod]; rw [matCast_comp, matCast_refl])

private def u4sl2RightUnitor (M : U4Sl2Mod) :
    CatIso U4Sl2Hom u4sl2Id u4sl2Comp (u4sl2Tensor M trivMod) M where
  hom :=
    { mat := matCast (Nat.mul_one M.dim)
      commK := matRightUnit_kron M.actK
      commE := by
        change matMul (matCast (Nat.mul_one M.dim))
          (matAdd (matKron M.actE (matPow (matId 1) 2)) (matKron (matId M.dim) (matZero 1 1))) = _
        have hp : matPow (matId 1) 2 = matId 1 := by funext i j; revert i j; decide
        rw [matKron_zero_right, matAdd_zero, hp]
        exact matRightUnit_kron M.actE
      commF := by
        change matMul (matCast (Nat.mul_one M.dim))
          (matAdd (matKron M.actF (matId 1)) (matKron (matPow M.actK 6) (matZero 1 1))) = _
        rw [matKron_zero_right, matAdd_zero]
        exact matRightUnit_kron M.actF }
  inv :=
    { mat := matCast (Nat.mul_one M.dim).symm
      commK := by
        have h := congrArg (fun X => matMul (matCast (Nat.mul_one M.dim).symm) (matMul X (matCast (Nat.mul_one M.dim).symm))) (matRightUnit_kron M.actK)
        simp only [← matMul_assoc] at h
        rw [matCast_comp, matCast_refl, matId_mul, matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm
      commE := by
        have hE : matMul (matCast (Nat.mul_one M.dim)) (u4sl2Tensor M trivMod).actE =
            matMul M.actE (matCast (Nat.mul_one M.dim)) := by
          change matMul (matCast (Nat.mul_one M.dim))
            (matAdd (matKron M.actE (matPow (matId 1) 2)) (matKron (matId M.dim) (matZero 1 1))) = _
          have hp : matPow (matId 1) 2 = matId 1 := by funext i j; revert i j; decide
          rw [matKron_zero_right, matAdd_zero, hp]; exact matRightUnit_kron M.actE
        dsimp only [u4sl2Tensor, trivMod] at hE ⊢
        have h := congrArg (fun X => matMul (matCast (Nat.mul_one M.dim).symm) (matMul X (matCast (Nat.mul_one M.dim).symm))) hE
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm
      commF := by
        have hF : matMul (matCast (Nat.mul_one M.dim)) (u4sl2Tensor M trivMod).actF =
            matMul M.actF (matCast (Nat.mul_one M.dim)) := by
          change matMul (matCast (Nat.mul_one M.dim))
            (matAdd (matKron M.actF (matId 1)) (matKron (matPow M.actK 6) (matZero 1 1))) = _
          rw [matKron_zero_right, matAdd_zero]; exact matRightUnit_kron M.actF
        dsimp only [u4sl2Tensor, trivMod] at hF ⊢
        have h := congrArg (fun X => matMul (matCast (Nat.mul_one M.dim).symm) (matMul X (matCast (Nat.mul_one M.dim).symm))) hF
        rw [← matMul_assoc, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul,
            matMul_assoc, matCast_comp, matCast_refl, matMul_id] at h
        exact h.symm }
  hom_inv := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor, trivMod]; rw [matCast_comp, matCast_refl])
  inv_hom := u4sl2Hom_ext (by dsimp only [u4sl2Comp, u4sl2Id, u4sl2Tensor, trivMod]; rw [matCast_comp, matCast_refl])

/-! ### Cartan `R_0`, Braiding `c_{M, N}`, and Hexagon Axioms -/

private def u4sl2R0 (M N : U4Sl2Mod) : Mat (M.dim * N.dim) (M.dim * N.dim) :=
  fun i j =>
    f17Mul ⟨15, by decide⟩
      (f17Sum (fun a : Fin 8 =>
        f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
            (matKron (matPow M.actK a.val) (matPow N.actK b.val) i j))))

private def u4sl2R0Inv (M N : U4Sl2Mod) : Mat (M.dim * N.dim) (M.dim * N.dim) :=
  fun i j =>
    f17Mul ⟨15, by decide⟩
      (f17Sum (fun a : Fin 8 =>
        f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
            (matKron (matPow M.actK a.val) (matPow N.actK b.val) i j))))

private def u4sl2RInvMat (M N : U4Sl2Mod) : Mat (M.dim * N.dim) (M.dim * N.dim) :=
  let facInv : Mat (M.dim * N.dim) (M.dim * N.dim) :=
    matAdd (matId (M.dim * N.dim)) (matSmul ⟨9, by decide⟩ (matKron M.actE N.actF))
  matMul facInv (u4sl2R0Inv M N)

private theorem matMul_sum_left {m k n r : Nat} (F : Fin r → Mat m k) (B : Mat k n) :
    matMul (fun i j => f17Sum (fun a => F a i j)) B =
      fun i j => f17Sum (fun a => matMul (F a) B i j) := by
  funext i j
  unfold matMul
  rw [f17Sum_congr (g := fun t => f17Sum (fun a => f17Mul (F a i t) (B t j)))]
  · exact f17Sum_swap _
  · intro t; exact (f17Sum_mul_right _ _).symm

private theorem matMul_sum_right {m k n r : Nat} (A : Mat m k) (G : Fin r → Mat k n) :
    matMul A (fun i j => f17Sum (fun a => G a i j)) =
      fun i j => f17Sum (fun a => matMul A (G a) i j) := by
  funext i j
  unfold matMul
  rw [f17Sum_congr (g := fun t => f17Sum (fun a => f17Mul (A i t) (G a t j)))]
  · exact f17Sum_swap _
  · intro t; exact (f17Sum_mul_left _ _).symm

/-- Fast 8-element orthogonality for `9^{ab} * 2^{(p-a)(q-b)}`. -/
private theorem f17_orth_9_2 (p q : Fin 8) :
    f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
      f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
             (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))) =
    if p.val = 0 ∧ q.val = 0 then ⟨13, by decide⟩ else ⟨0, by decide⟩ := by
  have hfac : ∀ a b : Fin 8,
      f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
             (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))) =
      f17Mul (f17Pow ⟨2, by decide⟩ (p.val * q.val))
             (f17Mul (f17Pow ⟨9, by decide⟩ (q.val * a.val)) (f17Pow ⟨9, by decide⟩ (p.val * b.val))) := by
    intro a b
    have h2mod : ∀ k, f17Pow ⟨2, by decide⟩ k = f17Pow ⟨2, by decide⟩ (k % 8) := by
      intro k
      have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
      have h8 : ∀ r, f17Pow ⟨2, by decide⟩ (8 * r) = ⟨1, by decide⟩ := by
        intro r; induction r with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, f17Pow_add, ih, f17One_mul]; decide
      calc f17Pow ⟨2, by decide⟩ k
          = f17Pow ⟨2, by decide⟩ (8 * (k / 8) + k % 8) := by rw [← hdiv]
        _ = f17Mul (f17Pow ⟨2, by decide⟩ (8 * (k / 8))) (f17Pow ⟨2, by decide⟩ (k % 8)) := f17Pow_add _ _ _
        _ = f17Pow ⟨2, by decide⟩ (k % 8) := by rw [h8, f17One_mul]
    have h9mod : ∀ k, f17Pow ⟨9, by decide⟩ k = f17Pow ⟨9, by decide⟩ (k % 8) := by
      intro k
      have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
      have h8 : ∀ r, f17Pow ⟨9, by decide⟩ (8 * r) = ⟨1, by decide⟩ := by
        intro r; induction r with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, f17Pow_add, ih, f17One_mul]; decide
      calc f17Pow ⟨9, by decide⟩ k
          = f17Pow ⟨9, by decide⟩ (8 * (k / 8) + k % 8) := by rw [← hdiv]
        _ = f17Mul (f17Pow ⟨9, by decide⟩ (8 * (k / 8))) (f17Pow ⟨9, by decide⟩ (k % 8)) := f17Pow_add _ _ _
        _ = f17Pow ⟨9, by decide⟩ (k % 8) := by rw [h8, f17One_mul]
    have h9eq2 : ∀ k, f17Pow ⟨9, by decide⟩ k = f17Pow ⟨2, by decide⟩ ((7 * k) % 8) := by
      intro k
      rw [h9mod k]
      have hsub : ∀ r : Fin 8, f17Pow ⟨9, by decide⟩ r.val = f17Pow ⟨2, by decide⟩ ((7 * r.val) % 8) := by
        intro r; revert r; decide
      have hm : (7 * (k % 8)) % 8 = (7 * k) % 8 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [← hm]; exact hsub ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    rw [h9eq2, h9eq2, h9eq2, ← f17Pow_add, ← f17Pow_add, ← f17Pow_add]
    rw [h2mod (7 * (a.val * b.val) % 8 + _), h2mod (p.val * q.val + _)]
    congr 1
    have hmod_eq :
        ((7 * (a.val * b.val)) % 8 + (p.val + 8 - a.val) % 8 * ((q.val + 8 - b.val) % 8)) % 8 =
        (p.val * q.val + ((7 * (q.val * a.val)) % 8 + (7 * (p.val * b.val)) % 8)) % 8 := by
      have ha := a.isLt; have hb := b.isLt; have hp := p.isLt; have hq := q.isLt
      have h1 : (p.val + 8 - a.val) % 8 = (p.val + 7 * a.val) % 8 := by omega
      have h2 : (q.val + 8 - b.val) % 8 = (q.val + 7 * b.val) % 8 := by omega
      rw [h1, h2]
      have hexp : (7 * (a.val * b.val) + (p.val + 7 * a.val) * (q.val + 7 * b.val)) % 8 =
                  (p.val * q.val + (7 * (q.val * a.val) + 7 * (p.val * b.val))) % 8 := by
        have hid : 7 * (a.val * b.val) + (p.val + 7 * a.val) * (q.val + 7 * b.val) =
                   p.val * q.val + (7 * (q.val * a.val) + 7 * (p.val * b.val)) + 8 * (7 * (a.val * b.val)) := by
          have : (p.val + 7 * a.val) * (q.val + 7 * b.val) =
                 p.val * q.val + 7 * (p.val * b.val) + 7 * (q.val * a.val) + 49 * (a.val * b.val) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have t1 : p.val * (7 * b.val) = 7 * (p.val * b.val) := by rw [← Nat.mul_assoc, Nat.mul_comm p.val 7, Nat.mul_assoc]
            have t2 : 7 * a.val * q.val = 7 * (q.val * a.val) := by rw [Nat.mul_assoc, Nat.mul_comm a.val q.val]
            have t3 : 7 * a.val * (7 * b.val) = 49 * (a.val * b.val) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc a.val 7 b.val, Nat.mul_comm a.val 7, Nat.mul_assoc, ← Nat.mul_assoc]
            rw [t1, t2, t3]
            omega
          omega
        rw [hid, Nat.add_mul_mod_self_left]
      calc ((7 * (a.val * b.val)) % 8 + (p.val + 7 * a.val) % 8 * ((q.val + 7 * b.val) % 8)) % 8
          = (7 * (a.val * b.val) + (p.val + 7 * a.val) * (q.val + 7 * b.val)) % 8 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        _ = (p.val * q.val + (7 * (q.val * a.val) + 7 * (p.val * b.val))) % 8 := hexp
        _ = (p.val * q.val + ((7 * (q.val * a.val)) % 8 + (7 * (p.val * b.val)) % 8)) % 8 := by
              have hr : (7 * (q.val * a.val) + 7 * (p.val * b.val)) % 8 =
                  ((7 * (q.val * a.val)) % 8 + (7 * (p.val * b.val)) % 8) % 8 := Nat.add_mod _ _ 8
              rw [Nat.add_mod (p.val * q.val), hr, ← Nat.add_mod (p.val * q.val)]
    exact hmod_eq
  rw [f17Sum_congr (fun a => f17Sum_congr (fun b => hfac a b))]
  rw [f17Sum_congr (fun a => f17Sum_mul_left _ _), f17Sum_mul_left]
  rw [f17Sum_congr (fun a => f17Sum_mul_left _ _), f17Sum_mul_right]
  have hs : ∀ r : Fin 8, f17Sum (fun x : Fin 8 => f17Pow ⟨9, by decide⟩ (r.val * x.val)) =
      if r.val = 0 then ⟨8, by decide⟩ else ⟨0, by decide⟩ := by
    intro r; revert r; decide
  rw [hs q, hs p]
  revert p q; decide

private theorem f17_orth_2_9 (p q : Fin 8) :
    f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
      f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
             (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))) =
    if p.val = 0 ∧ q.val = 0 then ⟨13, by decide⟩ else ⟨0, by decide⟩ := by
  -- Change variables a' = (p - a) % 8, b' = (q - b) % 8 to reduce to f17_orth_9_2!
  rw [← f17Sum_fin_bij
    (e := fun a' : Fin 8 => (⟨(p.val + 8 - a'.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
    (eInv := fun a : Fin 8 => ⟨(p.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩)
    (by intro a'; apply Fin.ext; revert p a'; decide)
    (by intro a; apply Fin.ext; revert p a; decide)]
  rw [f17Sum_congr (fun a' =>
    (f17Sum_fin_bij
      (e := fun b' : Fin 8 => (⟨(q.val + 8 - b'.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun b : Fin 8 => ⟨(q.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro b'; apply Fin.ext; revert q b'; decide)
      (by intro b; apply Fin.ext; revert q b; decide)
      (fun b => f17Mul (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a'.val) % 8) * b.val))
        (f17Pow ⟨9, by decide⟩ (((p.val + 8 - (p.val + 8 - a'.val) % 8) % 8) * ((q.val + 8 - b.val) % 8))))).symm)]
  rw [f17Sum_congr (fun a' => f17Sum_congr (fun b' => by
    have ha : (p.val + 8 - (p.val + 8 - a'.val) % 8) % 8 = a'.val := by revert p a'; decide
    have hb : (q.val + 8 - (q.val + 8 - b'.val) % 8) % 8 = b'.val := by revert q b'; decide
    rw [ha, hb, f17Mul_comm]))]
  exact f17_orth_9_2 p q

private theorem u4sl2R0_mul_R0Inv (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (u4sl2R0Inv M N) = matId (M.dim * N.dim) := by
  change matMul (matSmul ⟨15, by decide⟩ _) (matSmul ⟨15, by decide⟩ _) = _
  rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, matMul_sum_left]
  funext i j
  unfold matSmul
  have hinner : ∀ a : Fin 8,
      matMul (fun x y => f17Sum (fun b : Fin 8 => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
          (matKron (matPow M.actK a.val) (matPow N.actK b.val) x y)))
        (fun x y => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          f17Mul (f17Pow ⟨2, by decide⟩ (c.val * d.val))
            (matKron (matPow M.actK c.val) (matPow N.actK d.val) x y)))) i j =
      f17Sum (fun c : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨2, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j)))) := by
    intro a
    rw [matMul_sum_left]; dsimp only
    rw [f17Sum_congr (g := fun b => f17Sum (fun c => f17Sum (fun d =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨2, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j))))]
    · exact f17Sum_swap _
    · intro b
      rw [matMul_sum_right]; dsimp only
      apply f17Sum_congr; intro c
      rw [matMul_sum_right]; dsimp only
      apply f17Sum_congr; intro d
      change matMul (matSmul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val)))
                    (matSmul (f17Pow ⟨2, by decide⟩ (c.val * d.val)) (matKron (matPow M.actK c.val) (matPow N.actK d.val))) i j = _
      rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, ← matPow_add, ← matPow_add,
          u4sl2_K_pow_mod8 M (a.val + c.val), u4sl2_K_pow_mod8 N (b.val + d.val)]; rfl
  dsimp only; rw [f17Sum_congr hinner]
  have hre1 : ∀ a : Fin 8,
      f17Sum (fun c : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨2, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j)))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)))) := by
    intro a
    rw [← f17Sum_fin_bij
      (e := fun p : Fin 8 => (⟨(p.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun c : Fin 8 => ⟨(a.val + c.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro p; apply Fin.ext; revert a p; decide)
      (by intro c; apply Fin.ext; revert a c; decide)]
    apply f17Sum_congr; intro p
    apply f17Sum_congr; intro b
    rw [← f17Sum_fin_bij
      (e := fun q : Fin 8 => (⟨(q.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun d : Fin 8 => ⟨(b.val + d.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro q; apply Fin.ext; revert b q; decide)
      (by intro d; apply Fin.ext; revert b d; decide)]
    apply f17Sum_congr; intro q
    have ha : (a.val + (p.val + 8 - a.val) % 8) % 8 = p.val := by revert a p; decide
    have hb : (b.val + (q.val + 8 - b.val) % 8) % 8 = q.val := by revert b q; decide
    rw [ha, hb]
  rw [f17Sum_congr hre1, f17Sum_swap]
  have hgroup :
      f17Sum (fun p : Fin 8 => f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) := by
    apply f17Sum_congr; intro p
    rw [f17Sum_congr (g := fun a => f17Sum (fun q => f17Sum (fun b =>
      f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                     (f17Pow ⟨2, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
        (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)))) (fun a => f17Sum_swap _)]
    rw [f17Sum_swap]
    apply f17Sum_congr; intro q
    rw [← f17Sum_mul_right]
    apply f17Sum_congr; intro a
    rw [← f17Sum_mul_right]
  rw [hgroup, f17Sum_congr (fun p => f17Sum_congr (fun q => by rw [f17_orth_9_2 p q]))]
  have hp0 : f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
      f17Mul (if p.val = 0 ∧ q.val = 0 then ⟨13, by decide⟩ else ⟨0, by decide⟩)
        (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) =
      f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) := by
    rw [f17Sum_congr (g := fun p : Fin 8 => if p = ⟨0, by decide⟩ then
        f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) else ⟨0, by decide⟩)]
    · exact f17Sum_single ⟨0, by decide⟩ _
    · intro p
      by_cases hp : p = ⟨0, by decide⟩
      · subst hp
        rw [if_pos rfl]
        rw [f17Sum_congr (g := fun q : Fin 8 => if q = ⟨0, by decide⟩ then
            f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) else ⟨0, by decide⟩)]
        · exact f17Sum_single ⟨0, by decide⟩ _
        · intro q
          by_cases hq : q = ⟨0, by decide⟩
          · subst hq; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
          · have hqv : ¬((0 : Nat) = 0 ∧ q.val = 0) := fun h => hq (Fin.ext h.2)
            rw [if_neg hqv, if_neg hq, f17Zero_mul]
      · have hpv : p.val ≠ 0 := fun hv => hp (Fin.ext hv)
        rw [if_neg hp]
        rw [f17Sum_congr (g := fun _ => ⟨0, by decide⟩)]
        · exact f17Sum_zero 8
        · intro q; rw [if_neg (fun h => hpv h.1), f17Zero_mul]
  rw [hp0, ← f17Mul_assoc]
  have h15 : f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) ⟨13, by decide⟩ = ⟨1, by decide⟩ := by decide
  rw [h15, f17One_mul, matPow, matPow, matKron_id]

private theorem u4sl2R0Inv_mul_R0 (M N : U4Sl2Mod) :
    matMul (u4sl2R0Inv M N) (u4sl2R0 M N) = matId (M.dim * N.dim) := by
  change matMul (matSmul ⟨15, by decide⟩ _) (matSmul ⟨15, by decide⟩ _) = _
  rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, matMul_sum_left]
  funext i j
  unfold matSmul
  have hinner : ∀ a : Fin 8,
      matMul (fun x y => f17Sum (fun b : Fin 8 => f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
          (matKron (matPow M.actK a.val) (matPow N.actK b.val) x y)))
        (fun x y => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
            (matKron (matPow M.actK c.val) (matPow N.actK d.val) x y)))) i j =
      f17Sum (fun c : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j)))) := by
    intro a
    rw [matMul_sum_left]; dsimp only
    rw [f17Sum_congr (g := fun b => f17Sum (fun c => f17Sum (fun d =>
        f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j))))]
    · exact f17Sum_swap _
    · intro b
      rw [matMul_sum_right]; dsimp only
      apply f17Sum_congr; intro c
      rw [matMul_sum_right]; dsimp only
      apply f17Sum_congr; intro d
      change matMul (matSmul (f17Pow ⟨2, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val)))
                    (matSmul (f17Pow ⟨9, by decide⟩ (c.val * d.val)) (matKron (matPow M.actK c.val) (matPow N.actK d.val))) i j = _
      rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, ← matPow_add, ← matPow_add,
          u4sl2_K_pow_mod8 M (a.val + c.val), u4sl2_K_pow_mod8 N (b.val + d.val)]; rfl
  dsimp only; rw [f17Sum_congr hinner]
  have hre1 : ∀ a : Fin 8,
      f17Sum (fun c : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
          (matKron (matPow M.actK ((a.val + c.val) % 8)) (matPow N.actK ((b.val + d.val) % 8)) i j)))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)))) := by
    intro a
    rw [← f17Sum_fin_bij
      (e := fun p : Fin 8 => (⟨(p.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun c : Fin 8 => ⟨(a.val + c.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro p; apply Fin.ext; revert a p; decide)
      (by intro c; apply Fin.ext; revert a c; decide)]
    apply f17Sum_congr; intro p
    apply f17Sum_congr; intro b
    rw [← f17Sum_fin_bij
      (e := fun q : Fin 8 => (⟨(q.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun d : Fin 8 => ⟨(b.val + d.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro q; apply Fin.ext; revert b q; decide)
      (by intro d; apply Fin.ext; revert b d; decide)]
    apply f17Sum_congr; intro q
    have ha : (a.val + (p.val + 8 - a.val) % 8) % 8 = p.val := by revert a p; decide
    have hb : (b.val + (q.val + 8 - b.val) % 8) % 8 = q.val := by revert b q; decide
    rw [ha, hb]
  rw [f17Sum_congr hre1, f17Sum_swap]
  have hgroup :
      f17Sum (fun p : Fin 8 => f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) := by
    apply f17Sum_congr; intro p
    rw [f17Sum_congr (g := fun a => f17Sum (fun q => f17Sum (fun b =>
      f17Mul (f17Mul (f17Pow ⟨2, by decide⟩ (a.val * b.val))
                     (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
        (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)))) (fun a => f17Sum_swap _)]
    rw [f17Sum_swap]
    apply f17Sum_congr; intro q
    rw [← f17Sum_mul_right]
    apply f17Sum_congr; intro a
    rw [← f17Sum_mul_right]
  rw [hgroup, f17Sum_congr (fun p => f17Sum_congr (fun q => by rw [f17_orth_2_9 p q]))]
  have hp0 : f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
      f17Mul (if p.val = 0 ∧ q.val = 0 then ⟨13, by decide⟩ else ⟨0, by decide⟩)
        (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) =
      f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) := by
    rw [f17Sum_congr (g := fun p : Fin 8 => if p = ⟨0, by decide⟩ then
        f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) else ⟨0, by decide⟩)]
    · exact f17Sum_single ⟨0, by decide⟩ _
    · intro p
      by_cases hp : p = ⟨0, by decide⟩
      · subst hp
        rw [if_pos rfl]
        rw [f17Sum_congr (g := fun q : Fin 8 => if q = ⟨0, by decide⟩ then
            f17Mul ⟨13, by decide⟩ (matKron (matPow M.actK 0) (matPow N.actK 0) i j) else ⟨0, by decide⟩)]
        · exact f17Sum_single ⟨0, by decide⟩ _
        · intro q
          by_cases hq : q = ⟨0, by decide⟩
          · subst hq; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
          · have hqv : ¬((0 : Nat) = 0 ∧ q.val = 0) := fun h => hq (Fin.ext h.2)
            rw [if_neg hqv, if_neg hq, f17Zero_mul]
      · have hpv : p.val ≠ 0 := fun hv => hp (Fin.ext hv)
        rw [if_neg hp]
        rw [f17Sum_congr (g := fun _ => ⟨0, by decide⟩)]
        · exact f17Sum_zero 8
        · intro q; rw [if_neg (fun h => hpv h.1), f17Zero_mul]
  rw [hp0, ← f17Mul_assoc]
  have h15 : f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) ⟨13, by decide⟩ = ⟨1, by decide⟩ := by decide
  rw [h15, f17One_mul, matPow, matPow, matKron_id]

private theorem u4sl2RMat_mul_inv (M N : U4Sl2Mod) :
    matMul (u4sl2RMat M N) (u4sl2RInvMat M N) = matId (M.dim * N.dim) := by
  unfold u4sl2RMat u4sl2RInvMat
  change matMul (matMul (u4sl2R0 M N) _) (matMul _ (u4sl2R0Inv M N)) = _
  rw [matMul_assoc, ← matMul_assoc (matAdd _ _)]
  have hfac : matMul (matAdd (matId (M.dim * N.dim)) (matSmul ⟨8, by decide⟩ (matKron M.actE N.actF)))
                     (matAdd (matId (M.dim * N.dim)) (matSmul ⟨9, by decide⟩ (matKron M.actE N.actF))) =
              matId (M.dim * N.dim) := by
    rw [matAdd_mul, matMul_add, matMul_add, matId_mul, matMul_id, matId_mul,
        matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, M.rel_E2,
        matKron_zero_left, matSmul_matZero, matAdd_zero, matAdd_assoc, ← matAdd_smul]
    have h0 : f17Add ⟨9, by decide⟩ ⟨8, by decide⟩ = ⟨0, by decide⟩ := by decide
    rw [h0, matSmul_zero, matAdd_zero]
  rw [hfac, matId_mul, u4sl2R0_mul_R0Inv]

private theorem u4sl2RInvMat_mul (M N : U4Sl2Mod) :
    matMul (u4sl2RInvMat M N) (u4sl2RMat M N) = matId (M.dim * N.dim) := by
  unfold u4sl2RMat u4sl2RInvMat
  change matMul (matMul _ (u4sl2R0Inv M N)) (matMul (u4sl2R0 M N) _) = _
  rw [matMul_assoc, ← matMul_assoc (u4sl2R0Inv M N), u4sl2R0Inv_mul_R0, matId_mul]
  rw [matAdd_mul, matMul_add, matMul_add, matId_mul, matMul_id, matId_mul,
      matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, M.rel_E2,
      matKron_zero_left, matSmul_matZero, matAdd_zero, matAdd_assoc, ← matAdd_smul]
  have h0 : f17Add ⟨8, by decide⟩ ⟨9, by decide⟩ = ⟨0, by decide⟩ := by decide
  rw [h0, matSmul_zero, matAdd_zero]

private theorem u4sl2R0_swap (M N : U4Sl2Mod) :
    matMul (matSwap M.dim N.dim) (u4sl2R0 M N) = matMul (u4sl2R0 N M) (matSwap M.dim N.dim) := by
  change matMul _ (matSmul ⟨15, by decide⟩ _) = matMul (matSmul ⟨15, by decide⟩ _) _
  rw [matSmul_mul_right, matSmul_mul_left]; congr 1
  rw [matMul_sum_right, matMul_sum_left]
  funext i j
  rw [f17Sum_congr (fun a => by rw [matMul_sum_right])]
  rw [f17Sum_swap]
  apply f17Sum_congr; intro b
  rw [matMul_sum_left]
  apply f17Sum_congr; intro a
  change matMul (matSwap M.dim N.dim) (matSmul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
           (matKron (matPow M.actK a.val) (matPow N.actK b.val))) i j =
         matMul (matSmul (f17Pow ⟨9, by decide⟩ (b.val * a.val))
           (matKron (matPow N.actK b.val) (matPow M.actK a.val))) (matSwap M.dim N.dim) i j
  rw [matSmul_mul_right, matSmul_mul_left, matSwap_kron, Nat.mul_comm a.val b.val]

private theorem u4sl2R0_shift_E_left (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (matKron M.actE (matId N.dim)) =
      matMul (matKron M.actE (matPow N.actK 2)) (u4sl2R0 M N) := by
  change matMul (matSmul ⟨15, by decide⟩ _) _ = matMul _ (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right]; congr 1
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro a
  rw [matMul_sum_left, matMul_sum_right]; dsimp only
  rw [← f17Sum_fin_bij
    (e := fun b' : Fin 8 => (⟨(b'.val + 2) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
    (eInv := fun b : Fin 8 => ⟨(b.val + 6) % 8, Nat.mod_lt _ (by decide)⟩)
    (by intro b'; apply Fin.ext; revert b'; decide)
    (by intro b; apply Fin.ext; revert b; decide)]
  apply f17Sum_congr; intro b'
  change matMul (matSmul (f17Pow ⟨9, by decide⟩ (a.val * ((b'.val + 2) % 8)))
                  (matKron (matPow M.actK a.val) (matPow N.actK ((b'.val + 2) % 8))))
                (matKron M.actE (matId N.dim)) i j =
         matMul (matKron M.actE (matPow N.actK 2))
                (matSmul (f17Pow ⟨9, by decide⟩ (a.val * b'.val))
                  (matKron (matPow M.actK a.val) (matPow N.actK b'.val))) i j
  rw [matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul,
      u4sl2_K_pow_E M a.val, matMul_id, ← matPow_add, u4sl2_K_pow_mod8 N (2 + b'.val),
      matKron_smul_left, matSmul_smul]
  have h1 : f17Mul (f17Pow ⟨9, by decide⟩ (a.val * ((b'.val + 2) % 8))) (f17Pow ⟨4, by decide⟩ a.val) =
      f17Pow ⟨9, by decide⟩ (a.val * b'.val) := by revert a b'; decide
  have h2 : (b'.val + 2) % 8 = (2 + b'.val) % 8 := by rw [Nat.add_comm]
  rw [h1, h2]

private theorem u4sl2R0_shift_E_right (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actE) =
      matMul (matKron (matPow M.actK 2) N.actE) (u4sl2R0 M N) := by
  have h1 : matMul (matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actE)) (matSwap N.dim M.dim) =
      matMul (matMul (matKron (matPow M.actK 2) N.actE) (u4sl2R0 M N)) (matSwap N.dim M.dim) := by
    calc matMul (matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actE)) (matSwap N.dim M.dim)
        = matMul (u4sl2R0 M N) (matMul (matSwap N.dim M.dim) (matKron N.actE (matId M.dim))) := by
            rw [matMul_assoc, ← matSwap_kron]
      _ = matMul (matSwap N.dim M.dim) (matMul (u4sl2R0 N M) (matKron N.actE (matId M.dim))) := by
            rw [← matMul_assoc, ← u4sl2R0_swap, matMul_assoc]
      _ = matMul (matSwap N.dim M.dim) (matMul (matKron N.actE (matPow M.actK 2)) (u4sl2R0 N M)) := by
            rw [u4sl2R0_shift_E_left]
      _ = matMul (matMul (matKron (matPow M.actK 2) N.actE) (u4sl2R0 M N)) (matSwap N.dim M.dim) := by
            rw [← matMul_assoc, matSwap_kron, matMul_assoc, u4sl2R0_swap, ← matMul_assoc]
  have h2 := congrArg (fun X => matMul X (matSwap M.dim N.dim)) h1
  rw [matMul_assoc (matMul (u4sl2R0 M N) _), matMul_assoc (matMul (matKron _ _) _),
      matSwap_inv, matMul_id, matMul_id] at h2
  exact h2

private theorem u4sl2R0_shift_F_left (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (matKron M.actF (matId N.dim)) =
      matMul (matKron M.actF (matPow N.actK 6)) (u4sl2R0 M N) := by
  change matMul (matSmul ⟨15, by decide⟩ _) _ = matMul _ (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right]; congr 1
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro a
  rw [matMul_sum_left, matMul_sum_right]; dsimp only
  rw [← f17Sum_fin_bij
    (e := fun b' : Fin 8 => (⟨(b'.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
    (eInv := fun b : Fin 8 => ⟨(b.val + 2) % 8, Nat.mod_lt _ (by decide)⟩)
    (by intro b'; apply Fin.ext; revert b'; decide)
    (by intro b; apply Fin.ext; revert b; decide)]
  apply f17Sum_congr; intro b'
  change matMul (matSmul (f17Pow ⟨9, by decide⟩ (a.val * ((b'.val + 6) % 8)))
                  (matKron (matPow M.actK a.val) (matPow N.actK ((b'.val + 6) % 8))))
                (matKron M.actF (matId N.dim)) i j =
         matMul (matKron M.actF (matPow N.actK 6))
                (matSmul (f17Pow ⟨9, by decide⟩ (a.val * b'.val))
                  (matKron (matPow M.actK a.val) (matPow N.actK b'.val))) i j
  rw [matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul,
      u4sl2_K_pow_F M a.val, matMul_id, ← matPow_add, u4sl2_K_pow_mod8 N (6 + b'.val),
      matKron_smul_left, matSmul_smul]
  have h1 : f17Mul (f17Pow ⟨9, by decide⟩ (a.val * ((b'.val + 6) % 8))) (f17Pow ⟨13, by decide⟩ a.val) =
      f17Pow ⟨9, by decide⟩ (a.val * b'.val) := by revert a b'; decide
  have h2 : (b'.val + 6) % 8 = (6 + b'.val) % 8 := by rw [Nat.add_comm]
  rw [h1, h2]

private theorem u4sl2R0_shift_F_right (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actF) =
      matMul (matKron (matPow M.actK 6) N.actF) (u4sl2R0 M N) := by
  have h1 : matMul (matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actF)) (matSwap N.dim M.dim) =
      matMul (matMul (matKron (matPow M.actK 6) N.actF) (u4sl2R0 M N)) (matSwap N.dim M.dim) := by
    calc matMul (matMul (u4sl2R0 M N) (matKron (matId M.dim) N.actF)) (matSwap N.dim M.dim)
        = matMul (u4sl2R0 M N) (matMul (matSwap N.dim M.dim) (matKron N.actF (matId M.dim))) := by
            rw [matMul_assoc, ← matSwap_kron]
      _ = matMul (matSwap N.dim M.dim) (matMul (u4sl2R0 N M) (matKron N.actF (matId M.dim))) := by
            rw [← matMul_assoc, ← u4sl2R0_swap, matMul_assoc]
      _ = matMul (matSwap N.dim M.dim) (matMul (matKron N.actF (matPow M.actK 6)) (u4sl2R0 N M)) := by
            rw [u4sl2R0_shift_F_left]
      _ = matMul (matMul (matKron (matPow M.actK 6) N.actF) (u4sl2R0 M N)) (matSwap N.dim M.dim) := by
            rw [← matMul_assoc, matSwap_kron, matMul_assoc, u4sl2R0_swap, ← matMul_assoc]
  have h2 := congrArg (fun X => matMul X (matSwap M.dim N.dim)) h1
  rw [matMul_assoc (matMul (u4sl2R0 M N) _), matMul_assoc (matMul (matKron _ _) _),
      matSwap_inv, matMul_id, matMul_id] at h2
  exact h2

private theorem u4sl2R0_commK_left (M N : U4Sl2Mod) (k : Nat) :
    matMul (u4sl2R0 M N) (matKron (matPow M.actK k) (matId N.dim)) =
      matMul (matKron (matPow M.actK k) (matId N.dim)) (u4sl2R0 M N) := by
  change matMul (matSmul ⟨15, by decide⟩ _) _ = matMul _ (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right]; congr 1
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro a
  rw [matMul_sum_left, matMul_sum_right]
  apply f17Sum_congr; intro b
  change matMul (matSmul _ (matKron (matPow M.actK a.val) (matPow N.actK b.val))) _ i j =
         matMul _ (matSmul _ (matKron (matPow M.actK a.val) (matPow N.actK b.val))) i j
  rw [matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul,
      matMul_id, matId_mul, ← matPow_add, ← matPow_add, Nat.add_comm]

private theorem u4sl2R0_commK_right (M N : U4Sl2Mod) (k : Nat) :
    matMul (u4sl2R0 M N) (matKron (matId M.dim) (matPow N.actK k)) =
      matMul (matKron (matId M.dim) (matPow N.actK k)) (u4sl2R0 M N) := by
  change matMul (matSmul ⟨15, by decide⟩ _) _ = matMul _ (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right]; congr 1
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro a
  rw [matMul_sum_left, matMul_sum_right]
  apply f17Sum_congr; intro b
  change matMul (matSmul _ (matKron (matPow M.actK a.val) (matPow N.actK b.val))) _ i j =
         matMul _ (matSmul _ (matKron (matPow M.actK a.val) (matPow N.actK b.val))) i j
  rw [matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul,
      matMul_id, matId_mul, ← matPow_add, ← matPow_add, Nat.add_comm]

private theorem u4sl2R0_nat {M1 M2 N1 N2 : U4Sl2Mod}
    (f : U4Sl2Hom M1 N1) (g : U4Sl2Hom M2 N2) :
    matMul (u4sl2R0 N1 N2) (matKron f.mat g.mat) =
      matMul (matKron f.mat g.mat) (u4sl2R0 M1 M2) := by
  change matMul (matSmul ⟨15, by decide⟩ _) _ = matMul _ (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right]; congr 1
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro a
  rw [matMul_sum_left, matMul_sum_right]
  apply f17Sum_congr; intro b
  change matMul (matSmul _ (matKron (matPow N1.actK a.val) (matPow N2.actK b.val))) _ i j =
         matMul _ (matSmul _ (matKron (matPow M1.actK a.val) (matPow M2.actK b.val))) i j
  rw [matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul,
      u4sl2_hom_commK_pow f a.val, u4sl2_hom_commK_pow g b.val]

private theorem u4sl2Braid_commK (M N : U4Sl2Mod) :
    matMul (u4sl2BraidMat M N) (u4sl2Tensor M N).actK =
      matMul (u4sl2Tensor N M).actK (u4sl2BraidMat M N) := by
  unfold u4sl2BraidMat u4sl2RMat
  change matMul (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _)) (matKron M.actK N.actK) =
         matMul (matKron N.actK M.actK) (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _))
  rw [← matMul_assoc (matKron N.actK M.actK), ← matSwap_kron, matMul_assoc (matSwap M.dim N.dim)]
  rw [matMul_assoc (matSwap M.dim N.dim)]; congr 1
  have hKsplit : matKron M.actK N.actK = matMul (matKron (matPow M.actK 1) (matId N.dim)) (matKron (matId M.dim) (matPow N.actK 1)) := by
    change matKron M.actK N.actK = matMul (matKron (matMul (matId M.dim) M.actK) (matId N.dim)) (matKron (matId M.dim) (matMul (matId N.dim) N.actK))
    rw [matId_mul, matId_mul, ← matKron_mul, matMul_id, matId_mul]
  have hR0K : matMul (u4sl2R0 M N) (matKron M.actK N.actK) = matMul (matKron M.actK N.actK) (u4sl2R0 M N) := by
    rw [hKsplit, ← matMul_assoc, u4sl2R0_commK_left, matMul_assoc, u4sl2R0_commK_right, ← matMul_assoc]
  rw [matMul_assoc (u4sl2R0 M N), ← matMul_assoc (matKron M.actK N.actK), ← hR0K, matMul_assoc (u4sl2R0 M N)]
  congr 1
  rw [matAdd_mul, matMul_add, matId_mul, matMul_id, matSmul_mul_left, matSmul_mul_right,
      ← matKron_mul, ← matKron_mul, M.rel_KE, N.rel_KF, matKron_smul_left, matKron_smul_right, matSmul_smul, matSmul_smul]
  have h8413 : f17Mul (f17Mul ⟨8, by decide⟩ ⟨4, by decide⟩) ⟨13, by decide⟩ = ⟨8, by decide⟩ := by decide
  rw [h8413]

private theorem u4sl2Braid_commE (M N : U4Sl2Mod) :
    matMul (u4sl2BraidMat M N) (u4sl2Tensor M N).actE =
      matMul (u4sl2Tensor N M).actE (u4sl2BraidMat M N) := by
  unfold u4sl2BraidMat u4sl2RMat
  change matMul (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _))
                (matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE)) =
         matMul (matAdd (matKron N.actE (matPow M.actK 2)) (matKron (matId N.dim) M.actE))
                (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _))
  rw [← matMul_assoc (matAdd _ _), matAdd_mul, ← matSwap_kron, ← matSwap_kron, ← matMul_add,
      matMul_assoc (matSwap M.dim N.dim), matMul_assoc (matSwap M.dim N.dim)]
  congr 1
  -- Goal: R0 * (I + 8 E⊗F) * (E⊗K^2 + I⊗E) = (K^2⊗E + E⊗I) * R0 * (I + 8 E⊗F)
  have hL1 : matMul (matKron M.actE (matId N.dim)) (u4sl2R0 M N) =
      matMul (u4sl2R0 M N) (matKron M.actE (matPow N.actK 6)) := by
    have h := congrArg (fun X => matMul X (matKron (matId M.dim) (matPow N.actK 6))) (u4sl2R0_shift_E_left M N)
    rw [matMul_assoc, ← matKron_mul, matMul_id, matId_mul, matMul_assoc, u4sl2R0_commK_right,
        ← matMul_assoc, ← matKron_mul, matMul_id, ← matPow_add, N.rel_K8] at h
    exact h.symm
  rw [← matMul_assoc (matAdd _ _), matAdd_mul, ← u4sl2R0_shift_E_right, hL1, ← matMul_add,
      matMul_assoc (u4sl2R0 M N), matMul_assoc (u4sl2R0 M N)]
  congr 1
  -- Goal: (I + 8 E⊗F)(E⊗K^2 + I⊗E) = (I⊗E + E⊗K^6)(I + 8 E⊗F)
  rw [matAdd_mul, matMul_add, matMul_add, matAdd_mul, matMul_add, matMul_add]
  rw [matId_mul, matId_mul, matMul_id, matMul_id, matSmul_mul_left, matSmul_mul_left,
      matSmul_mul_right, matSmul_mul_right]
  rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
  rw [M.rel_E2, matKron_zero_left, matSmul_matZero, matZero_add,
      matId_mul, matMul_id, matKron_zero_left, matSmul_matZero, matAdd_zero]
  -- Left: (E⊗K^2 + I⊗E) + 8 (E⊗FE)
  -- Right: (I⊗E + 8 (E⊗EF)) + E⊗K^6
  have hNEF := congrArg (matSmul ⟨8, by decide⟩) N.rel_EF
  rw [matSub_eq, matSub_eq, matSmul_smul] at hNEF
  have h815 : f17Mul ⟨8, by decide⟩ ⟨15, by decide⟩ = ⟨1, by decide⟩ := by decide
  rw [h815, matSmul_one, matSmul_add, matSmul_smul] at hNEF
  -- From hNEF: 8 (EF) + 8*16 (FE) = K^2 + 16 K^6
  -- So K^2 + 8 (FE) = K^6 + 8 (EF)!
  have hkey : matAdd (matPow N.actK 2) (matSmul ⟨8, by decide⟩ (matMul N.actF N.actE)) =
      matAdd (matPow N.actK 6) (matSmul ⟨8, by decide⟩ (matMul N.actE N.actF)) := by
    have hadd := congrArg (fun X => matAdd X (matAdd (matPow N.actK 6) (matSmul ⟨8, by decide⟩ (matMul N.actF N.actE)))) hNEF
    have h816 : f17Add (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) ⟨8, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hL : matAdd (matAdd (matSmul ⟨8, by decide⟩ (matMul N.actE N.actF))
                             (matSmul (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) (matMul N.actF N.actE)))
                     (matAdd (matPow N.actK 6) (matSmul ⟨8, by decide⟩ (matMul N.actF N.actE))) =
              matAdd (matPow N.actK 6) (matSmul ⟨8, by decide⟩ (matMul N.actE N.actF)) := by
      have h816' : f17Add ⟨8, by decide⟩ (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) = ⟨0, by decide⟩ := by decide
      rw [matAdd_assoc, matAdd_comm (matSmul (f17Mul _ _) _), matAdd_assoc,
          ← matAdd_smul, h816', matSmul_zero, matAdd_zero, matAdd_comm]
    have hR : matAdd (matAdd (matPow N.actK 2) (matSmul ⟨16, by decide⟩ (matPow N.actK 6)))
                     (matAdd (matPow N.actK 6) (matSmul ⟨8, by decide⟩ (matMul N.actF N.actE))) =
              matAdd (matPow N.actK 2) (matSmul ⟨8, by decide⟩ (matMul N.actF N.actE)) := by
      rw [matAdd_assoc, ← matAdd_assoc (matSmul ⟨16, by decide⟩ _), matAdd_neg_cancel', matZero_add]
    rw [hL, hR] at hadd
    exact hadd.symm
  have hkron := congrArg (matKron M.actE) hkey
  rw [matKron_add_right, matKron_add_right, matKron_smul_right, matKron_smul_right] at hkron
  rw [matAdd_comm (matKron M.actE (matPow N.actK 2)), matAdd_assoc,
      hkron, matAdd_comm (matKron (matId M.dim) N.actE), matAdd_assoc,
      matAdd_comm (matKron M.actE (matPow N.actK 6)),
      matAdd_comm (matSmul ⟨8, by decide⟩ (matKron M.actE (matMul N.actE N.actF)))]

private theorem u4sl2Braid_commF (M N : U4Sl2Mod) :
    matMul (u4sl2BraidMat M N) (u4sl2Tensor M N).actF =
      matMul (u4sl2Tensor N M).actF (u4sl2BraidMat M N) := by
  unfold u4sl2BraidMat u4sl2RMat
  change matMul (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _))
                (matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF)) =
         matMul (matAdd (matKron N.actF (matId M.dim)) (matKron (matPow N.actK 6) M.actF))
                (matMul (matSwap M.dim N.dim) (matMul (u4sl2R0 M N) _))
  rw [← matMul_assoc (matAdd _ _), matAdd_mul, ← matSwap_kron, ← matSwap_kron, ← matMul_add,
      matMul_assoc (matSwap M.dim N.dim), matMul_assoc (matSwap M.dim N.dim)]
  congr 1
  have hL1 : matMul (matKron (matId M.dim) N.actF) (u4sl2R0 M N) =
      matMul (u4sl2R0 M N) (matKron (matPow M.actK 2) N.actF) := by
    have h := congrArg (fun X => matMul X (matKron (matPow M.actK 2) (matId N.dim))) (u4sl2R0_shift_F_right M N)
    rw [matMul_assoc, ← matKron_mul, matId_mul, matMul_id, matMul_assoc, u4sl2R0_commK_left,
        ← matMul_assoc, ← matKron_mul, matMul_id, ← matPow_add, M.rel_K8] at h
    exact h.symm
  rw [← matMul_assoc (matAdd _ _), matAdd_mul, hL1, ← u4sl2R0_shift_F_left, ← matMul_add,
      matMul_assoc (u4sl2R0 M N), matMul_assoc (u4sl2R0 M N)]
  congr 1
  rw [matAdd_mul, matMul_add, matMul_add, matAdd_mul, matMul_add, matMul_add]
  rw [matId_mul, matId_mul, matMul_id, matMul_id, matSmul_mul_left, matSmul_mul_left,
      matSmul_mul_right, matSmul_mul_right]
  rw [← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul]
  rw [N.rel_F2, matKron_zero_right, matSmul_matZero, matAdd_zero,
      matId_mul, matMul_id, matKron_zero_right, matSmul_matZero, matAdd_zero]
  have hMEF := congrArg (matSmul ⟨8, by decide⟩) M.rel_EF
  rw [matSub_eq, matSub_eq, matSmul_smul] at hMEF
  have h815 : f17Mul ⟨8, by decide⟩ ⟨15, by decide⟩ = ⟨1, by decide⟩ := by decide
  rw [h815, matSmul_one, matSmul_add, matSmul_smul] at hMEF
  have hkey : matAdd (matPow M.actK 6) (matSmul ⟨8, by decide⟩ (matMul M.actE M.actF)) =
      matAdd (matPow M.actK 2) (matSmul ⟨8, by decide⟩ (matMul M.actF M.actE)) := by
    have hadd := congrArg (fun X => matAdd X (matAdd (matPow M.actK 6) (matSmul ⟨8, by decide⟩ (matMul M.actF M.actE)))) hMEF
    have h816 : f17Add (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) ⟨8, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hL : matAdd (matAdd (matSmul ⟨8, by decide⟩ (matMul M.actE M.actF))
                             (matSmul (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) (matMul M.actF M.actE)))
                     (matAdd (matPow M.actK 6) (matSmul ⟨8, by decide⟩ (matMul M.actF M.actE))) =
              matAdd (matPow M.actK 6) (matSmul ⟨8, by decide⟩ (matMul M.actE M.actF)) := by
      have h816' : f17Add ⟨8, by decide⟩ (f17Mul ⟨8, by decide⟩ ⟨16, by decide⟩) = ⟨0, by decide⟩ := by decide
      rw [matAdd_assoc, matAdd_comm (matSmul (f17Mul _ _) _), matAdd_assoc,
          ← matAdd_smul, h816', matSmul_zero, matAdd_zero, matAdd_comm]
    have hR : matAdd (matAdd (matPow M.actK 2) (matSmul ⟨16, by decide⟩ (matPow M.actK 6)))
                     (matAdd (matPow M.actK 6) (matSmul ⟨8, by decide⟩ (matMul M.actF M.actE))) =
              matAdd (matPow M.actK 2) (matSmul ⟨8, by decide⟩ (matMul M.actF M.actE)) := by
      rw [matAdd_assoc, ← matAdd_assoc (matSmul ⟨16, by decide⟩ _), matAdd_neg_cancel', matZero_add]
    rw [hL, hR] at hadd
    exact hadd
  have hkron := congrArg (fun X => matKron X N.actF) hkey
  rw [matKron_add_left, matKron_add_left, matKron_smul_left, matKron_smul_left] at hkron
  rw [matAdd_assoc, hkron, matAdd_comm (matKron M.actF (matId N.dim)), matAdd_assoc,
      matAdd_comm (matKron M.actF (matId N.dim)), ← matAdd_assoc]

private def u4sl2Braid (M N : U4Sl2Mod) :
    CatIso U4Sl2Hom u4sl2Id u4sl2Comp (u4sl2Tensor M N) (u4sl2Tensor N M) where
  hom :=
    { mat := u4sl2BraidMat M N
      commK := u4sl2Braid_commK M N
      commE := u4sl2Braid_commE M N
      commF := u4sl2Braid_commF M N }
  inv :=
    { mat := matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)
      commK := by
        have hinv : matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) (u4sl2BraidMat M N) =
            matId (M.dim * N.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (matSwap N.dim M.dim), matSwap_inv, matId_mul, u4sl2RInvMat_mul]
        have hinvR : matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) =
            matId (N.dim * M.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (u4sl2RMat M N), u4sl2RMat_mul_inv, matId_mul, matSwap_inv]
        have hK := u4sl2Braid_commK M N
        dsimp only [u4sl2Tensor] at hK ⊢
        calc matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) (matKron N.actK M.actK)
            = matMul (matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) (matKron N.actK M.actK))
                (matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [hinvR, matMul_id]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (matKron N.actK M.actK) (u4sl2BraidMat M N))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matKron N.actK M.actK)]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (u4sl2BraidMat M N) (matKron M.actK N.actK))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by rw [← hK]
          _ = matMul (matKron M.actK N.actK) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) := by
                rw [← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)), hinv, matId_mul]
      commE := by
        have hinv : matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) (u4sl2BraidMat M N) =
            matId (M.dim * N.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (matSwap N.dim M.dim), matSwap_inv, matId_mul, u4sl2RInvMat_mul]
        have hinvR : matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) =
            matId (N.dim * M.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (u4sl2RMat M N), u4sl2RMat_mul_inv, matId_mul, matSwap_inv]
        have hE := u4sl2Braid_commE M N
        dsimp only [u4sl2Tensor] at hE ⊢
        calc matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matAdd (matKron N.actE (matPow M.actK 2)) (matKron (matId N.dim) M.actE))
            = matMul (matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                  (matAdd (matKron N.actE (matPow M.actK 2)) (matKron (matId N.dim) M.actE)))
                (matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [hinvR, matMul_id]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (matAdd (matKron N.actE (matPow M.actK 2)) (matKron (matId N.dim) M.actE)) (u4sl2BraidMat M N))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matAdd (matKron N.actE (matPow M.actK 2)) (matKron (matId N.dim) M.actE))]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (u4sl2BraidMat M N) (matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE)))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by rw [← hE]
          _ = matMul (matAdd (matKron M.actE (matPow N.actK 2)) (matKron (matId M.dim) N.actE))
                (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) := by
                rw [← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)), hinv, matId_mul]
      commF := by
        have hinv : matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) (u4sl2BraidMat M N) =
            matId (M.dim * N.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (matSwap N.dim M.dim), matSwap_inv, matId_mul, u4sl2RInvMat_mul]
        have hinvR : matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) =
            matId (N.dim * M.dim) := by
          unfold u4sl2BraidMat
          rw [matMul_assoc, ← matMul_assoc (u4sl2RMat M N), u4sl2RMat_mul_inv, matId_mul, matSwap_inv]
        have hF := u4sl2Braid_commF M N
        dsimp only [u4sl2Tensor] at hF ⊢
        calc matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matAdd (matKron N.actF (matId M.dim)) (matKron (matPow N.actK 6) M.actF))
            = matMul (matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                  (matAdd (matKron N.actF (matId M.dim)) (matKron (matPow N.actK 6) M.actF)))
                (matMul (u4sl2BraidMat M N) (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [hinvR, matMul_id]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (matAdd (matKron N.actF (matId M.dim)) (matKron (matPow N.actK 6) M.actF)) (u4sl2BraidMat M N))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by
                rw [matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matAdd (matKron N.actF (matId M.dim)) (matKron (matPow N.actK 6) M.actF))]
          _ = matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                (matMul (matMul (u4sl2BraidMat M N) (matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF)))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))) := by rw [← hF]
          _ = matMul (matAdd (matKron M.actF (matId N.dim)) (matKron (matPow M.actK 6) N.actF))
                (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) := by
                rw [← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)),
                    ← matMul_assoc (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)), hinv, matId_mul] }
  hom_inv := u4sl2Hom_ext (by
    change matMul (matMul (matSwap M.dim N.dim) (u4sl2RMat M N))
                  (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim)) = matId (N.dim * M.dim)
    rw [matMul_assoc, ← matMul_assoc (u4sl2RMat M N), u4sl2RMat_mul_inv, matId_mul, matSwap_inv])
  inv_hom := u4sl2Hom_ext (by
    change matMul (matMul (u4sl2RInvMat M N) (matSwap N.dim M.dim))
                  (matMul (matSwap M.dim N.dim) (u4sl2RMat M N)) = matId (M.dim * N.dim)
    rw [matMul_assoc, ← matMul_assoc (matSwap N.dim M.dim), matSwap_inv, matId_mul, u4sl2RInvMat_mul])

/-! ### Hexagon Axioms for `u4sl2Braid` -/

private theorem u4sl2R0_hex_left (X Y Z : U4Sl2Mod) :
    u4sl2R0 (u4sl2Tensor X Y) Z =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
              (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
                (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                  (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))) := by
  -- Both sides equal 15 * sum_{a, b} 9^{ab} (X.K^a ⊗ Y.K^a) ⊗ Z.K^b!
  -- Compute RHS directly using the 8-element orthogonality sum_c 15 * 9^{c(b1+b2-b)}!
  have h13 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
          (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
            (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
              (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))) =
      fun i j =>
        f17Mul ⟨15, by decide⟩
          (f17Sum (fun a : Fin 8 =>
            f17Sum (fun b : Fin 8 =>
              f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                (matKron (matKron (matPow X.actK a.val) (matId Y.dim)) (matPow Z.actK b.val) i j)))) := by
    have hstep : ∀ (A : Mat X.dim X.dim) (B : Mat Z.dim Z.dim),
        matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
              (matMul (matKron (matKron A B) (matId Y.dim))
                (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                  (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))) =
        matKron (matKron A (matId Y.dim)) B := by
      intro A B
      rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)),
          matAssoc_kron A B (matId Y.dim),
          matMul_assoc (matKron A (matKron B (matId Y.dim))),
          ← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)),
          matCast_comp, matCast_refl, matId_mul,
          ← matMul_assoc (matKron (matId X.dim) (matSwap Z.dim Y.dim)),
          ← matKron_mul, matId_mul, matSwap_kron,
          ← matMul_assoc (matKron A (matMul (matKron (matId Y.dim) B) (matSwap Z.dim Y.dim))),
          ← matKron_mul, matMul_id, matMul_assoc (matKron (matId Y.dim) B), matSwap_inv, matMul_id]
      rw [← matAssoc_kron A (matId Y.dim) B, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul]
    -- Apply linearity of matMul and matKron over the double sum in u4sl2R0 X Z
    funext i j
    have hKsum : ∀ (r : Nat) (F : Fin r → Mat (X.dim * Z.dim) (X.dim * Z.dim)),
        matKron (fun u v => f17Sum (fun a => F a u v)) (matId Y.dim) =
          fun u v => f17Sum (fun a => matKron (F a) (matId Y.dim) u v) := by
      intro r F; funext u v; unfold matKron; exact (f17Sum_mul_right _ _).symm
    change matMul (matCast _) (matMul _ (matMul _ (matMul (matKron (matSmul ⟨15, by decide⟩ _) _) _))) i j = _
    rw [matKron_smul_left, matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    unfold matSmul; congr 1
    rw [hKsum, matMul_sum_left, matMul_sum_right, matMul_sum_right, matMul_sum_right]
    apply f17Sum_congr; intro a
    rw [hKsum, matMul_sum_left, matMul_sum_right, matMul_sum_right, matMul_sum_right]
    apply f17Sum_congr; intro b
    change matMul _ (matMul _ (matMul _ (matMul (matKron (matSmul _ _) _) _))) i j = _
    rw [matKron_smul_left, matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    unfold matSmul; congr 1
    exact congrFun (congrFun (hstep (matPow X.actK a.val) (matPow Z.actK b.val)) i) j
  have h23 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
          (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))) =
      fun i j =>
        f17Mul ⟨15, by decide⟩
          (f17Sum (fun c : Fin 8 =>
            f17Sum (fun d : Fin 8 =>
              f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
                (matKron (matKron (matId X.dim) (matPow Y.actK c.val)) (matPow Z.actK d.val) i j)))) := by
    have hstep : ∀ (B : Mat Y.dim Y.dim) (C : Mat Z.dim Z.dim),
        matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (matKron B C))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))) =
        matKron (matKron (matId X.dim) B) C := by
      intro B C
      rw [← matAssoc_kron (matId X.dim) B C, ← matMul_assoc, matCast_comp, matCast_refl, matId_mul]
    funext i j
    have hKsum : ∀ (r : Nat) (F : Fin r → Mat (Y.dim * Z.dim) (Y.dim * Z.dim)),
        matKron (matId X.dim) (fun u v => f17Sum (fun a => F a u v)) =
          fun u v => f17Sum (fun a => matKron (matId X.dim) (F a) u v) := by
      intro r F; funext u v; unfold matKron; exact (f17Sum_mul_left _ _).symm
    change matMul (matCast _) (matMul (matKron _ (matSmul ⟨15, by decide⟩ _)) _) i j = _
    rw [matKron_smul_right, matSmul_mul_left, matSmul_mul_right]
    unfold matSmul; congr 1
    rw [hKsum, matMul_sum_left, matMul_sum_right]
    apply f17Sum_congr; intro c
    rw [hKsum, matMul_sum_left, matMul_sum_right]
    apply f17Sum_congr; intro d
    change matMul _ (matMul (matKron _ (matSmul _ _)) _) i j = _
    rw [matKron_smul_right, matSmul_mul_left, matSmul_mul_right]
    unfold matSmul; congr 1
    exact congrFun (congrFun (hstep (matPow Y.actK c.val) (matPow Z.actK d.val)) i) j
  rw [h13, h23]
  dsimp only [u4sl2Tensor]
  change _ = matMul (matSmul ⟨15, by decide⟩ _) (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, matMul_sum_left]
  funext i j
  unfold u4sl2R0 matSmul
  change f17Mul ⟨15, by decide⟩ (f17Sum (fun a : Fin 8 => f17Sum (fun e : Fin 8 =>
    f17Mul (f17Pow ⟨9, by decide⟩ (a.val * e.val))
      (matKron (matPow (matKron X.actK Y.actK) a.val) (matPow Z.actK e.val) i j)))) = _
  rw [f17Sum_congr (fun a => f17Sum_congr (fun e => by rw [matKron_pow]))]
  have hmul : ∀ a : Fin 8,
      matMul (fun u v => f17Sum (fun b : Fin 8 => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
          (matKron (matKron (matPow X.actK a.val) (matId Y.dim)) (matPow Z.actK b.val) u v)))
        (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
            (matKron (matKron (matId X.dim) (matPow Y.actK c.val)) (matPow Z.actK d.val) u v)))) i j =
      f17Sum (fun c : Fin 8 => f17Sum (fun e : Fin 8 =>
        f17Mul (f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (c.val * ((e.val + 8 - b.val) % 8)))))
          (matKron (matKron (matPow X.actK a.val) (matPow Y.actK c.val)) (matPow Z.actK e.val) i j))) := by
    intro a
    rw [matMul_sum_left]; dsimp only
    rw [f17Sum_congr (g := fun b => f17Sum (fun c => f17Sum (fun d =>
      f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
        (matKron (matKron (matPow X.actK a.val) (matPow Y.actK c.val)) (matPow Z.actK ((b.val + d.val) % 8)) i j))))]
    · rw [f17Sum_swap]
      apply f17Sum_congr; intro c
      rw [f17Sum_congr (fun b =>
        (f17Sum_fin_bij
          (e := fun e : Fin 8 => (⟨(e.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
          (eInv := fun d : Fin 8 => ⟨(b.val + d.val) % 8, Nat.mod_lt _ (by decide)⟩)
          (by intro e; apply Fin.ext; revert b e; decide)
          (by intro d; apply Fin.ext; revert b d; decide)
          (fun d => f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
            (matKron (matKron (matPow X.actK a.val) (matPow Y.actK c.val)) (matPow Z.actK ((b.val + d.val) % 8)) i j))).symm)]
      rw [f17Sum_swap]
      apply f17Sum_congr; intro e
      rw [← f17Sum_mul_right]
      apply f17Sum_congr; intro b
      have hb : (b.val + (e.val + 8 - b.val) % 8) % 8 = e.val := by revert b e; decide
      rw [hb]
    · intro b
      rw [matMul_sum_right]; dsimp only; apply f17Sum_congr; intro c
      rw [matMul_sum_right]; dsimp only; apply f17Sum_congr; intro d
      change matMul (matSmul _ (matKron (matKron _ _) _)) (matSmul _ (matKron (matKron _ _) _)) i j = _
      rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, ← matKron_mul,
          matMul_id, matId_mul, ← matPow_add, u4sl2_K_pow_mod8 Z (b.val + d.val)]; rfl
  dsimp only; rw [f17Sum_congr hmul]
  have hsum_b : ∀ a c e : Fin 8,
      f17Sum (fun b : Fin 8 =>
        f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
               (f17Pow ⟨9, by decide⟩ (c.val * ((e.val + 8 - b.val) % 8)))) =
      if c = a then f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (a.val * e.val)) else ⟨0, by decide⟩ := by
    intro a c e
    have hfac : ∀ b : Fin 8,
        f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
               (f17Pow ⟨9, by decide⟩ (c.val * ((e.val + 8 - b.val) % 8))) =
        f17Mul (f17Pow ⟨9, by decide⟩ (c.val * e.val))
               (f17Pow ⟨9, by decide⟩ (((a.val + 8 - c.val) % 8) * b.val)) := by
      intro b
      have h9mod : ∀ k, f17Pow ⟨9, by decide⟩ k = f17Pow ⟨9, by decide⟩ (k % 8) := by
        intro k
        have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
        have h8 : ∀ r, f17Pow ⟨9, by decide⟩ (8 * r) = ⟨1, by decide⟩ := by
          intro r; induction r with
          | zero => rfl
          | succ t ih => rw [Nat.mul_succ, f17Pow_add, ih, f17One_mul]; decide
        calc f17Pow ⟨9, by decide⟩ k
            = f17Pow ⟨9, by decide⟩ (8 * (k / 8) + k % 8) := by rw [← hdiv]
          _ = f17Mul (f17Pow ⟨9, by decide⟩ (8 * (k / 8))) (f17Pow ⟨9, by decide⟩ (k % 8)) := f17Pow_add _ _ _
          _ = f17Pow ⟨9, by decide⟩ (k % 8) := by rw [h8, f17One_mul]
      rw [← f17Pow_add, ← f17Pow_add]
      rw [h9mod (a.val * b.val + _), h9mod (c.val * e.val + _)]
      congr 1
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have he := e.isLt
      have h1 : (e.val + 8 - b.val) % 8 = (e.val + 7 * b.val) % 8 := by omega
      have h2 : (a.val + 8 - c.val) % 8 = (a.val + 7 * c.val) % 8 := by omega
      rw [h1, h2]
      have hmodL : (a.val * b.val + c.val * ((e.val + 7 * b.val) % 8)) % 8 =
          (a.val * b.val + c.val * (e.val + 7 * b.val)) % 8 := by
        rw [Nat.add_mod (a.val * b.val), Nat.mul_mod c.val ((e.val + 7 * b.val) % 8),
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hmodR : (c.val * e.val + (a.val + 7 * c.val) % 8 * b.val) % 8 =
          (c.val * e.val + (a.val + 7 * c.val) * b.val) % 8 := by
        rw [Nat.add_mod (c.val * e.val), Nat.mul_mod ((a.val + 7 * c.val) % 8) b.val,
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmodL, hmodR]
      congr 1
      rw [Nat.mul_add, Nat.add_mul]
      have t1 : c.val * (7 * b.val) = 7 * c.val * b.val := by
        rw [← Nat.mul_assoc, Nat.mul_comm c.val 7]
      omega
    rw [f17Sum_congr hfac, f17Sum_mul_left]
    have hgeom : ∀ r : Fin 8, f17Sum (fun b : Fin 8 => f17Pow ⟨9, by decide⟩ (r.val * b.val)) =
        if r.val = 0 then ⟨8, by decide⟩ else ⟨0, by decide⟩ := by intro r; revert r; decide
    rw [hgeom ⟨(a.val + 8 - c.val) % 8, Nat.mod_lt _ (by decide)⟩]
    by_cases hca : c = a
    · subst hca
      have hz : (c.val + 8 - c.val) % 8 = 0 := by have := c.isLt; omega
      rw [if_pos hz, if_pos rfl, f17Mul_comm]
    · have hnz : (a.val + 8 - c.val) % 8 ≠ 0 := by
        have ha := a.isLt; have hc := c.isLt
        intro h0; apply hca; apply Fin.ext; omega
      rw [if_neg hnz, if_neg hca, f17Mul_zero]
  symm
  rw [f17Sum_congr (fun a => f17Sum_congr (fun c => f17Sum_congr (fun e => by rw [hsum_b a c e])))]
  rw [f17Sum_congr (fun a => by
    have h1 : f17Sum (fun c : Fin 8 => f17Sum (fun e : Fin 8 =>
        f17Mul (if c = a then f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (a.val * e.val)) else ⟨0, by decide⟩)
          (matKron (matKron (matPow X.actK a.val) (matPow Y.actK c.val)) (matPow Z.actK e.val) i j))) =
      f17Sum (fun c : Fin 8 => if c = a then
        f17Sum (fun e : Fin 8 => f17Mul (f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (a.val * e.val)))
          (matKron (matKron (matPow X.actK a.val) (matPow Y.actK a.val)) (matPow Z.actK e.val) i j))
        else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro c
      by_cases hca : c = a
      · subst hca; rw [if_pos rfl]; apply f17Sum_congr; intro e; rw [if_pos rfl]
      · rw [if_neg hca]
        have h0 : f17Sum (fun e : Fin 8 =>
            f17Mul (if c = a then f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (a.val * e.val)) else ⟨0, by decide⟩)
              (matKron (matKron (matPow X.actK a.val) (matPow Y.actK c.val)) (matPow Z.actK e.val) i j)) =
            f17Sum (fun _ : Fin 8 => ⟨0, by decide⟩) := by
          apply f17Sum_congr; intro e; rw [if_neg hca, f17Zero_mul]
        exact h0.trans (f17Sum_zero 8)
    exact h1.trans (f17Sum_single a _))]
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  apply f17Sum_congr; intro a
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  apply f17Sum_congr; intro e
  rw [← f17Mul_assoc, ← f17Mul_assoc]
  have h158 : f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) ⟨8, by decide⟩ = ⟨15, by decide⟩ := by decide
  rw [h158]
  exact f17Mul_assoc _ _ _

private theorem u4sl2R0_hex_right (X Y Z : U4Sl2Mod) :
    u4sl2R0 X (u4sl2Tensor Y Z) =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
              (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
                (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                  (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))) := by
  -- Follows directly from u4sl2R0_hex_left Z Y X by conjugating with the full reversal swap!
  have h13 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
          (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
            (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
              (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))) =
      fun i j =>
        f17Mul ⟨15, by decide⟩
          (f17Sum (fun a : Fin 8 =>
            f17Sum (fun b : Fin 8 =>
              f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                (matKron (matPow X.actK a.val) (matKron (matId Y.dim) (matPow Z.actK b.val)) i j)))) := by
    have hstep : ∀ (A : Mat X.dim X.dim) (C : Mat Z.dim Z.dim),
        matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
              (matMul (matKron (matId Y.dim) (matKron A C))
                (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                  (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))) =
        matKron A (matKron (matId Y.dim) C) := by
      intro A C
      rw [← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm),
          ← matMul_assoc (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm) (matKron (matId Y.dim) (matKron A C))),
          matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm) (matKron (matId Y.dim) (matKron A C)),
          ← matAssoc_kron (matId Y.dim) A C,
          ← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm),
          matCast_comp, matCast_refl, matId_mul,
          ← matMul_assoc (matKron (matSwap Y.dim X.dim) (matId Z.dim)),
          ← matKron_mul, matId_mul, matSwap_kron,
          ← matMul_assoc (matKron (matMul (matKron A (matId Y.dim)) (matSwap Y.dim X.dim)) C),
          ← matKron_mul, matMul_id, matMul_assoc (matKron A (matId Y.dim)), matSwap_inv, matMul_id]
      rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)),
          matAssoc_kron A (matId Y.dim) C, matMul_assoc, matCast_comp, matCast_refl, matMul_id]
    funext i j
    have hKsum : ∀ (r : Nat) (F : Fin r → Mat (X.dim * Z.dim) (X.dim * Z.dim)),
        matKron (matId Y.dim) (fun u v => f17Sum (fun a => F a u v)) =
          fun u v => f17Sum (fun a => matKron (matId Y.dim) (F a) u v) := by
      intro r F; funext u v; unfold matKron; exact (f17Sum_mul_left _ _).symm
    change matMul (matCast _) (matMul _ (matMul _ (matMul (matKron _ (matSmul ⟨15, by decide⟩ _)) _))) i j = _
    rw [matKron_smul_right, matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    unfold matSmul; congr 1
    rw [hKsum, matMul_sum_left, matMul_sum_right, matMul_sum_right, matMul_sum_right]
    apply f17Sum_congr; intro a
    rw [hKsum, matMul_sum_left, matMul_sum_right, matMul_sum_right, matMul_sum_right]
    apply f17Sum_congr; intro b
    change matMul _ (matMul _ (matMul _ (matMul (matKron _ (matSmul _ _)) _))) i j = _
    rw [matKron_smul_right, matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    unfold matSmul; congr 1
    exact congrFun (congrFun (hstep (matPow X.actK a.val) (matPow Z.actK b.val)) i) j
  have h12 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
          (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)) =
      fun i j =>
        f17Mul ⟨15, by decide⟩
          (f17Sum (fun c : Fin 8 =>
            f17Sum (fun d : Fin 8 =>
              f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
                (matKron (matPow X.actK c.val) (matKron (matPow Y.actK d.val) (matId Z.dim)) i j)))) := by
    have hstep : ∀ (A : Mat X.dim X.dim) (B : Mat Y.dim Y.dim),
        matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (matKron A B) (matId Z.dim))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)) =
        matKron A (matKron B (matId Z.dim)) := by
      intro A B
      rw [← matMul_assoc, matAssoc_kron A B (matId Z.dim), matMul_assoc, matCast_comp, matCast_refl, matMul_id]
    funext i j
    have hKsum : ∀ (r : Nat) (F : Fin r → Mat (X.dim * Y.dim) (X.dim * Y.dim)),
        matKron (fun u v => f17Sum (fun a => F a u v)) (matId Z.dim) =
          fun u v => f17Sum (fun a => matKron (F a) (matId Z.dim) u v) := by
      intro r F; funext u v; unfold matKron; exact (f17Sum_mul_right _ _).symm
    change matMul (matCast _) (matMul (matKron (matSmul ⟨15, by decide⟩ _) _) _) i j = _
    rw [matKron_smul_left, matSmul_mul_left, matSmul_mul_right]
    unfold matSmul; congr 1
    rw [hKsum, matMul_sum_left, matMul_sum_right]
    apply f17Sum_congr; intro c
    rw [hKsum, matMul_sum_left, matMul_sum_right]
    apply f17Sum_congr; intro d
    change matMul _ (matMul (matKron (matSmul _ _) _) _) i j = _
    rw [matKron_smul_left, matSmul_mul_left, matSmul_mul_right]
    unfold matSmul; congr 1
    exact congrFun (congrFun (hstep (matPow X.actK c.val) (matPow Y.actK d.val)) i) j
  rw [h13, h12]
  dsimp only [u4sl2Tensor]
  change _ = matMul (matSmul ⟨15, by decide⟩ _) (matSmul ⟨15, by decide⟩ _)
  rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, matMul_sum_left]
  funext i j
  unfold u4sl2R0 matSmul
  change f17Mul ⟨15, by decide⟩ (f17Sum (fun e : Fin 8 => f17Sum (fun b : Fin 8 =>
    f17Mul (f17Pow ⟨9, by decide⟩ (e.val * b.val))
      (matKron (matPow X.actK e.val) (matPow (matKron Y.actK Z.actK) b.val) i j)))) = _
  rw [f17Sum_congr (fun e => f17Sum_congr (fun b => by rw [matKron_pow]))]
  have hmul : ∀ a : Fin 8,
      matMul (fun u v => f17Sum (fun b : Fin 8 => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
          (matKron (matPow X.actK a.val) (matKron (matId Y.dim) (matPow Z.actK b.val)) u v)))
        (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
            (matKron (matPow X.actK c.val) (matKron (matPow Y.actK d.val) (matId Z.dim)) u v)))) i j =
      f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 => f17Sum (fun e : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val)))
          (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j)))) := by
    intro a
    rw [matMul_sum_left]; dsimp only
    apply f17Sum_congr; intro b
    rw [matMul_sum_right]; dsimp only
    rw [f17Sum_congr (g := fun c => f17Sum (fun d =>
      f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (f17Pow ⟨9, by decide⟩ (c.val * d.val)))
        (matKron (matPow X.actK ((a.val + c.val) % 8)) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j)))]
    · rw [f17Sum_swap]
      apply f17Sum_congr; intro d
      rw [← f17Sum_fin_bij
        (e := fun e : Fin 8 => (⟨(e.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
        (eInv := fun c : Fin 8 => ⟨(a.val + c.val) % 8, Nat.mod_lt _ (by decide)⟩)
        (by intro e; apply Fin.ext; revert a e; decide)
        (by intro c; apply Fin.ext; revert a c; decide)]
      apply f17Sum_congr; intro e
      have ha : (a.val + (e.val + 8 - a.val) % 8) % 8 = e.val := by revert a e; decide
      rw [ha]
    · intro c
      rw [matMul_sum_right]; dsimp only; apply f17Sum_congr; intro d
      change matMul (matSmul _ (matKron _ (matKron _ _))) (matSmul _ (matKron _ (matKron _ _))) i j = _
      rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, ← matKron_mul,
          matId_mul, matMul_id, ← matPow_add, u4sl2_K_pow_mod8 X (a.val + c.val)]; rfl
  dsimp only; symm; rw [f17Sum_congr hmul, f17Sum_swap]
  have hgroup :
      f17Sum (fun b : Fin 8 => f17Sum (fun a : Fin 8 => f17Sum (fun d : Fin 8 => f17Sum (fun e : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val)))
          (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j))))) =
      f17Sum (fun e : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 =>
        f17Mul (f17Sum (fun a : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val))))
          (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j)))) := by
    have h1 :
        f17Sum (fun b : Fin 8 => f17Sum (fun a : Fin 8 => f17Sum (fun d : Fin 8 => f17Sum (fun e : Fin 8 =>
          f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                         (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val)))
            (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j))))) =
        f17Sum (fun b : Fin 8 => f17Sum (fun d : Fin 8 => f17Sum (fun e : Fin 8 =>
          f17Mul (f17Sum (fun a : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                   (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val))))
            (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j)))) := by
      apply f17Sum_congr; intro b
      rw [f17Sum_swap]
      apply f17Sum_congr; intro d
      rw [f17Sum_swap]
      apply f17Sum_congr; intro e
      rw [← f17Sum_mul_right]
    rw [h1, f17Sum_congr (fun b => f17Sum_swap _), f17Sum_swap]
  rw [hgroup]
  have hsum_a : ∀ e b d : Fin 8,
      f17Sum (fun a : Fin 8 =>
        f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
               (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val))) =
      if d = b then f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (e.val * b.val)) else ⟨0, by decide⟩ := by
    intro e b d
    have hfac : ∀ a : Fin 8,
        f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
               (f17Pow ⟨9, by decide⟩ (((e.val + 8 - a.val) % 8) * d.val)) =
        f17Mul (f17Pow ⟨9, by decide⟩ (e.val * d.val))
               (f17Pow ⟨9, by decide⟩ (((b.val + 8 - d.val) % 8) * a.val)) := by
      intro a
      have h9mod : ∀ k, f17Pow ⟨9, by decide⟩ k = f17Pow ⟨9, by decide⟩ (k % 8) := by
        intro k
        have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
        have h8 : ∀ r, f17Pow ⟨9, by decide⟩ (8 * r) = ⟨1, by decide⟩ := by
          intro r; induction r with
          | zero => rfl
          | succ t ih => rw [Nat.mul_succ, f17Pow_add, ih, f17One_mul]; decide
        calc f17Pow ⟨9, by decide⟩ k
            = f17Pow ⟨9, by decide⟩ (8 * (k / 8) + k % 8) := by rw [← hdiv]
          _ = f17Mul (f17Pow ⟨9, by decide⟩ (8 * (k / 8))) (f17Pow ⟨9, by decide⟩ (k % 8)) := f17Pow_add _ _ _
          _ = f17Pow ⟨9, by decide⟩ (k % 8) := by rw [h8, f17One_mul]
      rw [← f17Pow_add, ← f17Pow_add]
      rw [h9mod (a.val * b.val + _), h9mod (e.val * d.val + _)]
      congr 1
      have ha := a.isLt; have hb := b.isLt; have hd := d.isLt; have he := e.isLt
      have h1 : (e.val + 8 - a.val) % 8 = (e.val + 7 * a.val) % 8 := by omega
      have h2 : (b.val + 8 - d.val) % 8 = (b.val + 7 * d.val) % 8 := by omega
      rw [h1, h2]
      have hmodL : (a.val * b.val + (e.val + 7 * a.val) % 8 * d.val) % 8 =
          (a.val * b.val + (e.val + 7 * a.val) * d.val) % 8 := by
        rw [Nat.add_mod (a.val * b.val), Nat.mul_mod ((e.val + 7 * a.val) % 8) d.val,
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hmodR : (e.val * d.val + (b.val + 7 * d.val) % 8 * a.val) % 8 =
          (e.val * d.val + (b.val + 7 * d.val) * a.val) % 8 := by
        rw [Nat.add_mod (e.val * d.val), Nat.mul_mod ((b.val + 7 * d.val) % 8) a.val,
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmodL, hmodR]
      congr 1
      rw [Nat.add_mul, Nat.add_mul]
      have t1 : a.val * b.val = b.val * a.val := Nat.mul_comm _ _
      have t2 : 7 * a.val * d.val = 7 * d.val * a.val := by
        rw [Nat.mul_assoc, Nat.mul_comm a.val d.val, ← Nat.mul_assoc]
      omega
    rw [f17Sum_congr hfac, f17Sum_mul_left]
    have hgeom : ∀ r : Fin 8, f17Sum (fun a : Fin 8 => f17Pow ⟨9, by decide⟩ (r.val * a.val)) =
        if r.val = 0 then ⟨8, by decide⟩ else ⟨0, by decide⟩ := by intro r; revert r; decide
    rw [hgeom ⟨(b.val + 8 - d.val) % 8, Nat.mod_lt _ (by decide)⟩]
    by_cases hdb : d = b
    · subst hdb
      have hz : (d.val + 8 - d.val) % 8 = 0 := by have := d.isLt; omega
      rw [if_pos hz, if_pos rfl, f17Mul_comm]
    · have hnz : (b.val + 8 - d.val) % 8 ≠ 0 := by
        have hb := b.isLt; have hd := d.isLt
        intro h0; apply hdb; apply Fin.ext; omega
      rw [if_neg hnz, if_neg hdb, f17Mul_zero]
  rw [f17Sum_congr (fun e => f17Sum_congr (fun b => f17Sum_congr (fun d => by rw [hsum_a e b d])))]
  rw [f17Sum_congr (fun e => f17Sum_congr (fun b => by
    have h1 : f17Sum (fun d : Fin 8 =>
        f17Mul (if d = b then f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (e.val * b.val)) else ⟨0, by decide⟩)
          (matKron (matPow X.actK e.val) (matKron (matPow Y.actK d.val) (matPow Z.actK b.val)) i j)) =
      f17Sum (fun d : Fin 8 => if d = b then
        f17Mul (f17Mul ⟨8, by decide⟩ (f17Pow ⟨9, by decide⟩ (e.val * b.val)))
          (matKron (matPow X.actK e.val) (matKron (matPow Y.actK b.val) (matPow Z.actK b.val)) i j)
        else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro d
      by_cases hdb : d = b
      · subst hdb; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hdb, if_neg hdb, f17Zero_mul]
    exact h1.trans (f17Sum_single b _)))]
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  apply f17Sum_congr; intro e
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  apply f17Sum_congr; intro b
  rw [← f17Mul_assoc, ← f17Mul_assoc]
  have h158 : f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) ⟨8, by decide⟩ = ⟨15, by decide⟩ := by decide
  rw [h158]
  exact f17Mul_assoc _ _ _

private theorem u4sl2_swap_hex_left_exact (a b c : Nat) :
    matMul (matCast (Nat.mul_assoc c a b).symm)
      (matMul (matSwap (a * b) c) (matCast (Nat.mul_assoc a b c).symm)) =
    matMul (matKron (matSwap a c) (matId b))
      (matMul (matCast (Nat.mul_assoc a c b).symm) (matKron (matId a) (matSwap b c))) := by
  funext i j
  rw [matCast_mul_left, matSwap_mul_left]
  -- Evaluate both sides directly as permutation matrices!
  have hL : matCast (Nat.mul_assoc a b c).symm
      (finPair (finMod ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)
               (finDiv ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)) j =
      if (finDiv (finDiv i)).val = (finMod (finMod j)).val ∧
         (finMod (finDiv i)).val = (finDiv j).val ∧
         (finMod i).val = (finDiv (finMod j)).val
      then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
    unfold matCast
    -- Actually, compute RHS as well and check!
    have ha : 0 < a := by
      cases a with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt (Nat.zero_mul _)))
      | succ k => exact Nat.succ_pos k
    have hb : 0 < b := by
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_zero _)))
      | succ k => exact Nat.succ_pos k
    have hc : 0 < c := by
      cases c with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.zero_mul, Nat.zero_mul])))
      | succ k => exact Nat.succ_pos k
    have hj_decomp : j.val = (finDiv j).val * (b * c) + ((finDiv (finMod j)).val * c + (finMod (finMod j)).val) := by
      have h1 : j.val = (finDiv j).val * (b * c) + (finMod j).val := by
        change j.val = (j.val / (b * c)) * (b * c) + j.val % (b * c)
        rw [Nat.mul_comm (j.val / (b * c)) (b * c)]; exact (Nat.div_add_mod j.val (b * c)).symm
      have h2 : (finMod j).val = (finDiv (finMod j)).val * c + (finMod (finMod j)).val := by
        change (finMod j).val = ((finMod j).val / c) * c + (finMod j).val % c
        rw [Nat.mul_comm ((finMod j).val / c) c]; exact (Nat.div_add_mod (finMod j).val c).symm
      rw [h1, h2]
    have hdiv_i : (finDiv ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩).val = (finDiv (finDiv i)).val := by
      change i.val / (a * b) = (i.val / b) / a
      rw [Nat.div_div_eq_div_mul]; congr 1; exact Nat.mul_comm a b
    have hmod_i : (finMod ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩).val =
        (finMod (finDiv i)).val * b + (finMod i).val := by
      change i.val % (a * b) = ((i.val / b) % a) * b + i.val % b
      rw [nat_div_mod_aux i.val a b ha hb, Nat.mul_comm ((i.val % (a * b)) / b) b,
          ← Nat.mod_mul_left_mod i.val a b]
      exact (Nat.div_add_mod (i.val % (a * b)) b).symm
    have hfp : (finPair (finMod ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)
                        (finDiv ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)).val =
        ((finMod (finDiv i)).val * b + (finMod i).val) * c + (finDiv (finDiv i)).val := by
      change (finMod _).val * c + (finDiv _).val = _
      rw [hdiv_i, hmod_i]
    -- Compare the two conditions!
    have hiff : (finPair (finMod ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)
                         (finDiv ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_assoc c a b)⟩)).val = j.val ↔
        ((finDiv (finDiv i)).val = (finMod (finMod j)).val ∧
         (finMod (finDiv i)).val = (finDiv j).val ∧
         (finMod i).val = (finDiv (finMod j)).val) := by
      rw [hfp, hj_decomp]
      have h_ib := (finMod i).isLt
      have h_ia := (finMod (finDiv i)).isLt
      have h_ic := (finDiv (finDiv i)).isLt
      have h_jc := (finMod (finMod j)).isLt
      have h_jb := (finDiv (finMod j)).isLt
      have h_ja := (finDiv j).isLt
      constructor
      · intro heq
        have h1 : (finDiv (finDiv i)).val = (finMod (finMod j)).val := by
          have hm1 : (((finMod (finDiv i)).val * b + (finMod i).val) * c + (finDiv (finDiv i)).val) % c = (finDiv (finDiv i)).val := by
            rw [Nat.mul_comm _ c, Nat.mul_add_mod, Nat.mod_eq_of_lt h_ic]
          have hm2 : ((finDiv j).val * (b * c) + ((finDiv (finMod j)).val * c + (finMod (finMod j)).val)) % c = (finMod (finMod j)).val := by
            have : (finDiv j).val * (b * c) + ((finDiv (finMod j)).val * c + (finMod (finMod j)).val) =
                   c * ((finDiv j).val * b + (finDiv (finMod j)).val) + (finMod (finMod j)).val := by
              have t1 : c * ((finDiv j).val * b) = (finDiv j).val * (b * c) := by
                rw [Nat.mul_comm c ((finDiv j).val * b), Nat.mul_assoc]
              have t2 : c * (finDiv (finMod j)).val = (finDiv (finMod j)).val * c := Nat.mul_comm _ _
              rw [Nat.mul_add, t1, t2, Nat.add_assoc]
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h_jc]
          rw [← hm1, heq, hm2]
        have h2 : (finMod (finDiv i)).val * b + (finMod i).val = (finDiv j).val * b + (finDiv (finMod j)).val := by
          have hd1 : (((finMod (finDiv i)).val * b + (finMod i).val) * c + (finDiv (finDiv i)).val) / c =
                     (finMod (finDiv i)).val * b + (finMod i).val := by
            rw [Nat.mul_comm _ c, Nat.mul_add_div hc, Nat.div_eq_of_lt h_ic, Nat.add_zero]
          have hd2 : ((finDiv j).val * (b * c) + ((finDiv (finMod j)).val * c + (finMod (finMod j)).val)) / c =
                     (finDiv j).val * b + (finDiv (finMod j)).val := by
            have : (finDiv j).val * (b * c) + ((finDiv (finMod j)).val * c + (finMod (finMod j)).val) =
                   c * ((finDiv j).val * b + (finDiv (finMod j)).val) + (finMod (finMod j)).val := by
              have t1 : c * ((finDiv j).val * b) = (finDiv j).val * (b * c) := by
                rw [Nat.mul_comm c ((finDiv j).val * b), Nat.mul_assoc]
              have t2 : c * (finDiv (finMod j)).val = (finDiv (finMod j)).val * c := Nat.mul_comm _ _
              rw [Nat.mul_add, t1, t2, Nat.add_assoc]
            rw [this, Nat.mul_add_div hc, Nat.div_eq_of_lt h_jc, Nat.add_zero]
          rw [← hd1, heq, hd2]
        have h3 : (finMod i).val = (finDiv (finMod j)).val := by
          have hm1 : ((finMod (finDiv i)).val * b + (finMod i).val) % b = (finMod i).val := by
            rw [Nat.mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt h_ib]
          have hm2 : ((finDiv j).val * b + (finDiv (finMod j)).val) % b = (finDiv (finMod j)).val := by
            rw [Nat.mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt h_jb]
          rw [← hm1, h2, hm2]
        have h4 : (finMod (finDiv i)).val = (finDiv j).val := by
          have hd1 : ((finMod (finDiv i)).val * b + (finMod i).val) / b = (finMod (finDiv i)).val := by
            rw [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt h_ib, Nat.add_zero]
          have hd2 : ((finDiv j).val * b + (finDiv (finMod j)).val) / b = (finDiv j).val := by
            rw [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt h_jb, Nat.add_zero]
          rw [← hd1, h2, hd2]
        exact ⟨h1, h4, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rw [h1, h2, h3, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    by_cases hcnd : (finDiv (finDiv i)).val = (finMod (finMod j)).val ∧
        (finMod (finDiv i)).val = (finDiv j).val ∧
        (finMod i).val = (finDiv (finMod j)).val
    · rw [if_pos (hiff.mpr hcnd), if_pos hcnd]
    · rw [if_neg (fun h => hcnd (hiff.mp h)), if_neg hcnd]
  rw [hL]
  -- Now evaluate RHS!
  have hR : matMul (matKron (matSwap a c) (matId b))
      (matMul (matCast (Nat.mul_assoc a c b).symm) (matKron (matId a) (matSwap b c))) i j =
      if (finDiv (finDiv i)).val = (finMod (finMod j)).val ∧
         (finMod (finDiv i)).val = (finDiv j).val ∧
         (finMod i).val = (finDiv (finMod j)).val
      then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
    let k0 : Fin ((a * c) * b) := finPair (finPair (finMod (finDiv i)) (finDiv (finDiv i))) (finMod i)
    unfold matMul
    rw [f17Sum_congr (g := fun t => if t = k0 then
      matMul (matCast (Nat.mul_assoc a c b).symm) (matKron (matId a) (matSwap b c)) k0 j else ⟨0, by decide⟩)]
    · rw [f17Sum_single, matCast_mul_left]
      unfold matKron matId matSwap
      have hd1 : finDiv (⟨k0.val, Nat.lt_of_lt_of_eq k0.isLt (Nat.mul_assoc a c b)⟩ : Fin (a * (c * b))) = finMod (finDiv i) := by
        apply Fin.ext
        change (((finMod (finDiv i)).val * c + (finDiv (finDiv i)).val) * b + (finMod i).val) / (c * b) = (finMod (finDiv i)).val
        have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (finMod i).isLt
        have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) (finDiv (finDiv i)).isLt
        have hrem : (finDiv (finDiv i)).val * b + (finMod i).val < c * b := by
          have h1 : (finDiv (finDiv i)).val + 1 ≤ c := (finDiv (finDiv i)).isLt
          have h2 : ((finDiv (finDiv i)).val + 1) * b ≤ c * b := Nat.mul_le_mul_right b h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finMod i).isLt _) h2
        have hrew : ((finMod (finDiv i)).val * c + (finDiv (finDiv i)).val) * b + (finMod i).val =
            (c * b) * (finMod (finDiv i)).val + ((finDiv (finDiv i)).val * b + (finMod i).val) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (c * b), Nat.add_assoc]
        rw [hrew, Nat.mul_add_div (Nat.mul_pos hc hb), Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hm1 : finMod (⟨k0.val, Nat.lt_of_lt_of_eq k0.isLt (Nat.mul_assoc a c b)⟩ : Fin (a * (c * b))) =
          finPair (finDiv (finDiv i)) (finMod i) := by
        apply Fin.ext
        change (((finMod (finDiv i)).val * c + (finDiv (finDiv i)).val) * b + (finMod i).val) % (c * b) =
            (finDiv (finDiv i)).val * b + (finMod i).val
        have hrem : (finDiv (finDiv i)).val * b + (finMod i).val < c * b := by
          have h1 : (finDiv (finDiv i)).val + 1 ≤ c := (finDiv (finDiv i)).isLt
          have h2 : ((finDiv (finDiv i)).val + 1) * b ≤ c * b := Nat.mul_le_mul_right b h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finMod i).isLt _) h2
        have hrew : ((finMod (finDiv i)).val * c + (finDiv (finDiv i)).val) * b + (finMod i).val =
            (c * b) * (finMod (finDiv i)).val + ((finDiv (finDiv i)).val * b + (finMod i).val) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (c * b), Nat.add_assoc]
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      rw [hd1, hm1, finDiv_finPair, finMod_finPair]
      by_cases hcnd : (finDiv (finDiv i)).val = (finMod (finMod j)).val ∧
          (finMod (finDiv i)).val = (finDiv j).val ∧
          (finMod i).val = (finDiv (finMod j)).val
      · rcases hcnd with ⟨h1, h2, h3⟩
        have hfe : finMod (finDiv i) = finDiv j := Fin.ext h2
        rw [if_pos hfe, if_pos ⟨h1, h3⟩, if_pos ⟨h1, h2, h3⟩, f17Mul_one]
      · rw [if_neg hcnd]
        by_cases hfe : finMod (finDiv i) = finDiv j
        · have hne : ¬((finDiv (finDiv i)).val = (finMod (finMod j)).val ∧ (finMod i).val = (finDiv (finMod j)).val) :=
            fun ⟨h1, h3⟩ => hcnd ⟨h1, congrArg Fin.val hfe, h3⟩
          rw [if_pos hfe, if_neg hne, f17Mul_zero]
        · rw [if_neg hfe, f17Zero_mul]
    · intro t
      unfold matKron matSwap matId
      by_cases ht : t = k0
      · subst ht
        dsimp only [k0]
        rw [finDiv_finPair, finMod_finPair, finDiv_finPair, finMod_finPair,
            if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, f17Mul_one, f17One_mul]
        rfl
      · have hzero : f17Mul
            (if (finDiv (finDiv i)).val = (finMod (finDiv t)).val ∧ (finMod (finDiv i)).val = (finDiv (finDiv t)).val
             then (⟨1, by decide⟩ : F17) else ⟨0, by decide⟩)
            (if finMod i = finMod t then ⟨1, by decide⟩ else ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
          by_cases hm : finMod i = finMod t
          · have hnd : ¬((finDiv (finDiv i)).val = (finMod (finDiv t)).val ∧ (finMod (finDiv i)).val = (finDiv (finDiv t)).val) := by
              rintro ⟨h1, h2⟩
              apply ht
              rw [← finPair_div_mod t, ← finPair_div_mod (finDiv t)]
              congr 1
              · congr 1 <;> exact Fin.ext (by omega)
              · exact hm.symm
            rw [if_neg hnd, f17Zero_mul]
          · rw [if_neg hm, f17Mul_zero]
        rw [hzero, if_neg ht, f17Zero_mul]
  exact hR.symm


private theorem matTrans_cast {m n : Nat} (h : m = n) :
    matTrans (matCast h) = matCast h.symm := by
  funext i j; unfold matTrans matCast
  by_cases hEq : j.val = i.val
  · rw [if_pos hEq, if_pos hEq.symm]
  · rw [if_neg hEq, if_neg (fun h' => hEq h'.symm)]

private theorem matTrans_swap (m n : Nat) :
    matTrans (matSwap m n) = matSwap n m := by
  funext i j; unfold matTrans matSwap
  by_cases hEq : (finDiv j).val = (finMod i).val ∧ (finMod j).val = (finDiv i).val
  · rw [if_pos hEq, if_pos ⟨hEq.2.symm, hEq.1.symm⟩]
  · rw [if_neg hEq, if_neg (fun h' => hEq ⟨h'.2.symm, h'.1.symm⟩)]

private theorem matTrans_kron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) :
    matTrans (matKron A B) = matKron (matTrans A) (matTrans B) := by
  funext i j; rfl

private theorem u4sl2_swap_hex_right_exact (a b c : Nat) :
    matMul (matCast (Nat.mul_assoc b c a))
      (matMul (matSwap a (b * c)) (matCast (Nat.mul_assoc a b c))) =
    matMul (matKron (matId b) (matSwap a c))
      (matMul (matCast (Nat.mul_assoc b a c)) (matKron (matSwap a b) (matId c))) := by
  have h := congrArg matTrans (u4sl2_swap_hex_left_exact b c a)
  rw [matTrans_mul, matTrans_mul, matTrans_mul, matTrans_mul,
      matTrans_cast, matTrans_cast, matTrans_cast,
      matTrans_swap, matTrans_kron, matTrans_kron,
      matTrans_swap, matTrans_swap, matTrans_id, matTrans_id,
      matMul_assoc, matMul_assoc] at h
  exact h

private theorem u4sl2_braid_tensor_left (X Y Z : U4Sl2Mod) :
    u4sl2Comp (u4sl2AssocIso Z X Y).inv
      (u4sl2Comp (u4sl2Braid (u4sl2Tensor X Y) Z).hom (u4sl2AssocIso X Y Z).inv) =
    u4sl2Comp (u4sl2TensorHom (u4sl2Braid X Z).hom (u4sl2Id Y))
      (u4sl2Comp (u4sl2AssocIso X Z Y).inv (u4sl2TensorHom (u4sl2Id X) (u4sl2Braid Y Z).hom)) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2AssocIso, u4sl2Braid, u4sl2TensorHom, u4sl2Id, u4sl2Tensor]
  change matMul (matCast (Nat.mul_assoc Z.dim X.dim Y.dim).symm)
      (matMul (matMul (matSwap (X.dim * Y.dim) Z.dim)
          (matMul (u4sl2R0 (u4sl2Tensor X Y) Z)
            (matAdd (matId ((X.dim * Y.dim) * Z.dim))
              (matSmul ⟨8, by decide⟩ (matKron (u4sl2Tensor X Y).actE Z.actF)))))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)) =
    matMul (matKron (matMul (matSwap X.dim Z.dim)
        (matMul (u4sl2R0 X Z) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))) (matId Y.dim))
      (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
        (matKron (matId X.dim) (matMul (matSwap Y.dim Z.dim)
          (matMul (u4sl2R0 Y Z) (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF)))))))
  -- Pull swaps to the left on RHS using u4sl2_swap_hex_left_exact
  -- First rewrite matKron (matMul S R) I and matKron I (matMul S R)
  have hK1 : matKron (matMul (matSwap X.dim Z.dim) (matMul (u4sl2R0 X Z)
        (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))) (matId Y.dim) =
      matMul (matKron (matSwap X.dim Z.dim) (matId Y.dim))
        (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
          (matKron (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))) (matId Y.dim))) := by
    rw [← matKron_mul, ← matKron_mul, matId_mul, matId_mul]
  have hK2 : matKron (matId X.dim) (matMul (matSwap Y.dim Z.dim) (matMul (u4sl2R0 Y Z)
        (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF))))) =
      matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
        (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
          (matKron (matId X.dim) (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF))))) := by
    rw [← matKron_mul, ← matKron_mul, matId_mul, matId_mul]
  rw [hK1, hK2]
  -- Insert (matCast a*(b*c) * matCast (a*b)*c) and swap*swap = I to pull swaps out
  -- Let's rewrite LHS using u4sl2_swap_hex_left_exact first:
  have hLHS :
      matMul (matCast (Nat.mul_assoc Z.dim X.dim Y.dim).symm)
        (matMul (matMul (matSwap (X.dim * Y.dim) Z.dim)
            (matMul (u4sl2R0 (u4sl2Tensor X Y) Z)
              (matAdd (matId ((X.dim * Y.dim) * Z.dim))
                (matSmul ⟨8, by decide⟩ (matKron (u4sl2Tensor X Y).actE Z.actF)))))
          (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)) =
      matMul (matKron (matSwap X.dim Z.dim) (matId Y.dim))
        (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
              (matMul (u4sl2R0 (u4sl2Tensor X Y) Z)
                (matMul (matAdd (matId ((X.dim * Y.dim) * Z.dim))
                    (matSmul ⟨8, by decide⟩ (matKron (u4sl2Tensor X Y).actE Z.actF)))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))) := by
    have hsw := u4sl2_swap_hex_left_exact X.dim Y.dim Z.dim
    have hcc : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) = matId ((X.dim * Y.dim) * Z.dim) := by
      rw [matCast_comp, matCast_refl]
    calc matMul (matCast (Nat.mul_assoc Z.dim X.dim Y.dim).symm)
          (matMul (matMul (matSwap (X.dim * Y.dim) Z.dim)
              (matMul (u4sl2R0 (u4sl2Tensor X Y) Z)
                (matAdd (matId ((X.dim * Y.dim) * Z.dim))
                  (matSmul ⟨8, by decide⟩ (matKron (u4sl2Tensor X Y).actE Z.actF)))))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))
        = matMul (matMul (matCast (Nat.mul_assoc Z.dim X.dim Y.dim).symm)
            (matMul (matSwap (X.dim * Y.dim) Z.dim) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
              (matMul (u4sl2R0 (u4sl2Tensor X Y) Z)
                (matMul (matAdd (matId ((X.dim * Y.dim) * Z.dim))
                    (matSmul ⟨8, by decide⟩ (matKron (u4sl2Tensor X Y).actE Z.actF)))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))) := by
            simp only [matMul_assoc]
            rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)), hcc, matId_mul]
            congr 1; congr 1
            exact matMul_assoc (u4sl2R0 (u4sl2Tensor X Y) Z) _ _
      _ = _ := by rw [hsw]; simp only [matMul_assoc]
  rw [hLHS]
  -- Cancel the common left prefix: matKron (matSwap X Z) I * matCast * matKron I (matSwap Y Z)
  -- Wait: on RHS we have matKron (matSwap X Z) I * matKron R0_XZ I * matKron fac_XZ I * matCast * matKron I (matSwap Y Z) * ...
  -- Move matCast * matKron I (matSwap Y Z) left past matKron R0_XZ I * matKron fac_XZ I by inserting swap*swap = I!
  have hRHS :
      matMul (matKron (matSwap X.dim Z.dim) (matId Y.dim))
        (matMul (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
            (matKron (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))) (matId Y.dim)))
          (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
            (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
              (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
                (matKron (matId X.dim) (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF)))))))) =
      matMul (matKron (matSwap X.dim Z.dim) (matId Y.dim))
        (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
              (matMul
                (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                  (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
                    (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
                      (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
                        (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                          (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))))
                (matMul
                  (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                    (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
                      (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
                        (matMul (matKron (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))) (matId Y.dim))
                          (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                            (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                              (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))))
                  (matMul
                    (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                      (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
                        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))
                    (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                      (matKron (matId X.dim) (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF))))))))))) := by
    have hc1 : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) = matId (X.dim * (Y.dim * Z.dim)) := by
      rw [matCast_comp, matCast_refl]
    have hc2 : matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
        (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)) = matId ((X.dim * Z.dim) * Y.dim) := by
      rw [matCast_comp, matCast_refl]
    have hs1 : matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
        (matKron (matId X.dim) (matSwap Z.dim Y.dim)) = matId (X.dim * (Z.dim * Y.dim)) := by
      rw [← matKron_mul, matId_mul, matSwap_inv, matKron_id]
    simp only [matMul_assoc]
    -- Collapse adjacent inverse pairs on the RHS
    have hinv : ∀ (A : Mat ((X.dim * Z.dim) * Y.dim) (X.dim * (Y.dim * Z.dim))),
        matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
              (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
                (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
                  (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)) A))))) = A := by
      intro A
      rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm),
          hc1, matId_mul,
          ← matMul_assoc (matKron (matId X.dim) (matSwap Y.dim Z.dim)) (matKron (matId X.dim) (matSwap Z.dim Y.dim)),
          hs1, matId_mul,
          ← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm) (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)),
          hc2, matId_mul]
    -- Collapse RHS step by step
    symm
    congr 1
    rw [hinv]
    congr 1
    rw [hinv]
    apply congrArg (matMul _); apply congrArg (matMul _)
    rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm),
        hc1, matId_mul]
    apply congrArg (matMul _)
    rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm),
        hc1, matId_mul]
  rw [matMul_assoc (matKron (matSwap X.dim Z.dim) (matId Y.dim)), hRHS]
  congr 1; congr 1; congr 1; congr 1
  -- Now both sides are in ((X*Y)*Z) → (X*(Y*Z))!
  -- Compute the conjugated fac_13:
  have hfac13 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
          (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
            (matMul (matKron (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))) (matId Y.dim))
              (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))) =
      matAdd (matId ((X.dim * Y.dim) * Z.dim))
        (matSmul ⟨8, by decide⟩ (matKron (matKron X.actE (matId Y.dim)) Z.actF)) := by
    have hc1 : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) = matId ((X.dim * Y.dim) * Z.dim) := by
      rw [matCast_comp, matCast_refl]
    have hc2 : matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
        (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm) = matId (X.dim * (Z.dim * Y.dim)) := by
      rw [matCast_comp, matCast_refl]
    have hs1 : matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
        (matKron (matId X.dim) (matSwap Y.dim Z.dim)) = matId (X.dim * (Y.dim * Z.dim)) := by
      rw [← matKron_mul, matId_mul, matSwap_inv, matKron_id]
    rw [matKron_add_left, matKron_id, matKron_smul_left,
        matAdd_mul, matMul_add, matMul_add, matMul_add,
        matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    congr 1
    · rw [matId_mul, ← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)), hc2, matId_mul,
          ← matMul_assoc (matKron (matId X.dim) (matSwap Z.dim Y.dim)), hs1, matId_mul, hc1]
    · congr 1
      rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)),
          matAssoc_kron, matMul_assoc,
          ← matMul_assoc (matCast (Nat.mul_assoc X.dim Z.dim Y.dim)), hc2, matId_mul,
          ← matMul_assoc (matKron (matId X.dim) (matSwap Z.dim Y.dim)),
          ← matKron_mul, matId_mul, matSwap_kron,
          ← matMul_id X.actE, matKron_mul,
          matMul_assoc, ← matMul_assoc (matKron (matId X.dim) (matSwap Z.dim Y.dim)),
          ← matKron_mul, matId_mul, matSwap_inv, matKron_id, matId_mul,
          ← matMul_assoc, matAssoc_kron_symm, matMul_assoc, hc1, matMul_id, matMul_id]
  rw [hfac13]
  -- Move (I + 8 (E ⊗ I) ⊗ F) past R0_{23}:
  have hshift :
      matMul (matAdd (matId ((X.dim * Y.dim) * Z.dim))
          (matSmul ⟨8, by decide⟩ (matKron (matKron X.actE (matId Y.dim)) Z.actF)))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))) =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))
        (matAdd (matId ((X.dim * Y.dim) * Z.dim))
          (matSmul ⟨8, by decide⟩ (matKron (matKron X.actE (matPow Y.actK 2)) Z.actF))) := by
    rw [matAdd_mul, matMul_add, matId_mul, matMul_id, matSmul_mul_left, matSmul_mul_right]
    congr 1; congr 1
    have hEF : matMul (matKron (matId Y.dim) Z.actF) (u4sl2R0 Y Z) =
        matMul (u4sl2R0 Y Z) (matKron (matPow Y.actK 2) Z.actF) := by
      have h1 := u4sl2R0_shift_F_right Y Z
      have h2 := congrArg (fun M => matMul (matKron (matPow Y.actK 2) (matId Z.dim)) M) h1
      rw [← matMul_assoc (matKron (matPow Y.actK 2) (matId Z.dim)) (u4sl2R0 Y Z),
          ← u4sl2R0_commK_left Y Z 2, matMul_assoc, ← matKron_mul, matMul_id, matId_mul,
          ← matMul_assoc (matKron (matPow Y.actK 2) (matId Z.dim)) (matKron (matPow Y.actK 6) Z.actF),
          ← matKron_mul, ← matPow_add, Y.rel_K8, matId_mul] at h2
      exact h2.symm
    calc matMul (matKron (matKron X.actE (matId Y.dim)) Z.actF)
          (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
            (matMul (matKron (matId X.dim) (u4sl2R0 Y Z)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))
        = matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
            (matMul (matKron X.actE (matKron (matId Y.dim) Z.actF))
              (matMul (matKron (matId X.dim) (u4sl2R0 Y Z)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))) := by
            rw [← matMul_assoc, ← matAssoc_kron_symm, matMul_assoc]
      _ = matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
            (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
              (matMul (matKron X.actE (matKron (matPow Y.actK 2) Z.actF)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))) := by
            rw [← matMul_assoc (matKron X.actE _), ← matKron_mul, matMul_id, hEF,
                ← matId_mul X.actE, matKron_mul, matMul_assoc, matId_mul]
      _ = matMul (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
            (matMul (matKron (matId X.dim) (u4sl2R0 Y Z)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))
            (matKron (matKron X.actE (matPow Y.actK 2)) Z.actF) := by
            simp only [matMul_assoc]
            rw [← matAssoc_kron]
  -- Now combine R0_{13} * R0_{23} = R0_{X⊗Y, Z} and multiply the two (I + 8 ...) factors!
  have hR0 : u4sl2R0 (u4sl2Tensor X Y) Z =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (matSwap Z.dim Y.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim))
              (matMul (matKron (u4sl2R0 X Z) (matId Y.dim))
                (matMul (matCast (Nat.mul_assoc X.dim Z.dim Y.dim).symm)
                  (matMul (matKron (matId X.dim) (matSwap Y.dim Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
          (matMul (matKron (matId X.dim) (u4sl2R0 Y Z))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))) := u4sl2R0_hex_left X Y Z
  rw [← matMul_assoc (matAdd _ _), hshift, matMul_assoc (matMul (matCast _) _),
      ← matMul_assoc _ (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matMul (matKron (matId X.dim) (u4sl2R0 Y Z)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))),
      ← hR0]
  apply congrArg (matMul _)
  -- Remaining goal: (I + 8 (E⊗K^2 + I⊗E)⊗F) * cast = (I + 8 (E⊗K^2)⊗F) * cast * (I ⊗ (I + 8 E⊗F))
  have hfac23 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matKron (matId X.dim) (matAdd (matId (Y.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE Z.actF)))) =
      matMul (matAdd (matId ((X.dim * Y.dim) * Z.dim))
          (matSmul ⟨8, by decide⟩ (matKron (matKron (matId X.dim) Y.actE) Z.actF)))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) := by
    rw [matKron_add_right, matKron_id, matKron_smul_right,
        matMul_add, matAdd_mul, matMul_id, matId_mul,
        matSmul_mul_right, matSmul_mul_left, matAssoc_kron_symm]
  rw [hfac23, ← matMul_assoc]
  congr 1
  rw [matAdd_mul, matMul_add, matMul_add, matId_mul, matMul_id,
      matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matId_mul,
      ← matKron_mul, Z.rel_F2, matKron_zero_right, matSmul_matZero, matSmul_matZero, matAdd_zero,
      matAdd_assoc, ← matSmul_add, matAdd_comm (matKron (matKron (matId X.dim) Y.actE) Z.actF),
      ← matKron_add_left]
  rfl

private theorem u4sl2_braid_tensor_right (X Y Z : U4Sl2Mod) :
    u4sl2Comp (u4sl2AssocIso Y Z X).hom
      (u4sl2Comp (u4sl2Braid X (u4sl2Tensor Y Z)).hom (u4sl2AssocIso X Y Z).hom) =
    u4sl2Comp (u4sl2TensorHom (u4sl2Id Y) (u4sl2Braid X Z).hom)
      (u4sl2Comp (u4sl2AssocIso Y X Z).hom (u4sl2TensorHom (u4sl2Braid X Y).hom (u4sl2Id Z))) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2AssocIso, u4sl2Braid, u4sl2TensorHom, u4sl2Id, u4sl2Tensor]
  change matMul (matCast (Nat.mul_assoc Y.dim Z.dim X.dim))
      (matMul (matMul (matSwap X.dim (Y.dim * Z.dim))
          (matMul (u4sl2R0 X (u4sl2Tensor Y Z))
            (matAdd (matId (X.dim * (Y.dim * Z.dim)))
              (matSmul ⟨8, by decide⟩ (matKron X.actE (u4sl2Tensor Y Z).actF)))))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))) =
    matMul (matKron (matId Y.dim) (matMul (matSwap X.dim Z.dim)
        (matMul (u4sl2R0 X Z) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))))
      (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
        (matKron (matMul (matSwap X.dim Y.dim)
          (matMul (u4sl2R0 X Y) (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))))) (matId Z.dim)))
  have hK1 : matKron (matId Y.dim) (matMul (matSwap X.dim Z.dim) (matMul (u4sl2R0 X Z)
        (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))) =
      matMul (matKron (matId Y.dim) (matSwap X.dim Z.dim))
        (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
          (matKron (matId Y.dim) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))) := by
    rw [← matKron_mul, ← matKron_mul, matId_mul, matId_mul]
  have hK2 : matKron (matMul (matSwap X.dim Y.dim) (matMul (u4sl2R0 X Y)
        (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))))) (matId Z.dim) =
      matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
        (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
          (matKron (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))) (matId Z.dim))) := by
    rw [← matKron_mul, ← matKron_mul, matId_mul, matId_mul]
  rw [hK1, hK2]
  have hLHS :
      matMul (matCast (Nat.mul_assoc Y.dim Z.dim X.dim))
        (matMul (matMul (matSwap X.dim (Y.dim * Z.dim))
            (matMul (u4sl2R0 X (u4sl2Tensor Y Z))
              (matAdd (matId (X.dim * (Y.dim * Z.dim)))
                (matSmul ⟨8, by decide⟩ (matKron X.actE (u4sl2Tensor Y Z).actF)))))
          (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))) =
      matMul (matKron (matId Y.dim) (matSwap X.dim Z.dim))
        (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
          (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
              (matMul (u4sl2R0 X (u4sl2Tensor Y Z))
                (matMul (matAdd (matId (X.dim * (Y.dim * Z.dim)))
                    (matSmul ⟨8, by decide⟩ (matKron X.actE (u4sl2Tensor Y Z).actF)))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))))) := by
    have hsw := u4sl2_swap_hex_right_exact X.dim Y.dim Z.dim
    have hcc : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) = matId (X.dim * (Y.dim * Z.dim)) := by
      rw [matCast_comp, matCast_refl]
    calc matMul (matCast (Nat.mul_assoc Y.dim Z.dim X.dim))
          (matMul (matMul (matSwap X.dim (Y.dim * Z.dim))
              (matMul (u4sl2R0 X (u4sl2Tensor Y Z))
                (matAdd (matId (X.dim * (Y.dim * Z.dim)))
                  (matSmul ⟨8, by decide⟩ (matKron X.actE (u4sl2Tensor Y Z).actF)))))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)))
        = matMul (matMul (matCast (Nat.mul_assoc Y.dim Z.dim X.dim))
            (matMul (matSwap X.dim (Y.dim * Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
              (matMul (u4sl2R0 X (u4sl2Tensor Y Z))
                (matMul (matAdd (matId (X.dim * (Y.dim * Z.dim)))
                    (matSmul ⟨8, by decide⟩ (matKron X.actE (u4sl2Tensor Y Z).actF)))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))))) := by
            simp only [matMul_assoc]
            rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm), hcc, matId_mul]
            congr 1; congr 1
            exact matMul_assoc (u4sl2R0 X (u4sl2Tensor Y Z)) _ _
      _ = _ := by rw [hsw]; simp only [matMul_assoc]
  rw [hLHS]
  have hRHS :
      matMul (matKron (matId Y.dim) (matSwap X.dim Z.dim))
        (matMul (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
            (matKron (matId Y.dim) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF)))))
          (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
            (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
              (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
                (matKron (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))) (matId Z.dim)))))) =
      matMul (matKron (matId Y.dim) (matSwap X.dim Z.dim))
        (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
          (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
              (matMul
                (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                  (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
                    (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
                      (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
                        (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                          (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))))
                (matMul
                  (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                    (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
                      (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
                        (matMul (matKron (matId Y.dim) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))
                          (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                            (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                              (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))))
                  (matMul
                    (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                      (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
                        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))
                    (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                      (matKron (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))) (matId Z.dim))))))))) := by
    have hc1 : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) = matId ((X.dim * Y.dim) * Z.dim) := by
      rw [matCast_comp, matCast_refl]
    have hc2 : matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
        (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm) = matId (Y.dim * (X.dim * Z.dim)) := by
      rw [matCast_comp, matCast_refl]
    have hs1 : matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
        (matKron (matSwap Y.dim X.dim) (matId Z.dim)) = matId ((Y.dim * X.dim) * Z.dim) := by
      rw [← matKron_mul, matId_mul, matSwap_inv, matKron_id]
    simp only [matMul_assoc]
    have hinv : ∀ (A : Mat (Y.dim * (X.dim * Z.dim)) ((X.dim * Y.dim) * Z.dim)),
        matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
          (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)
              (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
                (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
                  (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm) A))))) = A := by
      intro A
      rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)),
          hc1, matId_mul,
          ← matMul_assoc (matKron (matSwap X.dim Y.dim) (matId Z.dim)) (matKron (matSwap Y.dim X.dim) (matId Z.dim)),
          hs1, matId_mul,
          ← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim)) (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm),
          hc2, matId_mul]
    symm
    congr 1
    rw [hinv]
    congr 1
    rw [hinv]
    apply congrArg (matMul _); apply congrArg (matMul _)
    rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)),
        hc1, matId_mul]
    apply congrArg (matMul _)
    rw [← matMul_assoc (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)),
        hc1, matId_mul]
  rw [matMul_assoc (matKron (matId Y.dim) (matSwap X.dim Z.dim)), hRHS]
  congr 1; congr 1; congr 1; congr 1
  have hfac13 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
          (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
            (matMul (matKron (matId Y.dim) (matAdd (matId (X.dim * Z.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Z.actF))))
              (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                  (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))) =
      matAdd (matId (X.dim * (Y.dim * Z.dim)))
        (matSmul ⟨8, by decide⟩ (matKron X.actE (matKron (matId Y.dim) Z.actF))) := by
    have hc1 : matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm) = matId (X.dim * (Y.dim * Z.dim)) := by
      rw [matCast_comp, matCast_refl]
    have hc2 : matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
        (matCast (Nat.mul_assoc Y.dim X.dim Z.dim)) = matId ((Y.dim * X.dim) * Z.dim) := by
      rw [matCast_comp, matCast_refl]
    have hs1 : matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
        (matKron (matSwap X.dim Y.dim) (matId Z.dim)) = matId ((X.dim * Y.dim) * Z.dim) := by
      rw [← matKron_mul, matId_mul, matSwap_inv, matKron_id]
    rw [matKron_add_right, matKron_id, matKron_smul_right,
        matAdd_mul, matMul_add, matMul_add, matMul_add,
        matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_mul_right]
    congr 1
    · rw [matId_mul, ← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm), hc2, matId_mul,
          ← matMul_assoc (matKron (matSwap Y.dim X.dim) (matId Z.dim)), hs1, matId_mul, hc1]
    · congr 1
      rw [← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm),
          matAssoc_kron_symm, matMul_assoc,
          ← matMul_assoc (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm), hc2, matId_mul,
          ← matMul_assoc (matKron (matSwap Y.dim X.dim) (matId Z.dim)),
          ← matKron_mul, matId_mul, matSwap_kron,
          ← matMul_id Z.actF, matKron_mul,
          matMul_assoc, ← matMul_assoc (matKron (matSwap Y.dim X.dim) (matId Z.dim)),
          ← matKron_mul, matId_mul, matSwap_inv, matKron_id, matId_mul,
          ← matMul_assoc, matAssoc_kron, matMul_assoc, hc1, matMul_id, matMul_id]
  rw [hfac13]
  have hshift :
      matMul (matAdd (matId (X.dim * (Y.dim * Z.dim)))
          (matSmul ⟨8, by decide⟩ (matKron X.actE (matKron (matId Y.dim) Z.actF))))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))) =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))
        (matAdd (matId (X.dim * (Y.dim * Z.dim)))
          (matSmul ⟨8, by decide⟩ (matKron X.actE (matKron (matPow Y.actK 6) Z.actF)))) := by
    rw [matAdd_mul, matMul_add, matId_mul, matMul_id, matSmul_mul_left, matSmul_mul_right]
    congr 1; congr 1
    have hEF : matMul (matKron X.actE (matId Y.dim)) (u4sl2R0 X Y) =
        matMul (u4sl2R0 X Y) (matKron X.actE (matPow Y.actK 6)) := by
      have h1 := u4sl2R0_shift_E_left X Y
      have h2 := congrArg (fun M => matMul (matKron (matId X.dim) (matPow Y.actK 6)) M) h1
      rw [← matMul_assoc (matKron (matId X.dim) (matPow Y.actK 6)) (u4sl2R0 X Y),
          ← u4sl2R0_commK_right X Y 6, matMul_assoc, ← matKron_mul, matId_mul, matMul_id,
          ← matMul_assoc (matKron (matId X.dim) (matPow Y.actK 6)) (matKron X.actE (matPow Y.actK 2)),
          ← matKron_mul, matId_mul, ← matPow_add, Y.rel_K8] at h2
      exact h2.symm
    calc matMul (matKron X.actE (matKron (matId Y.dim) Z.actF))
          (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
            (matMul (matKron (u4sl2R0 X Y) (matId Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))
        = matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
            (matMul (matKron (matKron X.actE (matId Y.dim)) Z.actF)
              (matMul (matKron (u4sl2R0 X Y) (matId Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))) := by
            rw [← matMul_assoc, ← matAssoc_kron, matMul_assoc]
      _ = matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
            (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
              (matMul (matKron (matKron X.actE (matPow Y.actK 6)) Z.actF) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))) := by
            rw [← matMul_assoc (matKron (matKron X.actE _) _), ← matKron_mul, matMul_id, hEF,
                ← matId_mul Z.actF, matKron_mul, matMul_assoc, matId_mul]
      _ = matMul (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
            (matMul (matKron (u4sl2R0 X Y) (matId Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))
            (matKron X.actE (matKron (matPow Y.actK 6) Z.actF)) := by
            simp only [matMul_assoc]
            rw [← matAssoc_kron_symm]
  have hR0 : u4sl2R0 X (u4sl2Tensor Y Z) =
      matMul
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (matSwap Y.dim X.dim) (matId Z.dim))
            (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim).symm)
              (matMul (matKron (matId Y.dim) (u4sl2R0 X Z))
                (matMul (matCast (Nat.mul_assoc Y.dim X.dim Z.dim))
                  (matMul (matKron (matSwap X.dim Y.dim) (matId Z.dim))
                    (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm)))))))
        (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
          (matMul (matKron (u4sl2R0 X Y) (matId Z.dim))
            (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))) := u4sl2R0_hex_right X Y Z
  rw [← matMul_assoc (matAdd _ _), hshift, matMul_assoc (matMul (matCast _) _),
      ← matMul_assoc _ (matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matMul (matKron (u4sl2R0 X Y) (matId Z.dim)) (matCast (Nat.mul_assoc X.dim Y.dim Z.dim).symm))),
      ← hR0]
  apply congrArg (matMul _)
  have hfac12 :
      matMul (matCast (Nat.mul_assoc X.dim Y.dim Z.dim))
        (matKron (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF))) (matId Z.dim)) =
      matMul (matAdd (matId (X.dim * (Y.dim * Z.dim)))
          (matSmul ⟨8, by decide⟩ (matKron X.actE (matKron Y.actF (matId Z.dim)))))
        (matCast (Nat.mul_assoc X.dim Y.dim Z.dim)) := by
    rw [matKron_add_left, matKron_id, matKron_smul_left,
        matMul_add, matAdd_mul, matMul_id, matId_mul,
        matSmul_mul_right, matSmul_mul_left, matAssoc_kron]
  rw [hfac12, ← matMul_assoc]
  congr 1
  rw [matAdd_mul, matMul_add, matMul_add, matId_mul, matMul_id,
      matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matId_mul,
      ← matKron_mul, X.rel_E2, matKron_zero_left, matSmul_matZero, matSmul_matZero, matAdd_zero,
      matAdd_assoc, ← matSmul_add, ← matKron_add_right]
  rfl

/-! ### Monoidal Coherence, Braiding Naturality, and Duality -/

private theorem u4sl2_assoc_nat {X1 X2 Y1 Y2 Z1 Z2 : U4Sl2Mod}
    (f : U4Sl2Hom X1 X2) (g : U4Sl2Hom Y1 Y2) (h : U4Sl2Hom Z1 Z2) :
    u4sl2Comp (u4sl2AssocIso X2 Y2 Z2).hom (u4sl2TensorHom (u4sl2TensorHom f g) h) =
      u4sl2Comp (u4sl2TensorHom f (u4sl2TensorHom g h)) (u4sl2AssocIso X1 Y1 Z1).hom := by
  apply u4sl2Hom_ext
  exact matAssoc_kron f.mat g.mat h.mat

private theorem u4sl2_leftUnitor_nat {X Y : U4Sl2Mod} (f : U4Sl2Hom X Y) :
    u4sl2Comp (u4sl2LeftUnitor Y).hom (u4sl2TensorHom (u4sl2Id trivMod) f) =
      u4sl2Comp f (u4sl2LeftUnitor X).hom := by
  apply u4sl2Hom_ext
  exact matLeftUnit_kron f.mat

private theorem u4sl2_rightUnitor_nat {X Y : U4Sl2Mod} (f : U4Sl2Hom X Y) :
    u4sl2Comp (u4sl2RightUnitor Y).hom (u4sl2TensorHom f (u4sl2Id trivMod)) =
      u4sl2Comp f (u4sl2RightUnitor X).hom := by
  apply u4sl2Hom_ext
  exact matRightUnit_kron f.mat

private theorem u4sl2_leftUnitor_unit :
    (u4sl2LeftUnitor trivMod).hom = (u4sl2RightUnitor trivMod).hom := by
  apply u4sl2Hom_ext; funext i j; revert i j; decide

private theorem u4sl2_leftUnitor_tensor (X Y : U4Sl2Mod) :
    u4sl2Comp (u4sl2LeftUnitor (u4sl2Tensor X Y)).hom (u4sl2AssocIso trivMod X Y).hom =
      u4sl2TensorHom (u4sl2LeftUnitor X).hom (u4sl2Id Y) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2LeftUnitor, u4sl2AssocIso, u4sl2TensorHom, u4sl2Id, u4sl2Tensor, trivMod]
  rw [matCast_comp]
  funext i j
  unfold matCast matKron matId; dsimp only
  have hL : i.val = j.val ↔ (finDiv i).val = (finDiv j).val ∧ finMod i = finMod j := by
    constructor
    · intro h
      have h1 : (finDiv i).val = (finDiv j).val := by
        unfold finDiv; dsimp only; rw [h]
      have h2 : finMod i = finMod j := by
        apply Fin.ext; unfold finMod; dsimp only; rw [h]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hi := congrArg Fin.val (finPair_div_mod i)
      have hj := congrArg Fin.val (finPair_div_mod j)
      dsimp only [finPair] at hi hj
      rw [← hi, ← hj, h1, congrArg Fin.val h2]
  by_cases hij : i.val = j.val
  · have ⟨h1, h2⟩ := hL.mp hij
    rw [if_pos hij, if_pos h1, if_pos h2, f17Mul_one]
  · rw [if_neg hij]
    by_cases h1 : (finDiv i).val = (finDiv j).val
    · have h2 : finMod i ≠ finMod j := fun h => hij (hL.mpr ⟨h1, h⟩)
      rw [if_pos h1, if_neg h2, f17Mul_zero]
    · rw [if_neg h1, f17Zero_mul]

private theorem u4sl2_braid_nat {X1 X2 Y1 Y2 : U4Sl2Mod}
    (f : U4Sl2Hom X1 X2) (g : U4Sl2Hom Y1 Y2) :
    u4sl2Comp (u4sl2Braid X2 Y2).hom (u4sl2TensorHom f g) =
      u4sl2Comp (u4sl2TensorHom g f) (u4sl2Braid X1 Y1).hom := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2Braid, u4sl2TensorHom, u4sl2Tensor]
  change matMul (matMul (matSwap X2.dim Y2.dim)
      (matMul (u4sl2R0 X2 Y2) (matAdd (matId (X2.dim * Y2.dim)) (matSmul ⟨8, by decide⟩ (matKron X2.actE Y2.actF)))))
      (matKron f.mat g.mat) =
    matMul (matKron g.mat f.mat)
      (matMul (matSwap X1.dim Y1.dim)
        (matMul (u4sl2R0 X1 Y1) (matAdd (matId (X1.dim * Y1.dim)) (matSmul ⟨8, by decide⟩ (matKron X1.actE Y1.actF)))))
  have hfac : matMul (matAdd (matId (X2.dim * Y2.dim)) (matSmul ⟨8, by decide⟩ (matKron X2.actE Y2.actF)))
        (matKron f.mat g.mat) =
      matMul (matKron f.mat g.mat)
        (matAdd (matId (X1.dim * Y1.dim)) (matSmul ⟨8, by decide⟩ (matKron X1.actE Y1.actF))) := by
    rw [matAdd_mul, matMul_add, matId_mul, matMul_id,
        matSmul_mul_left, matSmul_mul_right, ← matKron_mul, ← matKron_mul, f.commE, g.commF]
  rw [matMul_assoc (matSwap X2.dim Y2.dim), matMul_assoc (u4sl2R0 X2 Y2), hfac,
      ← matMul_assoc (u4sl2R0 X2 Y2), u4sl2R0_nat f g,
      matMul_assoc, ← matMul_assoc (matSwap X2.dim Y2.dim), matSwap_kron, matMul_assoc]

private def u4sl2Ev (M : U4Sl2Mod) : U4Sl2Hom (u4sl2Tensor (u4sl2Dual M) M) trivMod where
  mat := u4sl2EvMat M
  commK := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matId_mul]
    funext i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    unfold matMul u4sl2EvMat matKron matTrans
    rw [f17Sum_prod]
    have hcollapse : ∀ a : Fin M.dim,
        f17Sum (fun b : Fin M.dim =>
          f17Mul (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
            (f17Mul (matPow M.actK 7 (finDiv j) (finDiv (finPair a b))) (M.actK (finMod (finPair a b)) (finMod j)))) =
        f17Mul (matPow M.actK 7 (finDiv j) a) (M.actK a (finMod j)) := by
      intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
            (f17Mul (matPow M.actK 7 (finDiv j) (finDiv (finPair a b))) (M.actK (finMod (finPair a b)) (finMod j)))) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (matPow M.actK 7 (finDiv j) a) (M.actK a (finMod j)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17One_mul]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Zero_mul]
      exact h1.trans (f17Sum_single a _)
    rw [f17Sum_congr hcollapse]
    change matMul (matPow M.actK 7) M.actK (finDiv j) (finMod j) =
      if (finDiv j).val = (finMod j).val then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hK8 : matMul (matPow M.actK 7) M.actK = matId M.dim := by
      have h1 : matPow M.actK 8 = matMul (matPow M.actK 7) (matMul (matId M.dim) M.actK) := matPow_add M.actK 7 1
      rw [matId_mul] at h1
      rw [← h1, M.rel_K8]
    rw [hK8]
    unfold matId
    by_cases hEq : (finDiv j).val = (finMod j).val
    · rw [if_pos (Fin.ext hEq), if_pos hEq]
    · rw [if_neg (fun h => hEq (congrArg Fin.val h)), if_neg hEq]
  commE := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matZero_mul, matMul_add]
    funext i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    have hev : ∀ (A B : Mat M.dim M.dim),
        matMul (u4sl2EvMat M) (matKron (matTrans A) B) ⟨0, by decide⟩ j =
          matMul A B (finDiv j) (finMod j) := by
      intro A B
      unfold matMul u4sl2EvMat matKron matTrans
      rw [f17Sum_prod]
      apply f17Sum_congr; intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
            (f17Mul (A (finDiv j) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod j)))) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (A (finDiv j) a) (B a (finMod j)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17One_mul]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Zero_mul]
      exact h1.trans (f17Sum_single a _)
    change f17Add (matMul (u4sl2EvMat M) (matKron (matTrans (matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 6)))) (matPow M.actK 2)) ⟨0, by decide⟩ j)
                  (matMul (u4sl2EvMat M) (matKron (matId M.dim) M.actE) ⟨0, by decide⟩ j) = ⟨0, by decide⟩
    rw [← matTrans_id M.dim, hev, hev, matId_mul, matSmul_mul_left, matMul_assoc, ← matPow_add, M.rel_K8, matMul_id]
    exact f17Add_comm _ _ ▸ f17Add_neg (M.actE (finDiv j) (finMod j))
  commF := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matZero_mul, matMul_add]
    funext i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    have hev : ∀ (A B : Mat M.dim M.dim),
        matMul (u4sl2EvMat M) (matKron (matTrans A) B) ⟨0, by decide⟩ j =
          matMul A B (finDiv j) (finMod j) := by
      intro A B
      unfold matMul u4sl2EvMat matKron matTrans
      rw [f17Sum_prod]
      apply f17Sum_congr; intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
            (f17Mul (A (finDiv j) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod j)))) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (A (finDiv j) a) (B a (finMod j)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17One_mul]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Zero_mul]
      exact h1.trans (f17Sum_single a _)
    have hK76 : matPow (matTrans (matPow M.actK 7)) 6 = matTrans (matPow M.actK 2) := by
      rw [← matTrans_pow, matPow_mul_pow, u4sl2_K_pow_mod8]
    change f17Add (matMul (u4sl2EvMat M) (matKron (matTrans (matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) M.actF))) (matId M.dim)) ⟨0, by decide⟩ j)
                  (matMul (u4sl2EvMat M) (matKron (matPow (matTrans (matPow M.actK 7)) 6) M.actF) ⟨0, by decide⟩ j) = ⟨0, by decide⟩
    rw [hK76, hev, hev, matMul_id]
    exact f17Add_comm _ _ ▸ f17Add_neg (matMul (matPow M.actK 2) M.actF (finDiv j) (finMod j))

private def u4sl2Coev (M : U4Sl2Mod) : U4Sl2Hom trivMod (u4sl2Tensor M (u4sl2Dual M)) where
  mat := u4sl2CoevMat M
  commK := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matMul_id]
    funext i j
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj
    have hcoev : ∀ (A B : Mat M.dim M.dim),
        matMul (matKron A (matTrans B)) (u4sl2CoevMat M) i ⟨0, by decide⟩ =
          matMul A B (finDiv i) (finMod i) := by
      intro A B
      unfold matMul u4sl2CoevMat matKron matTrans
      rw [f17Sum_prod]
      apply f17Sum_congr; intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (f17Mul (A (finDiv i) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod i)))
            (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (A (finDiv i) a) (B a (finMod i)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17Mul_one]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Mul_zero]
      exact h1.trans (f17Sum_single a _)
    rw [hcoev]
    have hK8 : matMul M.actK (matPow M.actK 7) = matId M.dim := by
      have h1 : matPow M.actK 8 = matMul (matMul (matId M.dim) M.actK) (matPow M.actK 7) := matPow_add M.actK 1 7
      rw [matId_mul] at h1
      rw [← h1, M.rel_K8]
    rw [hK8]
    unfold u4sl2CoevMat matId
    by_cases hEq : (finDiv i).val = (finMod i).val
    · rw [if_pos hEq, if_pos (Fin.ext hEq)]
    · rw [if_neg hEq, if_neg (fun h => hEq (congrArg Fin.val h))]
  commE := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matMul_zero, matAdd_mul]
    funext i j
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj
    have hcoev : ∀ (A B : Mat M.dim M.dim),
        matMul (matKron A (matTrans B)) (u4sl2CoevMat M) i ⟨0, by decide⟩ =
          matMul A B (finDiv i) (finMod i) := by
      intro A B
      unfold matMul u4sl2CoevMat matKron matTrans
      rw [f17Sum_prod]
      apply f17Sum_congr; intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (f17Mul (A (finDiv i) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod i)))
            (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (A (finDiv i) a) (B a (finMod i)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17Mul_one]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Mul_zero]
      exact h1.trans (f17Sum_single a _)
    have hK72 : matPow (matTrans (matPow M.actK 7)) 2 = matTrans (matPow M.actK 6) := by
      rw [← matTrans_pow, matPow_mul_pow, u4sl2_K_pow_mod8]
    symm
    change f17Add (matMul (matKron M.actE (matPow (matTrans (matPow M.actK 7)) 2)) (u4sl2CoevMat M) i ⟨0, by decide⟩)
                  (matMul (matKron (matId M.dim) (matTrans (matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 6))))) (u4sl2CoevMat M) i ⟨0, by decide⟩) = ⟨0, by decide⟩
    rw [hK72, hcoev, hcoev, matId_mul]
    exact f17Add_neg (matMul M.actE (matPow M.actK 6) (finDiv i) (finMod i))
  commF := by
    dsimp only [u4sl2Tensor, u4sl2Dual, trivMod]
    rw [matMul_zero, matAdd_mul]
    funext i j
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj
    have hcoev : ∀ (A B : Mat M.dim M.dim),
        matMul (matKron A (matTrans B)) (u4sl2CoevMat M) i ⟨0, by decide⟩ =
          matMul A B (finDiv i) (finMod i) := by
      intro A B
      unfold matMul u4sl2CoevMat matKron matTrans
      rw [f17Sum_prod]
      apply f17Sum_congr; intro a
      have h1 : f17Sum (fun b : Fin M.dim =>
          f17Mul (f17Mul (A (finDiv i) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod i)))
            (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
          f17Sum (fun b : Fin M.dim => if b = a then
            f17Mul (A (finDiv i) a) (B a (finMod i)) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b
        rw [finDiv_finPair, finMod_finPair]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl, f17Mul_one]
        · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          rw [if_neg hne, if_neg hba, f17Mul_zero]
      exact h1.trans (f17Sum_single a _)
    symm
    change f17Add (matMul (matKron M.actF (matId M.dim)) (u4sl2CoevMat M) i ⟨0, by decide⟩)
                  (matMul (matKron (matPow M.actK 6) (matTrans (matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) M.actF)))) (u4sl2CoevMat M) i ⟨0, by decide⟩) = ⟨0, by decide⟩
    rw [← matTrans_id M.dim, hcoev, hcoev, matMul_id, matSmul_mul_right, ← matMul_assoc, ← matPow_add, M.rel_K8, matId_mul]
    exact f17Add_neg (M.actF (finDiv i) (finMod i))

private theorem u4sl2_zigzag_eval (X : U4Sl2Mod) :
    u4sl2Comp (u4sl2RightUnitor X).hom
      (u4sl2Comp (u4sl2TensorHom (u4sl2Id X) (u4sl2Ev X))
        (u4sl2Comp (u4sl2AssocIso X (u4sl2Dual X) X).hom
          (u4sl2Comp (u4sl2TensorHom (u4sl2Coev X) (u4sl2Id X)) (u4sl2LeftUnitor X).inv))) =
      u4sl2Id X := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2RightUnitor, u4sl2TensorHom, u4sl2Id, u4sl2Ev, u4sl2AssocIso,
              u4sl2Coev, u4sl2LeftUnitor, u4sl2Tensor, u4sl2Dual, trivMod]
  funext i j
  rw [matCast_mul_left, ← matMul_assoc, ← matMul_assoc, matCast_mul_right, matMul_assoc]
  have h1 : matMul (matKron (matId X.dim) (u4sl2EvMat X))
      (matMul (matCast (Nat.mul_assoc X.dim X.dim X.dim))
        (matKron (u4sl2CoevMat X) (matId X.dim)))
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩ =
      matId X.dim i j := by
    change f17Sum (fun k : Fin (X.dim * (X.dim * X.dim)) =>
        f17Mul (matKron (matId X.dim) (u4sl2EvMat X)
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩ k)
          (matMul (matCast (Nat.mul_assoc X.dim X.dim X.dim))
            (matKron (u4sl2CoevMat X) (matId X.dim)) k
            ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩)) = matId X.dim i j
    rw [f17Sum_prod]
    have hinner : ∀ a : Fin X.dim,
        f17Sum (fun b : Fin (X.dim * X.dim) =>
          f17Mul (matKron (matId X.dim) (u4sl2EvMat X)
              ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩ (finPair a b))
            (matMul (matCast (Nat.mul_assoc X.dim X.dim X.dim))
              (matKron (u4sl2CoevMat X) (matId X.dim)) (finPair a b)
              ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩)) =
        if a = i then
          f17Sum (fun b : Fin (X.dim * X.dim) =>
            f17Mul (u4sl2EvMat X ⟨0, by decide⟩ b)
              (matKron (u4sl2CoevMat X) (matId X.dim)
                ⟨(finPair i b).val, Nat.lt_of_lt_of_eq (finPair i b).isLt (Nat.mul_assoc X.dim X.dim X.dim).symm⟩
                ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩))
        else ⟨0, by decide⟩ := by
      intro a
      have hd : finDiv (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩ : Fin (X.dim * 1)) = i := by
        apply Fin.ext; unfold finDiv; dsimp only; exact Nat.div_one i.val
      have hm : finMod (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩ : Fin (X.dim * 1)) = ⟨0, by decide⟩ := by
        apply Fin.ext; unfold finMod; dsimp only; exact Nat.mod_one i.val
      by_cases hai : a = i
      · subst hai; rw [if_pos rfl]
        apply f17Sum_congr; intro b
        rw [matCast_mul_left]
        unfold matKron matId
        rw [hd, hm, finDiv_finPair, finMod_finPair, if_pos rfl, f17One_mul]
      · rw [if_neg hai]
        have h0 : f17Sum (fun b : Fin (X.dim * X.dim) =>
            f17Mul (matKron (matId X.dim) (u4sl2EvMat X)
                ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one X.dim).symm⟩ (finPair a b))
              (matMul (matCast (Nat.mul_assoc X.dim X.dim X.dim))
                (matKron (u4sl2CoevMat X) (matId X.dim)) (finPair a b)
                ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩)) =
            f17Sum (fun _ : Fin (X.dim * X.dim) => ⟨0, by decide⟩) := by
          apply f17Sum_congr; intro b
          unfold matKron matId
          rw [hd, finDiv_finPair, if_neg (fun h => hai h.symm), f17Zero_mul, f17Zero_mul]
        exact h0.trans (f17Sum_zero _)
    rw [f17Sum_congr hinner, f17Sum_single i]
    rw [f17Sum_prod]
    have hinner2 : ∀ b1 : Fin X.dim,
        f17Sum (fun b2 : Fin X.dim =>
          f17Mul (u4sl2EvMat X ⟨0, by decide⟩ (finPair b1 b2))
            (matKron (u4sl2CoevMat X) (matId X.dim)
              ⟨(finPair i (finPair b1 b2)).val, Nat.lt_of_lt_of_eq (finPair i (finPair b1 b2)).isLt (Nat.mul_assoc X.dim X.dim X.dim).symm⟩
              ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩)) =
        if b1 = j then (if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩) else ⟨0, by decide⟩ := by
      intro b1
      have h1 : f17Sum (fun b2 : Fin X.dim =>
          f17Mul (u4sl2EvMat X ⟨0, by decide⟩ (finPair b1 b2))
            (matKron (u4sl2CoevMat X) (matId X.dim)
              ⟨(finPair i (finPair b1 b2)).val, Nat.lt_of_lt_of_eq (finPair i (finPair b1 b2)).isLt (Nat.mul_assoc X.dim X.dim X.dim).symm⟩
              ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩)) =
          f17Sum (fun b2 : Fin X.dim => if b2 = b1 then
            (if b1 = j then (if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩) else ⟨0, by decide⟩)
            else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro b2
        unfold u4sl2EvMat
        rw [finDiv_finPair, finMod_finPair]
        by_cases hb : b2 = b1
        · subst hb; rw [if_pos rfl, if_pos rfl, f17One_mul]
          unfold matKron u4sl2CoevMat matId
          have hpos : 0 < X.dim := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
          have hdm1 : finDiv (⟨(finPair i (finPair b2 b2)).val, Nat.lt_of_lt_of_eq (finPair i (finPair b2 b2)).isLt (Nat.mul_assoc X.dim X.dim X.dim).symm⟩ : Fin ((X.dim * X.dim) * X.dim)) = finPair i b2 := by
            apply Fin.ext; unfold finDiv finPair; dsimp only
            have hrew : i.val * (X.dim * X.dim) + (b2.val * X.dim + b2.val) =
                (i.val * X.dim + b2.val) * X.dim + b2.val := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            rw [hrew, Nat.mul_comm _ X.dim, Nat.mul_add_div hpos, Nat.div_eq_of_lt b2.isLt, Nat.add_zero]
          have hdm2 : finMod (⟨(finPair i (finPair b2 b2)).val, Nat.lt_of_lt_of_eq (finPair i (finPair b2 b2)).isLt (Nat.mul_assoc X.dim X.dim X.dim).symm⟩ : Fin ((X.dim * X.dim) * X.dim)) = b2 := by
            apply Fin.ext; unfold finMod finPair; dsimp only
            have hrew : i.val * (X.dim * X.dim) + (b2.val * X.dim + b2.val) =
                (i.val * X.dim + b2.val) * X.dim + b2.val := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            rw [hrew, Nat.mul_comm _ X.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt b2.isLt]
          have hjm : finMod (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul X.dim).symm⟩ : Fin (1 * X.dim)) = j := by
            apply Fin.ext; unfold finMod; dsimp only; exact Nat.mod_eq_of_lt j.isLt
          rw [hdm1, hdm2, hjm, finDiv_finPair, finMod_finPair]
          by_cases hbj : b2 = j
          · subst hbj; rw [if_pos rfl, if_pos rfl, f17Mul_one]
            by_cases hij : i = b2
            · subst hij; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg hij, if_neg (fun h => hij (Fin.ext h))]
          · rw [if_neg hbj, if_neg hbj, f17Mul_zero]
        · rw [if_neg (fun h => hb (Fin.ext h.symm)), if_neg hb, f17Zero_mul]
      exact h1.trans (f17Sum_single b1 _)
    rw [f17Sum_congr hinner2, f17Sum_single j]
    rfl
  exact h1

private theorem u4sl2_zigzag_coeval (X : U4Sl2Mod) :
    u4sl2Comp (u4sl2LeftUnitor (u4sl2Dual X)).hom
      (u4sl2Comp (u4sl2TensorHom (u4sl2Ev X) (u4sl2Id (u4sl2Dual X)))
        (u4sl2Comp (u4sl2AssocIso (u4sl2Dual X) X (u4sl2Dual X)).inv
          (u4sl2Comp (u4sl2TensorHom (u4sl2Id (u4sl2Dual X)) (u4sl2Coev X)) (u4sl2RightUnitor (u4sl2Dual X)).inv))) =
      u4sl2Id (u4sl2Dual X) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2RightUnitor, u4sl2TensorHom, u4sl2Id, u4sl2Ev, u4sl2AssocIso,
              u4sl2Coev, u4sl2LeftUnitor, u4sl2Tensor, u4sl2Dual, trivMod]
  -- Transpose of u4sl2_zigzag_eval!
  have hEvT : matTrans (u4sl2EvMat X) = u4sl2CoevMat X := by
    funext i j; rfl
  have hCoevT : matTrans (u4sl2CoevMat X) = u4sl2EvMat X := by
    funext i j; rfl
  have hz := congrArg matTrans (congrArg U4Sl2Hom.mat (u4sl2_zigzag_eval X))
  dsimp only [u4sl2Comp, u4sl2RightUnitor, u4sl2TensorHom, u4sl2Id, u4sl2Ev, u4sl2AssocIso,
              u4sl2Coev, u4sl2LeftUnitor, u4sl2Tensor, u4sl2Dual, trivMod] at hz
  rw [matTrans_mul, matTrans_mul, matTrans_mul, matTrans_mul,
      matTrans_cast, matTrans_cast, matTrans_cast,
      matTrans_kron, matTrans_kron, matTrans_id, hEvT, hCoevT,
      matMul_assoc, matMul_assoc, matMul_assoc] at hz
  exact hz


/-! ### 16-Dimensional Even Subalgebra `A16` and Ribbon Twist -/

private abbrev A16 := Fin 16 → F17

private def a16Zero : A16 := fun _ => ⟨0, by decide⟩

private def a16Add (x y : A16) : A16 := fun k => f17Add (x k) (y k)

private def a16Smul (c : F17) (x : A16) : A16 := fun k => f17Mul c (x k)

private def a16Idx (a f e : Nat) : Fin 16 :=
  ⟨(a % 4) * 4 + (f % 2) * 2 + (e % 2), by omega⟩

private def a16Basis (a f e : Nat) : A16 :=
  fun k => if k = a16Idx a f e then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def a16MulBasis (i j : Fin 16) : A16 :=
  let a := i.val / 4
  let f := (i.val / 2) % 2
  let e := i.val % 2
  let b := j.val / 4
  let g := (j.val / 2) % 2
  let h := j.val % 2
  let sgn : F17 := if (b * (f + e)) % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩
  if e = 0 ∨ g = 0 then
    if f + g < 2 ∧ e + h < 2 then
      a16Smul sgn (a16Basis (a + b) (f + g) (e + h))
    else
      a16Zero
  else
    let sgnf : F17 := if f = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩
    let t1 : A16 := if f = 0 ∧ h = 0 then a16Smul sgn (a16Basis (a + b) 1 1) else a16Zero
    let t2 : A16 := a16Smul (f17Mul sgn (f17Mul ⟨15, by decide⟩ sgnf)) (a16Basis (a + b + 1) f h)
    let t3 : A16 := a16Smul (f17Mul sgn (f17Mul ⟨2, by decide⟩ sgnf)) (a16Basis (a + b + 3) f h)
    a16Add t1 (a16Add t2 t3)

private def a16Mul (x y : A16) : A16 :=
  fun k => f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
    f17Mul (f17Mul (x i) (y j)) (a16MulBasis i j k)))

private def a16BasisMat (M : U4Sl2Mod) (k : Fin 16) : Mat M.dim M.dim :=
  matMul (matPow M.actK (2 * (k.val / 4)))
    (matMul (matPow M.actF ((k.val / 2) % 2)) (matPow M.actE (k.val % 2)))

private def evalA16 (M : U4Sl2Mod) (x : A16) : Mat M.dim M.dim :=
  fun i j => f17Sum (fun k : Fin 16 => f17Mul (x k) (a16BasisMat M k i j))

private theorem evalA16_zero (M : U4Sl2Mod) : evalA16 M a16Zero = matZero M.dim M.dim := by
  funext i j; unfold evalA16 a16Zero matZero
  have h : f17Sum (fun k : Fin 16 => f17Mul ⟨0, by decide⟩ (a16BasisMat M k i j)) =
      f17Sum (fun _ : Fin 16 => ⟨0, by decide⟩) := by
    apply f17Sum_congr; intro k; exact f17Zero_mul _
  exact h.trans (f17Sum_zero 16)

private theorem evalA16_add (M : U4Sl2Mod) (x y : A16) :
    evalA16 M (a16Add x y) = matAdd (evalA16 M x) (evalA16 M y) := by
  funext i j; unfold evalA16 a16Add matAdd; dsimp only
  rw [← f17Sum_add]; apply f17Sum_congr; intro k; exact f17Add_mul _ _ _

private theorem evalA16_smul (M : U4Sl2Mod) (c : F17) (x : A16) :
    evalA16 M (a16Smul c x) = matSmul c (evalA16 M x) := by
  funext i j; unfold evalA16 a16Smul matSmul; dsimp only
  rw [← f17Sum_mul_left]; apply f17Sum_congr; intro k; exact f17Mul_assoc _ _ _

private theorem evalA16_basis (M : U4Sl2Mod) (a f e : Nat) :
    evalA16 M (a16Basis a f e) = a16BasisMat M (a16Idx a f e) := by
  funext i j; unfold evalA16 a16Basis
  have h : f17Sum (fun k : Fin 16 => f17Mul (if k = a16Idx a f e then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        (a16BasisMat M k i j)) =
      f17Sum (fun k : Fin 16 => if k = a16Idx a f e then a16BasisMat M (a16Idx a f e) i j else ⟨0, by decide⟩) := by
    apply f17Sum_congr; intro k
    by_cases hk : k = a16Idx a f e
    · subst hk; rw [if_pos rfl, if_pos rfl, f17One_mul]
    · rw [if_neg hk, if_neg hk, f17Zero_mul]
  exact h.trans (f17Sum_single (a16Idx a f e) _)

private theorem a16BasisMat_eq (M : U4Sl2Mod) (a f e : Nat) :
    a16BasisMat M (a16Idx a f e) =
      matMul (matPow M.actK (2 * (a % 4)))
        (matMul (matPow M.actF (f % 2)) (matPow M.actE (e % 2))) := by
  unfold a16BasisMat a16Idx
  have h1 : ((a % 4) * 4 + (f % 2) * 2 + e % 2) / 4 = a % 4 := by omega
  have h2 : (((a % 4) * 4 + (f % 2) * 2 + e % 2) / 2) % 2 = f % 2 := by omega
  have h3 : ((a % 4) * 4 + (f % 2) * 2 + e % 2) % 2 = e % 2 := by omega
  dsimp only
  rw [h1, h2, h3]

private theorem u4sl2_K2b_E (M : U4Sl2Mod) (b : Nat) :
    matMul (matPow M.actK (2 * b)) M.actE =
      matSmul (if b % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩)
        (matMul M.actE (matPow M.actK (2 * b))) := by
  rw [u4sl2_K_pow_E]
  have hp : f17Pow ⟨4, by decide⟩ (2 * b) = if b % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩ := by
    induction b with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ, f17Pow_add, ih]
      by_cases ht : t % 2 = 0
      · have h1 : (t + 1) % 2 ≠ 0 := by omega
        rw [if_pos ht, if_neg h1]; decide
      · have h1 : (t + 1) % 2 = 0 := by omega
        rw [if_neg ht, if_pos h1]; decide
  rw [hp]

private theorem u4sl2_K2b_F (M : U4Sl2Mod) (b : Nat) :
    matMul (matPow M.actK (2 * b)) M.actF =
      matSmul (if b % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩)
        (matMul M.actF (matPow M.actK (2 * b))) := by
  rw [u4sl2_K_pow_F]
  have hp : f17Pow ⟨13, by decide⟩ (2 * b) = if b % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩ := by
    induction b with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ, f17Pow_add, ih]
      by_cases ht : t % 2 = 0
      · have h1 : (t + 1) % 2 ≠ 0 := by omega
        rw [if_pos ht, if_neg h1]; decide
      · have h1 : (t + 1) % 2 = 0 := by omega
        rw [if_neg ht, if_pos h1]; decide
  rw [hp]

private theorem matPow_one {n : Nat} (A : Mat n n) : matPow A 1 = A := matId_mul A

private theorem evalA16_mulBasis_aux (M : U4Sl2Mod) (a f e b g h : Nat)
    (hf : f = 0 ∨ f = 1) (he : e = 0 ∨ e = 1) (hg : g = 0 ∨ g = 1) (hh : h = 0 ∨ h = 1) :
    evalA16 M
      (let sgn : F17 := if (b * (f + e)) % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩
       if e = 0 ∨ g = 0 then
         if f + g < 2 ∧ e + h < 2 then a16Smul sgn (a16Basis (a + b) (f + g) (e + h)) else a16Zero
       else
         let sgnf : F17 := if f = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩
         let t1 : A16 := if f = 0 ∧ h = 0 then a16Smul sgn (a16Basis (a + b) 1 1) else a16Zero
         let t2 : A16 := a16Smul (f17Mul sgn (f17Mul ⟨15, by decide⟩ sgnf)) (a16Basis (a + b + 1) f h)
         let t3 : A16 := a16Smul (f17Mul sgn (f17Mul ⟨2, by decide⟩ sgnf)) (a16Basis (a + b + 3) f h)
         a16Add t1 (a16Add t2 t3)) =
    matMul (matMul (matPow M.actK (2 * a)) (matMul (matPow M.actF f) (matPow M.actE e)))
           (matMul (matPow M.actK (2 * b)) (matMul (matPow M.actF g) (matPow M.actE h))) := by
  dsimp only
  have hshift :
      matMul (matMul (matPow M.actF f) (matPow M.actE e)) (matPow M.actK (2 * b)) =
      matSmul (if (b * (f + e)) % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩)
        (matMul (matPow M.actK (2 * b)) (matMul (matPow M.actF f) (matPow M.actE e))) := by
    rcases hf with hf0 | hf1 <;> rcases he with he0 | he1
    · rw [hf0, he0]; dsimp only [matPow]; rw [matId_mul, matId_mul, matMul_id]
      have hz : (b * (0 + 0)) % 2 = 0 := by omega
      rw [if_pos hz, matSmul_one]
    · rw [hf0, he1, matPow_one]; dsimp only [matPow]; rw [matId_mul]
      have h1 := u4sl2_K2b_E M b
      have hb : (b * (0 + 1)) % 2 = b % 2 := by rw [Nat.zero_add, Nat.mul_one]
      rw [hb]
      by_cases hbe : b % 2 = 0
      · rw [if_pos hbe, matSmul_one] at h1 ⊢; exact h1.symm
      · rw [if_neg hbe] at h1 ⊢
        have h2 := congrArg (matSmul ⟨16, by decide⟩) h1
        rw [matSmul_smul] at h2
        have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
        rw [h16, matSmul_one] at h2; exact h2.symm
    · rw [hf1, he0, matPow_one]; dsimp only [matPow]; rw [matMul_id]
      have h1 := u4sl2_K2b_F M b
      have hb : (b * (1 + 0)) % 2 = b % 2 := by rw [Nat.add_zero, Nat.mul_one]
      rw [hb]
      by_cases hbe : b % 2 = 0
      · rw [if_pos hbe, matSmul_one] at h1 ⊢; exact h1.symm
      · rw [if_neg hbe] at h1 ⊢
        have h2 := congrArg (matSmul ⟨16, by decide⟩) h1
        rw [matSmul_smul] at h2
        have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
        rw [h16, matSmul_one] at h2; exact h2.symm
    · rw [hf1, he1, matPow_one, matPow_one]
      have hz : (b * (1 + 1)) % 2 = 0 := by omega
      rw [if_pos hz, matSmul_one]
      have hE := u4sl2_K2b_E M b
      have hF := u4sl2_K2b_F M b
      by_cases hbe : b % 2 = 0
      · rw [if_pos hbe, matSmul_one] at hE hF
        rw [matMul_assoc, ← hE, ← matMul_assoc, ← hF, matMul_assoc]
      · rw [if_neg hbe] at hE hF
        have hE' : matMul M.actE (matPow M.actK (2 * b)) = matSmul ⟨16, by decide⟩ (matMul (matPow M.actK (2 * b)) M.actE) := by
          have h2 := congrArg (matSmul ⟨16, by decide⟩) hE
          rw [matSmul_smul] at h2
          have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
          rw [h16, matSmul_one] at h2; exact h2.symm
        have hF' : matMul M.actF (matPow M.actK (2 * b)) = matSmul ⟨16, by decide⟩ (matMul (matPow M.actK (2 * b)) M.actF) := by
          have h2 := congrArg (matSmul ⟨16, by decide⟩) hF
          rw [matSmul_smul] at h2
          have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
          rw [h16, matSmul_one] at h2; exact h2.symm
        rw [matMul_assoc, hE', matSmul_mul_right, ← matMul_assoc, hF', matSmul_mul_left, matSmul_smul]
        have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
        rw [h16, matSmul_one, matMul_assoc]
  have hKmul : ∀ r, matPow M.actK (2 * r) = matPow M.actK (2 * (r % 4)) := by
    intro r
    rw [u4sl2_K_pow_mod8, u4sl2_K_pow_mod8]
    congr 1; omega
  have hRHS1 :
      matMul (matMul (matPow M.actK (2 * a)) (matMul (matPow M.actF f) (matPow M.actE e)))
             (matMul (matPow M.actK (2 * b)) (matMul (matPow M.actF g) (matPow M.actE h))) =
      matSmul (if (b * (f + e)) % 2 = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩)
        (matMul (matPow M.actK (2 * (a + b)))
          (matMul (matPow M.actF f) (matMul (matMul (matPow M.actE e) (matPow M.actF g)) (matPow M.actE h)))) := by
    rw [matMul_assoc, ← matMul_assoc (matMul (matPow M.actF f) (matPow M.actE e)), hshift,
        matSmul_mul_left, matSmul_mul_right, ← matMul_assoc (matPow M.actK (2 * a)),
        ← matMul_assoc (matPow M.actK (2 * a)) (matPow M.actK (2 * b)),
        ← matPow_add, ← Nat.mul_add]
    simp only [matMul_assoc]
  rw [hRHS1]
  have hEF : matMul M.actE M.actF =
      matAdd (matMul M.actF M.actE)
        (matAdd (matSmul ⟨15, by decide⟩ (matPow M.actK 2))
                (matSmul ⟨2, by decide⟩ (matPow M.actK 6))) := by
    have h1 := M.rel_EF
    rw [matSub_eq, matSub_eq, matSmul_add, matSmul_smul] at h1
    have h1516 : f17Mul ⟨15, by decide⟩ ⟨16, by decide⟩ = ⟨2, by decide⟩ := by decide
    rw [h1516] at h1
    have h2 := congrArg (fun X => matAdd (matMul M.actF M.actE) X) h1
    rw [matAdd_comm (matMul M.actF M.actE) (matAdd (matMul M.actE M.actF) _),
        matAdd_assoc, matAdd_neg_cancel', matAdd_zero] at h2
    exact h2
  rcases he with he0 | he1 <;> rcases hg with hg0 | hg1
  · subst he0; subst hg0
    simp only [true_or, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    have hlt : f < 2 ∧ h < 2 := by omega
    rw [if_pos hlt, evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
    have hf2 : f % 2 = f := by omega
    have hh2 : h % 2 = h := by omega
    rw [hf2, hh2]
    dsimp only [matPow]; rw [matId_mul, matId_mul]
  · subst he0; subst hg1
    simp only [true_or, ↓reduceIte, Nat.zero_add]
    dsimp only [matPow]; rw [matId_mul, matId_mul]
    rcases hf with hf0 | hf1
    · subst hf0; simp only [Nat.zero_add]
      have hlt : 1 < 2 ∧ h < 2 := by omega
      rw [if_pos hlt, evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
      have hh2 : h % 2 = h := by omega
      rw [hh2]; dsimp only [matPow]; rw [matId_mul, matId_mul]
    · subst hf1
      have hlt : ¬(1 + 1 < 2 ∧ h < 2) := by omega
      rw [if_neg hlt, evalA16_zero, matPow_one, ← matMul_assoc M.actF M.actF, M.rel_F2,
          matZero_mul, matMul_zero, matSmul_matZero]
  · subst he1; subst hg0
    simp only [or_true, ↓reduceIte, Nat.add_zero]
    dsimp only [matPow]; rw [matMul_id]
    rcases hh with hh0 | hh1
    · subst hh0; simp only [Nat.add_zero]
      have hlt : f < 2 ∧ 1 < 2 := by omega
      rw [if_pos hlt, evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
      have hf2 : f % 2 = f := by omega
      rw [hf2]; dsimp only [matPow]; rw [matMul_id]
    · subst hh1
      have hlt : ¬(f < 2 ∧ 1 + 1 < 2) := by omega
      rw [if_neg hlt, evalA16_zero, matId_mul, matPow_one, M.rel_E2, matMul_zero, matMul_zero, matSmul_matZero]
  · subst he1; subst hg1
    rw [if_neg (by decide)]
    rw [matPow_one, matPow_one, hEF, matAdd_mul, matAdd_mul, matMul_add, matMul_add,
        matMul_add, matMul_add, matSmul_add, matSmul_add,
        evalA16_add, evalA16_add]
    congr 1
    · rcases hf with hf0 | hf1 <;> rcases hh with hh0 | hh1
      · subst hf0; subst hh0
        rw [if_pos ⟨rfl, rfl⟩, evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
        dsimp only [matPow]; rw [matId_mul, matId_mul, matId_mul, matMul_id]
      · subst hf0; subst hh1
        rw [if_neg (by omega), evalA16_zero, matPow_one, matMul_assoc M.actF M.actE M.actE,
            M.rel_E2, matMul_zero, matMul_zero, matMul_zero, matSmul_matZero]
      · subst hf1; subst hh0
        rw [if_neg (by omega), evalA16_zero, matPow_one,
            ← matMul_assoc M.actF (matMul M.actF M.actE), ← matMul_assoc M.actF M.actF,
            M.rel_F2, matZero_mul, matZero_mul, matMul_zero, matSmul_matZero]
      · subst hf1; subst hh1
        rw [if_neg (by omega), evalA16_zero, matPow_one,
            ← matMul_assoc M.actF (matMul M.actF M.actE), ← matMul_assoc M.actF M.actF,
            M.rel_F2, matZero_mul, matZero_mul, matMul_zero, matSmul_matZero]
    · have hFK : ∀ (k : Nat) (_ : k = 1 ∨ k = 3),
          matMul (matPow M.actF f) (matPow M.actK (2 * k)) =
          matSmul (if f = 0 then ⟨1, by decide⟩ else ⟨16, by decide⟩)
            (matMul (matPow M.actK (2 * k)) (matPow M.actF f)) := by
        intro k hk
        rcases hf with hf0 | hf1
        · rw [hf0, if_pos rfl, matSmul_one]; dsimp only [matPow]; rw [matId_mul, matMul_id]
        · rw [hf1, if_neg (by decide), matPow_one]
          have h1 := u4sl2_K2b_F M k
          have hkodd : k % 2 ≠ 0 := by omega
          rw [if_neg hkodd] at h1
          have h2 := congrArg (matSmul ⟨16, by decide⟩) h1
          rw [matSmul_smul] at h2
          have h16 : f17Mul ⟨16, by decide⟩ ⟨16, by decide⟩ = ⟨1, by decide⟩ := by decide
          rw [h16, matSmul_one] at h2; exact h2.symm
      congr 1
      · rw [evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
        have hf2 : f % 2 = f := by omega
        have hh2 : h % 2 = h := by omega
        rw [hf2, hh2]
        rw [matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_smul,
            ← matMul_assoc (matPow M.actF f) (matPow M.actK 2),
            hFK 1 (Or.inl rfl), matSmul_mul_left, matSmul_mul_right, matSmul_smul,
            ← matMul_assoc (matPow M.actK (2 * (a + b))),
            ← matMul_assoc (matPow M.actK (2 * (a + b))) (matPow M.actK (2 * 1)),
            ← matPow_add, ← Nat.mul_add,
            matMul_assoc (matPow M.actK _), f17Mul_assoc]
      · rw [evalA16_smul, evalA16_basis, a16BasisMat_eq, ← hKmul]
        have hf2 : f % 2 = f := by omega
        have hh2 : h % 2 = h := by omega
        rw [hf2, hh2]
        rw [matSmul_mul_left, matSmul_mul_right, matSmul_mul_right, matSmul_smul,
            ← matMul_assoc (matPow M.actF f) (matPow M.actK 6),
            hFK 3 (Or.inr rfl), matSmul_mul_left, matSmul_mul_right, matSmul_smul,
            ← matMul_assoc (matPow M.actK (2 * (a + b))),
            ← matMul_assoc (matPow M.actK (2 * (a + b))) (matPow M.actK (2 * 3)),
            ← matPow_add, ← Nat.mul_add,
            matMul_assoc (matPow M.actK _), f17Mul_assoc]

private theorem evalA16_mulBasis (M : U4Sl2Mod) (i j : Fin 16) :
    evalA16 M (a16MulBasis i j) = matMul (a16BasisMat M i) (a16BasisMat M j) :=
  evalA16_mulBasis_aux M (i.val / 4) ((i.val / 2) % 2) (i.val % 2)
    (j.val / 4) ((j.val / 2) % 2) (j.val % 2)
    (by omega) (by omega) (by omega) (by omega)

private theorem evalA16_mul (M : U4Sl2Mod) (x y : A16) :
    evalA16 M (a16Mul x y) = matMul (evalA16 M x) (evalA16 M y) := by
  funext u v
  unfold evalA16 a16Mul
  have hL :
      f17Sum (fun k : Fin 16 => f17Mul (f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
        f17Mul (f17Mul (x i) (y j)) (a16MulBasis i j k)))) (a16BasisMat M k u v)) =
      f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
        f17Mul (f17Mul (x i) (y j)) (evalA16 M (a16MulBasis i j) u v))) := by
    have h1 : f17Sum (fun k : Fin 16 => f17Mul (f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
        f17Mul (f17Mul (x i) (y j)) (a16MulBasis i j k)))) (a16BasisMat M k u v)) =
      f17Sum (fun k : Fin 16 => f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
        f17Mul (f17Mul (x i) (y j)) (f17Mul (a16MulBasis i j k) (a16BasisMat M k u v))))) := by
      apply f17Sum_congr; intro k
      rw [← f17Sum_mul_right]
      apply f17Sum_congr; intro i
      rw [← f17Sum_mul_right]
      apply f17Sum_congr; intro j
      exact f17Mul_assoc _ _ _
    rw [h1, f17Sum_swap]
    apply f17Sum_congr; intro i
    rw [f17Sum_swap]
    apply f17Sum_congr; intro j
    rw [f17Sum_mul_left]; rfl
  rw [hL]
  have h2 : f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
      f17Mul (f17Mul (x i) (y j)) (evalA16 M (a16MulBasis i j) u v))) =
    f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
      f17Mul (f17Mul (x i) (y j)) (matMul (a16BasisMat M i) (a16BasisMat M j) u v))) := by
    apply f17Sum_congr; intro i; apply f17Sum_congr; intro j
    rw [evalA16_mulBasis]
  rw [h2]
  unfold matMul
  symm
  have hR : f17Sum (fun t : Fin M.dim =>
      f17Mul (f17Sum (fun i : Fin 16 => f17Mul (x i) (a16BasisMat M i u t)))
             (f17Sum (fun j : Fin 16 => f17Mul (y j) (a16BasisMat M j t v)))) =
    f17Sum (fun t : Fin M.dim => f17Sum (fun i : Fin 16 => f17Sum (fun j : Fin 16 =>
      f17Mul (f17Mul (x i) (y j)) (f17Mul (a16BasisMat M i u t) (a16BasisMat M j t v))))) := by
    apply f17Sum_congr; intro t
    rw [← f17Sum_mul_right]
    apply f17Sum_congr; intro i
    rw [← f17Sum_mul_left]
    apply f17Sum_congr; intro j
    rw [f17Mul_assoc, ← f17Mul_assoc (a16BasisMat M i u t), f17Mul_comm (a16BasisMat M i u t) (y j),
        f17Mul_assoc (y j), ← f17Mul_assoc (x i)]
  rw [hR, f17Sum_swap]
  apply f17Sum_congr; intro i
  rw [f17Sum_swap]
  apply f17Sum_congr; intro j
  rw [f17Sum_mul_left]

/-! ### Concrete `A16` Elements for `theta` and `v` -/

private def a16I : A16 := a16Basis 0 0 0
private def a16K2 : A16 := a16Basis 1 0 0
private def a16K4 : A16 := a16Basis 2 0 0
private def a16K6 : A16 := a16Basis 3 0 0
private def a16E : A16 := a16Basis 0 0 1
private def a16F : A16 := a16Basis 0 1 0
private def a16FE : A16 := a16Basis 0 1 1

private def a16U0inv : A16 :=
  a16Add (a16Add a16I (a16Smul ⟨9, by decide⟩ a16K2))
         (a16Add (a16Smul ⟨16, by decide⟩ a16K4) (a16Smul ⟨9, by decide⟩ a16K6))

private def a16U0invAlt : A16 :=
  a16Add (a16Add a16I (a16Smul ⟨8, by decide⟩ a16K2))
         (a16Add (a16Smul ⟨16, by decide⟩ a16K4) (a16Smul ⟨8, by decide⟩ a16K6))

private def a16ThetaVal : A16 := fun k =>
  match k.val with
  | 0 => ⟨9, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 7 => ⟨13, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨16, by decide⟩
  | 15 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

private def a16VVal : A16 := fun k =>
  match k.val with
  | 0 => ⟨9, by decide⟩
  | 3 => ⟨15, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨13, by decide⟩
  | 15 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

private theorem a16Theta_eq_val :
    a16Add (a16Mul a16K2 a16U0inv) (a16Smul ⟨8, by decide⟩ (a16Mul a16U0invAlt a16FE)) = a16ThetaVal := by
  funext k; revert k; decide

private theorem evalA16_I (M : U4Sl2Mod) : evalA16 M a16I = matId M.dim := by
  unfold a16I; rw [evalA16_basis, a16BasisMat_eq]; dsimp only [matPow]; rw [matId_mul, matId_mul]

private theorem evalA16_K2 (M : U4Sl2Mod) : evalA16 M a16K2 = matPow M.actK 2 := by
  unfold a16K2; rw [evalA16_basis, a16BasisMat_eq]
  change matMul (matPow M.actK 2) (matMul (matId M.dim) (matId M.dim)) = matPow M.actK 2
  rw [matId_mul, matMul_id]

private theorem evalA16_K4 (M : U4Sl2Mod) : evalA16 M a16K4 = matPow M.actK 4 := by
  unfold a16K4; rw [evalA16_basis, a16BasisMat_eq]
  change matMul (matPow M.actK 4) (matMul (matId M.dim) (matId M.dim)) = matPow M.actK 4
  rw [matId_mul, matMul_id]

private theorem evalA16_K6 (M : U4Sl2Mod) : evalA16 M a16K6 = matPow M.actK 6 := by
  unfold a16K6; rw [evalA16_basis, a16BasisMat_eq]
  change matMul (matPow M.actK 6) (matMul (matId M.dim) (matId M.dim)) = matPow M.actK 6
  rw [matId_mul, matMul_id]

private theorem evalA16_E (M : U4Sl2Mod) : evalA16 M a16E = M.actE := by
  unfold a16E; rw [evalA16_basis, a16BasisMat_eq]; dsimp only [matPow]; rw [matId_mul, matId_mul, matId_mul]

private theorem evalA16_F (M : U4Sl2Mod) : evalA16 M a16F = M.actF := by
  unfold a16F; rw [evalA16_basis, a16BasisMat_eq]; dsimp only [matPow]; rw [matId_mul, matMul_id, matId_mul]

private theorem evalA16_FE (M : U4Sl2Mod) : evalA16 M a16FE = matMul M.actF M.actE := by
  unfold a16FE; rw [evalA16_basis, a16BasisMat_eq]; dsimp only [matPow]; rw [matId_mul, matId_mul, matId_mul]

private theorem evalA16_theta (M : U4Sl2Mod) : evalA16 M a16ThetaVal = u4sl2TwistMat M := by
  rw [← a16Theta_eq_val]
  unfold a16U0inv a16U0invAlt u4sl2TwistMat; dsimp only
  rw [evalA16_add, evalA16_mul, evalA16_smul, evalA16_mul,
      evalA16_add, evalA16_add, evalA16_add, evalA16_add, evalA16_add, evalA16_add,
      evalA16_smul, evalA16_smul, evalA16_smul, evalA16_smul, evalA16_smul,
      evalA16_I, evalA16_K2, evalA16_K4, evalA16_K6, evalA16_FE]

private theorem a16Theta_mul_V : a16Mul a16ThetaVal a16VVal = a16I := by
  funext k; revert k; decide

private theorem a16V_mul_Theta : a16Mul a16VVal a16ThetaVal = a16I := by
  funext k; revert k; decide

private theorem a16Theta_commE : a16Mul a16ThetaVal a16E = a16Mul a16E a16ThetaVal := by
  funext k; revert k; decide

private theorem a16Theta_commF : a16Mul a16ThetaVal a16F = a16Mul a16F a16ThetaVal := by
  funext k; revert k; decide

private theorem a16V_commE : a16Mul a16VVal a16E = a16Mul a16E a16VVal := by
  funext k; revert k; decide

private theorem a16V_commF : a16Mul a16VVal a16F = a16Mul a16F a16VVal := by
  funext k; revert k; decide

private theorem u4sl2_K_comm_FE (M : U4Sl2Mod) :
    matMul M.actK (matMul M.actF M.actE) = matMul (matMul M.actF M.actE) M.actK := by
  rw [← matMul_assoc, M.rel_KF, matSmul_mul_left, matMul_assoc, M.rel_KE,
      matSmul_mul_right, matSmul_smul]
  have h134 : f17Mul ⟨13, by decide⟩ ⟨4, by decide⟩ = ⟨1, by decide⟩ := by decide
  rw [h134, matSmul_one, matMul_assoc]

private theorem evalA16_commK_of_even (M : U4Sl2Mod) (x : A16)
    (heven : ∀ k : Fin 16, (k.val / 2) % 2 ≠ k.val % 2 → x k = ⟨0, by decide⟩) :
    matMul (evalA16 M x) M.actK = matMul M.actK (evalA16 M x) := by
  unfold evalA16
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro k
  by_cases hfe : (k.val / 2) % 2 = k.val % 2
  · have hK : matMul (a16BasisMat M k) M.actK = matMul M.actK (a16BasisMat M k) := by
      unfold a16BasisMat
      have hKpow : ∀ r, matMul (matPow M.actK r) M.actK = matMul M.actK (matPow M.actK r) := by
        intro r
        have h1 : matPow M.actK (r + 1) = matMul (matPow M.actK r) (matPow M.actK 1) := matPow_add M.actK r 1
        have h2 : matPow M.actK (1 + r) = matMul (matPow M.actK 1) (matPow M.actK r) := matPow_add M.actK 1 r
        rw [Nat.add_comm 1 r, matPow_one] at h2
        rw [matPow_one] at h1
        rw [← h1, h2]
      have h01 : (k.val / 2) % 2 = 0 ∨ (k.val / 2) % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [← hfe, h0]; dsimp only [matPow]; rw [matId_mul, matMul_id, hKpow]
      · rw [← hfe, h1, matPow_one, matPow_one, matMul_assoc, ← u4sl2_K_comm_FE, ← matMul_assoc, hKpow, matMul_assoc]
    change matMul (matSmul (x k) (a16BasisMat M k)) M.actK i j =
           matMul M.actK (matSmul (x k) (a16BasisMat M k)) i j
    rw [matSmul_mul_left, matSmul_mul_right, hK]
  · rw [heven k hfe]
    change matMul (matSmul ⟨0, by decide⟩ (a16BasisMat M k)) M.actK i j =
           matMul M.actK (matSmul ⟨0, by decide⟩ (a16BasisMat M k)) i j
    rw [matSmul_zero, matZero_mul, matMul_zero]

private def u4sl2Twist (M : U4Sl2Mod) : CatIso U4Sl2Hom u4sl2Id u4sl2Comp M M where
  hom := {
    mat := u4sl2TwistMat M
    commK := by
      rw [← evalA16_theta]
      exact evalA16_commK_of_even M a16ThetaVal (by intro k; revert k; decide)
    commE := by
      rw [← evalA16_theta, ← evalA16_E, ← evalA16_mul, ← evalA16_mul, a16Theta_commE]
    commF := by
      rw [← evalA16_theta, ← evalA16_F, ← evalA16_mul, ← evalA16_mul, a16Theta_commF]
  }
  inv := {
    mat := evalA16 M a16VVal
    commK := evalA16_commK_of_even M a16VVal (by intro k; revert k; decide)
    commE := by
      rw [← evalA16_E, ← evalA16_mul, ← evalA16_mul, a16V_commE]
    commF := by
      rw [← evalA16_F, ← evalA16_mul, ← evalA16_mul, a16V_commF]
  }
  hom_inv := by
    apply u4sl2Hom_ext
    dsimp only [u4sl2Comp, u4sl2Id]
    rw [← evalA16_theta, ← evalA16_mul, a16Theta_mul_V, evalA16_I]
  inv_hom := by
    apply u4sl2Hom_ext
    dsimp only [u4sl2Comp, u4sl2Id]
    rw [← evalA16_theta, ← evalA16_mul, a16V_mul_Theta, evalA16_I]

private theorem u4sl2_twist_nat {X Y : U4Sl2Mod} (f : U4Sl2Hom X Y) :
    u4sl2Comp (u4sl2Twist Y).hom f = u4sl2Comp f (u4sl2Twist X).hom := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2Twist]
  rw [← evalA16_theta, ← evalA16_theta]
  unfold evalA16
  rw [matMul_sum_left, matMul_sum_right]
  funext i j
  apply f17Sum_congr; intro k
  change matMul (matSmul (a16ThetaVal k) (a16BasisMat Y k)) f.mat i j =
         matMul f.mat (matSmul (a16ThetaVal k) (a16BasisMat X k)) i j
  rw [matSmul_mul_left, matSmul_mul_right]
  have hbk : matMul (a16BasisMat Y k) f.mat = matMul f.mat (a16BasisMat X k) := by
    unfold a16BasisMat
    have hE : matMul (matPow Y.actE (k.val % 2)) f.mat = matMul f.mat (matPow X.actE (k.val % 2)) := by
      have h01 : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; dsimp only [matPow]; rw [matId_mul, matMul_id]
      · rw [h1, matPow_one, matPow_one]; exact f.commE.symm
    have hF : matMul (matPow Y.actF ((k.val / 2) % 2)) f.mat = matMul f.mat (matPow X.actF ((k.val / 2) % 2)) := by
      have h01 : (k.val / 2) % 2 = 0 ∨ (k.val / 2) % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; dsimp only [matPow]; rw [matId_mul, matMul_id]
      · rw [h1, matPow_one, matPow_one]; exact f.commF.symm
    rw [matMul_assoc, matMul_assoc, hE, ← matMul_assoc (matPow Y.actF _), hF,
        matMul_assoc f.mat, ← matMul_assoc (matPow Y.actK _) f.mat,
        ← u4sl2_hom_commK_pow f _, matMul_assoc]
  rw [hbk]

private theorem u4sl2_twist_unit : (u4sl2Twist trivMod).hom = u4sl2Id trivMod := by
  apply u4sl2Hom_ext; funext i j; revert i j; decide

/-! ### Dual Compatibility of `u4sl2Twist` via `A16` Antipode -/

private def a16ShiftK2 (a : Nat) (x : A16) : A16 :=
  fun k => x ⟨((k.val / 4 + 4 - a % 4) % 4) * 4 + k.val % 4, by omega⟩

private def a16SF : A16 := a16Smul ⟨16, by decide⟩ (a16Basis 1 1 0)

private def a16SEsFVal : A16 := fun k =>
  match k.val with
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨15, by decide⟩
  | 12 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

private theorem a16SEsF_eq : a16Mul (a16Basis 3 0 1) a16SF = a16SEsFVal := by
  funext k; revert k; decide

private theorem a16SEsF_mul_K2 (b : Fin 4) :
    a16Mul a16SEsFVal (a16Basis b.val 0 0) = a16ShiftK2 b.val a16SEsFVal := by
  funext k; revert b k; decide

private theorem evalA16_sE (M : U4Sl2Mod) :
    evalA16 M (a16Basis 3 0 1) = matSmul ⟨16, by decide⟩ (matMul M.actE (matPow M.actK 6)) := by
  rw [evalA16_basis, a16BasisMat_eq]
  change matMul (matPow M.actK 6) (matMul (matId M.dim) (matMul (matId M.dim) M.actE)) = _
  rw [matId_mul, matId_mul, u4sl2_K6_E]

private theorem evalA16_sF (M : U4Sl2Mod) :
    evalA16 M a16SF = matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) M.actF) := by
  unfold a16SF; rw [evalA16_smul, evalA16_basis, a16BasisMat_eq]
  change matSmul ⟨16, by decide⟩ (matMul (matPow M.actK 2) (matMul (matMul (matId M.dim) M.actF) (matId M.dim))) = _
  rw [matId_mul, matMul_id]

private def a16DualBasis (k : Fin 16) : A16 :=
  let a := k.val / 4
  let f := (k.val / 2) % 2
  let e := k.val % 2
  let b := (4 - a % 4) % 4
  let kPart : A16 := a16Basis b 0 0
  if e = 0 then
    if f = 0 then kPart else a16Mul a16SF kPart
  else
    if f = 0 then a16Mul (a16Basis 3 0 1) kPart
    else a16ShiftK2 b a16SEsFVal

private def a16Dual (x : A16) : A16 :=
  fun j => f17Sum (fun k : Fin 16 => f17Mul (x k) (a16DualBasis k j))

private theorem evalA16_dualBasis (M : U4Sl2Mod) (k : Fin 16) :
    a16BasisMat (u4sl2Dual M) k = matTrans (evalA16 M (a16DualBasis k)) := by
  unfold a16BasisMat a16DualBasis; dsimp only
  have hK : matPow (u4sl2Dual M).actK (2 * (k.val / 4)) =
      matTrans (evalA16 M (a16Basis ((4 - (k.val / 4) % 4) % 4) 0 0)) := by
    rw [evalA16_basis, a16BasisMat_eq]
    change matPow (matTrans (matPow M.actK 7)) (2 * (k.val / 4)) =
           matTrans (matMul (matPow M.actK (2 * ((4 - k.val / 4 % 4) % 4 % 4))) (matMul (matId M.dim) (matId M.dim)))
    rw [matId_mul, matMul_id, ← matTrans_pow, matPow_mul_pow, u4sl2_K_pow_mod8, u4sl2_K_pow_mod8]
    congr 2; omega
  have hF01 : (k.val / 2) % 2 = 0 ∨ (k.val / 2) % 2 = 1 := by omega
  have hE01 : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
  rcases hE01 with he0 | he1 <;> rcases hF01 with hf0 | hf1
  · rw [he0, hf0, if_pos rfl, if_pos rfl, hK]
    dsimp only [matPow, u4sl2Dual]; rw [matId_mul, matMul_id]
  · rw [he0, hf1, if_pos rfl, if_neg (by decide), evalA16_mul, evalA16_sF, matTrans_mul, ← hK, matPow_one]
    dsimp only [matPow, u4sl2Dual]; rw [matMul_id]
  · rw [he1, hf0, if_neg (by decide), if_pos rfl, evalA16_mul, evalA16_sE, matTrans_mul, ← hK, matPow_one]
    change matMul (matPow (u4sl2Dual M).actK (2 * (k.val / 4))) (matMul (matId (u4sl2Dual M).dim) (u4sl2Dual M).actE) = _
    rw [matId_mul]; rfl
  · rw [he1, hf1, if_neg (by decide), if_neg (by decide)]
    have hb : (4 - k.val / 4 % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [← a16SEsF_mul_K2 ⟨(4 - k.val / 4 % 4) % 4, hb⟩, ← a16SEsF_eq,
        evalA16_mul, evalA16_mul, evalA16_sE, evalA16_sF,
        matTrans_mul, matTrans_mul, ← hK, matPow_one, matPow_one]
    rfl

private theorem evalA16_dual (M : U4Sl2Mod) (x : A16) :
    evalA16 (u4sl2Dual M) x = matTrans (evalA16 M (a16Dual x)) := by
  funext i j
  unfold evalA16 a16Dual matTrans
  have hL : f17Sum (fun k : Fin 16 => f17Mul (x k) (a16BasisMat (u4sl2Dual M) k i j)) =
      f17Sum (fun k : Fin 16 => f17Mul (x k) (f17Sum (fun t : Fin 16 => f17Mul (a16DualBasis k t) (a16BasisMat M t j i)))) := by
    apply f17Sum_congr; intro k
    rw [evalA16_dualBasis]; rfl
  rw [hL]
  have h1 : f17Sum (fun k : Fin 16 => f17Mul (x k) (f17Sum (fun t : Fin 16 => f17Mul (a16DualBasis k t) (a16BasisMat M t j i)))) =
      f17Sum (fun k : Fin 16 => f17Sum (fun t : Fin 16 => f17Mul (f17Mul (x k) (a16DualBasis k t)) (a16BasisMat M t j i))) := by
    apply f17Sum_congr; intro k
    rw [← f17Sum_mul_left]
    apply f17Sum_congr; intro t
    exact (f17Mul_assoc _ _ _).symm
  rw [h1, f17Sum_swap]
  apply f17Sum_congr; intro t
  rw [f17Sum_mul_right]

private theorem a16Dual_theta : a16Dual a16ThetaVal = a16ThetaVal := by
  funext j
  have h0 : a16Dual a16ThetaVal j =
      f17Sum (fun k : Fin 16 => if (k.val / 2) % 2 = k.val % 2 then
        f17Mul (a16ThetaVal k) (a16DualBasis k j) else ⟨0, by decide⟩) := by
    unfold a16Dual; apply f17Sum_congr; intro k
    by_cases hfe : (k.val / 2) % 2 = k.val % 2
    · rw [if_pos hfe]
    · rw [if_neg hfe]
      have hz : a16ThetaVal k = ⟨0, by decide⟩ := by
        revert k hfe; decide
      rw [hz, f17Zero_mul]
  rw [h0]
  revert j; decide

private theorem u4sl2_twist_dual (X : U4Sl2Mod) :
    u4sl2Comp (u4sl2Ev X) (u4sl2TensorHom (u4sl2Twist (u4sl2Dual X)).hom (u4sl2Id X)) =
      u4sl2Comp (u4sl2Ev X) (u4sl2TensorHom (u4sl2Id (u4sl2Dual X)) (u4sl2Twist X).hom) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Comp, u4sl2Ev, u4sl2TensorHom, u4sl2Twist, u4sl2Id]
  rw [← evalA16_theta (u4sl2Dual X), evalA16_dual, a16Dual_theta, evalA16_theta]
  funext i j
  dsimp only [u4sl2Tensor, u4sl2Dual, trivMod] at i j ⊢
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi
  have hev : ∀ (A B : Mat X.dim X.dim),
      matMul (u4sl2EvMat X) (matKron (matTrans A) B) ⟨0, by decide⟩ j =
        matMul A B (finDiv j) (finMod j) := by
    intro A B
    unfold matMul u4sl2EvMat matKron matTrans
    rw [f17Sum_prod]
    apply f17Sum_congr; intro a
    have h1 : f17Sum (fun b : Fin X.dim =>
        f17Mul (if (finDiv (finPair a b)).val = (finMod (finPair a b)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
          (f17Mul (A (finDiv j) (finDiv (finPair a b))) (B (finMod (finPair a b)) (finMod j)))) =
        f17Sum (fun b : Fin X.dim => if b = a then
          f17Mul (A (finDiv j) a) (B a (finMod j)) else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro b
      rw [finDiv_finPair, finMod_finPair]
      by_cases hba : b = a
      · subst hba; rw [if_pos rfl, if_pos rfl, f17One_mul]
      · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
        rw [if_neg hne, if_neg hba, f17Zero_mul]
    exact h1.trans (f17Sum_single a _)
  change matMul (u4sl2EvMat X) (matKron (matTrans (u4sl2TwistMat X)) (matId X.dim)) ⟨0, by decide⟩ j =
         matMul (u4sl2EvMat X) (matKron (matId X.dim) (u4sl2TwistMat X)) ⟨0, by decide⟩ j
  rw [hev (u4sl2TwistMat X) (matId X.dim)]
  have hid : matId X.dim = matTrans (matId X.dim) := (matTrans_id X.dim).symm
  rw [hid, hev (matId X.dim) (u4sl2TwistMat X), ← hid, matMul_id, matId_mul]

/-! ### `twist_tensor` via `A16 ⊗ A16` (`A256`) and `R0^2` -/

private abbrev A256 := Fin 16 → Fin 16 → F17

private def a256Add (X Y : A256) : A256 := fun k1 k2 => f17Add (X k1 k2) (Y k1 k2)
private def a256Smul (c : F17) (X : A256) : A256 := fun k1 k2 => f17Mul c (X k1 k2)
private def a256Kron (u v : A16) : A256 := fun k1 k2 => f17Mul (u k1) (v k2)

private def a256ShiftK2 (a b : Nat) (X : A256) : A256 :=
  fun k1 k2 => X ⟨((k1.val / 4 + 4 - a % 4) % 4) * 4 + k1.val % 4, by omega⟩
                 ⟨((k2.val / 4 + 4 - b % 4) % 4) * 4 + k2.val % 4, by omega⟩

private def evalA256 (M N : U4Sl2Mod) (X : A256) : Mat (M.dim * N.dim) (M.dim * N.dim) :=
  fun i j => f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 =>
    f17Mul (X k1 k2) (matKron (a16BasisMat M k1) (a16BasisMat N k2) i j)))

private theorem evalA256_add (M N : U4Sl2Mod) (X Y : A256) :
    evalA256 M N (a256Add X Y) = matAdd (evalA256 M N X) (evalA256 M N Y) := by
  funext i j; unfold evalA256 a256Add matAdd; dsimp only
  rw [← f17Sum_add]
  apply f17Sum_congr; intro k1
  rw [← f17Sum_add]
  apply f17Sum_congr; intro k2
  exact f17Add_mul _ _ _

private theorem evalA256_smul (M N : U4Sl2Mod) (c : F17) (X : A256) :
    evalA256 M N (a256Smul c X) = matSmul c (evalA256 M N X) := by
  funext i j; unfold evalA256 a256Smul matSmul; dsimp only
  rw [← f17Sum_mul_left]
  apply f17Sum_congr; intro k1
  rw [← f17Sum_mul_left]
  apply f17Sum_congr; intro k2
  exact f17Mul_assoc _ _ _

private theorem evalA256_kron (M N : U4Sl2Mod) (u v : A16) :
    evalA256 M N (a256Kron u v) = matKron (evalA16 M u) (evalA16 N v) := by
  funext i j; unfold evalA256 a256Kron matKron evalA16
  rw [← f17Sum_mul_right]
  apply f17Sum_congr; intro k1
  rw [← f17Sum_mul_left]
  apply f17Sum_congr; intro k2
  rw [f17Mul_assoc, ← f17Mul_assoc (v k2), f17Mul_comm (v k2), f17Mul_assoc, ← f17Mul_assoc (u k1)]

private theorem a16BasisMat_mul_K2 (M : U4Sl2Mod) (a : Nat) (k : Fin 16) :
    matMul (matPow M.actK (2 * a)) (a16BasisMat M k) =
      a16BasisMat M ⟨((a + k.val / 4) % 4) * 4 + k.val % 4, by omega⟩ := by
  unfold a16BasisMat
  rw [← matMul_assoc, ← matPow_add, ← Nat.mul_add]
  have h1 : (((a + k.val / 4) % 4) * 4 + k.val % 4) / 4 = (a + k.val / 4) % 4 := by omega
  have h2 : ((((a + k.val / 4) % 4) * 4 + k.val % 4) / 2) % 2 = (k.val / 2) % 2 := by omega
  have h3 : (((a + k.val / 4) % 4) * 4 + k.val % 4) % 2 = k.val % 2 := by omega
  dsimp only
  rw [h1, h2, h3, u4sl2_K_pow_mod8 M (2 * (a + k.val / 4)), u4sl2_K_pow_mod8 M (2 * ((a + k.val / 4) % 4))]
  congr 2; omega

private theorem evalA256_shiftK2 (M N : U4Sl2Mod) (a b : Nat) (X : A256) :
    evalA256 M N (a256ShiftK2 a b X) =
      matMul (matKron (matPow M.actK (2 * a)) (matPow N.actK (2 * b))) (evalA256 M N X) := by
  unfold evalA256 a256ShiftK2
  rw [matMul_sum_right]
  funext i j
  have hinner :
      f17Sum (fun k1 : Fin 16 =>
        matMul (matKron (matPow M.actK (2 * a)) (matPow N.actK (2 * b)))
          (fun u v => f17Sum (fun k2 : Fin 16 => f17Mul (X k1 k2) (matKron (a16BasisMat M k1) (a16BasisMat N k2) u v))) i j) =
      f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 =>
        matMul (matKron (matPow M.actK (2 * a)) (matPow N.actK (2 * b)))
          (fun u v => f17Mul (X k1 k2) (matKron (a16BasisMat M k1) (a16BasisMat N k2) u v)) i j)) := by
    apply f17Sum_congr; intro k1
    rw [matMul_sum_right]
  rw [hinner]
  let e1 : Fin 16 → Fin 16 := fun k => ⟨((a + k.val / 4) % 4) * 4 + k.val % 4, by omega⟩
  let e1Inv : Fin 16 → Fin 16 := fun k => ⟨((k.val / 4 + 4 - a % 4) % 4) * 4 + k.val % 4, by omega⟩
  let e2 : Fin 16 → Fin 16 := fun k => ⟨((b + k.val / 4) % 4) * 4 + k.val % 4, by omega⟩
  let e2Inv : Fin 16 → Fin 16 := fun k => ⟨((k.val / 4 + 4 - b % 4) % 4) * 4 + k.val % 4, by omega⟩
  rw [← f17Sum_fin_bij e1 e1Inv
    (by intro k; apply Fin.ext; dsimp only [e1, e1Inv]; omega)
    (by intro k; apply Fin.ext; dsimp only [e1, e1Inv]; omega)]
  apply f17Sum_congr; intro k1
  rw [← f17Sum_fin_bij e2 e2Inv
    (by intro k; apply Fin.ext; dsimp only [e2, e2Inv]; omega)
    (by intro k; apply Fin.ext; dsimp only [e2, e2Inv]; omega)]
  apply f17Sum_congr; intro k2
  have hk1 : e1Inv (e1 k1) = k1 := by apply Fin.ext; dsimp only [e1, e1Inv]; omega
  have hk2 : e2Inv (e2 k2) = k2 := by apply Fin.ext; dsimp only [e2, e2Inv]; omega
  dsimp only [e1, e2] at hk1 hk2 ⊢
  change f17Mul (X (e1Inv (e1 k1)) (e2Inv (e2 k2))) (matKron (a16BasisMat M (e1 k1)) (a16BasisMat N (e2 k2)) i j) =
         matMul (matKron (matPow M.actK (2 * a)) (matPow N.actK (2 * b)))
           (matSmul (X k1 k2) (matKron (a16BasisMat M k1) (a16BasisMat N k2))) i j
  rw [hk1, hk2, matSmul_mul_right, ← matKron_mul, a16BasisMat_mul_K2, a16BasisMat_mul_K2]; rfl

private theorem u4sl2R0_sq (M N : U4Sl2Mod) :
    matMul (u4sl2R0 M N) (u4sl2R0 M N) =
      fun i j => f17Mul ⟨13, by decide⟩ (f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
        f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
          (matKron (matPow M.actK (2 * a.val)) (matPow N.actK (2 * b.val)) i j)))) := by
  change matMul (matSmul ⟨15, by decide⟩ _) (matSmul ⟨15, by decide⟩ _) = _
  rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul]
  rw [matMul_sum_left]
  funext i j
  have hL1 :
      f17Sum (fun a : Fin 8 =>
        matMul
          (fun u v => f17Sum (fun b : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v)))
          (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val)) (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v)))) i j) =
      f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
        matMul
          (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v))
          (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val)) (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v)))) i j)) := by
    apply f17Sum_congr; intro a
    rw [matMul_sum_left]
  change f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) _ = _
  dsimp only
  rw [hL1]
  -- Expand inner product over (c, d : Fin 8)
  have hmul : ∀ (a b : Fin 8),
      matMul
        (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
          (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v))
        (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
            (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v)))) i j =
      f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) := by
    intro a b
    rw [matMul_sum_right]
    have hR1 :
        f17Sum (fun c : Fin 8 =>
          matMul
            (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
              (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v))
            (fun u v => f17Sum (fun d : Fin 8 =>
              f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
                (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v))) i j) =
        f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
          matMul
            (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
              (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v))
            (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val))
              (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v)) i j)) := by
      apply f17Sum_congr; intro c
      rw [matMul_sum_right]
    dsimp only
    rw [hR1]
    rw [← f17Sum_fin_bij
      (e := fun p : Fin 8 => (⟨(p.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun c : Fin 8 => ⟨(a.val + c.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro p; apply Fin.ext; dsimp only; have hp := p.isLt; have ha := a.isLt; omega)
      (by intro c; apply Fin.ext; dsimp only; have hc := c.isLt; have ha := a.isLt; omega)]
    apply f17Sum_congr; intro p
    rw [← f17Sum_fin_bij
      (e := fun q : Fin 8 => (⟨(q.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (eInv := fun d : Fin 8 => ⟨(b.val + d.val) % 8, Nat.mod_lt _ (by decide)⟩)
      (by intro q; apply Fin.ext; dsimp only; have hq := q.isLt; have hb := b.isLt; omega)
      (by intro d; apply Fin.ext; dsimp only; have hd := d.isLt; have hb := b.isLt; omega)]
    apply f17Sum_congr; intro q
    change matMul (matSmul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val)))
             (matSmul (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8)))
               (matKron (matPow M.actK ((p.val + 8 - a.val) % 8)) (matPow N.actK ((q.val + 8 - b.val) % 8)))) i j = _
    rw [matSmul_mul_left, matSmul_mul_right, matSmul_smul, ← matKron_mul, ← matPow_add, ← matPow_add,
        u4sl2_K_pow_mod8 M (a.val + _), u4sl2_K_pow_mod8 N (b.val + _)]
    have hp : (a.val + (p.val + 8 - a.val) % 8) % 8 = p.val := by have := p.isLt; have := a.isLt; omega
    have hq : (b.val + (q.val + 8 - b.val) % 8) % 8 = q.val := by have := q.isLt; have := b.isLt; omega
    rw [hp, hq]; rfl
  have hmulAll :
      f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
        matMul
          (fun u v => f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val)) (matKron (matPow M.actK a.val) (matPow N.actK b.val) u v))
          (fun u v => f17Sum (fun c : Fin 8 => f17Sum (fun d : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (c.val * d.val)) (matKron (matPow M.actK c.val) (matPow N.actK d.val) u v)))) i j)) =
      f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) :=
    f17Sum_congr (fun a => f17Sum_congr (fun b => hmul a b))
  rw [hmulAll]
  -- Swap sums: (a, b, p, q) -> (p, q, a, b)
  have hswap :
      f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) := by
    have h1 : f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 => f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) =
      f17Sum (fun a : Fin 8 => f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 => f17Sum (fun b : Fin 8 =>
        f17Mul (f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                       (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))))) := by
      apply f17Sum_congr; intro a
      rw [f17Sum_swap]
      apply f17Sum_congr; intro p
      rw [f17Sum_swap]
    rw [h1, f17Sum_swap]
    apply f17Sum_congr; intro p
    rw [f17Sum_swap]
    apply f17Sum_congr; intro q
    rw [← f17Sum_mul_right]
    apply f17Sum_congr; intro a
    rw [← f17Sum_mul_right]
  rw [hswap]
  have hpow9 : ∀ n : Nat, f17Pow ⟨9, by decide⟩ n = f17Pow ⟨9, by decide⟩ (n % 8) := by
    have h8q : ∀ q : Nat, f17Pow ⟨9, by decide⟩ (8 * q) = ⟨1, by decide⟩ := by
      intro q
      induction q with
      | zero => rfl
      | succ k ih =>
        have hm : 8 * (k + 1) = 8 * k + 8 := by omega
        have h8 : f17Pow ⟨9, by decide⟩ 8 = ⟨1, by decide⟩ := by decide
        rw [hm, f17Pow_add, ih, h8, f17One_mul]
    intro n
    have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
    have h1 : f17Pow ⟨9, by decide⟩ n = f17Pow ⟨9, by decide⟩ (8 * (n / 8) + n % 8) :=
      congrArg (f17Pow ⟨9, by decide⟩) hdiv
    rw [h1, f17Pow_add, h8q (n / 8), f17One_mul]
  have hcoeff : ∀ p q : Fin 8,
      f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩)
        (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8)))))) =
      if p.val % 2 = 0 ∧ q.val % 2 = 0 then
        f17Mul ⟨13, by decide⟩ (f17Pow ⟨13, by decide⟩ ((p.val / 2) * (q.val / 2)))
      else ⟨0, by decide⟩ := by
    intro p q
    have hred :
        f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                 (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))) =
        f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ ((a.val * b.val) % 8))
                 (f17Pow ⟨9, by decide⟩ ((((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8)) % 8)))) := by
      apply f17Sum_congr; intro a; apply f17Sum_congr; intro b
      rw [hpow9 (a.val * b.val), hpow9 (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))]
    rw [hred]
    have hfin8 : ∀ r : Fin 8,
        r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ ∨ r = ⟨3, by decide⟩ ∨
        r = ⟨4, by decide⟩ ∨ r = ⟨5, by decide⟩ ∨ r = ⟨6, by decide⟩ ∨ r = ⟨7, by decide⟩ := by
      intro r; rcases r with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    rcases hfin8 p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hfin8 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩) _ = _
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  have hstep1 :
      f17Sum (fun p : Fin 8 => f17Mul (f17Mul ⟨15, by decide⟩ ⟨15, by decide⟩)
        (f17Sum (fun q : Fin 8 => f17Mul
          (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
                   (f17Pow ⟨9, by decide⟩ (((p.val + 8 - a.val) % 8) * ((q.val + 8 - b.val) % 8))))))
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)))) =
      f17Sum (fun p : Fin 8 => f17Sum (fun q : Fin 8 =>
        f17Mul (if p.val % 2 = 0 ∧ q.val % 2 = 0 then
          f17Mul ⟨13, by decide⟩ (f17Pow ⟨13, by decide⟩ ((p.val / 2) * (q.val / 2))) else ⟨0, by decide⟩)
          (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j))) := by
    apply f17Sum_congr; intro p
    rw [← f17Sum_mul_left]
    apply f17Sum_congr; intro q
    rw [← f17Mul_assoc, hcoeff p q]
  rw [hstep1]
  -- Collapse even-indexed Fin 8 sum to Fin 4 sum!
  have hevenSum : ∀ (F : Fin 8 → F17),
      (∀ r : Fin 8, r.val % 2 ≠ 0 → F r = ⟨0, by decide⟩) →
      f17Sum F = f17Sum (fun a : Fin 4 => F ⟨2 * a.val, by omega⟩) := by
    intro F hodd
    have h8 : f17Sum F = f17Add (f17Add (f17Add (f17Add (f17Add (f17Add (f17Add (f17Add ⟨0, by decide⟩ (F ⟨0, by decide⟩)) (F ⟨1, by decide⟩)) (F ⟨2, by decide⟩)) (F ⟨3, by decide⟩)) (F ⟨4, by decide⟩)) (F ⟨5, by decide⟩)) (F ⟨6, by decide⟩)) (F ⟨7, by decide⟩) := rfl
    have h4 : f17Sum (fun a : Fin 4 => F ⟨2 * a.val, by omega⟩) =
        f17Add (f17Add (f17Add (f17Add ⟨0, by decide⟩ (F ⟨0, by decide⟩)) (F ⟨2, by decide⟩)) (F ⟨4, by decide⟩)) (F ⟨6, by decide⟩) := rfl
    rw [h8, h4, hodd ⟨1, by decide⟩ (by decide), hodd ⟨3, by decide⟩ (by decide),
        hodd ⟨5, by decide⟩ (by decide), hodd ⟨7, by decide⟩ (by decide),
        f17Add_zero, f17Add_zero, f17Add_zero, f17Add_zero]
  rw [hevenSum _ (by
    intro p hp
    have h0 : f17Sum (fun q : Fin 8 => f17Mul (if p.val % 2 = 0 ∧ q.val % 2 = 0 then
        f17Mul ⟨13, by decide⟩ (f17Pow ⟨13, by decide⟩ ((p.val / 2) * (q.val / 2))) else ⟨0, by decide⟩)
        (matKron (matPow M.actK p.val) (matPow N.actK q.val) i j)) =
      f17Sum (fun _ : Fin 8 => ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro q; rw [if_neg (fun h => hp h.1), f17Zero_mul]
    exact h0.trans (f17Sum_zero 8))]
  apply f17Sum_congr; intro a
  rw [← f17Sum_mul_left]
  rw [hevenSum _ (by
    intro q hq
    rw [if_neg (fun h => hq h.2), f17Zero_mul])]
  apply f17Sum_congr; intro b
  have hev : (2 * a.val) % 2 = 0 ∧ (2 * b.val) % 2 = 0 := by omega
  have hda : (2 * a.val) / 2 = a.val := by omega
  have hdb : (2 * b.val) / 2 = b.val := by omega
  dsimp only
  rw [if_pos hev, hda, hdb, f17Mul_assoc]

private def a16FK6 : A16 := a16Smul ⟨16, by decide⟩ (a16Basis 3 1 0)
private def a16K2E : A16 := a16Basis 1 0 1

private theorem a16FK6_eq : a16Mul a16F a16K6 = a16FK6 := by funext k; revert k; decide
private theorem a16K2E_eq : a16Mul a16K2 a16E = a16K2E := by funext k; revert k; decide

private def a16EThetaVal : A16 := fun k =>
  match k.val with
  | 1 => ⟨9, by decide⟩ | 5 => ⟨1, by decide⟩ | 9 => ⟨9, by decide⟩ | 13 => ⟨16, by decide⟩ | _ => ⟨0, by decide⟩

private def a16FThetaVal : A16 := fun k =>
  match k.val with
  | 2 => ⟨9, by decide⟩ | 6 => ⟨16, by decide⟩ | 10 => ⟨9, by decide⟩ | 14 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

private def a16FK6ThetaVal : A16 := fun k =>
  match k.val with
  | 2 => ⟨1, by decide⟩ | 6 => ⟨8, by decide⟩ | 10 => ⟨16, by decide⟩ | 14 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩

private def a16K2EThetaVal : A16 := fun k =>
  match k.val with
  | 1 => ⟨16, by decide⟩ | 5 => ⟨9, by decide⟩ | 9 => ⟨1, by decide⟩ | 13 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩

private def a16FK6EThetaVal : A16 := fun k =>
  match k.val with
  | 3 => ⟨1, by decide⟩ | 7 => ⟨8, by decide⟩ | 11 => ⟨16, by decide⟩ | 15 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩

private def a16K2EFThetaVal : A16 := fun k =>
  match k.val with
  | 3 => ⟨16, by decide⟩ | 4 => ⟨4, by decide⟩ | 7 => ⟨9, by decide⟩
  | 11 => ⟨1, by decide⟩ | 12 => ⟨13, by decide⟩ | 15 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩

private theorem a16ETheta_eq : a16Mul a16E a16ThetaVal = a16EThetaVal := by funext k; revert k; decide
private theorem a16FTheta_eq : a16Mul a16F a16ThetaVal = a16FThetaVal := by funext k; revert k; decide
private theorem a16FK6Theta_eq : a16Mul a16FK6 a16ThetaVal = a16FK6ThetaVal := by funext k; revert k; decide
private theorem a16K2ETheta_eq : a16Mul a16K2E a16ThetaVal = a16K2EThetaVal := by funext k; revert k; decide
private theorem a16FK6ETheta_eq : a16Mul a16FK6 a16EThetaVal = a16FK6EThetaVal := by funext k; revert k; decide
private theorem a16K2EFTheta_eq : a16Mul a16K2E a16FThetaVal = a16K2EFThetaVal := by funext k; revert k; decide

private def a256S2 : A256 :=
  a256Add (a256Add (a256Kron a16ThetaVal a16ThetaVal) (a256Smul ⟨8, by decide⟩ (a256Kron a16EThetaVal a16FThetaVal)))
          (a256Add (a256Smul ⟨8, by decide⟩ (a256Kron a16FK6ThetaVal a16K2EThetaVal))
                   (a256Smul ⟨13, by decide⟩ (a256Kron a16FK6EThetaVal a16K2EFThetaVal)))

private def a256ApplyR0Sq (S : A256) : A256 :=
  fun k1 k2 => f17Mul ⟨13, by decide⟩ (f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
    f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val)) (a256ShiftK2 a.val b.val S k1 k2))))

private def a256RHS : A256 := a256ApplyR0Sq a256S2

private def a16K6E : A16 := a16Basis 3 0 1
private def a16FK2 : A16 := a16Smul ⟨16, by decide⟩ (a16Basis 1 1 0)

private theorem a16K6E_eq : a16Mul a16K6 a16E = a16K6E := by funext k; revert k; decide
private theorem a16FK2_eq : a16Mul a16F a16K2 = a16FK2 := by funext k; revert k; decide

private def a256dFE : A256 :=
  a256Add (a256Add (a256Kron a16FE a16K2) (a256Kron a16F a16E))
          (a256Add (a256Kron a16K6E a16FK2) (a256Kron a16K6 a16FE))

private def a256LHS : A256 :=
  a256Add
    (a256Add (a256Add (a256Smul ⟨9, by decide⟩ (a256Kron a16I a16I)) (a256Kron a16K2 a16K2))
             (a256Add (a256Smul ⟨9, by decide⟩ (a256Kron a16K4 a16K4)) (a256Smul ⟨16, by decide⟩ (a256Kron a16K6 a16K6))))
    (a256Smul ⟨8, by decide⟩
      (a256Add (a256Add a256dFE (a256Smul ⟨8, by decide⟩ (a256ShiftK2 1 1 a256dFE)))
               (a256Add (a256Smul ⟨16, by decide⟩ (a256ShiftK2 2 2 a256dFE))
                        (a256Smul ⟨8, by decide⟩ (a256ShiftK2 3 3 a256dFE)))))

private theorem a256LHS_eq_RHS : a256LHS = a256RHS := by
  funext k1 k2; revert k1 k2; decide

private theorem u4sl2_twist_tensor_lhs (X Y : U4Sl2Mod) :
    u4sl2TwistMat (u4sl2Tensor X Y) = evalA256 X Y a256LHS := by
  unfold u4sl2TwistMat a256LHS a256dFE
  dsimp only [u4sl2Tensor]
  simp only [evalA256_add, evalA256_smul, evalA256_shiftK2, evalA256_kron,
      evalA16_I, evalA16_K2, evalA16_K4, evalA16_K6, evalA16_E, evalA16_F, evalA16_FE]
  rw [← a16K6E_eq, ← a16FK2_eq, evalA16_mul, evalA16_mul, evalA16_K6, evalA16_E, evalA16_F, evalA16_K2]
  have hK2 : matPow (matKron X.actK Y.actK) 2 = matKron (matPow X.actK 2) (matPow Y.actK 2) := matKron_pow _ _ 2
  have hK4 : matPow (matKron X.actK Y.actK) 4 = matKron (matPow X.actK 4) (matPow Y.actK 4) := matKron_pow _ _ 4
  have hK6 : matPow (matKron X.actK Y.actK) 6 = matKron (matPow X.actK 6) (matPow Y.actK 6) := matKron_pow _ _ 6
  rw [hK2, hK4, hK6]
  congr 1
  · rw [matMul_add, matMul_add, matMul_add, matMul_id,
        matSmul_mul_right, matSmul_mul_right, matSmul_mul_right,
        ← matKron_mul, ← matKron_mul, ← matKron_mul,
        ← matPow_add, ← matPow_add, ← matPow_add, ← matPow_add, ← matPow_add, ← matPow_add,
        X.rel_K8, Y.rel_K8, matKron_id]
    have hreord : ∀ (A B C D : Mat (X.dim * Y.dim) (X.dim * Y.dim)),
        matAdd (matAdd A B) (matAdd C D) = matAdd (matAdd D A) (matAdd B C) := by
      intro A B C D
      rw [matAdd_comm C D, ← matAdd_assoc (matAdd A B) D C, matAdd_comm (matAdd A B) D,
          ← matAdd_assoc D A B, matAdd_assoc (matAdd D A) B C]
    exact hreord _ _ _ _
  · congr 1
    have hdFE : matMul (matAdd (matKron X.actF (matId Y.dim)) (matKron (matPow X.actK 6) Y.actF))
                       (matAdd (matKron X.actE (matPow Y.actK 2)) (matKron (matId X.dim) Y.actE)) =
        matAdd (matAdd (matKron (matMul X.actF X.actE) (matPow Y.actK 2)) (matKron X.actF Y.actE))
               (matAdd (matKron (matMul (matPow X.actK 6) X.actE) (matMul Y.actF (matPow Y.actK 2)))
                       (matKron (matPow X.actK 6) (matMul Y.actF Y.actE))) := by
      rw [matAdd_mul, matMul_add, matMul_add, ← matKron_mul, ← matKron_mul, ← matKron_mul, ← matKron_mul,
          matId_mul, matMul_id, matId_mul, matMul_id]
    rw [hdFE, matAdd_mul, matAdd_mul, matAdd_mul, matId_mul,
        matSmul_mul_left, matSmul_mul_left, matSmul_mul_left]

private theorem u4sl2_twist_tensor_S2 (X Y : U4Sl2Mod) :
    matMul (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron (matMul X.actF (matPow X.actK 6)) (matMul (matPow Y.actK 2) Y.actE))))
      (matMul (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF)))
              (matKron (u4sl2TwistMat X) (u4sl2TwistMat Y))) =
    evalA256 X Y a256S2 := by
  unfold a256S2
  simp only [evalA256_add, evalA256_smul, evalA256_kron]
  rw [← a16FK6ETheta_eq, ← a16K2EFTheta_eq, ← a16ETheta_eq, ← a16FTheta_eq,
      ← a16FK6Theta_eq, ← a16K2ETheta_eq, ← a16FK6_eq, ← a16K2E_eq]
  simp only [evalA16_mul, evalA16_E, evalA16_F, evalA16_K2, evalA16_K6, evalA16_theta]
  rw [matAdd_mul, matId_mul, matSmul_mul_left,
      matAdd_mul, matId_mul, matSmul_mul_left, matMul_add,
      matSmul_mul_right, matSmul_add, matSmul_smul,
      ← matKron_mul, ← matKron_mul, ← matKron_mul]
  have h88 : f17Mul ⟨8, by decide⟩ ⟨8, by decide⟩ = ⟨13, by decide⟩ := by decide
  rw [h88]

private theorem f17Sum_swap_2_2 {m n p q : Nat} (g : Fin m → Fin n → Fin p → Fin q → F17) :
    f17Sum (fun k1 : Fin m => f17Sum (fun k2 : Fin n => f17Sum (fun a : Fin p => f17Sum (fun b : Fin q => g k1 k2 a b)))) =
    f17Sum (fun a : Fin p => f17Sum (fun b : Fin q => f17Sum (fun k1 : Fin m => f17Sum (fun k2 : Fin n => g k1 k2 a b)))) := by
  have ht : f17Sum (fun k1 : Fin m => f17Sum (fun k2 : Fin n => f17Sum (fun a : Fin p => f17Sum (fun b : Fin q => g k1 k2 a b)))) =
      f17Sum (fun k1 : Fin m => f17Sum (fun a : Fin p => f17Sum (fun b : Fin q => f17Sum (fun k2 : Fin n => g k1 k2 a b)))) := by
    apply f17Sum_congr; intro k1
    rw [f17Sum_swap]
    apply f17Sum_congr; intro a
    rw [f17Sum_swap]
  rw [ht, f17Sum_swap]
  apply f17Sum_congr; intro a
  rw [f17Sum_swap]

private theorem u4sl2_twist_tensor_R0sqEval (X Y : U4Sl2Mod) (S : A256) :
    matMul (matMul (u4sl2R0 X Y) (u4sl2R0 X Y)) (evalA256 X Y S) = evalA256 X Y (a256ApplyR0Sq S) := by
  rw [u4sl2R0_sq X Y]
  change matMul (matSmul ⟨13, by decide⟩ _) (evalA256 X Y S) = _
  rw [matSmul_mul_left, matMul_sum_left]
  funext i j
  have hL2 :
      f17Sum (fun a : Fin 4 =>
        matMul (fun u v => f17Sum (fun b : Fin 4 =>
          f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
            (matKron (matPow X.actK (2 * a.val)) (matPow Y.actK (2 * b.val)) u v)))
          (evalA256 X Y S) i j) =
      f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
        matMul (fun u v => f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
          (matKron (matPow X.actK (2 * a.val)) (matPow Y.actK (2 * b.val)) u v))
          (evalA256 X Y S) i j)) := by
    apply f17Sum_congr; intro a
    rw [matMul_sum_left]
  change f17Mul ⟨13, by decide⟩ _ = _
  dsimp only
  rw [hL2]
  have h1 : f17Mul ⟨13, by decide⟩ (f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
      matMul (fun u v => f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
        (matKron (matPow X.actK (2 * a.val)) (matPow Y.actK (2 * b.val)) u v))
        (evalA256 X Y S) i j))) =
    f17Mul ⟨13, by decide⟩ (f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
      f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
        (evalA256 X Y (a256ShiftK2 a.val b.val S) i j)))) := by
    apply congrArg (f17Mul ⟨13, by decide⟩)
    apply f17Sum_congr; intro a; apply f17Sum_congr; intro b
    rw [evalA256_shiftK2]
    exact congrFun (congrFun (matSmul_mul_left (f17Pow ⟨13, by decide⟩ (a.val * b.val))
      (matKron (matPow X.actK (2 * a.val)) (matPow Y.actK (2 * b.val))) (evalA256 X Y S)) i) j
  rw [h1]
  rw [← f17Sum_mul_left]
  symm
  change f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 =>
      f17Mul (a256ApplyR0Sq S k1 k2) (matKron (a16BasisMat X k1) (a16BasisMat Y k2) i j))) =
    f17Sum (fun a : Fin 4 => f17Mul ⟨13, by decide⟩ (f17Sum (fun b : Fin 4 =>
      f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
        (f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 =>
          f17Mul (a256ShiftK2 a.val b.val S k1 k2) (matKron (a16BasisMat X k1) (a16BasisMat Y k2) i j)))))))
  have hpull :
      f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 =>
        f17Mul (a256ApplyR0Sq S k1 k2)
          (matKron (a16BasisMat X k1) (a16BasisMat Y k2) i j))) =
      f17Sum (fun k1 : Fin 16 => f17Sum (fun k2 : Fin 16 => f17Sum (fun a : Fin 4 => f17Sum (fun b : Fin 4 =>
        f17Mul ⟨13, by decide⟩ (f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
          (f17Mul (a256ShiftK2 a.val b.val S k1 k2)
            (matKron (a16BasisMat X k1) (a16BasisMat Y k2) i j))))))) := by
    apply f17Sum_congr; intro k1; apply f17Sum_congr; intro k2
    unfold a256ApplyR0Sq
    rw [f17Mul_assoc, ← f17Sum_mul_right, ← f17Sum_mul_left]
    apply f17Sum_congr; intro a
    rw [← f17Sum_mul_right, ← f17Sum_mul_left]
    apply f17Sum_congr; intro b
    rw [f17Mul_assoc]
  rw [hpull]
  have hswap2 := f17Sum_swap_2_2 (fun (k1 : Fin 16) (k2 : Fin 16) (a : Fin 4) (b : Fin 4) =>
    f17Mul ⟨13, by decide⟩ (f17Mul (f17Pow ⟨13, by decide⟩ (a.val * b.val))
      (f17Mul (a256ShiftK2 a.val b.val S k1 k2)
        (matKron (a16BasisMat X k1) (a16BasisMat Y k2) i j))))
  rw [hswap2]
  apply f17Sum_congr; intro a
  rw [← f17Sum_mul_left]
  apply f17Sum_congr; intro b
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]
  apply f17Sum_congr; intro k1
  rw [← f17Sum_mul_left, ← f17Sum_mul_left]

private theorem u4sl2_twist_tensor (X Y : U4Sl2Mod) :
    (u4sl2Twist (u4sl2Tensor X Y)).hom =
      u4sl2Comp (u4sl2Braid Y X).hom
        (u4sl2Comp (u4sl2Braid X Y).hom (u4sl2TensorHom (u4sl2Twist X).hom (u4sl2Twist Y).hom)) := by
  apply u4sl2Hom_ext
  dsimp only [u4sl2Twist, u4sl2Comp, u4sl2Braid, u4sl2TensorHom]
  have hRHS :
      matMul (u4sl2BraidMat Y X) (matMul (u4sl2BraidMat X Y) (matKron (u4sl2TwistMat X) (u4sl2TwistMat Y))) =
      evalA256 X Y a256RHS := by
    unfold u4sl2BraidMat u4sl2RMat
    change matMul (matMul (matSwap Y.dim X.dim) (matMul (u4sl2R0 Y X)
        (matAdd (matId (Y.dim * X.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE X.actF)))))
      (matMul (matMul (matSwap X.dim Y.dim) (matMul (u4sl2R0 X Y)
        (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actE Y.actF)))))
        (matKron (u4sl2TwistMat X) (u4sl2TwistMat Y))) = _
    have hswapFE :
        matMul (matSwap Y.dim X.dim)
          (matMul (matAdd (matId (Y.dim * X.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE X.actF)))
                  (matSwap X.dim Y.dim)) =
        matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actF Y.actE)) := by
      rw [matAdd_mul, matId_mul, matMul_add, matSwap_inv,
          matSmul_mul_left, matSmul_mul_right, ← matMul_assoc, matSwap_kron,
          matMul_assoc, matSwap_inv, matMul_id]
    have hR21 :
        matMul (matMul (matSwap Y.dim X.dim) (matMul (u4sl2R0 Y X)
          (matAdd (matId (Y.dim * X.dim)) (matSmul ⟨8, by decide⟩ (matKron Y.actE X.actF)))))
          (matSwap X.dim Y.dim) =
        matMul (u4sl2R0 X Y) (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ (matKron X.actF Y.actE))) := by
      rw [matMul_assoc (matSwap Y.dim X.dim), matMul_assoc (u4sl2R0 Y X),
          ← matMul_assoc (matSwap Y.dim X.dim) (u4sl2R0 Y X),
          u4sl2R0_swap, matMul_assoc (u4sl2R0 X Y), hswapFE]
    have hshiftFE :
        matMul (matKron X.actF Y.actE) (u4sl2R0 X Y) =
          matMul (u4sl2R0 X Y) (matKron (matMul X.actF (matPow X.actK 6)) (matMul (matPow Y.actK 2) Y.actE)) := by
      have hF : matMul (matKron X.actF (matId Y.dim)) (u4sl2R0 X Y) =
          matMul (u4sl2R0 X Y) (matKron X.actF (matPow Y.actK 2)) := by
        have h1 := u4sl2R0_shift_F_left X Y
        have h2 := congrArg (fun M => matMul (matKron (matId X.dim) (matPow Y.actK 2)) M) h1
        rw [← matMul_assoc (matKron (matId X.dim) (matPow Y.actK 2)) (u4sl2R0 X Y),
            ← u4sl2R0_commK_right X Y 2, matMul_assoc, ← matKron_mul, matId_mul, matMul_id,
            ← matMul_assoc (matKron (matId X.dim) (matPow Y.actK 2)) (matKron X.actF (matPow Y.actK 6)),
            ← matKron_mul, matId_mul, ← matPow_add, Y.rel_K8] at h2
        exact h2.symm
      have hE : matMul (matKron (matId X.dim) Y.actE) (u4sl2R0 X Y) =
          matMul (u4sl2R0 X Y) (matKron (matPow X.actK 6) Y.actE) := by
        have h1 := u4sl2R0_shift_E_right X Y
        have h2 := congrArg (fun M => matMul (matKron (matPow X.actK 6) (matId Y.dim)) M) h1
        rw [← matMul_assoc (matKron (matPow X.actK 6) (matId Y.dim)) (u4sl2R0 X Y),
            ← u4sl2R0_commK_left X Y 6, matMul_assoc, ← matKron_mul, matMul_id, matId_mul,
            ← matMul_assoc (matKron (matPow X.actK 6) (matId Y.dim)) (matKron (matPow X.actK 2) Y.actE),
            ← matKron_mul, ← matPow_add, X.rel_K8, matId_mul] at h2
        exact h2.symm
      have hsplit : matKron X.actF Y.actE = matMul (matKron X.actF (matId Y.dim)) (matKron (matId X.dim) Y.actE) := by
        rw [← matKron_mul, matMul_id, matId_mul]
      rw [hsplit, matMul_assoc, hE, ← matMul_assoc, hF, matMul_assoc, ← matKron_mul]
    have hdist : ∀ (B : Mat (X.dim * Y.dim) (X.dim * Y.dim)),
        matAdd (u4sl2R0 X Y) (matSmul ⟨8, by decide⟩ (matMul (u4sl2R0 X Y) B)) =
        matMul (u4sl2R0 X Y) (matAdd (matId (X.dim * Y.dim)) (matSmul ⟨8, by decide⟩ B)) := by
      intro B; rw [matMul_add, matMul_id, matSmul_mul_right]
    rw [← matMul_assoc (matMul (matSwap Y.dim X.dim) _), ← matMul_assoc (matMul (matSwap Y.dim X.dim) _),
        hR21, matMul_assoc (u4sl2R0 X Y), ← matMul_assoc (matAdd _ _) (u4sl2R0 X Y),
        matAdd_mul, matId_mul, matSmul_mul_left, hshiftFE, hdist,
        matMul_assoc (u4sl2R0 X Y) (matAdd _ _),
        ← matMul_assoc (u4sl2R0 X Y) (u4sl2R0 X Y),
        matMul_assoc (matMul (u4sl2R0 X Y) (u4sl2R0 X Y)),
        matMul_assoc (matAdd _ _) (matAdd _ _) (matKron (u4sl2TwistMat X) (u4sl2TwistMat Y)),
        u4sl2_twist_tensor_S2, u4sl2_twist_tensor_R0sqEval X Y a256S2]; rfl
  change u4sl2TwistMat (u4sl2Tensor X Y) =
         matMul (u4sl2BraidMat Y X) (matMul (u4sl2BraidMat X Y) (matKron (u4sl2TwistMat X) (u4sl2TwistMat Y)))
  rw [u4sl2_twist_tensor_lhs, hRHS, a256LHS_eq_RHS]

private def u4sl2RibbonCat : RibbonCat U4Sl2Mod U4Sl2Hom where
  id := u4sl2Id
  comp := u4sl2Comp
  id_comp := fun f => u4sl2Hom_ext (matId_mul f.mat)
  comp_id := fun f => u4sl2Hom_ext (matMul_id f.mat)
  assoc := fun h g f => u4sl2Hom_ext (matMul_assoc h.mat g.mat f.mat)
  unitObj := trivMod
  tensorObj := u4sl2Tensor
  tensorHom := u4sl2TensorHom
  tensor_id := fun X Y => u4sl2Hom_ext (matKron_id X.dim Y.dim)
  tensor_comp := fun g1 f1 g2 f2 => u4sl2Hom_ext (matKron_mul g1.mat f1.mat g2.mat f2.mat)
  assocIso := u4sl2AssocIso
  assoc_nat := u4sl2_assoc_nat
  leftUnitor := u4sl2LeftUnitor
  leftUnitor_nat := u4sl2_leftUnitor_nat
  rightUnitor := u4sl2RightUnitor
  rightUnitor_nat := u4sl2_rightUnitor_nat
  leftUnitor_unit := u4sl2_leftUnitor_unit
  leftUnitor_tensor := u4sl2_leftUnitor_tensor
  braid := u4sl2Braid
  braid_nat := u4sl2_braid_nat
  braid_tensor_left := u4sl2_braid_tensor_left
  braid_tensor_right := u4sl2_braid_tensor_right
  dual := u4sl2Dual
  ev := u4sl2Ev
  coev := u4sl2Coev
  zigzag_eval := u4sl2_zigzag_eval
  zigzag_coeval := u4sl2_zigzag_coeval
  twist := u4sl2Twist
  twist_nat := u4sl2_twist_nat
  twist_unit := u4sl2_twist_unit
  twist_tensor := u4sl2_twist_tensor
  twist_dual := u4sl2_twist_dual

/-! ## Section 5: General Matrix Evaluation Helpers for `u4sl2RibbonCat` -/

private theorem matPow_diag {n : Nat} (w : Fin n → F17) (A : Mat n n)
    (hA : ∀ i j, A i j = if i = j then w i else ⟨0, by decide⟩) :
    ∀ k i j, matPow A k i j = if i = j then f17Pow (w i) k else ⟨0, by decide⟩ := by
  intro k
  induction k with
  | zero =>
    intro i j; unfold matPow matId f17Pow; rfl
  | succ k ih =>
    intro i j
    unfold matPow matMul f17Pow
    have h1 : f17Sum (fun t : Fin n => f17Mul (matPow A k i t) (A t j)) =
        f17Sum (fun t : Fin n => if t = j then f17Mul (matPow A k i j) (w j) else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro t
      rw [hA t j]
      by_cases htj : t = j
      · subst htj; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg htj, if_neg htj, f17Mul_zero]
    rw [h1, f17Sum_single j _, ih i j]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hij, if_neg hij, f17Zero_mul]

private theorem u4sl2R0_diag (M N : U4Sl2Mod) (w1 : Fin M.dim → F17) (w2 : Fin N.dim → F17)
    (hM : ∀ i j, M.actK i j = if i = j then w1 i else ⟨0, by decide⟩)
    (hN : ∀ i j, N.actK i j = if i = j then w2 i else ⟨0, by decide⟩)
    (i j : Fin (M.dim * N.dim)) :
    u4sl2R0 M N i j =
      if i = j then
        f17Mul ⟨15, by decide⟩ (f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
            (f17Mul (f17Pow (w1 (finDiv i)) a.val) (f17Pow (w2 (finMod i)) b.val)))))
      else ⟨0, by decide⟩ := by
  unfold u4sl2R0 matKron
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    apply congrArg (f17Mul ⟨15, by decide⟩)
    apply f17Sum_congr; intro a; apply f17Sum_congr; intro b
    have h1 := matPow_diag w1 M.actK hM a.val (finDiv i) (finDiv i)
    have h2 := matPow_diag w2 N.actK hN b.val (finMod i) (finMod i)
    rw [if_pos rfl] at h1 h2
    rw [h1, h2]
  · rw [if_neg hij]
    have hneq : finDiv i ≠ finDiv j ∨ finMod i ≠ finMod j := by
      by_cases h1 : finDiv i = finDiv j
      · right; intro h2
        apply hij
        rw [← finPair_div_mod i, ← finPair_div_mod j, h1, h2]
      · exact Or.inl h1
    have hzero : f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
        f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
          (f17Mul (matPow M.actK a.val (finDiv i) (finDiv j)) (matPow N.actK b.val (finMod i) (finMod j))))) =
        ⟨0, by decide⟩ := by
      have hz1 : f17Sum (fun a : Fin 8 => f17Sum (fun b : Fin 8 =>
          f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
            (f17Mul (matPow M.actK a.val (finDiv i) (finDiv j)) (matPow N.actK b.val (finMod i) (finMod j))))) =
        f17Sum (fun _ : Fin 8 => ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro a
        have hz2 : f17Sum (fun b : Fin 8 =>
            f17Mul (f17Pow ⟨9, by decide⟩ (a.val * b.val))
              (f17Mul (matPow M.actK a.val (finDiv i) (finDiv j)) (matPow N.actK b.val (finMod i) (finMod j)))) =
          f17Sum (fun _ : Fin 8 => ⟨0, by decide⟩) := by
          apply f17Sum_congr; intro b
          have h1 := matPow_diag w1 M.actK hM a.val (finDiv i) (finDiv j)
          have h2 := matPow_diag w2 N.actK hN b.val (finMod i) (finMod j)
          rcases hneq with hne | hne
          · rw [if_neg hne] at h1; rw [h1, f17Zero_mul, f17Mul_zero]
          · rw [if_neg hne] at h2; rw [h2, f17Mul_zero, f17Mul_zero]
        exact hz2.trans (f17Sum_zero 8)
      exact hz1.trans (f17Sum_zero 8)
    rw [hzero, f17Mul_zero]

private theorem scalarAct_mat_raw {n : Nat} (s : Mat 1 1) :
    matMul (matCast (Nat.one_mul n))
      (matMul (matKron s (matId n)) (matCast (Nat.one_mul n).symm)) =
    matSmul (s ⟨0, by decide⟩ ⟨0, by decide⟩) (matId n) := by
  funext i j
  unfold matMul matCast matKron matSmul matId
  have h1 : f17Sum (fun t : Fin (1 * n) =>
      f17Mul (if i.val = t.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        (f17Sum (fun u : Fin (1 * n) =>
          f17Mul (f17Mul (s (finDiv t) (finDiv u)) (if finMod t = finMod u then ⟨1, by decide⟩ else ⟨0, by decide⟩))
            (if u.val = j.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)))) =
      f17Sum (fun t : Fin (1 * n) => if t = (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n)) then
        f17Sum (fun u : Fin (1 * n) =>
          f17Mul (f17Mul (s (finDiv (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n))) (finDiv u))
            (if finMod (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n)) = finMod u then ⟨1, by decide⟩ else ⟨0, by decide⟩))
            (if u.val = j.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) else ⟨0, by decide⟩) := by
    apply f17Sum_congr; intro t
    by_cases ht : t = (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n))
    · subst ht; rw [if_pos rfl, if_pos rfl, f17One_mul]
    · have hne : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      rw [if_neg hne, if_neg ht, f17Zero_mul]
  rw [h1, f17Sum_single (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n)) _]
  have h2 : f17Sum (fun u : Fin (1 * n) =>
      f17Mul (f17Mul (s (finDiv (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n))) (finDiv u))
        (if finMod (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n)) = finMod u then ⟨1, by decide⟩ else ⟨0, by decide⟩))
        (if u.val = j.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
      f17Sum (fun u : Fin (1 * n) => if u = (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * n)) then
        f17Mul (s (finDiv (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n))) (finDiv (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * n))))
          (if finMod (⟨i.val, by have := i.isLt; omega⟩ : Fin (1 * n)) = finMod (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * n)) then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        else ⟨0, by decide⟩) := by
    apply f17Sum_congr; intro u
    by_cases hu : u = (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * n))
    · subst hu; rw [if_pos rfl, if_pos rfl, f17Mul_one]
    · have hne : u.val ≠ j.val := fun h => hu (Fin.ext h)
      rw [if_neg hne, if_neg hu, f17Mul_zero]
  rw [h2, f17Sum_single (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * n)) _]
  have hdi : finDiv (m := 1) (n := n) ⟨i.val, by have := i.isLt; omega⟩ = ⟨0, by decide⟩ := by
    apply Fin.ext; unfold finDiv; dsimp only; exact Nat.div_eq_of_lt i.isLt
  have hdj : finDiv (m := 1) (n := n) ⟨j.val, by have := j.isLt; omega⟩ = ⟨0, by decide⟩ := by
    apply Fin.ext; unfold finDiv; dsimp only; exact Nat.div_eq_of_lt j.isLt
  have hmi : finMod (m := 1) (n := n) ⟨i.val, by have := i.isLt; omega⟩ = i := by
    apply Fin.ext; unfold finMod; dsimp only; exact Nat.mod_eq_of_lt i.isLt
  have hmj : finMod (m := 1) (n := n) ⟨j.val, by have := j.isLt; omega⟩ = j := by
    apply Fin.ext; unfold finMod; dsimp only; exact Nat.mod_eq_of_lt j.isLt
  rw [hdi, hdj, hmi, hmj]

private theorem u4sl2_scalarAct_mat (M : U4Sl2Mod)
    (s : U4Sl2Hom u4sl2RibbonCat.unitObj u4sl2RibbonCat.unitObj) :
    (scalarAct u4sl2RibbonCat M s (u4sl2RibbonCat.id M)).mat =
      matSmul (s.mat ⟨0, by decide⟩ ⟨0, by decide⟩) (matId M.dim) :=
  scalarAct_mat_raw s.mat

private theorem qtr_mat_raw {n : Nat} (F : Mat n n) (R : Mat 1 (n * n)) :
    matMul R (matMul (matKron F (matId n)) (fun (k : Fin (n * n)) (_ : Fin 1) => if (finDiv k).val = (finMod k).val then ⟨1, by decide⟩ else ⟨0, by decide⟩))
      ⟨0, by decide⟩ ⟨0, by decide⟩ =
      f17Sum (fun a : Fin n => f17Sum (fun b : Fin n =>
        f17Mul (R ⟨0, by decide⟩ (finPair a b)) (F a b))) := by
  have hinner : ∀ (k : Fin (n * n)),
      matMul (matKron F (matId n))
        (fun t (_ : Fin 1) => if (finDiv t).val = (finMod t).val then ⟨1, by decide⟩ else ⟨0, by decide⟩) k ⟨0, by decide⟩ =
        F (finDiv k) (finMod k) := by
    intro k
    unfold matMul matKron matId
    rw [f17Sum_prod]
    have h1 : f17Sum (fun c : Fin n => f17Sum (fun d : Fin n =>
        f17Mul (f17Mul (F (finDiv k) (finDiv (finPair c d)))
          (if finMod k = finMod (finPair c d) then ⟨1, by decide⟩ else ⟨0, by decide⟩))
          (if (finDiv (finPair c d)).val = (finMod (finPair c d)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩))) =
      f17Sum (fun c : Fin n => if c = finMod k then F (finDiv k) (finMod k) else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro c
      have h2 : f17Sum (fun d : Fin n =>
          f17Mul (f17Mul (F (finDiv k) (finDiv (finPair c d)))
            (if finMod k = finMod (finPair c d) then ⟨1, by decide⟩ else ⟨0, by decide⟩))
            (if (finDiv (finPair c d)).val = (finMod (finPair c d)).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
        f17Sum (fun d : Fin n => if d = c then
          (if c = finMod k then F (finDiv k) (finMod k) else ⟨0, by decide⟩) else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro d
        rw [finDiv_finPair, finMod_finPair]
        by_cases hdc : d = c
        · subst hdc; rw [if_pos rfl, if_pos rfl, f17Mul_one]
          by_cases hck : d = finMod k
          · subst hck; rw [if_pos rfl, if_pos rfl, f17Mul_one]
          · have hne : finMod k ≠ d := fun h => hck h.symm
            rw [if_neg hne, if_neg hck, f17Mul_zero]
        · have hne : c.val ≠ d.val := fun h => hdc (Fin.ext h.symm)
          rw [if_neg hne, if_neg hdc, f17Mul_zero]
      exact h2.trans (f17Sum_single c _)
    exact h1.trans (f17Sum_single (finMod k) _)
  change f17Sum (fun k : Fin (n * n) =>
      f17Mul (R ⟨0, by decide⟩ k)
        (matMul (matKron F (matId n))
          (fun (t : Fin (n * n)) (_ : Fin 1) => if (finDiv t).val = (finMod t).val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
          k ⟨0, by decide⟩)) = _
  rw [f17Sum_prod]
  apply f17Sum_congr; intro a; apply f17Sum_congr; intro b
  rw [hinner (finPair a b), finDiv_finPair, finMod_finPair]

private theorem u4sl2_qtr_mat (M : U4Sl2Mod) (f : U4Sl2Hom M M) (R : Mat 1 (M.dim * M.dim))
    (hR : (rightEv u4sl2RibbonCat M).mat = R) :
    (qtr u4sl2RibbonCat M f).mat ⟨0, by decide⟩ ⟨0, by decide⟩ =
      f17Sum (fun a : Fin M.dim => f17Sum (fun b : Fin M.dim =>
        f17Mul (R ⟨0, by decide⟩ (finPair a b)) (f.mat a b))) := by
  calc (qtr u4sl2RibbonCat M f).mat ⟨0, by decide⟩ ⟨0, by decide⟩
      = f17Sum (fun a : Fin M.dim => f17Sum (fun b : Fin M.dim =>
          f17Mul ((rightEv u4sl2RibbonCat M).mat ⟨0, by decide⟩ (finPair a b)) (f.mat a b))) :=
        qtr_mat_raw f.mat (rightEv u4sl2RibbonCat M).mat
    _ = f17Sum (fun a : Fin M.dim => f17Sum (fun b : Fin M.dim =>
          f17Mul (R ⟨0, by decide⟩ (finPair a b)) (f.mat a b))) := by
      apply f17Sum_congr; intro a; apply f17Sum_congr; intro b; rw [hR]; rfl

private theorem ptrRight_mat_raw {m n : Nat} (F : Mat (m * n) (m * n)) (R : Mat 1 (n * n))
    (a b : Fin m) :
    matMul (matCast (Nat.mul_one m))
      (matMul (matKron (matId m) R)
        (matMul (matCast (Nat.mul_assoc m n n))
          (matMul (matKron F (matId n))
            (matMul (matCast (Nat.mul_assoc m n n).symm)
              (matMul (matKron (matId m) (fun (k : Fin (n * n)) (_ : Fin 1) =>
                if (finDiv k).val = (finMod k).val then ⟨1, by decide⟩ else ⟨0, by decide⟩))
                (matCast (Nat.mul_one m).symm)))))) a b =
      f17Sum (fun c : Fin n => f17Sum (fun d : Fin n =>
        f17Mul (R ⟨0, by decide⟩ (finPair c d)) (F (finPair a c) (finPair b d)))) := by
  let coeM : Mat (n * n) 1 := fun k _ => if (finDiv k).val = (finMod k).val then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hRU_hom : ∀ (A : Mat (m * 1) m) (x y : Fin m),
      matMul (matCast (Nat.mul_one m)) A x y = A ⟨x.val, by have := x.isLt; omega⟩ y := by
    intro A x y; unfold matMul matCast
    let x' : Fin (m * 1) := ⟨x.val, by have := x.isLt; omega⟩
    have h1 : f17Sum (fun t : Fin (m * 1) => f17Mul (if x.val = t.val then ⟨1, by decide⟩ else ⟨0, by decide⟩) (A t y)) =
        f17Sum (fun t : Fin (m * 1) => if t = x' then A x' y else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro t
      by_cases ht : t = x'
      · subst ht; rw [if_pos rfl, if_pos rfl, f17One_mul]
      · have hne : x.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        rw [if_neg hne, if_neg ht, f17Zero_mul]
    exact h1.trans (f17Sum_single x' (A x' y))
  have hRU_inv : ∀ (A : Mat (m * 1) (m * 1)) (x : Fin (m * 1)) (y : Fin m),
      matMul A (matCast (Nat.mul_one m).symm) x y = A x ⟨y.val, by have := y.isLt; omega⟩ := by
    intro A x y; unfold matMul matCast
    let y' : Fin (m * 1) := ⟨y.val, by have := y.isLt; omega⟩
    have h1 : f17Sum (fun t : Fin (m * 1) => f17Mul (A x t) (if t.val = y.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
        f17Sum (fun t : Fin (m * 1) => if t = y' then A x y' else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro t
      by_cases ht : t = y'
      · subst ht; rw [if_pos rfl, if_pos rfl, f17Mul_one]
      · have hne : t.val ≠ y.val := fun h => ht (Fin.ext h)
        rw [if_neg hne, if_neg ht, f17Mul_zero]
    exact h1.trans (f17Sum_single y' (A x y'))
  have hAssoc_hom : ∀ (A : Mat ((m * n) * n) (m * 1)) (x : Fin (m * (n * n))) (y : Fin (m * 1)),
      matMul (matCast (Nat.mul_assoc m n n)) A x y =
        A ⟨x.val, by have := x.isLt; rw [Nat.mul_assoc]; exact this⟩ y := by
    intro A x y; unfold matMul matCast
    let x' : Fin ((m * n) * n) := ⟨x.val, by have := x.isLt; rw [Nat.mul_assoc]; exact this⟩
    have h1 : f17Sum (fun t : Fin ((m * n) * n) =>
        f17Mul (if x.val = t.val then ⟨1, by decide⟩ else ⟨0, by decide⟩) (A t y)) =
      f17Sum (fun t : Fin ((m * n) * n) => if t = x' then A x' y else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro t
      by_cases ht : t = x'
      · subst ht; rw [if_pos rfl, if_pos rfl, f17One_mul]
      · have hne : x.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        rw [if_neg hne, if_neg ht, f17Zero_mul]
    exact h1.trans (f17Sum_single x' (A x' y))
  have hAssoc_inv : ∀ (A : Mat (m * (n * n)) (m * 1)) (x : Fin ((m * n) * n)) (y : Fin (m * 1)),
      matMul (matCast (Nat.mul_assoc m n n).symm) A x y =
        A ⟨x.val, by have := x.isLt; rw [← Nat.mul_assoc]; exact this⟩ y := by
    intro A x y; unfold matMul matCast
    let x' : Fin (m * (n * n)) := ⟨x.val, by have := x.isLt; rw [← Nat.mul_assoc]; exact this⟩
    have h1 : f17Sum (fun t : Fin (m * (n * n)) =>
        f17Mul (if x.val = t.val then ⟨1, by decide⟩ else ⟨0, by decide⟩) (A t y)) =
      f17Sum (fun t : Fin (m * (n * n)) => if t = x' then A x' y else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro t
      by_cases ht : t = x'
      · subst ht; rw [if_pos rfl, if_pos rfl, f17One_mul]
      · have hne : x.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        rw [if_neg hne, if_neg ht, f17Zero_mul]
    exact h1.trans (f17Sum_single x' (A x' y))
  have hStep1 : ∀ (k : Fin ((m * n) * n)),
      matMul (matKron F (matId n))
        (matMul (matCast (Nat.mul_assoc m n n).symm)
          (matKron (matId m) coeM)) k ⟨b.val, by have := b.isLt; omega⟩ =
        F (finDiv k) (finPair b (finMod k)) := by
    intro k
    unfold matMul
    rw [f17Sum_prod]
    have h1 : f17Sum (fun u : Fin (m * n) => f17Sum (fun v : Fin n =>
        f17Mul (matKron F (matId n) k (finPair u v))
          (matMul (matCast (Nat.mul_assoc m n n).symm)
            (matKron (matId m) coeM) (finPair u v) ⟨b.val, by have := b.isLt; omega⟩))) =
      f17Sum (fun u : Fin (m * n) => if u = finPair b (finMod k) then
        F (finDiv k) (finPair b (finMod k)) else ⟨0, by decide⟩) := by
      apply f17Sum_congr; intro u
      have h2 : f17Sum (fun v : Fin n =>
          f17Mul (matKron F (matId n) k (finPair u v))
            (matMul (matCast (Nat.mul_assoc m n n).symm)
              (matKron (matId m) coeM) (finPair u v) ⟨b.val, by have := b.isLt; omega⟩)) =
        f17Sum (fun v : Fin n => if v = finMod k then
          (if u = finPair b (finMod k) then F (finDiv k) (finPair b (finMod k)) else ⟨0, by decide⟩)
          else ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro v
        rw [hAssoc_inv]
        dsimp only [matKron, matId, coeM]
        rw [finDiv_finPair, finMod_finPair]
        by_cases hvk : v = finMod k
        · rw [hvk, if_pos rfl, if_pos rfl, f17Mul_one]
          have hpairVal : (finPair u (finMod k)).val = (finDiv u).val * (n * n) + (finPair (finMod u) (finMod k)).val := by
            unfold finPair finDiv finMod; dsimp only
            have hdiv : u.val = (u.val / n) * n + u.val % n := by
              rw [Nat.mul_comm (u.val / n) n]; exact (Nat.div_add_mod u.val n).symm
            calc u.val * n + (k.val % n)
                = ((u.val / n) * n + u.val % n) * n + (k.val % n) := by rw [← hdiv]
              _ = (u.val / n) * (n * n) + ((u.val % n) * n + (k.val % n)) := by
                    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          have hnn : 0 < n * n := Nat.lt_of_le_of_lt (Nat.zero_le _) (finPair (finMod u) (finMod k)).isLt
          have hD : finDiv (m := m) (n := n * n)
              ⟨(finPair u (finMod k)).val, by have := (finPair u (finMod k)).isLt; rw [← Nat.mul_assoc]; exact this⟩ = finDiv u := by
            apply Fin.ext
            change (finPair u (finMod k)).val / (n * n) = (finDiv u).val
            rw [hpairVal, Nat.mul_comm (finDiv u).val (n * n), Nat.mul_add_div hnn,
                Nat.div_eq_of_lt (finPair (finMod u) (finMod k)).isLt, Nat.add_zero]
          have hM : finMod (m := m) (n := n * n)
              ⟨(finPair u (finMod k)).val, by have := (finPair u (finMod k)).isLt; rw [← Nat.mul_assoc]; exact this⟩ = finPair (finMod u) (finMod k) := by
            apply Fin.ext
            change (finPair u (finMod k)).val % (n * n) = (finPair (finMod u) (finMod k)).val
            rw [hpairVal, Nat.mul_comm (finDiv u).val (n * n), Nat.mul_add_mod, Nat.mod_eq_of_lt (finPair (finMod u) (finMod k)).isLt]
          have hDb : finDiv (m := m) (n := 1) ⟨b.val, by have := b.isLt; omega⟩ = b := by
            apply Fin.ext; unfold finDiv; dsimp only; exact Nat.div_one b.val
          rw [hD, hM, hDb, finDiv_finPair, finMod_finPair]
          by_cases hu : u = finPair b (finMod k)
          · subst hu; rw [if_pos rfl, finDiv_finPair, finMod_finPair, if_pos rfl, if_pos rfl, f17One_mul, f17Mul_one]
          · rw [if_neg hu]
            by_cases hdu : finDiv u = b
            · have hmu : (finMod u).val ≠ (finMod k).val := by
                intro heq; apply hu
                rw [← finPair_div_mod u, hdu, Fin.ext heq]
              rw [if_pos hdu, if_neg hmu, f17Mul_zero, f17Mul_zero]
            · rw [if_neg hdu, f17Zero_mul, f17Mul_zero]
        · have hne : finMod k ≠ v := fun h => hvk h.symm
          rw [if_neg hne, if_neg hvk, f17Mul_zero, f17Zero_mul]
      exact h2.trans (f17Sum_single (finMod k) _)
    exact h1.trans (f17Sum_single (finPair b (finMod k)) _)
  change matMul (matCast (Nat.mul_one m))
      (matMul (matKron (matId m) R)
        (matMul (matCast (Nat.mul_assoc m n n))
          (matMul (matKron F (matId n))
            (matMul (matCast (Nat.mul_assoc m n n).symm)
              (matMul (matKron (matId m) coeM) (matCast (Nat.mul_one m).symm)))))) a b = _
  rw [hRU_hom, ← matMul_assoc, ← matMul_assoc, ← matMul_assoc, ← matMul_assoc, hRU_inv]
  rw [matMul_assoc, matMul_assoc, matMul_assoc]
  unfold matMul
  rw [f17Sum_prod]
  have houter : f17Sum (fun x : Fin m => f17Sum (fun w : Fin (n * n) =>
      f17Mul (matKron (matId m) R ⟨a.val, by have := a.isLt; omega⟩ (finPair x w))
        (matMul (matCast (Nat.mul_assoc m n n))
          (matMul (matKron F (matId n))
            (matMul (matCast (Nat.mul_assoc m n n).symm)
              (matKron (matId m) coeM))) (finPair x w) ⟨b.val, by have := b.isLt; omega⟩))) =
    f17Sum (fun x : Fin m => if x = a then
      f17Sum (fun w : Fin (n * n) =>
        f17Mul (R ⟨0, by decide⟩ w)
          (F (finPair a (finDiv w)) (finPair b (finMod w)))) else ⟨0, by decide⟩) := by
    apply f17Sum_congr; intro x
    have hDa : finDiv (m := m) (n := 1) ⟨a.val, by have := a.isLt; omega⟩ = a := by
      apply Fin.ext; unfold finDiv; dsimp only; exact Nat.div_one a.val
    have hMa : finMod (m := m) (n := 1) ⟨a.val, by have := a.isLt; omega⟩ = ⟨0, by decide⟩ := by
      apply Fin.ext; unfold finMod; dsimp only; exact Nat.mod_one a.val
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl]
      apply f17Sum_congr; intro w
      rw [hAssoc_hom, hStep1]
      dsimp only [matKron, matId]
      rw [hDa, hMa, finDiv_finPair, finMod_finPair, if_pos rfl, f17One_mul]
      have hpairVal : (finPair x w).val = (finPair x (finDiv w)).val * n + (finMod w).val := by
        unfold finPair finDiv finMod; dsimp only
        have hdiv : w.val = (w.val / n) * n + w.val % n := by
          rw [Nat.mul_comm (w.val / n) n]; exact (Nat.div_add_mod w.val n).symm
        calc x.val * (n * n) + w.val
            = x.val * (n * n) + ((w.val / n) * n + w.val % n) := by rw [← hdiv]
          _ = (x.val * n + w.val / n) * n + w.val % n := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (finMod w).isLt
      have hD2 : finDiv (m := m * n) (n := n)
          ⟨(finPair x w).val, by have := (finPair x w).isLt; rw [Nat.mul_assoc]; exact this⟩ = finPair x (finDiv w) := by
        apply Fin.ext
        change (finPair x w).val / n = (finPair x (finDiv w)).val
        rw [hpairVal, Nat.mul_comm (finPair x (finDiv w)).val n, Nat.mul_add_div hn,
            Nat.div_eq_of_lt (finMod w).isLt, Nat.add_zero]
      have hM2 : finMod (m := m * n) (n := n)
          ⟨(finPair x w).val, by have := (finPair x w).isLt; rw [Nat.mul_assoc]; exact this⟩ = finMod w := by
        apply Fin.ext
        change (finPair x w).val % n = (finMod w).val
        rw [hpairVal, Nat.mul_comm (finPair x (finDiv w)).val n, Nat.mul_add_mod, Nat.mod_eq_of_lt (finMod w).isLt]
      rw [hD2, hM2]
    · rw [if_neg hxa]
      have hz : f17Sum (fun w : Fin (n * n) =>
          f17Mul (matKron (matId m) R ⟨a.val, by have := a.isLt; omega⟩ (finPair x w))
            (matMul (matCast (Nat.mul_assoc m n n))
              (matMul (matKron F (matId n))
                (matMul (matCast (Nat.mul_assoc m n n).symm)
                  (matKron (matId m) coeM))) (finPair x w) ⟨b.val, by have := b.isLt; omega⟩)) =
        f17Sum (fun _ : Fin (n * n) => ⟨0, by decide⟩) := by
        apply f17Sum_congr; intro w
        dsimp only [matKron, matId]
        have hne : a ≠ x := fun h => hxa h.symm
        rw [hDa, finDiv_finPair, if_neg hne, f17Zero_mul, f17Zero_mul]
      exact hz.trans (f17Sum_zero _)
  change f17Sum (fun x : Fin m => f17Sum (fun w : Fin (n * n) =>
      f17Mul (matKron (matId m) R ⟨a.val, by have := a.isLt; omega⟩ (finPair x w))
        (matMul (matCast (Nat.mul_assoc m n n))
          (matMul (matKron F (matId n))
            (matMul (matCast (Nat.mul_assoc m n n).symm)
              (matKron (matId m) coeM))) (finPair x w) ⟨b.val, by have := b.isLt; omega⟩))) = _
  rw [houter, f17Sum_single a _, f17Sum_prod]
  apply f17Sum_congr; intro c; apply f17Sum_congr; intro d
  rw [finDiv_finPair, finMod_finPair]

private theorem u4sl2_ptrRight_mat (X Y : U4Sl2Mod)
    (f : U4Sl2Hom (u4sl2RibbonCat.tensorObj X Y) (u4sl2RibbonCat.tensorObj X Y))
    (R : Mat 1 (Y.dim * Y.dim)) (hR : (rightEv u4sl2RibbonCat Y).mat = R) (a b : Fin X.dim) :
    (ptrRight u4sl2RibbonCat X Y f).mat a b =
      f17Sum (fun c : Fin Y.dim => f17Sum (fun d : Fin Y.dim =>
        f17Mul (R ⟨0, by decide⟩ (finPair c d)) (f.mat (finPair a c) (finPair b d)))) := by
  calc (ptrRight u4sl2RibbonCat X Y f).mat a b
      = f17Sum (fun c : Fin Y.dim => f17Sum (fun d : Fin Y.dim =>
          f17Mul ((rightEv u4sl2RibbonCat Y).mat ⟨0, by decide⟩ (finPair c d)) (f.mat (finPair a c) (finPair b d)))) :=
        ptrRight_mat_raw f.mat (rightEv u4sl2RibbonCat Y).mat a b
    _ = f17Sum (fun c : Fin Y.dim => f17Sum (fun d : Fin Y.dim =>
          f17Mul (R ⟨0, by decide⟩ (finPair c d)) (f.mat (finPair a c) (finPair b d)))) := by
      apply f17Sum_congr; intro c; apply f17Sum_congr; intro d; rw [hR]; rfl

/-! ## Section 6: Part B — Schur-Simple `fundMod` with `qdim = 0` -/

private theorem fund_isSchurSimple : IsSchurSimple u4sl2RibbonCat fundMod := by
  refine ⟨fun f => {
      mat := fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩
      commK := by
        funext i j
        have h0 : ∀ a b : Fin 1, matMul (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) (matId 1) a b =
            matMul (matId 1) (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) a b := by
          intro a b; rw [matMul_id, matId_mul]
        exact h0 i j
      commE := by
        funext i j
        have h0 : ∀ a b : Fin 1, matMul (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) (matZero 1 1) a b =
            matMul (matZero 1 1) (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) a b := by
          intro a b; rw [matMul_zero, matZero_mul]
        exact h0 i j
      commF := by
        funext i j
        have h0 : ∀ a b : Fin 1, matMul (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) (matZero 1 1) a b =
            matMul (matZero 1 1) (fun _ _ => f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) a b := by
          intro a b; rw [matMul_zero, matZero_mul]
        exact h0 i j
    }, ?_, ?_⟩
  · intro f
    apply u4sl2Hom_ext
    rw [u4sl2_scalarAct_mat]
    have hK01 := congrFun (congrFun f.commK ⟨0, by decide⟩) ⟨1, by decide⟩
    have hK10 := congrFun (congrFun f.commK ⟨1, by decide⟩) ⟨0, by decide⟩
    have hE01 := congrFun (congrFun f.commE ⟨0, by decide⟩) ⟨1, by decide⟩
    have h01 : f.mat ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
      have hsub : f17Add (f17Add ⟨0, by decide⟩ (f17Mul (f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) ⟨0, by decide⟩))
          (f17Mul (f.mat ⟨0, by decide⟩ ⟨1, by decide⟩) ⟨9, by decide⟩) =
        f17Add (f17Add ⟨0, by decide⟩ (f17Mul ⟨2, by decide⟩ (f.mat ⟨0, by decide⟩ ⟨1, by decide⟩)))
          (f17Mul ⟨0, by decide⟩ (f.mat ⟨1, by decide⟩ ⟨1, by decide⟩)) := hK01
      rw [f17Mul_zero, f17Zero_add, f17Zero_add, f17Zero_add, f17Zero_mul, f17Add_zero] at hsub
      generalize f.mat ⟨0, by decide⟩ ⟨1, by decide⟩ = x at hsub ⊢
      revert x hsub; decide
    have h10 : f.mat ⟨1, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      have hsub : f17Add (f17Add ⟨0, by decide⟩ (f17Mul (f.mat ⟨1, by decide⟩ ⟨0, by decide⟩) ⟨2, by decide⟩))
          (f17Mul (f.mat ⟨1, by decide⟩ ⟨1, by decide⟩) ⟨0, by decide⟩) =
        f17Add (f17Add ⟨0, by decide⟩ (f17Mul ⟨0, by decide⟩ (f.mat ⟨0, by decide⟩ ⟨0, by decide⟩)))
          (f17Mul ⟨9, by decide⟩ (f.mat ⟨1, by decide⟩ ⟨0, by decide⟩)) := hK10
      rw [f17Zero_add, f17Mul_zero, f17Add_zero, f17Zero_mul, f17Zero_add, f17Zero_add] at hsub
      generalize f.mat ⟨1, by decide⟩ ⟨0, by decide⟩ = x at hsub ⊢
      revert x hsub; decide
    have h11 : f.mat ⟨1, by decide⟩ ⟨1, by decide⟩ = f.mat ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      have h1 : f17Add (f17Add ⟨0, by decide⟩ (f17Mul (f.mat ⟨0, by decide⟩ ⟨0, by decide⟩) ⟨1, by decide⟩))
          (f17Mul (f.mat ⟨0, by decide⟩ ⟨1, by decide⟩) ⟨0, by decide⟩) =
        f17Add (f17Add ⟨0, by decide⟩ (f17Mul ⟨0, by decide⟩ (f.mat ⟨0, by decide⟩ ⟨1, by decide⟩)))
          (f17Mul ⟨1, by decide⟩ (f.mat ⟨1, by decide⟩ ⟨1, by decide⟩)) := hE01
      rw [f17Zero_add, f17Mul_one, f17Mul_zero, f17Add_zero, f17Zero_mul, f17Zero_add, f17Zero_add, f17One_mul] at h1
      exact h1.symm
    funext i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => dsimp only [matSmul, matId]; rw [if_pos rfl, f17Mul_one]
    | 0, _, 1, _ => dsimp only [matSmul, matId]; rw [if_neg (fun h => by cases h), f17Mul_zero, h01]
    | 1, _, 0, _ => dsimp only [matSmul, matId]; rw [if_neg (fun h => by cases h), f17Mul_zero, h10]
    | 1, _, 1, _ => dsimp only [matSmul, matId]; rw [if_pos rfl, f17Mul_one, h11]
  · intro s
    apply u4sl2Hom_ext
    funext i j
    change (scalarAct u4sl2RibbonCat fundMod s (u4sl2RibbonCat.id fundMod)).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = s.mat i j
    rw [u4sl2_scalarAct_mat]
    dsimp only [matSmul, matId]
    rw [if_pos rfl, f17Mul_one]
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; exact Nat.lt_one_iff.mp this)
    subst hi; subst hj; rfl

private def r0FundVal : Mat 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨9, by decide⟩ | 2, 2 => ⟨9, by decide⟩ | 3, 3 => ⟨2, by decide⟩ | _, _ => ⟨0, by decide⟩

private def r0FundDualVal : Mat 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨9, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨9, by decide⟩ | _, _ => ⟨0, by decide⟩

private theorem r0Fund_eq : u4sl2R0 fundMod fundMod = r0FundVal := by
  have h : ∀ i j : Fin 4, u4sl2R0 fundMod fundMod i j = r0FundVal i j := by
    intro i j
    rw [u4sl2R0_diag fundMod fundMod
      (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
      (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
      (by intro a b; revert a b; decide)
      (by intro a b; revert a b; decide) i j]
    revert i j; decide
  funext i j; exact h i j

private theorem r0FundDual_eq : u4sl2R0 fundMod (u4sl2Dual fundMod) = r0FundDualVal := by
  have h : ∀ i j : Fin 4, u4sl2R0 fundMod (u4sl2Dual fundMod) i j = r0FundDualVal i j := by
    intro i j
    rw [u4sl2R0_diag fundMod (u4sl2Dual fundMod)
      (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
      (fun k => if k.val = 0 then ⟨9, by decide⟩ else ⟨2, by decide⟩)
      (by intro a b; revert a b; decide)
      (by intro a b; revert a b; decide) i j]
    revert i j; decide
  funext i j; exact h i j

private def braidFundVal : Mat 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨2, by decide⟩ | 1, 2 => ⟨9, by decide⟩ | 2, 1 => ⟨9, by decide⟩
  | 2, 2 => ⟨4, by decide⟩ | 3, 3 => ⟨2, by decide⟩ | _, _ => ⟨0, by decide⟩

private theorem braidFund_eq : u4sl2BraidMat fundMod fundMod = braidFundVal := by
  unfold u4sl2BraidMat u4sl2RMat
  change matMul (matSwap 2 2) (matMul (u4sl2R0 fundMod fundMod)
    (matAdd (matId 4) (matSmul ⟨8, by decide⟩ (matKron fundMod.actE fundMod.actF)))) = braidFundVal
  rw [r0Fund_eq]
  funext i j; revert i j; decide

private def twistFundVal : Mat 2 2 := fun i j =>
  if i = j then ⟨8, by decide⟩ else ⟨0, by decide⟩

private def twistInvFundVal : Mat 2 2 := fun i j =>
  if i = j then ⟨15, by decide⟩ else ⟨0, by decide⟩

private theorem twistFund_eq : u4sl2TwistMat fundMod = twistFundVal := by
  have hK2 : matPow fundMod.actK 2 = (fun i j : Fin 2 =>
      if i = j then (if i.val = 0 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 2, matPow fundMod.actK 2 i j =
        if i = j then (if i.val = 0 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
        fundMod.actK (by intro a b; revert a b; decide) 2 i j]
      revert i j; decide
    funext i j; exact h i j
  have hK4 : matPow fundMod.actK 4 = (fun i j : Fin 2 =>
      if i = j then ⟨16, by decide⟩ else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 2, matPow fundMod.actK 4 i j =
        if i = j then ⟨16, by decide⟩ else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
        fundMod.actK (by intro a b; revert a b; decide) 4 i j]
      revert i j; decide
    funext i j; exact h i j
  have hK6 : matPow fundMod.actK 6 = (fun i j : Fin 2 =>
      if i = j then (if i.val = 0 then ⟨13, by decide⟩ else ⟨4, by decide⟩) else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 2, matPow fundMod.actK 6 i j =
        if i = j then (if i.val = 0 then ⟨13, by decide⟩ else ⟨4, by decide⟩) else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨9, by decide⟩)
        fundMod.actK (by intro a b; revert a b; decide) 6 i j]
      revert i j; decide
    funext i j; exact h i j
  let K2v : Mat 2 2 := fun i j => if i = j then (if i.val = 0 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else ⟨0, by decide⟩
  let K4v : Mat 2 2 := fun i j => if i = j then ⟨16, by decide⟩ else ⟨0, by decide⟩
  let K6v : Mat 2 2 := fun i j => if i = j then (if i.val = 0 then ⟨13, by decide⟩ else ⟨4, by decide⟩) else ⟨0, by decide⟩
  unfold u4sl2TwistMat; dsimp only
  rw [hK2, hK4, hK6]
  have h : ∀ i j : Fin 2,
      matAdd
        (matMul K2v (matAdd (matAdd (matId 2) (matSmul ⟨9, by decide⟩ K2v))
          (matAdd (matSmul ⟨16, by decide⟩ K4v) (matSmul ⟨9, by decide⟩ K6v))))
        (matSmul ⟨8, by decide⟩ (matMul
          (matAdd (matAdd (matId 2) (matSmul ⟨8, by decide⟩ K2v))
            (matAdd (matSmul ⟨16, by decide⟩ K4v) (matSmul ⟨8, by decide⟩ K6v)))
          (matMul fundMod.actF fundMod.actE))) i j = twistFundVal i j := by decide
  funext i j; exact h i j

private theorem twistInvFund_eq : (u4sl2Twist fundMod).inv.mat = twistInvFundVal := by
  let V : Mat 2 2 := (u4sl2Twist fundMod).inv.mat
  have hmul : matMul twistInvFundVal twistFundVal = matId 2 := by funext i j; revert i j; decide
  have hhi0 : matMul (u4sl2TwistMat fundMod) V = matId 2 :=
    congrArg U4Sl2Hom.mat (u4sl2Twist fundMod).hom_inv
  have hhi : matMul twistFundVal V = matId 2 := by
    have htf : (u4sl2TwistMat fundMod : Mat 2 2) = twistFundVal := twistFund_eq
    rw [← htf]; exact hhi0
  have h1 : matMul twistInvFundVal (matId 2) = V := by
    rw [← hhi, ← matMul_assoc, hmul, matId_mul]
  exact h1.symm.trans (matMul_id twistInvFundVal)

private def rightEvFundVal : Mat 1 4 := fun _ j =>
  match j.val with | 0 => ⟨4, by decide⟩ | 3 => ⟨13, by decide⟩ | _ => ⟨0, by decide⟩

private theorem rightEvFund_eq : (rightEv u4sl2RibbonCat fundMod).mat = rightEvFundVal := by
  change matMul (u4sl2EvMat fundMod) (matMul (matMul (matSwap 2 2) (matMul (u4sl2R0 fundMod (u4sl2Dual fundMod))
    (matAdd (matId 4) (matSmul ⟨8, by decide⟩ (matKron fundMod.actE (u4sl2Dual fundMod).actF)))))
    (matKron (u4sl2TwistMat fundMod) (matId 2))) = rightEvFundVal
  rw [r0FundDual_eq, twistFund_eq]
  have h : ∀ (i : Fin 1) (j : Fin 4),
      matMul (u4sl2EvMat fundMod) (matMul (matMul (matSwap 2 2) (matMul r0FundDualVal
        (matAdd (matId 4) (matSmul ⟨8, by decide⟩ (matKron fundMod.actE (u4sl2Dual fundMod).actF)))))
        (matKron twistFundVal (matId 2))) i j = rightEvFundVal i j := by decide
  funext i j; exact h i j

private theorem fund_qdim_zero_mat : (qdim u4sl2RibbonCat fundMod).mat = matZero 1 1 := by
  funext i j
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; exact Nat.lt_one_iff.mp this)
  subst hi; subst hj
  unfold qdim
  rw [u4sl2_qtr_mat fundMod (u4sl2RibbonCat.id fundMod) rightEvFundVal rightEvFund_eq]
  decide

private theorem fund_qdim_isZero : IsZeroScalar u4sl2RibbonCat (qdim u4sl2RibbonCat fundMod) := by
  intro s
  constructor
  · apply u4sl2Hom_ext
    change matMul s.mat (qdim u4sl2RibbonCat fundMod).mat = (qdim u4sl2RibbonCat fundMod).mat
    rw [fund_qdim_zero_mat]
    exact matMul_zero s.mat
  · apply u4sl2Hom_ext
    change matMul (qdim u4sl2RibbonCat fundMod).mat s.mat = (qdim u4sl2RibbonCat fundMod).mat
    rw [fund_qdim_zero_mat]
    exact matZero_mul s.mat

private theorem fund_unknot0_00 :
    (evalTangle11 u4sl2RibbonCat fundMod unknot0).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
  decide

private theorem fund_unlink2_0_00 :
    (evalTangle11 u4sl2RibbonCat fundMod unlink2_0).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  change (ptrRight u4sl2RibbonCat fundMod fundMod (u4sl2RibbonCat.id (u4sl2RibbonCat.tensorObj fundMod fundMod))).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩
  rw [u4sl2_ptrRight_mat fundMod fundMod _ rightEvFundVal rightEvFund_eq]
  decide

private theorem fund_hopfLink0_00 :
    (evalTangle11 u4sl2RibbonCat fundMod hopfLink0).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨15, by decide⟩ := by
  have hB : (evalBraid2 u4sl2RibbonCat fundMod [true, true]).mat =
      matMul braidFundVal (matMul braidFundVal (matId 4)) := by
    dsimp only [evalBraid2, u4sl2RibbonCat, u4sl2Comp, u4sl2Braid, u4sl2Id]
    rw [braidFund_eq]; rfl
  unfold evalTangle11 hopfLink0
  rw [u4sl2_ptrRight_mat fundMod fundMod _ rightEvFundVal rightEvFund_eq, hB]
  decide

private theorem fund_trefoil0_00 :
    (evalTangle11 u4sl2RibbonCat fundMod trefoil0).mat ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨14, by decide⟩ := by
  have hB : (evalBraid2 u4sl2RibbonCat fundMod [true, true, true]).mat =
      matMul braidFundVal (matMul braidFundVal (matMul braidFundVal (matId 4))) := by
    dsimp only [evalBraid2, u4sl2RibbonCat, u4sl2Comp, u4sl2Braid, u4sl2Id]
    rw [braidFund_eq]; rfl
  have hP : (ptrRight u4sl2RibbonCat fundMod fundMod
      (evalBraid2 u4sl2RibbonCat fundMod [true, true, true])).mat =
      fun a b => f17Sum (fun c : Fin 2 => f17Sum (fun d : Fin 2 =>
        f17Mul (rightEvFundVal ⟨0, by decide⟩ (finPair c d))
          (matMul braidFundVal (matMul braidFundVal (matMul braidFundVal (matId 4)))
            (finPair a c) (finPair b d)))) := by
    funext a b
    rw [u4sl2_ptrRight_mat fundMod fundMod _ rightEvFundVal rightEvFund_eq, hB]; rfl
  have hT : (evalTangle11 u4sl2RibbonCat fundMod trefoil0).mat =
      matMul (matMul (u4sl2Twist fundMod).inv.mat (matMul (u4sl2Twist fundMod).inv.mat (u4sl2Twist fundMod).inv.mat))
        (ptrRight u4sl2RibbonCat fundMod fundMod
          (evalBraid2 u4sl2RibbonCat fundMod [true, true, true])).mat := by
    dsimp only [evalTangle11, trefoil0, u4sl2RibbonCat, u4sl2Comp]
  rw [hT, twistInvFund_eq, hP]
  decide

/-! ## Section 7: Part C — Non-Simple `sumMod = V (+) 1` with `qdim = 1` -/

private def sumProjTriv : U4Sl2Hom sumMod sumMod where
  mat := fun i j => if i.val = 2 ∧ j.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  commK := by funext i j; revert i j; decide
  commE := by funext i j; revert i j; decide
  commF := by funext i j; revert i j; decide

private theorem sum_not_schurSimple : ¬ IsSchurSimple u4sl2RibbonCat sumMod := by
  rintro ⟨lam, hleft, _⟩
  have h := hleft sumProjTriv
  have hmat : (scalarAct u4sl2RibbonCat sumMod (lam sumProjTriv) (u4sl2RibbonCat.id sumMod)).mat = sumProjTriv.mat :=
    congrArg U4Sl2Hom.mat h
  rw [u4sl2_scalarAct_mat] at hmat
  have h00 := congrFun (congrFun hmat ⟨0, by decide⟩) ⟨0, by decide⟩
  have h22 := congrFun (congrFun hmat ⟨2, by decide⟩) ⟨2, by decide⟩
  dsimp only [matSmul, matId, sumProjTriv] at h00 h22
  rw [if_pos rfl, f17Mul_one, if_neg (by decide)] at h00
  rw [if_pos rfl, f17Mul_one, if_pos ⟨rfl, rfl⟩] at h22
  rw [h00] at h22
  cases h22

private def r0SumVal : Mat 9 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨9, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨9, by decide⟩ | 4, 4 => ⟨2, by decide⟩ | 5, 5 => ⟨1, by decide⟩
  | 6, 6 => ⟨1, by decide⟩ | 7, 7 => ⟨1, by decide⟩ | 8, 8 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def r0SumDualVal : Mat 9 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨9, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨9, by decide⟩ | 5, 5 => ⟨1, by decide⟩
  | 6, 6 => ⟨1, by decide⟩ | 7, 7 => ⟨1, by decide⟩ | 8, 8 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private theorem fin9_cases (i : Fin 9) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨
    i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨
    i = ⟨6, by decide⟩ ∨ i = ⟨7, by decide⟩ ∨ i = ⟨8, by decide⟩ := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

private theorem r0Sum_eq : u4sl2R0 sumMod sumMod = r0SumVal := by
  have h : ∀ i j : Fin 9, u4sl2R0 sumMod sumMod i j = r0SumVal i j := by
    intro i j
    rw [u4sl2R0_diag sumMod sumMod
      (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
      (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
      (by intro a b; revert a b; decide)
      (by intro a b; revert a b; decide) i j]
    rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert j; decide)
  funext i j; exact h i j

private theorem r0SumDual_eq : u4sl2R0 sumMod (u4sl2Dual sumMod) = r0SumDualVal := by
  have h : ∀ i j : Fin 9, u4sl2R0 sumMod (u4sl2Dual sumMod) i j = r0SumDualVal i j := by
    intro i j
    rw [u4sl2R0_diag sumMod (u4sl2Dual sumMod)
      (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
      (fun k => match k.val with | 0 => ⟨9, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨1, by decide⟩)
      (by intro a b; revert a b; decide)
      (by intro a b; revert a b; decide) i j]
    rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert j; decide)
  funext i j; exact h i j

private def braidSumVal : Mat 9 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨2, by decide⟩ | 1, 3 => ⟨9, by decide⟩ | 2, 6 => ⟨1, by decide⟩
  | 3, 1 => ⟨9, by decide⟩ | 3, 3 => ⟨4, by decide⟩ | 4, 4 => ⟨2, by decide⟩
  | 5, 7 => ⟨1, by decide⟩ | 6, 2 => ⟨1, by decide⟩ | 7, 5 => ⟨1, by decide⟩
  | 8, 8 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private theorem braidSum_eq : u4sl2BraidMat sumMod sumMod = braidSumVal := by
  unfold u4sl2BraidMat u4sl2RMat
  change matMul (matSwap 3 3) (matMul (u4sl2R0 sumMod sumMod)
    (matAdd (matId 9) (matSmul ⟨8, by decide⟩ (matKron sumMod.actE sumMod.actF)))) = braidSumVal
  rw [r0Sum_eq]
  funext i j
  rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert j; decide)

private def twistSumVal : Mat 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨8, by decide⟩ | 1, 1 => ⟨8, by decide⟩ | 2, 2 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private def twistInvSumVal : Mat 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨15, by decide⟩ | 1, 1 => ⟨15, by decide⟩ | 2, 2 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private theorem twistSum_eq : u4sl2TwistMat sumMod = twistSumVal := by
  have hK2 : matPow sumMod.actK 2 = (fun i j : Fin 3 =>
      if i = j then (match i.val with | 0 => ⟨4, by decide⟩ | 1 => ⟨13, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 3, matPow sumMod.actK 2 i j =
        if i = j then (match i.val with | 0 => ⟨4, by decide⟩ | 1 => ⟨13, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
        sumMod.actK (by intro a b; revert a b; decide) 2 i j]
      revert i j; decide
    funext i j; exact h i j
  have hK4 : matPow sumMod.actK 4 = (fun i j : Fin 3 =>
      if i = j then (match i.val with | 0 => ⟨16, by decide⟩ | 1 => ⟨16, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 3, matPow sumMod.actK 4 i j =
        if i = j then (match i.val with | 0 => ⟨16, by decide⟩ | 1 => ⟨16, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
        sumMod.actK (by intro a b; revert a b; decide) 4 i j]
      revert i j; decide
    funext i j; exact h i j
  have hK6 : matPow sumMod.actK 6 = (fun i j : Fin 3 =>
      if i = j then (match i.val with | 0 => ⟨13, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩) := by
    have h : ∀ i j : Fin 3, matPow sumMod.actK 6 i j =
        if i = j then (match i.val with | 0 => ⟨13, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩ := by
      intro i j
      rw [matPow_diag (fun k => match k.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | _ => ⟨1, by decide⟩)
        sumMod.actK (by intro a b; revert a b; decide) 6 i j]
      revert i j; decide
    funext i j; exact h i j
  let K2v : Mat 3 3 := fun i j => if i = j then (match i.val with | 0 => ⟨4, by decide⟩ | 1 => ⟨13, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩
  let K4v : Mat 3 3 := fun i j => if i = j then (match i.val with | 0 => ⟨16, by decide⟩ | 1 => ⟨16, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩
  let K6v : Mat 3 3 := fun i j => if i = j then (match i.val with | 0 => ⟨13, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨1, by decide⟩) else ⟨0, by decide⟩
  unfold u4sl2TwistMat; dsimp only
  rw [hK2, hK4, hK6]
  have h : ∀ i j : Fin 3,
      matAdd
        (matMul K2v (matAdd (matAdd (matId 3) (matSmul ⟨9, by decide⟩ K2v))
          (matAdd (matSmul ⟨16, by decide⟩ K4v) (matSmul ⟨9, by decide⟩ K6v))))
        (matSmul ⟨8, by decide⟩ (matMul
          (matAdd (matAdd (matId 3) (matSmul ⟨8, by decide⟩ K2v))
            (matAdd (matSmul ⟨16, by decide⟩ K4v) (matSmul ⟨8, by decide⟩ K6v)))
          (matMul sumMod.actF sumMod.actE))) i j = twistSumVal i j := by decide
  funext i j; exact h i j

private theorem twistInvSum_eq : (u4sl2Twist sumMod).inv.mat = twistInvSumVal := by
  let V : Mat 3 3 := (u4sl2Twist sumMod).inv.mat
  have hmul : matMul twistInvSumVal twistSumVal = matId 3 := by funext i j; revert i j; decide
  have hhi0 : matMul (u4sl2TwistMat sumMod) V = matId 3 :=
    congrArg U4Sl2Hom.mat (u4sl2Twist sumMod).hom_inv
  have hhi : matMul twistSumVal V = matId 3 := by
    have hts : (u4sl2TwistMat sumMod : Mat 3 3) = twistSumVal := twistSum_eq
    rw [← hts]; exact hhi0
  have h1 : matMul twistInvSumVal (matId 3) = V := by
    rw [← hhi, ← matMul_assoc, hmul, matId_mul]
  exact h1.symm.trans (matMul_id twistInvSumVal)

private def rightEvSumVal : Mat 1 9 := fun _ j =>
  match j.val with | 0 => ⟨4, by decide⟩ | 4 => ⟨13, by decide⟩ | 8 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

private theorem rightEvSum_eq : (rightEv u4sl2RibbonCat sumMod).mat = rightEvSumVal := by
  have h0 : (rightEv u4sl2RibbonCat sumMod).mat =
      matMul (u4sl2EvMat sumMod) (matMul (matMul (matSwap 3 3) (matMul (u4sl2R0 sumMod (u4sl2Dual sumMod))
        (matAdd (matId 9) (matSmul ⟨8, by decide⟩ (matKron sumMod.actE (u4sl2Dual sumMod).actF)))))
        (matKron (u4sl2TwistMat sumMod) (matId 3))) := by
    unfold rightEv
    dsimp only [u4sl2RibbonCat, u4sl2Comp, u4sl2Ev, u4sl2Braid, u4sl2BraidMat, u4sl2RMat, u4sl2TensorHom, u4sl2Twist, u4sl2Id]
    rfl
  rw [h0, r0SumDual_eq, twistSum_eq]
  have h : ∀ (i : Fin 1) (j : Fin 9),
      matMul (u4sl2EvMat sumMod) (matMul (matMul (matSwap 3 3) (matMul r0SumDualVal
        (matAdd (matId 9) (matSmul ⟨8, by decide⟩ (matKron sumMod.actE (u4sl2Dual sumMod).actF)))))
        (matKron twistSumVal (matId 3))) i j = rightEvSumVal i j := by
    intro i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
    subst hi
    rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  funext i j; exact h i j

private theorem sum_qdim_eq_id : qdim u4sl2RibbonCat sumMod = u4sl2Id trivMod := by
  apply u4sl2Hom_ext
  funext i j
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; exact Nat.lt_one_iff.mp this)
  subst hi; subst hj
  unfold qdim
  rw [u4sl2_qtr_mat sumMod (u4sl2RibbonCat.id sumMod) rightEvSumVal rightEvSum_eq]
  decide

private theorem sum_qdim_isUnit : IsUnitScalar u4sl2RibbonCat (qdim u4sl2RibbonCat sumMod) := by
  refine ⟨u4sl2Id trivMod, ?_, ?_⟩
  · rw [sum_qdim_eq_id]; exact u4sl2RibbonCat.id_comp _
  · rw [sum_qdim_eq_id]; exact u4sl2RibbonCat.id_comp _

private def sumUnknotVal : Mat 3 3 := matId 3

private def sumHopfVal : Mat 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨16, by decide⟩ | 1, 1 => ⟨16, by decide⟩ | 2, 2 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private def sumTrefoilVal : Mat 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨14, by decide⟩ | 1, 1 => ⟨14, by decide⟩ | 2, 2 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

private theorem sum_unknot0_mat :
    (evalTangle11 u4sl2RibbonCat sumMod unknot0).mat = sumUnknotVal := rfl

private def braidSum2Val : Mat 9 9 := matMul braidSumVal braidSumVal

private theorem sum_hopfLink0_mat :
    (evalTangle11 u4sl2RibbonCat sumMod hopfLink0).mat = sumHopfVal := by
  have hB : (evalBraid2 u4sl2RibbonCat sumMod [true, true]).mat = braidSum2Val := by
    dsimp only [evalBraid2, u4sl2RibbonCat, u4sl2Comp, u4sl2Braid, u4sl2Id]
    rw [braidSum_eq]
    exact congrArg (matMul braidSumVal) (matMul_id braidSumVal)
  have h : ∀ a b : Fin 3, (evalTangle11 u4sl2RibbonCat sumMod hopfLink0).mat a b = sumHopfVal a b := by
    intro a b
    have hP := u4sl2_ptrRight_mat sumMod sumMod (evalBraid2 u4sl2RibbonCat sumMod [true, true]) rightEvSumVal rightEvSum_eq a b
    rw [hB] at hP
    have hdec : ∀ x y : Fin 3,
        f17Sum (fun c : Fin 3 => f17Sum (fun d : Fin 3 =>
          f17Mul (rightEvSumVal ⟨0, by decide⟩ (finPair c d)) (braidSum2Val (finPair x c) (finPair y d)))) =
        sumHopfVal x y := by decide
    exact hP.trans (hdec a b)
  funext a b; exact h a b

private theorem sum_trefoil0_mat :
    (evalTangle11 u4sl2RibbonCat sumMod trefoil0).mat = sumTrefoilVal := by
  have hB : (evalBraid2 u4sl2RibbonCat sumMod [true, true, true]).mat =
      matMul braidSumVal braidSum2Val := by
    dsimp only [evalBraid2, u4sl2RibbonCat, u4sl2Comp, u4sl2Braid, u4sl2Id]
    rw [braidSum_eq]
    exact congrArg (matMul braidSumVal) (congrArg (matMul braidSumVal) (matMul_id braidSumVal))
  have hP : (ptrRight u4sl2RibbonCat sumMod sumMod
      (evalBraid2 u4sl2RibbonCat sumMod [true, true, true])).mat =
      fun a b => f17Sum (fun c : Fin 3 => f17Sum (fun d : Fin 3 =>
        f17Mul (rightEvSumVal ⟨0, by decide⟩ (finPair c d))
          (matMul braidSumVal braidSum2Val (finPair a c) (finPair b d)))) := by
    funext a b
    rw [u4sl2_ptrRight_mat sumMod sumMod _ rightEvSumVal rightEvSum_eq, hB]; rfl
  have hT : (evalTangle11 u4sl2RibbonCat sumMod trefoil0).mat =
      matMul (matMul (u4sl2Twist sumMod).inv.mat (matMul (u4sl2Twist sumMod).inv.mat (u4sl2Twist sumMod).inv.mat))
        (ptrRight u4sl2RibbonCat sumMod sumMod
          (evalBraid2 u4sl2RibbonCat sumMod [true, true, true])).mat := by
    dsimp only [evalTangle11, trefoil0, u4sl2RibbonCat, u4sl2Comp]
  rw [hT, twistInvSum_eq, hP]
  have h : ∀ a b : Fin 3,
      matMul (matMul twistInvSumVal (matMul twistInvSumVal twistInvSumVal))
        (fun a b => f17Sum (fun c : Fin 3 => f17Sum (fun d : Fin 3 =>
          f17Mul (rightEvSumVal ⟨0, by decide⟩ (finPair c d))
            (matMul braidSumVal braidSum2Val (finPair a c) (finPair b d))))) a b =
        sumTrefoilVal a b := by decide
  funext a b; exact h a b

private theorem sum_closure_unknot_eq_hopf :
    evalLink u4sl2RibbonCat sumMod (ClosedLink.closure unknot0) =
      evalLink u4sl2RibbonCat sumMod (ClosedLink.closure hopfLink0) := by
  apply u4sl2Hom_ext
  funext i j
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; exact Nat.lt_one_iff.mp this)
  subst hi; subst hj
  unfold evalLink
  rw [u4sl2_qtr_mat sumMod _ rightEvSumVal rightEvSum_eq,
      u4sl2_qtr_mat sumMod _ rightEvSumVal rightEvSum_eq,
      sum_unknot0_mat, sum_hopfLink0_mat]
  decide

private theorem sum_closure_unknot_eq_trefoil :
    evalLink u4sl2RibbonCat sumMod (ClosedLink.closure unknot0) =
      evalLink u4sl2RibbonCat sumMod (ClosedLink.closure trefoil0) := by
  apply u4sl2Hom_ext
  funext i j
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; exact Nat.lt_one_iff.mp this)
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; exact Nat.lt_one_iff.mp this)
  subst hi; subst hj
  unfold evalLink
  rw [u4sl2_qtr_mat sumMod _ rightEvSumVal rightEvSum_eq,
      u4sl2_qtr_mat sumMod _ rightEvSumVal rightEvSum_eq,
      sum_unknot0_mat, sum_trefoil0_mat]
  decide

private theorem parts_BC :
    ∃ C : RibbonCat U4Sl2Mod U4Sl2Hom,
      C.unitObj = trivMod ∧
      (∀ M N, (C.tensorObj M N).dim = M.dim * N.dim) ∧
      (∀ M, (C.dual M).dim = M.dim) ∧
      (∀ M N, HEq (C.braid M N).hom.mat (u4sl2BraidMat M N)) ∧
      (∀ M, (C.twist M).hom.mat = u4sl2TwistMat M) ∧
      (∀ M, HEq (C.ev M).mat (u4sl2EvMat M)) ∧
      (∀ M, HEq (C.coev M).mat (u4sl2CoevMat M)) ∧
      IsSchurSimple C fundMod ∧
      IsZeroScalar C (qdim C fundMod) ∧
      (∀ K : Tangle11, evalLink C fundMod (ClosedLink.closure K) = qdim C fundMod) ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod unlink2_0 ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod hopfLink0 ∧
      evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod trefoil0 ∧
      evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod hopfLink0 ∧
      evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod trefoil0 ∧
      evalTangle11 C fundMod hopfLink0 ≠ evalTangle11 C fundMod trefoil0 ∧
      ¬ IsSchurSimple C sumMod ∧
      IsUnitScalar C (qdim C sumMod) ∧
      evalLink C sumMod (ClosedLink.closure unknot0) = evalLink C sumMod (ClosedLink.closure hopfLink0) ∧
      evalLink C sumMod (ClosedLink.closure unknot0) = evalLink C sumMod (ClosedLink.closure trefoil0) ∧
      evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod hopfLink0 ∧
      evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod trefoil0 ∧
      evalTangle11 C sumMod hopfLink0 ≠ evalTangle11 C sumMod trefoil0 := by
  refine ⟨u4sl2RibbonCat, rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => HEq.rfl, fun _ => rfl, fun _ => HEq.rfl, fun _ => HEq.rfl,
    fund_isSchurSimple, fund_qdim_isZero,
    (part_A u4sl2RibbonCat fundMod).2.2.2.2 fund_isSchurSimple fund_qdim_isZero,
    ?_, ?_, ?_, ?_, ?_, ?_,
    sum_not_schurSimple, sum_qdim_isUnit,
    sum_closure_unknot_eq_hopf, sum_closure_unknot_eq_trefoil,
    ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_unknot0_00, fund_unlink2_0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_unknot0_00, fund_hopfLink0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_unknot0_00, fund_trefoil0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_unlink2_0_00, fund_hopfLink0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_unlink2_0_00, fund_trefoil0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [fund_hopfLink0_00, fund_trefoil0_00] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [sum_unknot0_mat, sum_hopfLink0_mat] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [sum_unknot0_mat, sum_trefoil0_mat] at h0; cases h0
  · intro h; have h0 := congrFun (congrFun (congrArg U4Sl2Hom.mat h) ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [sum_hopfLink0_mat, sum_trefoil0_mat] at h0; cases h0

end OMA.P_mo_79272

theorem OMA.solution : type_of% @OMA.S_mo_79272.main :=
  ⟨fun C V => OMA.P_mo_79272.part_A C V, OMA.P_mo_79272.parts_BC⟩
