import OMAStatements.S_mo_326547

open OMA.S_mo_326547

universe u u₁ u₂

/-! ## Section 1: Field, Vector Space, Dual, and Finite-Dimensional Reflexivity Helpers -/

private theorem kfield_add_zero (k : KField) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem kfield_mul_zero (k : KField) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h2 := congrArg (fun t => k.add t (k.neg (k.mul a k.zero))) h
  rw [k.add_assoc, k.add_neg, kfield_add_zero] at h2
  exact h2

private theorem kfield_mul_one (k : KField) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

private theorem kvec_add_zero {k : KField} (V : KVec.{u} k) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem kvec_smul_zero {k : KField} (V : KVec.{u} k) (a : k.Carrier) :
    V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul a V.zero))) h
  rw [V.add_assoc, V.add_neg, kvec_add_zero] at h2
  exact h2

private theorem kvec_zero_smul {k : KField} (V : KVec.{u} k) (x : V.Carrier) :
    V.smul k.zero x = V.zero := by
  have h : V.add (V.smul k.zero x) (V.smul k.zero x) = V.smul k.zero x := by
    rw [← V.add_smul, k.zero_add]
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul k.zero x))) h
  rw [V.add_assoc, V.add_neg, kvec_add_zero] at h2
  exact h2

private theorem kLinMap_ext {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    {f g : KLinMap V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr; funext x; exact h x

private theorem kLinMap_map_zero {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (f : KLinMap V W) : f.toFun V.zero = W.zero := by
  have h : f.toFun (V.smul k.zero V.zero) = W.smul k.zero (f.toFun V.zero) := f.map_smul _ _
  rw [kvec_zero_smul, kvec_zero_smul] at h
  exact h

private def kLinIso_symm {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (e : KLinIso V W) : KLinIso W V where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

private def kLinIso_trans {k : KField} {U : KVec.{u} k} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (e₁ : KLinIso U V) (e₂ : KLinIso V W) : KLinIso U W where
  toMap := KLinMap.comp e₂.toMap e₁.toMap
  invMap := KLinMap.comp e₁.invMap e₂.invMap
  left_inv x := by dsimp [KLinMap.comp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by dsimp [KLinMap.comp]; rw [e₁.right_inv, e₂.right_inv]

private def kDualMap {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (f : KLinMap V W) : KLinMap (KDual W) (KDual V) where
  toFun φ := KLinMap.comp φ f
  map_add φ ψ := by apply kLinMap_ext; intro x; rfl
  map_smul a φ := by apply kLinMap_ext; intro x; rfl

private def kDualIso {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (e : KLinIso V W) : KLinIso (KDual W) (KDual V) where
  toMap := kDualMap e.toMap
  invMap := kDualMap e.invMap
  left_inv φ := by
    apply kLinMap_ext; intro y; dsimp [kDualMap, KLinMap.comp]; rw [e.right_inv]
  right_inv ψ := by
    apply kLinMap_ext; intro x; dsimp [kDualMap, KLinMap.comp]; rw [e.left_inv]

private def evalDoubleDual {k : KField} (V : KVec.{u} k) : KLinMap V (KDual (KDual V)) where
  toFun x :=
    { toFun := fun φ => φ.toFun x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  map_add x y := by
    apply kLinMap_ext; intro φ; exact φ.map_add x y
  map_smul a x := by
    apply kLinMap_ext; intro φ; exact φ.map_smul a x

private def finSum (k : KField) : (n : Nat) → (Fin n → k.Carrier) → k.Carrier
  | 0, _ => k.zero
  | n + 1, f => k.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum k n (fun i => f i.succ))

private theorem finSum_add (k : KField) :
    ∀ (n : Nat) (f g : Fin n → k.Carrier),
      finSum k n (fun i => k.add (f i) (g i)) = k.add (finSum k n f) (finSum k n g)
  | 0, _, _ => (k.zero_add k.zero).symm
  | n + 1, f, g => by
    dsimp [finSum]
    rw [finSum_add k n, k.add_assoc, k.add_assoc]
    apply congrArg (k.add (f 0))
    rw [← k.add_assoc (g 0), k.add_comm (g 0), k.add_assoc]

private theorem finSum_smul (k : KField) :
    ∀ (n : Nat) (a : k.Carrier) (f : Fin n → k.Carrier),
      finSum k n (fun i => k.mul a (f i)) = k.mul a (finSum k n f)
  | 0, a, _ => (kfield_mul_zero k a).symm
  | n + 1, a, f => by
    dsimp [finSum]
    rw [finSum_smul k n, k.left_distrib]

private def stdBasis (k : KField) (n : Nat) (i : Fin n) : (KFinVec k n).Carrier :=
  fun j => if j = i then k.one else k.zero

private def coordProj (k : KField) (n : Nat) (i : Fin n) : (KDual (KFinVec k n)).Carrier where
  toFun v := v i
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem finVec_eval_decomp (k : KField) :
    ∀ (n : Nat) (φ : (KDual (KFinVec k n)).Carrier) (v : (KFinVec k n).Carrier),
      φ.toFun v = finSum k n (fun i => k.mul (v i) (φ.toFun (stdBasis k n i)))
  | 0, φ, v => by
    have hv : v = (KFinVec k 0).zero := funext fun i => Fin.elim0 i
    rw [hv]; exact kLinMap_map_zero φ
  | n + 1, φ, v => by
    let head : (KFinVec k (n + 1)).Carrier :=
      (KFinVec k (n + 1)).smul (v ⟨0, Nat.zero_lt_succ n⟩) (stdBasis k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
    let tail : (KFinVec k (n + 1)).Carrier :=
      fun j => match j with
        | ⟨0, _⟩ => k.zero
        | ⟨m + 1, hm⟩ => v ⟨m + 1, hm⟩
    have hv : v = (KFinVec k (n + 1)).add head tail := by
      funext j
      cases j with
      | mk jval hj =>
        cases jval with
        | zero =>
          dsimp [head, tail, stdBasis, KFinVec]
          change v 0 = k.add (k.mul (v 0) k.one) k.zero
          rw [kfield_mul_one, kfield_add_zero]
        | succ m =>
          dsimp [head, tail, stdBasis, KFinVec]
          rw [kfield_mul_zero, k.zero_add]
    let liftTail : KLinMap (KFinVec k n) (KFinVec k (n + 1)) :=
      { toFun := fun w j => match j with
          | ⟨0, _⟩ => k.zero
          | ⟨m + 1, hm⟩ => w ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        map_add := fun w₁ w₂ => by
          funext j; cases j with
          | mk jval hj =>
            cases jval with
            | zero => exact (k.zero_add k.zero).symm
            | succ m => rfl
        map_smul := fun a w => by
          funext j; cases j with
          | mk jval hj =>
            cases jval with
            | zero => exact (kfield_mul_zero k a).symm
            | succ m => rfl }
    have htail : tail = liftTail.toFun (fun i : Fin n => v i.succ) := by
      funext j; cases j with
      | mk jval hj =>
        cases jval with
        | zero => rfl
        | succ m => rfl
    have hstd : ∀ i : Fin n, liftTail.toFun (stdBasis k n i) = stdBasis k (n + 1) i.succ := by
      intro i; funext j; cases j with
      | mk jval hj =>
        cases jval with
        | zero =>
          dsimp [liftTail, stdBasis]
          change k.zero = if (0 : Fin (n + 1)) = i.succ then k.one else k.zero
          have hne : (0 : Fin (n + 1)) ≠ i.succ := by
            intro heq; cases heq
          rw [if_neg hne]
        | succ m =>
          dsimp [liftTail, stdBasis]
          by_cases hmi : (⟨m, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) = i
          · rw [if_pos hmi]
            have hsucc : (⟨m + 1, hj⟩ : Fin (n + 1)) = i.succ := by
              rw [← hmi]; rfl
            rw [if_pos hsucc]
          · have hne : (⟨m + 1, hj⟩ : Fin (n + 1)) ≠ i.succ := by
              intro heq; apply hmi; apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val heq)
            rw [if_neg hmi, if_neg hne]
    calc
      φ.toFun v = φ.toFun ((KFinVec k (n + 1)).add head tail) := congrArg φ.toFun hv
      _ = k.add (φ.toFun head) (φ.toFun tail) := φ.map_add head tail
      _ = k.add (k.mul (v ⟨0, Nat.zero_lt_succ n⟩) (φ.toFun (stdBasis k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)))
            (φ.toFun (liftTail.toFun (fun i : Fin n => v i.succ))) := by
          have hh : φ.toFun head = k.mul (v ⟨0, Nat.zero_lt_succ n⟩) (φ.toFun (stdBasis k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)) :=
            φ.map_smul (v ⟨0, Nat.zero_lt_succ n⟩) (stdBasis k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
          rw [hh, htail]
      _ = k.add (k.mul (v ⟨0, Nat.zero_lt_succ n⟩) (φ.toFun (stdBasis k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)))
            (finSum k n (fun i => k.mul (v i.succ) (φ.toFun (liftTail.toFun (stdBasis k n i))))) := by
          have ih := finVec_eval_decomp k n (KLinMap.comp φ liftTail) (fun i : Fin n => v i.succ)
          dsimp [KLinMap.comp] at ih
          rw [ih]
      _ = finSum k (n + 1) (fun i => k.mul (v i) (φ.toFun (stdBasis k (n + 1) i))) := by
          dsimp [finSum]
          apply congrArg (k.add _)
          have hfun : (fun i : Fin n => k.mul (v i.succ) (φ.toFun (liftTail.toFun (stdBasis k n i)))) =
              (fun i : Fin n => k.mul (v i.succ) (φ.toFun (stdBasis k (n + 1) i.succ))) := by
            funext i; rw [hstd i]
          rw [hfun]

private def finVecSumDual (k : KField) :
    (n : Nat) → (Fin n → k.Carrier) → (KDual (KFinVec k n)).Carrier
  | n, c =>
    { toFun := fun v => finSum k n (fun i => k.mul (v i) (c i))
      map_add := fun u v => by
        dsimp [KFinVec]
        have h : (fun i => k.mul (k.add (u i) (v i)) (c i)) =
            (fun i => k.add (k.mul (u i) (c i)) (k.mul (v i) (c i))) := by
          funext i
          rw [k.mul_comm (k.add _ _), k.left_distrib, k.mul_comm (c i), k.mul_comm (c i)]
        rw [h, finSum_add]
      map_smul := fun a v => by
        dsimp [KFinVec]
        have h : (fun i => k.mul (k.mul a (v i)) (c i)) =
            (fun i => k.mul a (k.mul (v i) (c i))) := by
          funext i; exact k.mul_assoc a (v i) (c i)
        rw [h, finSum_smul] }

private theorem dual_finVec_eval (k : KField) :
    ∀ (n : Nat) (Ψ : (KDual (KDual (KFinVec k n))).Carrier) (c : Fin n → k.Carrier),
      Ψ.toFun (finVecSumDual k n c) = finSum k n (fun i => k.mul (c i) (Ψ.toFun (coordProj k n i)))
  | 0, Ψ, c => by
    have h0 : finVecSumDual k 0 c = (KDual (KFinVec k 0)).zero := by
      apply kLinMap_ext; intro v; rfl
    rw [h0]; exact kLinMap_map_zero Ψ
  | n + 1, Ψ, c => by
    let head : (KDual (KFinVec k (n + 1))).Carrier :=
      (KDual (KFinVec k (n + 1))).smul (c ⟨0, Nat.zero_lt_succ n⟩)
        (coordProj k (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
    let liftDual : KLinMap (KDual (KFinVec k n)) (KDual (KFinVec k (n + 1))) :=
      { toFun := fun φ =>
          { toFun := fun v => φ.toFun (fun i => v i.succ)
            map_add := fun u v => φ.map_add _ _
            map_smul := fun a v => φ.map_smul a _ }
        map_add := fun φ ψ => by apply kLinMap_ext; intro v; rfl
        map_smul := fun a φ => by apply kLinMap_ext; intro v; rfl }
    have hdecomp : finVecSumDual k (n + 1) c =
        (KDual (KFinVec k (n + 1))).add head
          (liftDual.toFun (finVecSumDual k n (fun i => c i.succ))) := by
      apply kLinMap_ext; intro v
      dsimp [finVecSumDual, finSum, head, coordProj, liftDual, KDual]
      rw [k.mul_comm (c 0) (v 0)]
    have hproj : ∀ i : Fin n, liftDual.toFun (coordProj k n i) = coordProj k (n + 1) i.succ := by
      intro i; apply kLinMap_ext; intro v; rfl
    rw [hdecomp, Ψ.map_add, Ψ.map_smul]
    have ih := dual_finVec_eval k n (KLinMap.comp Ψ liftDual) (fun i => c i.succ)
    dsimp [KLinMap.comp] at ih
    rw [ih]
    dsimp [finSum]
    apply congrArg (k.add _)
    have hfun : (fun i : Fin n => k.mul (c i.succ) (Ψ.toFun (liftDual.toFun (coordProj k n i)))) =
        (fun i : Fin n => k.mul (c i.succ) (Ψ.toFun (coordProj k (n + 1) i.succ))) := by
      funext i; rw [hproj i]
    rw [hfun]

private def finVec_evalDoubleDual_iso (k : KField) (n : Nat) :
    KLinIso (KFinVec k n) (KDual (KDual (KFinVec k n))) where
  toMap := evalDoubleDual (KFinVec k n)
  invMap :=
    { toFun := fun Ψ i => Ψ.toFun (coordProj k n i)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  left_inv v := by
    funext i; rfl
  right_inv Ψ := by
    apply kLinMap_ext; intro φ
    dsimp [evalDoubleDual]
    have hφ : φ = finVecSumDual k n (fun i => φ.toFun (stdBasis k n i)) := by
      apply kLinMap_ext; intro v
      exact finVec_eval_decomp k n φ v
    calc
      φ.toFun (fun i => Ψ.toFun (coordProj k n i))
          = finSum k n (fun i => k.mul (Ψ.toFun (coordProj k n i)) (φ.toFun (stdBasis k n i))) :=
        finVec_eval_decomp k n φ (fun i => Ψ.toFun (coordProj k n i))
      _ = finSum k n (fun i => k.mul (φ.toFun (stdBasis k n i)) (Ψ.toFun (coordProj k n i))) := by
        have hcomm : (fun i => k.mul (Ψ.toFun (coordProj k n i)) (φ.toFun (stdBasis k n i))) =
            (fun i => k.mul (φ.toFun (stdBasis k n i)) (Ψ.toFun (coordProj k n i))) := by
          funext i; exact k.mul_comm _ _
        rw [hcomm]
      _ = Ψ.toFun (finVecSumDual k n (fun i => φ.toFun (stdBasis k n i))) :=
        (dual_finVec_eval k n Ψ (fun i => φ.toFun (stdBasis k n i))).symm
      _ = Ψ.toFun φ := by rw [← hφ]

private noncomputable def evalDoubleDualIso_of_finDim {k : KField} {V : KVec.{u} k} (hV : IsFinDim V) :
    KLinIso V (KDual (KDual V)) := by
  let n := Classical.choose hV
  let e : KLinIso V (KFinVec k n) := Classical.choice (Classical.choose_spec hV)
  let base := finVec_evalDoubleDual_iso k n
  refine
    { toMap := evalDoubleDual V
      invMap := KLinMap.comp e.invMap (KLinMap.comp base.invMap (kDualMap (kDualMap e.toMap)))
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have hnat : (kDualMap (kDualMap e.toMap)).toFun ((evalDoubleDual V).toFun x) =
        base.toMap.toFun (e.toMap.toFun x) := by
      apply kLinMap_ext; intro φ; rfl
    change e.invMap.toFun (base.invMap.toFun ((kDualMap (kDualMap e.toMap)).toFun ((evalDoubleDual V).toFun x))) = x
    rw [hnat, base.left_inv, e.left_inv]
  · intro Ψ
    apply kLinMap_ext; intro φ
    let Ψ' : (KDual (KDual (KFinVec k n))).Carrier := (kDualMap (kDualMap e.toMap)).toFun Ψ
    have h1 : (base.toMap.toFun (base.invMap.toFun Ψ')).toFun ((kDualMap e.invMap).toFun φ) =
        Ψ'.toFun ((kDualMap e.invMap).toFun φ) :=
      congrArg (fun f => f.toFun ((kDualMap e.invMap).toFun φ)) (base.right_inv Ψ')
    have h2 : (kDualMap e.toMap).toFun ((kDualMap e.invMap).toFun φ) = φ := by
      apply kLinMap_ext; intro x; dsimp [kDualMap, KLinMap.comp]; rw [e.left_inv]
    change φ.toFun (e.invMap.toFun (base.invMap.toFun Ψ')) = Ψ.toFun φ
    change (base.toMap.toFun (base.invMap.toFun Ψ')).toFun ((kDualMap e.invMap).toFun φ) =
      Ψ.toFun ((kDualMap e.toMap).toFun ((kDualMap e.invMap).toFun φ)) at h1
    rw [h2] at h1
    exact h1

/-! ## Section 2: Part 1 — Agreement on Proper Categories -/

private theorem part1_proper_iff {k : KField} {C : KLinCat.{u} k} (hC : IsProperCat C)
    (S : KLinEquiv C C) :
    Nonempty (ClassicalSerreData C S) ↔ Nonempty (RelativeSerreData C S.toFtr) := by
  constructor
  · rintro ⟨d⟩
    refine ⟨{
      iso := fun A _ B =>
        kLinIso_trans (evalDoubleDualIso_of_finDim (hC A (S.toFtr.obj B)).2)
          (kDualIso (d.iso B A))
      nat_left := fun {A₁ A₂} _ _ {B} u α β => by
        dsimp [kLinIso_trans, kDualIso, kDualMap, evalDoubleDualIso_of_finDim, evalDoubleDual,
          KLinMap.comp]
        exact (d.nat_right u β α).symm
      nat_right := fun {A} _ {B₁ B₂} v α β => by
        dsimp [kLinIso_trans, kDualIso, kDualMap, evalDoubleDualIso_of_finDim, evalDoubleDual,
          KLinMap.comp]
        exact (d.nat_left v β α).symm }⟩
  · rintro ⟨d⟩
    refine ⟨{
      iso := fun A B =>
        kLinIso_trans (evalDoubleDualIso_of_finDim (hC A B).2)
          (kDualIso (d.iso B (hC B) A))
      nat_left := fun {A₁ A₂ B} u f g => by
        dsimp [kLinIso_trans, kDualIso, kDualMap, evalDoubleDualIso_of_finDim, evalDoubleDual,
          KLinMap.comp]
        exact (d.nat_right (hC B) u g f).symm
      nat_right := fun {A B₁ B₂} v f g => by
        dsimp [kLinIso_trans, kDualIso, kDualMap, evalDoubleDualIso_of_finDim, evalDoubleDual,
          KLinMap.comp]
        exact (d.nat_left (hC B₂) (hC B₁) v g f).symm }⟩

/-! ## Section 3: Parts 2a, 2b, 2c — Uniqueness, Rigidity, Equivalence & Shift Invariance -/

private theorem kLinNatTrans_ext {k : KField} {C : KLinCat.{u₁} k} {D : KLinCat.{u₂} k}
    {F G : KLinFtr C D} {α β : KLinNatTrans F G}
    (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr; funext X; exact h X

private theorem part2a_prop_uniqueness {k : KField} {C : KLinCat.{u} k} {S₁ S₂ : KLinFtr C C}
    (d₁ : RelativeSerreData C S₁) (d₂ : RelativeSerreData C S₂)
    (hS : ∀ A : C.Obj, IsProperObj C A → IsProperObj C (S₁.obj A) ∧ IsProperObj C (S₂.obj A)) :
    ∃ θ : ∀ (A : C.Obj), IsProperObj C A → (C.Hom (S₁.obj A) (S₂.obj A)).Carrier,
      (∀ (A : C.Obj) (hA : IsProperObj C A), IsKLinIso C (θ A hA)) ∧
      (∀ {A₁ A₂ : C.Obj} (hA₁ : IsProperObj C A₁) (hA₂ : IsProperObj C A₂)
        (f : (C.Hom A₁ A₂).Carrier),
        C.comp (S₁.map.toFun f) (θ A₂ hA₂) = C.comp (θ A₁ hA₁) (S₂.map.toFun f)) ∧
      (∀ (A B : C.Obj) (hA : IsProperObj C A) (hB : IsProperObj C B)
        (α : (C.Hom A (S₁.obj B)).Carrier),
        (d₂.iso A hA B).toMap.toFun (C.comp α (θ B hB)) = (d₁.iso A hA B).toMap.toFun α) ∧
      (∀ θ' : ∀ (A : C.Obj), IsProperObj C A → (C.Hom (S₁.obj A) (S₂.obj A)).Carrier,
        (∀ (A B : C.Obj) (hA : IsProperObj C A) (hB : IsProperObj C B)
          (α : (C.Hom A (S₁.obj B)).Carrier),
          (d₂.iso A hA B).toMap.toFun (C.comp α (θ' B hB)) = (d₁.iso A hA B).toMap.toFun α) →
        ∀ (A : C.Obj) (hA : IsProperObj C A), θ' A hA = θ A hA) := by
  let θ : ∀ (A : C.Obj), IsProperObj C A → (C.Hom (S₁.obj A) (S₂.obj A)).Carrier :=
    fun A hA => (d₂.iso (S₁.obj A) (hS A hA).1 A).invMap.toFun
      ((d₁.iso (S₁.obj A) (hS A hA).1 A).toMap.toFun (C.id (S₁.obj A)))
  let θInv : ∀ (A : C.Obj), IsProperObj C A → (C.Hom (S₂.obj A) (S₁.obj A)).Carrier :=
    fun A hA => (d₁.iso (S₂.obj A) (hS A hA).2 A).invMap.toFun
      ((d₂.iso (S₂.obj A) (hS A hA).2 A).toMap.toFun (C.id (S₂.obj A)))
  have hcompat : ∀ (A B : C.Obj) (hA : IsProperObj C A) (hB : IsProperObj C B)
      (α : (C.Hom A (S₁.obj B)).Carrier),
      (d₂.iso A hA B).toMap.toFun (C.comp α (θ B hB)) = (d₁.iso A hA B).toMap.toFun α := by
    intro A B hA hB α
    apply kLinMap_ext; intro β
    rw [d₂.nat_left (hS B hB).1 hA α (θ B hB) β]
    dsimp [θ]
    rw [(d₂.iso (S₁.obj B) (hS B hB).1 B).right_inv]
    rw [← d₁.nat_left (hS B hB).1 hA α (C.id (S₁.obj B)) β, C.comp_id]
  have hcompat_inv : ∀ (A B : C.Obj) (hA : IsProperObj C A) (hB : IsProperObj C B)
      (α : (C.Hom A (S₂.obj B)).Carrier),
      (d₁.iso A hA B).toMap.toFun (C.comp α (θInv B hB)) = (d₂.iso A hA B).toMap.toFun α := by
    intro A B hA hB α
    apply kLinMap_ext; intro β
    rw [d₁.nat_left (hS B hB).2 hA α (θInv B hB) β]
    dsimp [θInv]
    rw [(d₁.iso (S₂.obj B) (hS B hB).2 B).right_inv]
    rw [← d₂.nat_left (hS B hB).2 hA α (C.id (S₂.obj B)) β, C.comp_id]
  refine ⟨θ, ?_, ?_, hcompat, ?_⟩
  · intro A hA
    refine ⟨θInv A hA, ?_, ?_⟩
    · have h1 := hcompat_inv (S₁.obj A) A (hS A hA).1 hA (θ A hA)
      have h2 := hcompat (S₁.obj A) A (hS A hA).1 hA (C.id (S₁.obj A))
      rw [C.id_comp] at h2
      rw [h2] at h1
      have h3 := congrArg (d₁.iso (S₁.obj A) (hS A hA).1 A).invMap.toFun h1
      rw [(d₁.iso (S₁.obj A) (hS A hA).1 A).left_inv,
        (d₁.iso (S₁.obj A) (hS A hA).1 A).left_inv] at h3
      exact h3
    · have h1 := hcompat (S₂.obj A) A (hS A hA).2 hA (θInv A hA)
      have h2 := hcompat_inv (S₂.obj A) A (hS A hA).2 hA (C.id (S₂.obj A))
      rw [C.id_comp] at h2
      rw [h2] at h1
      have h3 := congrArg (d₂.iso (S₂.obj A) (hS A hA).2 A).invMap.toFun h1
      rw [(d₂.iso (S₂.obj A) (hS A hA).2 A).left_inv,
        (d₂.iso (S₂.obj A) (hS A hA).2 A).left_inv] at h3
      exact h3
  · intro A₁ A₂ hA₁ hA₂ f
    have h1 : (d₂.iso (S₁.obj A₁) (hS A₁ hA₁).1 A₂).toMap.toFun (C.comp (S₁.map.toFun f) (θ A₂ hA₂)) =
        (d₂.iso (S₁.obj A₁) (hS A₁ hA₁).1 A₂).toMap.toFun (C.comp (θ A₁ hA₁) (S₂.map.toFun f)) := by
      rw [hcompat (S₁.obj A₁) A₂ (hS A₁ hA₁).1 hA₂ (S₁.map.toFun f)]
      apply kLinMap_ext; intro β
      rw [d₂.nat_right (hS A₁ hA₁).1 f (θ A₁ hA₁) β]
      have h2 := congrArg (fun φ => φ.toFun (C.comp f β))
        (hcompat (S₁.obj A₁) A₁ (hS A₁ hA₁).1 hA₁ (C.id (S₁.obj A₁)))
      rw [C.id_comp] at h2
      rw [h2, ← d₁.nat_right (hS A₁ hA₁).1 f (C.id (S₁.obj A₁)) β, C.id_comp]
    have h3 := congrArg (d₂.iso (S₁.obj A₁) (hS A₁ hA₁).1 A₂).invMap.toFun h1
    rw [(d₂.iso (S₁.obj A₁) (hS A₁ hA₁).1 A₂).left_inv,
      (d₂.iso (S₁.obj A₁) (hS A₁ hA₁).1 A₂).left_inv] at h3
    exact h3
  · intro θ' hθ' A hA
    have h1 := hθ' (S₁.obj A) A (hS A hA).1 hA (C.id (S₁.obj A))
    rw [C.id_comp] at h1
    have h2 := congrArg (d₂.iso (S₁.obj A) (hS A hA).1 A).invMap.toFun h1
    rw [(d₂.iso (S₁.obj A) (hS A hA).1 A).left_inv] at h2
    exact h2

private theorem part2b_rigidity {k : KField} {C : KLinCat.{u} k} {S₁ S₂ : KLinFtr C C}
    (d₁ : RelativeSerreData C S₁) (d₂ : RelativeSerreData C S₂)
    (hSep : ProperSeparates C) (θ₁ θ₂ : KLinNatTrans S₁ S₂)
    (h₁ : ∀ (A : C.Obj) (hA : IsProperObj C A) (B : C.Obj) (α : (C.Hom A (S₁.obj B)).Carrier),
      (d₂.iso A hA B).toMap.toFun (C.comp α (θ₁.app B)) = (d₁.iso A hA B).toMap.toFun α)
    (h₂ : ∀ (A : C.Obj) (hA : IsProperObj C A) (B : C.Obj) (α : (C.Hom A (S₁.obj B)).Carrier),
      (d₂.iso A hA B).toMap.toFun (C.comp α (θ₂.app B)) = (d₁.iso A hA B).toMap.toFun α) :
    θ₁ = θ₂ := by
  apply kLinNatTrans_ext; intro B
  apply hSep
  intro A hA α
  have heq : (d₂.iso A hA B).toMap.toFun (C.comp α (θ₁.app B)) =
      (d₂.iso A hA B).toMap.toFun (C.comp α (θ₂.app B)) := by
    rw [h₁ A hA B α, h₂ A hA B α]
  have hinv := congrArg (d₂.iso A hA B).invMap.toFun heq
  rw [(d₂.iso A hA B).left_inv, (d₂.iso A hA B).left_inv] at hinv
  exact hinv

private theorem part2c_global_unique {k : KField} {C : KLinCat.{u} k} {S₁ S₂ : KLinFtr C C}
    (d₁ : RelativeSerreData C S₁) (d₂ : RelativeSerreData C S₂)
    (hDet : ProperDetects C) :
    ∃ θ : KLinNatTrans S₁ S₂,
      IsKLinNatIso θ ∧
      (∀ (A : C.Obj) (hA : IsProperObj C A) (B : C.Obj) (α : (C.Hom A (S₁.obj B)).Carrier),
        (d₂.iso A hA B).toMap.toFun (C.comp α (θ.app B)) = (d₁.iso A hA B).toMap.toFun α) ∧
      (∀ θ' : KLinNatTrans S₁ S₂,
        (∀ (A : C.Obj) (hA : IsProperObj C A) (B : C.Obj) (α : (C.Hom A (S₁.obj B)).Carrier),
          (d₂.iso A hA B).toMap.toFun (C.comp α (θ'.app B)) = (d₁.iso A hA B).toMap.toFun α) →
        θ' = θ) := by
  let mkYon : ∀ (B : C.Obj), ProperYonedaNat C (S₁.obj B) (S₂.obj B) := fun B =>
    { app := fun A hA => KLinMap.comp (d₂.iso A hA B).invMap (d₁.iso A hA B).toMap
      nat := fun {A₁ A₂} hA₁ hA₂ u f => by
        dsimp [KLinMap.comp]
        have h1 : (d₂.iso A₂ hA₂ B).toMap.toFun
            ((d₂.iso A₂ hA₂ B).invMap.toFun ((d₁.iso A₂ hA₂ B).toMap.toFun (C.comp u f))) =
            (d₂.iso A₂ hA₂ B).toMap.toFun
              (C.comp u ((d₂.iso A₁ hA₁ B).invMap.toFun ((d₁.iso A₁ hA₁ B).toMap.toFun f))) := by
          rw [(d₂.iso A₂ hA₂ B).right_inv]
          apply kLinMap_ext; intro β
          rw [d₂.nat_left hA₁ hA₂ u _ β, (d₂.iso A₁ hA₁ B).right_inv, d₁.nat_left hA₁ hA₂ u f β]
        have h2 := congrArg (d₂.iso A₂ hA₂ B).invMap.toFun h1
        rw [(d₂.iso A₂ hA₂ B).left_inv, (d₂.iso A₂ hA₂ B).left_inv] at h2
        exact h2 }
  let mkYonInv : ∀ (B : C.Obj), ProperYonedaNat C (S₂.obj B) (S₁.obj B) := fun B =>
    { app := fun A hA => KLinMap.comp (d₁.iso A hA B).invMap (d₂.iso A hA B).toMap
      nat := fun {A₁ A₂} hA₁ hA₂ u f => by
        dsimp [KLinMap.comp]
        have h1 : (d₁.iso A₂ hA₂ B).toMap.toFun
            ((d₁.iso A₂ hA₂ B).invMap.toFun ((d₂.iso A₂ hA₂ B).toMap.toFun (C.comp u f))) =
            (d₁.iso A₂ hA₂ B).toMap.toFun
              (C.comp u ((d₁.iso A₁ hA₁ B).invMap.toFun ((d₂.iso A₁ hA₁ B).toMap.toFun f))) := by
          rw [(d₁.iso A₂ hA₂ B).right_inv]
          apply kLinMap_ext; intro β
          rw [d₁.nat_left hA₁ hA₂ u _ β, (d₁.iso A₁ hA₁ B).right_inv, d₂.nat_left hA₁ hA₂ u f β]
        have h2 := congrArg (d₁.iso A₂ hA₂ B).invMap.toFun h1
        rw [(d₁.iso A₂ hA₂ B).left_inv, (d₁.iso A₂ hA₂ B).left_inv] at h2
        exact h2 }
  let θapp : (B : C.Obj) → (C.Hom (S₁.obj B) (S₂.obj B)).Carrier :=
    fun B => Classical.choose (hDet.2 (mkYon B))
  have hθapp : ∀ (B : C.Obj) (A : C.Obj) (hA : IsProperObj C A) (α : (C.Hom A (S₁.obj B)).Carrier),
      (d₂.iso A hA B).invMap.toFun ((d₁.iso A hA B).toMap.toFun α) = C.comp α (θapp B) :=
    fun B A hA α => by
      have h := Classical.choose_spec (hDet.2 (mkYon B)) A hA α
      exact h
  let θInvApp : (B : C.Obj) → (C.Hom (S₂.obj B) (S₁.obj B)).Carrier :=
    fun B => Classical.choose (hDet.2 (mkYonInv B))
  have hθInvApp : ∀ (B : C.Obj) (A : C.Obj) (hA : IsProperObj C A) (α : (C.Hom A (S₂.obj B)).Carrier),
      (d₁.iso A hA B).invMap.toFun ((d₂.iso A hA B).toMap.toFun α) = C.comp α (θInvApp B) :=
    fun B A hA α => by
      have h := Classical.choose_spec (hDet.2 (mkYonInv B)) A hA α
      exact h
  have hcompat : ∀ (A : C.Obj) (hA : IsProperObj C A) (B : C.Obj) (α : (C.Hom A (S₁.obj B)).Carrier),
      (d₂.iso A hA B).toMap.toFun (C.comp α (θapp B)) = (d₁.iso A hA B).toMap.toFun α := by
    intro A hA B α
    rw [← hθapp B A hA α, (d₂.iso A hA B).right_inv]
  let θ : KLinNatTrans S₁ S₂ :=
    { app := θapp
      naturality := fun {B₁ B₂} v => by
        apply hDet.1
        intro A hA α
        have h1 : (d₂.iso A hA B₂).toMap.toFun (C.comp α (C.comp (S₁.map.toFun v) (θapp B₂))) =
            (d₂.iso A hA B₂).toMap.toFun (C.comp α (C.comp (θapp B₁) (S₂.map.toFun v))) := by
          rw [← C.assoc, ← C.assoc, hcompat A hA B₂ (C.comp α (S₁.map.toFun v))]
          apply kLinMap_ext; intro β
          rw [d₂.nat_right hA v (C.comp α (θapp B₁)) β, hcompat A hA B₁ α,
            d₁.nat_right hA v α β]
        have h2 := congrArg (d₂.iso A hA B₂).invMap.toFun h1
        rw [(d₂.iso A hA B₂).left_inv, (d₂.iso A hA B₂).left_inv] at h2
        exact h2 }
  refine ⟨θ, ?_, hcompat, ?_⟩
  · intro B
    refine ⟨θInvApp B, ?_, ?_⟩
    · apply hDet.1; intro A hA α
      rw [← C.assoc, ← hθapp B A hA α, ← hθInvApp B A hA, (d₂.iso A hA B).right_inv,
        (d₁.iso A hA B).left_inv, C.comp_id]
    · apply hDet.1; intro A hA α
      rw [← C.assoc, ← hθInvApp B A hA α, ← hθapp B A hA, (d₁.iso A hA B).right_inv,
        (d₂.iso A hA B).left_inv, C.comp_id]
  · intro θ' hθ'
    exact part2b_rigidity d₁ d₂ hDet.1 θ' θ hθ' hcompat

private def equivHomIso {k : KField} {C : KLinCat.{u₁} k} {D : KLinCat.{u₂} k}
    (F : KLinEquiv C D) (X Y : C.Obj) :
    KLinIso (C.Hom X Y) (D.Hom (F.toFtr.obj X) (F.toFtr.obj Y)) where
  toMap := F.toFtr.map
  invMap :=
    { toFun := fun g => C.comp (F.unit X) (C.comp (F.invFtr.map.toFun g) (F.unitInv Y))
      map_add := fun g₁ g₂ => by
        rw [F.invFtr.map.map_add, C.comp_add_left, C.comp_add_right]
      map_smul := fun a g => by
        rw [F.invFtr.map.map_smul, C.comp_smul_left, C.comp_smul_right] }
  left_inv f := by
    dsimp only
    rw [← C.assoc, ← F.unit_nat f, C.assoc, F.unit_left, C.comp_id]
  right_inv g := by
    dsimp only
    have hinv : D.comp (F.toFtr.map.toFun (F.unit X)) (F.toFtr.map.toFun (F.unitInv X)) =
        D.id (F.toFtr.obj X) := by
      rw [← F.toFtr.map_comp, F.unit_left, F.toFtr.map_id]
    have hnat : D.comp (F.toFtr.map.toFun (F.unit X))
        (D.comp (F.toFtr.map.toFun (F.invFtr.map.toFun g)) (F.toFtr.map.toFun (F.unitInv Y))) =
        g := by
      have hcu := F.counit_nat g
      have h1 : D.comp (F.toFtr.map.toFun (F.invFtr.map.toFun (F.toFtr.map.toFun (F.unit X))))
          (F.counit (F.toFtr.obj (F.invFtr.obj (F.toFtr.obj X)))) =
          D.comp (F.counit (F.toFtr.obj X)) (F.toFtr.map.toFun (F.unit X)) :=
        F.counit_nat (F.toFtr.map.toFun (F.unit X))
      have hcancel : ∀ {A B : D.Obj} (f₁ f₂ : (D.Hom A B).Carrier),
          F.invFtr.map.toFun f₁ = F.invFtr.map.toFun f₂ → f₁ = f₂ := by
        intro A B f₁ f₂ heq
        have h3 := congrArg F.toFtr.map.toFun heq
        have h4 := congrArg (fun t => D.comp t (F.counit B)) h3
        rw [F.counit_nat f₁, F.counit_nat f₂] at h4
        have h5 := congrArg (fun t => D.comp (F.counitInv A) t) h4
        rw [← D.assoc, ← D.assoc, F.counit_right, D.id_comp, D.id_comp] at h5
        exact h5
      apply hcancel
      rw [← F.toFtr.map_comp, ← F.toFtr.map_comp]
      have h2 := F.unit_nat (C.comp (F.unit X) (C.comp (F.invFtr.map.toFun g) (F.unitInv Y)))
      have h3 := congrArg (fun t => C.comp (F.unitInv X) t) h2
      rw [← C.assoc, ← C.assoc, F.unit_right, C.id_comp] at h3
      rw [← C.assoc, ← C.assoc, F.unit_right, C.id_comp, C.assoc, F.unit_right, C.comp_id] at h3
      exact (C.assoc (F.unit X) (F.invFtr.map.toFun g) (F.unitInv Y) ▸ h3.symm)
    rw [F.toFtr.map_comp, F.toFtr.map_comp]
    exact hnat

private def equivHomAdjIso {k : KField} {C : KLinCat.{u₁} k} {D : KLinCat.{u₂} k}
    (F : KLinEquiv C D) (X : C.Obj) (Y : D.Obj) :
    KLinIso (D.Hom (F.toFtr.obj X) Y) (C.Hom X (F.invFtr.obj Y)) :=
  kLinIso_trans
    { toMap :=
        { toFun := fun g => D.comp g (F.counitInv Y)
          map_add := fun g₁ g₂ => D.comp_add_left g₁ g₂ _
          map_smul := fun a g => D.comp_smul_left a g _ }
      invMap :=
        { toFun := fun h => D.comp h (F.counit Y)
          map_add := fun h₁ h₂ => D.comp_add_left h₁ h₂ _
          map_smul := fun a h => D.comp_smul_left a h _ }
      left_inv := fun g => by dsimp only; rw [D.assoc, F.counit_right, D.comp_id]
      right_inv := fun h => by dsimp only; rw [D.assoc, F.counit_left, D.comp_id] }
    (kLinIso_symm (equivHomIso F X (F.invFtr.obj Y)))

private def equivHomAdjIsoLeft {k : KField} {C : KLinCat.{u₁} k} {D : KLinCat.{u₂} k}
    (F : KLinEquiv C D) (Y : D.Obj) (X : C.Obj) :
    KLinIso (D.Hom Y (F.toFtr.obj X)) (C.Hom (F.invFtr.obj Y) X) :=
  kLinIso_trans
    { toMap :=
        { toFun := fun g => D.comp (F.counit Y) g
          map_add := fun g₁ g₂ => D.comp_add_right _ g₁ g₂
          map_smul := fun a g => D.comp_smul_right a _ g }
      invMap :=
        { toFun := fun h => D.comp (F.counitInv Y) h
          map_add := fun h₁ h₂ => D.comp_add_right _ h₁ h₂
          map_smul := fun a h => D.comp_smul_right a _ h }
      left_inv := fun g => by dsimp only; rw [← D.assoc, F.counit_right, D.id_comp]
      right_inv := fun h => by dsimp only; rw [← D.assoc, F.counit_left, D.id_comp] }
    (kLinIso_symm (equivHomIso F (F.invFtr.obj Y) X))

private theorem isFinDim_of_iso {k : KField} {V : KVec.{u₁} k} {W : KVec.{u₂} k}
    (e : KLinIso V W) (hW : IsFinDim W) : IsFinDim V := by
  rcases hW with ⟨n, ⟨eW⟩⟩
  exact ⟨n, ⟨kLinIso_trans e eW⟩⟩

private theorem part2c_equiv_invariance {k : KField} {C : KLinCat.{u₁} k} {D : KLinCat.{u₂} k}
    (F : KLinEquiv C D) :
    (∀ A : C.Obj, IsProperObj C A ↔ IsProperObj D (F.toFtr.obj A)) ∧
    (∀ {S_C : KLinFtr C C} {S_D : KLinFtr D D},
      RelativeSerreData C S_C → RelativeSerreData D S_D → ProperDetects D →
      ∃ γ : KLinNatTrans (compKLinFtr S_C F.toFtr) (compKLinFtr F.toFtr S_D),
        IsKLinNatIso γ) := by
  have hProp : ∀ A : C.Obj, IsProperObj C A ↔ IsProperObj D (F.toFtr.obj A) := by
    intro A
    constructor
    · intro hA Y
      exact ⟨isFinDim_of_iso (equivHomAdjIsoLeft F Y A) (hA (F.invFtr.obj Y)).1,
        isFinDim_of_iso (equivHomAdjIso F A Y) (hA (F.invFtr.obj Y)).2⟩
    · intro hFA B
      exact ⟨isFinDim_of_iso (equivHomIso F B A) (hFA (F.toFtr.obj B)).1,
        isFinDim_of_iso (equivHomIso F A B) (hFA (F.toFtr.obj B)).2⟩
  refine ⟨hProp, ?_⟩
  intro S_C S_D dC dD hDetD
  let S' : KLinFtr D D := compKLinFtr F.invFtr (compKLinFtr S_C F.toFtr)
  have hInvProp : ∀ A : D.Obj, IsProperObj D A → IsProperObj C (F.invFtr.obj A) := by
    intro A hA
    apply (hProp (F.invFtr.obj A)).2
    intro Y
    let eL : KLinIso (D.Hom Y (F.toFtr.obj (F.invFtr.obj A))) (D.Hom Y A) :=
      { toMap := { toFun := fun g => D.comp g (F.counit A), map_add := fun _ _ => D.comp_add_left _ _ _,
                   map_smul := fun _ _ => D.comp_smul_left _ _ _ }
        invMap := { toFun := fun g => D.comp g (F.counitInv A), map_add := fun _ _ => D.comp_add_left _ _ _,
                    map_smul := fun _ _ => D.comp_smul_left _ _ _ }
        left_inv := fun g => by dsimp only; rw [D.assoc, F.counit_left, D.comp_id]
        right_inv := fun g => by dsimp only; rw [D.assoc, F.counit_right, D.comp_id] }
    let eR : KLinIso (D.Hom (F.toFtr.obj (F.invFtr.obj A)) Y) (D.Hom A Y) :=
      { toMap := { toFun := fun g => D.comp (F.counitInv A) g, map_add := fun _ _ => D.comp_add_right _ _ _,
                   map_smul := fun _ _ => D.comp_smul_right _ _ _ }
        invMap := { toFun := fun g => D.comp (F.counit A) g, map_add := fun _ _ => D.comp_add_right _ _ _,
                    map_smul := fun _ _ => D.comp_smul_right _ _ _ }
        left_inv := fun g => by dsimp only; rw [← D.assoc, F.counit_left, D.id_comp]
        right_inv := fun g => by dsimp only; rw [← D.assoc, F.counit_right, D.id_comp] }
    exact ⟨isFinDim_of_iso eL (hA Y).1, isFinDim_of_iso eR (hA Y).2⟩
  let invHomIso : ∀ X Y : D.Obj, KLinIso (D.Hom X Y) (C.Hom (F.invFtr.obj X) (F.invFtr.obj Y)) :=
    fun X Y =>
      { toMap := F.invFtr.map
        invMap :=
          { toFun := fun f => D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y))
            map_add := fun f₁ f₂ => by rw [F.toFtr.map.map_add, D.comp_add_left, D.comp_add_right]
            map_smul := fun a f => by rw [F.toFtr.map.map_smul, D.comp_smul_left, D.comp_smul_right] }
        left_inv := fun g => by
          dsimp only; rw [F.counit_nat g, ← D.assoc, F.counit_right, D.id_comp]
        right_inv := fun f => by
          dsimp only
          have h1 : F.toFtr.map.toFun (F.invFtr.map.toFun
              (D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y)))) =
              F.toFtr.map.toFun f := by
            have h2 := F.counit_nat (D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y)))
            have h3 := congrArg (fun t => D.comp t (F.counitInv Y)) h2
            calc
              F.toFtr.map.toFun (F.invFtr.map.toFun
                  (D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y))))
                  = D.comp (D.comp (F.toFtr.map.toFun (F.invFtr.map.toFun
                      (D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y)))))
                      (F.counit Y)) (F.counitInv Y) := by
                    rw [D.assoc, F.counit_left, D.comp_id]
              _ = D.comp (D.comp (F.counit X)
                    (D.comp (F.counitInv X) (D.comp (F.toFtr.map.toFun f) (F.counit Y))))
                    (F.counitInv Y) := h3
              _ = D.comp (D.comp (F.toFtr.map.toFun f) (F.counit Y)) (F.counitInv Y) := by
                    rw [← D.assoc (F.counit X), F.counit_left, D.id_comp]
              _ = F.toFtr.map.toFun f := by
                    rw [D.assoc, F.counit_left, D.comp_id]
          have h6 := congrArg (equivHomIso F (F.invFtr.obj X) (F.invFtr.obj Y)).invMap.toFun h1
          exact (equivHomIso F _ _).left_inv _ |>.symm.trans (h6.trans ((equivHomIso F _ _).left_inv _)) }
  let d' : RelativeSerreData D S' :=
    { iso := fun A hA B =>
        kLinIso_trans (equivHomAdjIsoLeft F A (S_C.obj (F.invFtr.obj B)))
          (kLinIso_trans (dC.iso (F.invFtr.obj A) (hInvProp A hA) (F.invFtr.obj B))
            (kDualIso (invHomIso B A)))
      nat_left := fun {A₁ A₂} hA₁ hA₂ {B} u α β => by
        dsimp [kLinIso_trans, equivHomAdjIsoLeft, equivHomIso, kDualIso, kLinIso_symm,
          kDualMap, invHomIso, KLinMap.comp]
        have hcomp : C.comp (F.unit (F.invFtr.obj A₂))
            (C.comp (F.invFtr.map.toFun (D.comp (F.counit A₂) (D.comp u α)))
              (F.unitInv (S_C.obj (F.invFtr.obj B)))) =
            C.comp (F.invFtr.map.toFun u)
              (C.comp (F.unit (F.invFtr.obj A₁))
                (C.comp (F.invFtr.map.toFun (D.comp (F.counit A₁) α))
                  (F.unitInv (S_C.obj (F.invFtr.obj B))))) := by
          have hfu : F.toFtr.map.toFun (C.comp (F.unit (F.invFtr.obj A₂))
              (C.comp (F.invFtr.map.toFun (D.comp (F.counit A₂) (D.comp u α)))
                (F.unitInv (S_C.obj (F.invFtr.obj B))))) =
              F.toFtr.map.toFun (C.comp (F.invFtr.map.toFun u)
                (C.comp (F.unit (F.invFtr.obj A₁))
                  (C.comp (F.invFtr.map.toFun (D.comp (F.counit A₁) α))
                    (F.unitInv (S_C.obj (F.invFtr.obj B)))))) := by
            have hL := (equivHomIso F (F.invFtr.obj A₂) (S_C.obj (F.invFtr.obj B))).right_inv
              (D.comp (F.counit A₂) (D.comp u α))
            have hR := (equivHomIso F (F.invFtr.obj A₁) (S_C.obj (F.invFtr.obj B))).right_inv
              (D.comp (F.counit A₁) α)
            dsimp only [S', compKLinFtr, equivHomIso] at α hL hR ⊢
            rw [hL, F.toFtr.map_comp, hR, ← D.assoc, ← F.counit_nat u, D.assoc]
          have h2 := congrArg (equivHomIso F (F.invFtr.obj A₂) (S_C.obj (F.invFtr.obj B))).invMap.toFun hfu
          exact ((equivHomIso F _ _).left_inv _).symm.trans (h2.trans ((equivHomIso F _ _).left_inv _))
        change ((dC.iso (F.invFtr.obj A₂) (hInvProp A₂ hA₂) (F.invFtr.obj B)).toMap.toFun
          (C.comp (F.unit (F.invFtr.obj A₂))
            (C.comp (F.invFtr.map.toFun (D.comp (F.counit A₂) (D.comp u α)))
              (F.unitInv (S_C.obj (F.invFtr.obj B)))))).toFun (F.invFtr.map.toFun β) = _
        rw [hcomp, dC.nat_left (hInvProp A₁ hA₁) (hInvProp A₂ hA₂), ← F.invFtr.map_comp]
        rfl
      nat_right := fun {A} hA {B₁ B₂} v α β => by
        dsimp [S', compKLinFtr, kLinIso_trans, equivHomAdjIsoLeft, equivHomIso, kDualIso,
          kLinIso_symm, kDualMap, invHomIso, KLinMap.comp]
        have hcomp : C.comp (F.unit (F.invFtr.obj A))
            (C.comp (F.invFtr.map.toFun (D.comp (F.counit A)
              (D.comp α (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun v))))))
              (F.unitInv (S_C.obj (F.invFtr.obj B₂)))) =
            C.comp (C.comp (F.unit (F.invFtr.obj A))
              (C.comp (F.invFtr.map.toFun (D.comp (F.counit A) α))
                (F.unitInv (S_C.obj (F.invFtr.obj B₁)))))
              (S_C.map.toFun (F.invFtr.map.toFun v)) := by
          have hfv : F.toFtr.map.toFun (C.comp (F.unit (F.invFtr.obj A))
              (C.comp (F.invFtr.map.toFun (D.comp (F.counit A)
                (D.comp α (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun v))))))
                (F.unitInv (S_C.obj (F.invFtr.obj B₂))))) =
              F.toFtr.map.toFun (C.comp (C.comp (F.unit (F.invFtr.obj A))
                (C.comp (F.invFtr.map.toFun (D.comp (F.counit A) α))
                  (F.unitInv (S_C.obj (F.invFtr.obj B₁)))))
                (S_C.map.toFun (F.invFtr.map.toFun v))) := by
            have hL := (equivHomIso F (F.invFtr.obj A) (S_C.obj (F.invFtr.obj B₂))).right_inv
              (D.comp (F.counit A) (D.comp α (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun v)))))
            have hR := (equivHomIso F (F.invFtr.obj A) (S_C.obj (F.invFtr.obj B₁))).right_inv
              (D.comp (F.counit A) α)
            dsimp only [S', compKLinFtr, equivHomIso] at α hL hR ⊢
            rw [hL, F.toFtr.map_comp, hR, ← D.assoc]
          have h2 := congrArg (equivHomIso F (F.invFtr.obj A) (S_C.obj (F.invFtr.obj B₂))).invMap.toFun hfv
          exact ((equivHomIso F _ _).left_inv _).symm.trans (h2.trans ((equivHomIso F _ _).left_inv _))
        change ((dC.iso (F.invFtr.obj A) (hInvProp A hA) (F.invFtr.obj B₂)).toMap.toFun
          (C.comp (F.unit (F.invFtr.obj A))
            (C.comp (F.invFtr.map.toFun (D.comp (F.counit A)
              (D.comp α (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun v))))))
              (F.unitInv (S_C.obj (F.invFtr.obj B₂)))))).toFun (F.invFtr.map.toFun β) = _
        rw [hcomp, dC.nat_right (hInvProp A hA), ← F.invFtr.map_comp]
        rfl }
  rcases part2c_global_unique d' dD hDetD with ⟨θ, hθ_iso, _, _⟩
  refine ⟨{
    app := fun X => D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X))) (θ.app (F.toFtr.obj X))
    naturality := fun {X Y} f => by
      dsimp [compKLinFtr, KLinMap.comp]
      calc
        D.comp (F.toFtr.map.toFun (S_C.map.toFun f))
            (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit Y))) (θ.app (F.toFtr.obj Y)))
            = D.comp (D.comp (F.toFtr.map.toFun (S_C.map.toFun f))
                (F.toFtr.map.toFun (S_C.map.toFun (F.unit Y)))) (θ.app (F.toFtr.obj Y)) :=
              (D.assoc _ _ _).symm
        _ = D.comp (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))
                (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun (F.toFtr.map.toFun f)))))
                (θ.app (F.toFtr.obj Y)) := by
              rw [← F.toFtr.map_comp, ← S_C.map_comp, F.unit_nat f, S_C.map_comp, F.toFtr.map_comp]
        _ = D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))
                (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.invFtr.map.toFun (F.toFtr.map.toFun f))))
                  (θ.app (F.toFtr.obj Y))) := D.assoc _ _ _
        _ = D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))
                (D.comp (θ.app (F.toFtr.obj X)) (S_D.map.toFun (F.toFtr.map.toFun f))) := by
              have hnat := θ.naturality (F.toFtr.map.toFun f)
              dsimp [S', compKLinFtr, KLinMap.comp] at hnat
              rw [hnat]
        _ = D.comp (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X))) (θ.app (F.toFtr.obj X)))
                (S_D.map.toFun (F.toFtr.map.toFun f)) := (D.assoc _ _ _).symm }, ?_⟩
  intro X
  rcases hθ_iso (F.toFtr.obj X) with ⟨g, hg1, hg2⟩
  refine ⟨D.comp g (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X))), ?_, ?_⟩
  · calc
      D.comp (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X))) (θ.app (F.toFtr.obj X)))
          (D.comp g (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X))))
          = D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))
              (D.comp (D.comp (θ.app (F.toFtr.obj X)) g)
                (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X)))) :=
            (D.assoc _ _ _).trans (congrArg (D.comp _) (D.assoc _ _ _).symm)
      _ = D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))
            (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X))) :=
            congrArg (D.comp _) ((congrArg (fun h => D.comp h _) hg1).trans (D.id_comp _))
      _ = D.id (F.toFtr.obj (S_C.obj X)) := by
            rw [← F.toFtr.map_comp, ← S_C.map_comp, F.unit_left, S_C.map_id, F.toFtr.map_id]
  · calc
      D.comp (D.comp g (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X))))
          (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unit X))) (θ.app (F.toFtr.obj X)))
          = D.comp g (D.comp (D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X)))
              (F.toFtr.map.toFun (S_C.map.toFun (F.unit X)))) (θ.app (F.toFtr.obj X))) :=
            (D.assoc _ _ _).trans (congrArg (D.comp _) (D.assoc _ _ _).symm)
      _ = D.comp g (θ.app (F.toFtr.obj X)) := by
            have hid : D.comp (F.toFtr.map.toFun (S_C.map.toFun (F.unitInv X)))
                (F.toFtr.map.toFun (S_C.map.toFun (F.unit X))) = D.id (S'.obj (F.toFtr.obj X)) := by
              rw [← F.toFtr.map_comp, ← S_C.map_comp, F.unit_right, S_C.map_id, F.toFtr.map_id]; rfl
            exact congrArg (D.comp g) ((congrArg (fun h => D.comp h _) hid).trans (D.id_comp _))
      _ = D.id (S_D.obj (F.toFtr.obj X)) := hg2

/-! ## Section 4: Part 3 — Non-Proper Obstruction via Cantor Diagonalization -/

private def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

private theorem xorRange_eq_of_zero_above (f : Nat → Bool) (N : Nat)
    (hN : ∀ n, N ≤ n → f n = false) : ∀ M, N ≤ M → xorRange M f = xorRange N f := by
  intro M hNM
  induction M with
  | zero =>
    have hN0 : N = 0 := Nat.le_zero.mp hNM
    subst hN0; rfl
  | succ m ih =>
    by_cases hlt : N ≤ m
    · dsimp [xorRange]; rw [ih hlt, hN m hlt]; cases xorRange N f <;> rfl
    · have heq : N = m + 1 := Nat.le_antisymm hNM (Nat.lt_of_not_ge hlt)
      subst heq; rfl

private theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [xorRange]; rw [ih]
    cases xorRange m f <;> cases xorRange m g <;> cases f m <;> cases g m <;> rfl

private theorem xorRange_and (n : Nat) (a : Bool) (f : Nat → Bool) :
    xorRange n (fun i => and a (f i)) = and a (xorRange n f) := by
  induction n with
  | zero => cases a <;> rfl
  | succ m ih =>
    dsimp [xorRange]; rw [ih]
    cases a <;> cases xorRange m f <;> cases f m <;> rfl

private theorem xorRange_delta (n k : Nat) (hk : k < n) (b : Bool) :
    xorRange n (fun i => if i = k then b else false) = b := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    dsimp [xorRange]
    by_cases hkm : k = m
    · subst hkm
      have hzero : ∀ r, r ≤ k → xorRange r (fun i => if i = k then b else false) = false := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r' ihr =>
          dsimp [xorRange]
          rw [ihr (Nat.le_of_succ_le hr), if_neg (Nat.ne_of_lt hr)]; rfl
      rw [hzero k (Nat.le_refl k), if_pos rfl]
      cases b <;> rfl
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      rw [ih hlt, if_neg (Ne.symm hkm)]
      cases b <;> rfl

private def polyMonomial (k : Nat) : F2PolyVec.Carrier :=
  ⟨fun i => if i = k then true else false, ⟨k + 1, fun _ hn => if_neg (Nat.ne_of_gt hn)⟩⟩

private noncomputable def evalSeqFunctional (g : Nat → Bool) : (KDual F2PolyVec).Carrier where
  toFun p := xorRange (Classical.choose p.2) (fun i => and (g i) (p.1 i))
  map_add p q := by
    let Np := Classical.choose p.2
    let Nq := Classical.choose q.2
    let Npq := Classical.choose (F2PolyVec.add p q).2
    let M := max Npq (max Np Nq)
    have hM1 : xorRange Npq (fun i => and (g i) ((F2PolyVec.add p q).1 i)) =
        xorRange M (fun i => and (g i) ((F2PolyVec.add p q).1 i)) :=
      (xorRange_eq_of_zero_above _ Npq (fun n hn => by
        rw [Classical.choose_spec (F2PolyVec.add p q).2 n hn]; cases g n <;> rfl)
        M (Nat.le_max_left _ _)).symm
    have hM2 : xorRange Np (fun i => and (g i) (p.1 i)) =
        xorRange M (fun i => and (g i) (p.1 i)) :=
      (xorRange_eq_of_zero_above _ Np (fun n hn => by
        rw [Classical.choose_spec p.2 n hn]; cases g n <;> rfl)
        M (Nat.le_trans (Nat.le_max_left Np Nq) (Nat.le_max_right _ _))).symm
    have hM3 : xorRange Nq (fun i => and (g i) (q.1 i)) =
        xorRange M (fun i => and (g i) (q.1 i)) :=
      (xorRange_eq_of_zero_above _ Nq (fun n hn => by
        rw [Classical.choose_spec q.2 n hn]; cases g n <;> rfl)
        M (Nat.le_trans (Nat.le_max_right Np Nq) (Nat.le_max_right _ _))).symm
    dsimp only
    rw [hM1, hM2, hM3, ← xorRange_xor]
    have hfun : (fun i => and (g i) ((F2PolyVec.add p q).1 i)) =
        (fun i => xor (and (g i) (p.1 i)) (and (g i) (q.1 i))) := by
      funext i; dsimp [F2PolyVec]; cases g i <;> cases p.1 i <;> cases q.1 i <;> rfl
    rw [hfun]
  map_smul a p := by
    let Np := Classical.choose p.2
    let Nap := Classical.choose (F2PolyVec.smul a p).2
    let M := max Nap Np
    have hM1 : xorRange Nap (fun i => and (g i) ((F2PolyVec.smul a p).1 i)) =
        xorRange M (fun i => and (g i) ((F2PolyVec.smul a p).1 i)) :=
      (xorRange_eq_of_zero_above _ Nap (fun n hn => by
        rw [Classical.choose_spec (F2PolyVec.smul a p).2 n hn]; cases g n <;> rfl)
        M (Nat.le_max_left _ _)).symm
    have hM2 : xorRange Np (fun i => and (g i) (p.1 i)) =
        xorRange M (fun i => and (g i) (p.1 i)) :=
      (xorRange_eq_of_zero_above _ Np (fun n hn => by
        rw [Classical.choose_spec p.2 n hn]; cases g n <;> rfl)
        M (Nat.le_max_right _ _)).symm
    dsimp only
    rw [hM1, hM2, ← xorRange_and]
    have hfun : (fun i => and (g i) ((F2PolyVec.smul a p).1 i)) =
        (fun i => and a (and (g i) (p.1 i))) := by
      funext i; dsimp [F2PolyVec]; cases a <;> cases g i <;> cases p.1 i <;> rfl
    rw [hfun]

private theorem evalSeqFunctional_monomial (g : Nat → Bool) (k : Nat) :
    (evalSeqFunctional g).toFun (polyMonomial k) = g k := by
  dsimp [evalSeqFunctional]
  let N := Classical.choose (polyMonomial k).2
  let M := max N (k + 1)
  have hM : xorRange N (fun i => and (g i) ((polyMonomial k).1 i)) =
      xorRange M (fun i => and (g i) ((polyMonomial k).1 i)) :=
    (xorRange_eq_of_zero_above _ N (fun n hn => by
      rw [Classical.choose_spec (polyMonomial k).2 n hn]; cases g n <;> rfl)
      M (Nat.le_max_left _ _)).symm
  rw [hM]
  have hfun : (fun i => and (g i) ((polyMonomial k).1 i)) =
      (fun i => if i = k then g k else false) := by
    funext i; dsimp [polyMonomial]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl]; cases g i <;> rfl
    · rw [if_neg hik, if_neg hik]; cases g i <;> rfl
  rw [hfun]
  exact xorRange_delta M k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right N (k + 1))) (g k)

private theorem no_inj_seq_nat (ι : (Nat → Bool) → Nat) (hι : ∀ f g, ι f = ι g → f = g) : False := by
  classical
  let diag : Nat → Bool := fun n =>
    if h : ∃ f : Nat → Bool, ι f = n then !(Classical.choose h n) else false
  have hdiag : ∃ f : Nat → Bool, ι f = ι diag := ⟨diag, rfl⟩
  have heq : Classical.choose hdiag = diag := hι _ _ (Classical.choose_spec hdiag)
  have hval : diag (ι diag) = !(Classical.choose hdiag (ι diag)) := by
    dsimp [diag]; exact dif_pos hdiag
  rw [heq] at hval
  cases h : diag (ι diag) <;> rw [h] at hval <;> cases hval

private theorem part3_nonproper_obstruction (C : KLinCat.{0} F2Field)
    (hCount : IsHomCountable C)
    (hEnd : ∃ X : C.Obj, Nonempty (KLinIso (C.Hom X X) F2PolyVec))
    (S : KLinEquiv C C) : ¬ Nonempty (ClassicalSerreData C S) := by
  rintro ⟨dS⟩
  rcases hEnd with ⟨X, ⟨eEnd⟩⟩
  let A := S.invFtr.obj X
  rcases hCount A X with ⟨eNat, heNat⟩
  let postCounit : KLinIso (C.Hom X (S.toFtr.obj A)) (C.Hom X X) :=
    { toMap := { toFun := fun f => C.comp f (S.counit X),
                 map_add := fun _ _ => C.comp_add_left _ _ _,
                 map_smul := fun _ _ => C.comp_smul_left _ _ _ }
      invMap := { toFun := fun f => C.comp f (S.counitInv X),
                  map_add := fun _ _ => C.comp_add_left _ _ _,
                  map_smul := fun _ _ => C.comp_smul_left _ _ _ }
      left_inv := fun f => by dsimp only; rw [C.assoc, S.counit_left, C.comp_id]
      right_inv := fun f => by dsimp only; rw [C.assoc, S.counit_right, C.comp_id] }
  let embed : (Nat → Bool) → Nat := fun g =>
    eNat ((dS.iso A X).invMap.toFun
      ((kDualIso (kLinIso_trans postCounit eEnd)).toMap.toFun (evalSeqFunctional g)))
  apply no_inj_seq_nat embed
  intro g₁ g₂ heq
  have h1 := heNat _ _ heq
  have h2 := congrArg (dS.iso A X).toMap.toFun h1
  rw [(dS.iso A X).right_inv, (dS.iso A X).right_inv] at h2
  have h3 := congrArg (kDualIso (kLinIso_trans postCounit eEnd)).invMap.toFun h2
  rw [(kDualIso _).left_inv, (kDualIso _).left_inv] at h3
  funext k
  have h4 := congrArg (fun φ => φ.toFun (polyMonomial k)) h3
  rw [evalSeqFunctional_monomial, evalSeqFunctional_monomial] at h4
  exact h4

/-! ## Section 5: Part 4 — Concrete Non-Proper `D^b_coh(A^1_{F_2})`-Model `CAff` -/

private abbrev F2Poly := F2PolyVec.Carrier

private def polyOne : F2Poly := polyMonomial 0

private def polyMul (p q : F2Poly) : F2Poly :=
  ⟨fun k => xorRange (k + 1) (fun i => and (p.1 i) (q.1 (k - i))), by
    rcases p.2 with ⟨Np, hp⟩
    rcases q.2 with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    have h0 : ∀ r, r ≤ k + 1 →
        xorRange r (fun i => and (p.1 i) (q.1 (k - i))) = false := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r' ihr =>
        dsimp [xorRange]
        rw [ihr (Nat.le_of_succ_le hr)]
        by_cases h1 : Np ≤ r'
        · rw [hp r' h1]; rfl
        · have h2 : Nq ≤ k - r' := by omega
          rw [hq (k - r') h2]; cases p.1 r' <;> rfl
    exact h0 (k + 1) (Nat.le_refl _)⟩

private theorem polyMul_zero_left (p : F2Poly) : polyMul F2PolyVec.zero p = F2PolyVec.zero := by
  apply Subtype.ext; funext k; dsimp [polyMul, F2PolyVec]
  have h0 : ∀ r, xorRange r (fun i => and false (p.1 (k - i))) = false := by
    intro r; induction r with
    | zero => rfl
    | succ r' ih => dsimp [xorRange]; rw [ih]; rfl
  exact h0 (k + 1)

private theorem polyMul_one_left (p : F2Poly) : polyMul polyOne p = p := by
  apply Subtype.ext; funext k; dsimp [polyMul, polyOne, polyMonomial]
  have hfun : (fun i => and (if i = 0 then true else false) (p.1 (k - i))) =
      (fun i => if i = 0 then p.1 k else false) := by
    funext i
    by_cases hi : i = 0
    · subst hi; rw [if_pos rfl, if_pos rfl, Nat.sub_zero]; cases p.1 k <;> rfl
    · rw [if_neg hi, if_neg hi]; rfl
  rw [hfun]
  exact xorRange_delta (k + 1) 0 (Nat.zero_lt_succ k) (p.1 k)

private theorem xorRange_rev (n : Nat) (f : Nat → Bool) :
    xorRange n (fun i => f (n - 1 - i)) = xorRange n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : ∀ r, r ≤ m + 1 →
        xorRange r (fun i => f (m - i)) =
          xor (xorRange r (fun i => f (m - i))) false := by
      intro r _; cases xorRange r (fun i => f (m - i)) <;> rfl
    clear hstep
    -- prove by splitting off i = 0 on LHS
    have hsplit : ∀ (r : Nat) (g : Nat → Bool),
        xorRange (r + 1) g = xor (g 0) (xorRange r (fun i => g (i + 1))) := by
      intro r g
      induction r with
      | zero => dsimp [xorRange]; cases g 0 <;> rfl
      | succ r' ihr =>
        dsimp [xorRange] at ihr ⊢
        rw [ihr]
        cases g 0 <;> cases xorRange r' (fun i => g (i + 1)) <;> cases g (r' + 1) <;> rfl
    have h1 : (fun i => f (m + 1 - 1 - i)) = (fun i => f (m - i)) := by
      funext i; rw [Nat.add_sub_cancel]
    rw [h1, hsplit m (fun i => f (m - i)), Nat.sub_zero]
    have h2 : (fun i => f (m - (i + 1))) = (fun i => f (m - 1 - i)) := by
      funext i; rw [Nat.sub_sub, Nat.add_comm 1 i]
    rw [h2, ih]
    dsimp [xorRange]
    cases f m <;> cases xorRange m f <;> rfl

private theorem polyMul_comm (p q : F2Poly) : polyMul p q = polyMul q p := by
  apply Subtype.ext; funext k; dsimp [polyMul]
  have h1 := xorRange_rev (k + 1) (fun i => and (p.1 i) (q.1 (k - i)))
  rw [← h1]
  have hfun : ∀ r, r ≤ k + 1 →
      xorRange r (fun i => and (p.1 (k + 1 - 1 - i)) (q.1 (k - (k + 1 - 1 - i)))) =
      xorRange r (fun i => and (q.1 i) (p.1 (k - i))) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r' ih =>
      change xor (xorRange r' _) (and (p.1 (k + 1 - 1 - r')) (q.1 (k - (k + 1 - 1 - r')))) =
        xor (xorRange r' _) (and (q.1 r') (p.1 (k - r')))
      rw [ih (Nat.le_of_succ_le hr)]
      have hsub1 : k + 1 - 1 - r' = k - r' := by omega
      have hsub2 : k - (k - r') = r' := by omega
      rw [hsub1, hsub2]
      cases p.1 (k - r') <;> cases q.1 r' <;> rfl
  exact hfun (k + 1) (Nat.le_refl _)

private theorem polyMul_one_right (p : F2Poly) : polyMul p polyOne = p := by
  rw [polyMul_comm, polyMul_one_left]

private theorem polyMul_add_left (p₁ p₂ q : F2Poly) :
    polyMul (F2PolyVec.add p₁ p₂) q = F2PolyVec.add (polyMul p₁ q) (polyMul p₂ q) := by
  apply Subtype.ext; funext k; dsimp [polyMul, F2PolyVec]
  rw [← xorRange_xor]
  have hfun : (fun i => and (xor (p₁.1 i) (p₂.1 i)) (q.1 (k - i))) =
      (fun i => xor (and (p₁.1 i) (q.1 (k - i))) (and (p₂.1 i) (q.1 (k - i)))) := by
    funext i; cases p₁.1 i <;> cases p₂.1 i <;> cases q.1 (k - i) <;> rfl
  rw [hfun]

private theorem polyMul_add_right (p q₁ q₂ : F2Poly) :
    polyMul p (F2PolyVec.add q₁ q₂) = F2PolyVec.add (polyMul p q₁) (polyMul p q₂) := by
  rw [polyMul_comm, polyMul_add_left, polyMul_comm q₁ p, polyMul_comm q₂ p]

private theorem polyMul_smul_left (a : Bool) (p q : F2Poly) :
    polyMul (F2PolyVec.smul a p) q = F2PolyVec.smul a (polyMul p q) := by
  apply Subtype.ext; funext k; dsimp [polyMul, F2PolyVec]
  rw [← xorRange_and]
  have hfun : (fun i => and (and a (p.1 i)) (q.1 (k - i))) =
      (fun i => and a (and (p.1 i) (q.1 (k - i)))) := by
    funext i; cases a <;> cases p.1 i <;> cases q.1 (k - i) <;> rfl
  rw [hfun]

private theorem polyMul_smul_right (a : Bool) (p q : F2Poly) :
    polyMul p (F2PolyVec.smul a q) = F2PolyVec.smul a (polyMul p q) := by
  rw [polyMul_comm, polyMul_smul_left, polyMul_comm]

private theorem xorRange_swap (m n : Nat) (f : Nat → Nat → Bool) :
    xorRange m (fun i => xorRange n (fun j => f i j)) =
    xorRange n (fun j => xorRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [xorRange]
    have h0 : ∀ r, xorRange r (fun _ => false) = false := by
      intro r; induction r with
      | zero => rfl
      | succ r' ih => dsimp [xorRange]; rw [ih]; rfl
    exact (h0 n).symm
  | succ m' ih =>
    dsimp [xorRange]
    rw [ih, ← xorRange_xor]

private theorem polyMul_assoc (p q r : F2Poly) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  apply Subtype.ext; funext k; dsimp [polyMul]
  -- Rewrite both sides as double sum over i, j < k + 1 with i + j <= k
  let F : Nat → Nat → Bool := fun i j =>
    if i + j ≤ k then and (and (p.1 i) (q.1 j)) (r.1 (k - (i + j))) else false
  have hLHS : xorRange (k + 1) (fun s =>
      and (xorRange (s + 1) (fun i => and (p.1 i) (q.1 (s - i)))) (r.1 (k - s))) =
      xorRange (k + 1) (fun i => xorRange (k + 1) (fun j => F i j)) := by
    -- Express inner sum over s = 0..k
    have h1 : ∀ s, s ≤ k →
        and (xorRange (s + 1) (fun i => and (p.1 i) (q.1 (s - i)))) (r.1 (k - s)) =
        xorRange (k + 1) (fun i => if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false) := by
      intro s hs
      have hcomm : and (xorRange (s + 1) (fun i => and (p.1 i) (q.1 (s - i)))) (r.1 (k - s)) =
          and (r.1 (k - s)) (xorRange (s + 1) (fun i => and (p.1 i) (q.1 (s - i)))) := by
        cases r.1 (k - s) <;> cases xorRange (s + 1) _ <;> rfl
      rw [hcomm, ← xorRange_and]
      have hpad := xorRange_eq_of_zero_above
        (fun i => if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false)
        (s + 1) (fun i hi => if_neg (by omega)) (k + 1) (Nat.succ_le_succ hs)
      rw [hpad]
      have hmatch : ∀ t, t ≤ s + 1 →
          xorRange t (fun i => and (r.1 (k - s)) (and (p.1 i) (q.1 (s - i)))) =
          xorRange t (fun i => if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false) := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t' iht =>
          dsimp [xorRange]; rw [iht (Nat.le_of_succ_le ht), if_pos (by omega)]
          cases r.1 (k - s) <;> cases p.1 t' <;> cases q.1 (s - t') <;> rfl
      exact hmatch (s + 1) (Nat.le_refl _)
    have h2 : ∀ t, t ≤ k + 1 →
        xorRange t (fun s => and (xorRange (s + 1) (fun i => and (p.1 i) (q.1 (s - i)))) (r.1 (k - s))) =
        xorRange t (fun s => xorRange (k + 1) (fun i =>
          if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false)) := by
      intro t ht; induction t with
      | zero => rfl
      | succ t' iht =>
        change xor (xorRange t' _) (and (xorRange (t' + 1) (fun i => and (p.1 i) (q.1 (t' - i)))) (r.1 (k - t'))) =
          xor (xorRange t' _) _
        rw [iht (Nat.le_of_succ_le ht), h1 t' (by omega)]
    rw [h2 (k + 1) (Nat.le_refl _), xorRange_swap]
    have h3 : ∀ t, t ≤ k + 1 →
        xorRange t (fun i => xorRange (k + 1) (fun s =>
          if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false)) =
        xorRange t (fun i => xorRange (k + 1) (fun j => F i j)) := by
      intro t ht; induction t with
      | zero => rfl
      | succ t' iht =>
        change xor (xorRange t' _) _ = xor (xorRange t' _) _
        rw [iht (Nat.le_of_succ_le ht)]
        apply congrArg (xor _)
        -- Shift index s = i + j in inner xorRange (k + 1)
        have hshift : ∀ (i : Nat), i ≤ k →
            xorRange (k + 1) (fun s =>
              if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false) =
            xorRange (k + 1) (fun j => F i j) := by
          intro i hi
          have hlow : ∀ m, m ≤ i →
              xorRange m (fun s => if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false) = false := by
            intro m hm; induction m with
            | zero => rfl
            | succ m' ihm =>
              dsimp [xorRange]; rw [ihm (Nat.le_of_succ_le hm), if_neg (by omega)]; rfl
          have hadd : ∀ d, i + d ≤ k + 1 →
              xorRange (i + d) (fun s => if i ≤ s then and (and (p.1 i) (q.1 (s - i))) (r.1 (k - s)) else false) =
              xorRange d (fun j => F i j) := by
            intro d hd; induction d with
            | zero => rw [Nat.add_zero]; exact hlow i (Nat.le_refl _)
            | succ d' ihd =>
              have hstep : i + (d' + 1) = (i + d') + 1 := by omega
              rw [hstep]; dsimp [xorRange, F]
              rw [ihd (by omega), if_pos (by omega), if_pos (by omega)]
              have hsub : i + d' - i = d' := by omega
              rw [hsub]
          have heq1 : k + 1 = i + (k + 1 - i) := by omega
          have hpad := xorRange_eq_of_zero_above (fun j => F i j) (k + 1 - i)
            (fun j hj => by dsimp [F]; rw [if_neg (by omega)]) (k + 1) (by omega)
          rw [hpad, ← hadd (k + 1 - i) (by omega), ← heq1]
        exact hshift t' (by omega)
    exact h3 (k + 1) (Nat.le_refl _)
  have hRHS : xorRange (k + 1) (fun i =>
      and (p.1 i) (xorRange (k - i + 1) (fun j => and (q.1 j) (r.1 (k - i - j))))) =
      xorRange (k + 1) (fun i => xorRange (k + 1) (fun j => F i j)) := by
    have h1 : ∀ t, t ≤ k + 1 →
        xorRange t (fun i => and (p.1 i) (xorRange (k - i + 1) (fun j => and (q.1 j) (r.1 (k - i - j))))) =
        xorRange t (fun i => xorRange (k + 1) (fun j => F i j)) := by
      intro t ht; induction t with
      | zero => rfl
      | succ t' iht =>
        change xor (xorRange t' _) (and (p.1 t') (xorRange (k - t' + 1) (fun j => and (q.1 j) (r.1 (k - t' - j))))) =
          xor (xorRange t' _) (xorRange (k + 1) (fun j => F t' j))
        rw [iht (Nat.le_of_succ_le ht)]
        apply congrArg (xor _)
        rw [← xorRange_and]
        have hpad := xorRange_eq_of_zero_above (fun j => F t' j) (k - t' + 1)
          (fun j hj => by dsimp [F]; rw [if_neg (by omega)]) (k + 1) (by omega)
        rw [hpad]
        have hmatch : ∀ d, d ≤ k - t' + 1 →
            xorRange d (fun j => and (p.1 t') (and (q.1 j) (r.1 (k - t' - j)))) =
            xorRange d (fun j => F t' j) := by
          intro d hd; induction d with
          | zero => rfl
          | succ d' ihd =>
            dsimp [xorRange, F]; rw [ihd (Nat.le_of_succ_le hd), if_pos (by omega)]
            have hsub : k - t' - d' = k - (t' + d') := by omega
            rw [hsub]
            cases xorRange d' (fun j => F t' j) <;> cases p.1 t' <;> cases q.1 d' <;> cases r.1 (k - (t' + d')) <;> rfl
        exact hmatch (k - t' + 1) (Nat.le_refl _)
    exact h1 (k + 1) (Nat.le_refl _)
  rw [hLHS, hRHS]

private def shiftX (s : Nat) (p : F2Poly) : F2Poly :=
  ⟨fun k => if k < s then false else p.1 (k - s), by
    rcases p.2 with ⟨N, hN⟩
    refine ⟨s + N, fun k hk => ?_⟩
    dsimp only; rw [if_neg (by omega), hN (k - s) (by omega)]⟩

private theorem shiftX_zero (p : F2Poly) : shiftX 0 p = p := by
  apply Subtype.ext; funext k; rfl

private theorem shiftX_add (s₁ s₂ : Nat) (p : F2Poly) :
    shiftX s₁ (shiftX s₂ p) = shiftX (s₁ + s₂) p := by
  apply Subtype.ext; funext k; dsimp [shiftX]
  by_cases h1 : k < s₁
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : k - s₁ < s₂
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
      have hsub : k - s₁ - s₂ = k - (s₁ + s₂) := by omega
      rw [hsub]

private theorem shiftX_polyMul_left (s : Nat) (p q : F2Poly) :
    polyMul (shiftX s p) q = shiftX s (polyMul p q) := by
  apply Subtype.ext; funext k; dsimp [polyMul, shiftX]
  by_cases hk : k < s
  · rw [if_pos hk]
    have h0 : ∀ r, r ≤ k + 1 →
        xorRange r (fun i => and (if i < s then false else p.1 (i - s)) (q.1 (k - i))) = false := by
      intro r hr; induction r with
      | zero => rfl
      | succ r' ih =>
        dsimp [xorRange]; rw [ih (Nat.le_of_succ_le hr), if_pos (by omega)]; rfl
    exact h0 (k + 1) (Nat.le_refl _)
  · rw [if_neg hk]
    have hlow : ∀ m, m ≤ s →
        xorRange m (fun i => and (if i < s then false else p.1 (i - s)) (q.1 (k - i))) = false := by
      intro m hm; induction m with
      | zero => rfl
      | succ m' ih =>
        dsimp [xorRange]; rw [ih (Nat.le_of_succ_le hm), if_pos (by omega)]; rfl
    have hadd : ∀ d, s + d ≤ k + 1 →
        xorRange (s + d) (fun i => and (if i < s then false else p.1 (i - s)) (q.1 (k - i))) =
        xorRange d (fun j => and (p.1 j) (q.1 (k - s - j))) := by
      intro d hd; induction d with
      | zero => rw [Nat.add_zero]; exact hlow s (Nat.le_refl _)
      | succ d' ih =>
        have hstep : s + (d' + 1) = (s + d') + 1 := by omega
        rw [hstep]; dsimp [xorRange]
        rw [ih (by omega), if_neg (by omega)]
        have h1 : s + d' - s = d' := by omega
        have h2 : k - (s + d') = k - s - d' := by omega
        rw [h1, h2]
    have heq : k + 1 = s + (k - s + 1) := by omega
    rw [heq]
    exact hadd (k - s + 1) (by omega)

private theorem shiftX_polyMul_right (s : Nat) (p q : F2Poly) :
    polyMul p (shiftX s q) = shiftX s (polyMul p q) := by
  rw [polyMul_comm, shiftX_polyMul_left, polyMul_comm]

private theorem shiftX_poly_add (s : Nat) (p q : F2Poly) :
    shiftX s (F2PolyVec.add p q) = F2PolyVec.add (shiftX s p) (shiftX s q) := by
  apply Subtype.ext; funext k; dsimp [shiftX, F2PolyVec]
  by_cases hk : k < s
  · simp [hk]
  · simp [hk]

private theorem shiftX_poly_smul (s : Nat) (a : Bool) (p : F2Poly) :
    shiftX s (F2PolyVec.smul a p) = F2PolyVec.smul a (shiftX s p) := by
  apply Subtype.ext; funext k; dsimp [shiftX, F2PolyVec]
  by_cases hk : k < s
  · simp [hk]
  · simp [hk]

private theorem polyMul_trunc_left (p₁ p₂ q : F2Poly) (M : Nat)
    (h : ∀ k, k < M → p₁.1 k = p₂.1 k) :
    ∀ k, k < M → (polyMul p₁ q).1 k = (polyMul p₂ q).1 k := by
  intro k hk; dsimp [polyMul]
  have h0 : ∀ r, r ≤ k + 1 →
      xorRange r (fun i => and (p₁.1 i) (q.1 (k - i))) =
      xorRange r (fun i => and (p₂.1 i) (q.1 (k - i))) := by
    intro r hr; induction r with
    | zero => rfl
    | succ r' ih =>
      dsimp [xorRange]; rw [ih (Nat.le_of_succ_le hr), h r' (by omega)]
  exact h0 (k + 1) (Nat.le_refl _)

private theorem polyMul_trunc_right (p q₁ q₂ : F2Poly) (M : Nat)
    (h : ∀ k, k < M → q₁.1 k = q₂.1 k) :
    ∀ k, k < M → (polyMul p q₁).1 k = (polyMul p q₂).1 k := by
  intro k hk
  rw [polyMul_comm p q₁, polyMul_comm p q₂]
  exact polyMul_trunc_left q₁ q₂ p M h k hk

private theorem shiftX_trunc (s : Nat) (p₁ p₂ : F2Poly) (M : Nat)
    (h : ∀ k, k + s < M → p₁.1 k = p₂.1 k) :
    ∀ k, k < M → (shiftX s p₁).1 k = (shiftX s p₂).1 k := by
  intro k hk; dsimp [shiftX]
  by_cases hks : k < s
  · rw [if_pos hks, if_pos hks]
  · rw [if_neg hks, if_neg hks, h (k - s) (by omega)]

/-! ### Construction of the Non-Proper `D^b_coh(A^1_{F_2})`-Model `CAff` -/

private inductive AffObj : Type where
  | O : Int → AffObj
  | T : Nat → Int → AffObj

private inductive AffHomKind : Type where
  | zero : AffHomKind
  | poly : AffHomKind
  | trunc : Nat → AffHomKind

private abbrev AffVec : AffHomKind → KVec.{0} F2Field
  | .zero => KFinVec F2Field 0
  | .poly => F2PolyVec
  | .trunc m => KFinVec F2Field (m + 1)

private def affToPoly : {K : AffHomKind} → (AffVec K).Carrier → F2Poly
  | .zero, _ => F2PolyVec.zero
  | .poly, p => p
  | .trunc m, v =>
    ⟨fun k => if h : k < m + 1 then v ⟨k, h⟩ else false,
      ⟨m + 1, fun _ hk => dif_neg (Nat.not_lt.mpr hk)⟩⟩

private def affOfPoly : (K : AffHomKind) → F2Poly → (AffVec K).Carrier
  | .zero, _ => fun i => Fin.elim0 i
  | .poly, p => p
  | .trunc _, p => fun i => p.1 i.1

private theorem affOfPoly_zero (K : AffHomKind) :
    affOfPoly K F2PolyVec.zero = (AffVec K).zero := by
  cases K with
  | zero => funext i; exact Fin.elim0 i
  | poly => rfl
  | trunc _ => rfl

private theorem affOfPoly_add (K : AffHomKind) (p q : F2Poly) :
    affOfPoly K (F2PolyVec.add p q) = (AffVec K).add (affOfPoly K p) (affOfPoly K q) := by
  cases K with
  | zero => funext i; exact Fin.elim0 i
  | poly => rfl
  | trunc _ => rfl

private theorem affOfPoly_smul (K : AffHomKind) (a : Bool) (p : F2Poly) :
    affOfPoly K (F2PolyVec.smul a p) = (AffVec K).smul a (affOfPoly K p) := by
  cases K with
  | zero => funext i; exact Fin.elim0 i
  | poly => rfl
  | trunc _ => rfl

private theorem affToPoly_add : {K : AffHomKind} → (x y : (AffVec K).Carrier) →
    affToPoly ((AffVec K).add x y) = F2PolyVec.add (affToPoly x) (affToPoly y)
  | .zero, _, _ => by apply Subtype.ext; funext k; rfl
  | .poly, _, _ => rfl
  | .trunc m, x, y => by
    apply Subtype.ext; funext k; dsimp [affToPoly, F2PolyVec, KFinVec]
    by_cases hk : k < m + 1
    · rw [dif_pos hk, dif_pos hk, dif_pos hk]
    · rw [dif_neg hk, dif_neg hk, dif_neg hk]; rfl

private theorem affToPoly_smul : {K : AffHomKind} → (a : Bool) → (x : (AffVec K).Carrier) →
    affToPoly ((AffVec K).smul a x) = F2PolyVec.smul a (affToPoly x)
  | .zero, a, _ => by apply Subtype.ext; funext k; dsimp [affToPoly, F2PolyVec]; cases a <;> rfl
  | .poly, _, _ => rfl
  | .trunc m, a, x => by
    apply Subtype.ext; funext k; dsimp [affToPoly, F2PolyVec, KFinVec]
    by_cases hk : k < m + 1
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk, dif_neg hk]; cases a <;> rfl

private theorem affOfPoly_toPoly : {K : AffHomKind} → (x : (AffVec K).Carrier) →
    affOfPoly K (affToPoly x) = x
  | .zero, _ => funext fun i => Fin.elim0 i
  | .poly, _ => rfl
  | .trunc m, x => funext fun i => by dsimp [affOfPoly, affToPoly]; simp [i.2]

private theorem affToPoly_ofPoly_trunc (m : Nat) (p : F2Poly) (k : Nat) (hk : k < m + 1) :
    (affToPoly (affOfPoly (.trunc m) p)).1 k = p.1 k := by
  dsimp [affToPoly, affOfPoly]; simp [hk]

private def affHomKind : AffObj → AffObj → AffHomKind
  | .O d₁, .O d₂ => if d₁ = d₂ then .poly else .zero
  | .O d₁, .T m d₂ => if d₁ = d₂ then .trunc m else .zero
  | .T m d₁, .O d₂ => if d₂ = d₁ + 1 then .trunc m else .zero
  | .T m d₁, .T n d₂ => if d₂ = d₁ ∨ d₂ = d₁ + 1 then .trunc (min m n) else .zero

private def affCompActive (A B C : AffObj) : Bool :=
  match affHomKind A B, affHomKind B C, affHomKind A C with
  | .zero, _, _ => false
  | _, .zero, _ => false
  | _, _, .zero => false
  | _, _, _ => true

private def affCompShift : AffObj → AffObj → AffObj → Nat
  | .O _, .T m _, .T n _ => n - min m n
  | .T m _, .T n _, .O _ => m - min m n
  | .T m d₁, .T n d₂, .T k d₃ =>
    if d₂ = d₁ ∧ d₃ = d₁ then n + min m k - min m n - min n k
    else if d₂ = d₁ ∧ d₃ = d₁ + 1 then m - min m n
    else k - min n k
  | _, _, _ => 0

private def affId (A : AffObj) : (AffVec (affHomKind A A)).Carrier :=
  affOfPoly (affHomKind A A) polyOne

private def affComp {A B C : AffObj} (f : (AffVec (affHomKind A B)).Carrier)
    (g : (AffVec (affHomKind B C)).Carrier) : (AffVec (affHomKind A C)).Carrier :=
  if affCompActive A B C then
    affOfPoly (affHomKind A C) (shiftX (affCompShift A B C) (polyMul (affToPoly f) (affToPoly g)))
  else
    (AffVec (affHomKind A C)).zero

private theorem affHomKind_self_O (d : Int) : affHomKind (.O d) (.O d) = .poly := by
  dsimp [affHomKind]; rw [if_pos rfl]

private theorem affHomKind_self_T (m : Nat) (d : Int) : affHomKind (.T m d) (.T m d) = .trunc m := by
  dsimp [affHomKind]; rw [if_pos (Or.inl rfl), Nat.min_self]

private theorem affComp_id_left_arith (A B : AffObj) (h : affHomKind A B ≠ .zero) :
    affCompActive A A B = true ∧ affCompShift A A B = 0 ∧
    (∀ k, (affHomKind A B = .poly → (affToPoly (affId A)).1 k = polyOne.1 k) ∧
          (∀ m, affHomKind A B = .trunc m → k < m + 1 → (affToPoly (affId A)).1 k = polyOne.1 k)) := by
  cases A with
  | O d₁ =>
    have hAA : affHomKind (.O d₁) (.O d₁) = .poly := affHomKind_self_O d₁
    have hact : affCompActive (.O d₁) (.O d₁) B = true := by
      dsimp [affCompActive]; rw [hAA]; cases hB : affHomKind (.O d₁) B with
      | zero => exact absurd hB h
      | poly => rfl
      | trunc _ => rfl
    have hsh : affCompShift (.O d₁) (.O d₁) B = 0 := by cases B <;> rfl
    refine ⟨hact, hsh, fun k => ?_⟩
    have hid : affToPoly (affId (.O d₁)) = polyOne := by
      have hcast : ∀ (K : AffHomKind) (hK : K = .poly), affToPoly (affOfPoly K polyOne) = polyOne := by
        intro K hK; cases hK; rfl
      exact hcast _ hAA
    rw [hid]
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | T m d₁ =>
    have hAA : affHomKind (.T m d₁) (.T m d₁) = .trunc m := affHomKind_self_T m d₁
    have hact : affCompActive (.T m d₁) (.T m d₁) B = true := by
      dsimp [affCompActive]; rw [hAA]; cases hB : affHomKind (.T m d₁) B with
      | zero => exact absurd hB h
      | poly => rfl
      | trunc _ => rfl
    have hsh : affCompShift (.T m d₁) (.T m d₁) B = 0 := by
      cases B with
      | O d₂ => dsimp [affCompShift]; omega
      | T n d₂ =>
        dsimp [affHomKind] at h
        have hd : d₂ = d₁ ∨ d₂ = d₁ + 1 := by
          by_cases h1 : d₂ = d₁ ∨ d₂ = d₁ + 1
          · exact h1
          · exfalso; apply h; rw [if_neg h1]
        dsimp [affCompShift]
        rcases hd with rfl | rfl
        · rw [if_pos ⟨rfl, rfl⟩]; omega
        · rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]; omega
    refine ⟨hact, hsh, fun k => ⟨fun hpoly => ?_, fun r hr hkr => ?_⟩⟩
    · cases B <;> dsimp [affHomKind] at hpoly <;> split at hpoly <;> cases hpoly
    · have hrm : r ≤ m := by
        cases B with
        | O d₂ =>
          dsimp [affHomKind] at hr; split at hr
          · injection hr with hr'; omega
          · cases hr
        | T n d₂ =>
          dsimp [affHomKind] at hr; split at hr
          · injection hr with hr'; omega
          · cases hr
      have hcast : ∀ (K : AffHomKind) (hK : K = .trunc m),
          (affToPoly (affOfPoly K polyOne)).1 k = polyOne.1 k := by
        intro K hK; cases hK; exact affToPoly_ofPoly_trunc m polyOne k (by omega)
      exact hcast _ hAA

private theorem affComp_id_left {A B : AffObj} (f : (AffVec (affHomKind A B)).Carrier) :
    affComp (affId A) f = f := by
  by_cases h0 : affHomKind A B = .zero
  · have hgen : ∀ (K : AffHomKind) (hK : K = .zero) (x y : (AffVec K).Carrier), x = y := by
      intro K hK x y; cases hK; funext i; exact Fin.elim0 i
    exact hgen _ h0 _ _
  · rcases affComp_id_left_arith A B h0 with ⟨hact, hsh, hid⟩
    dsimp [affComp]
    rw [if_pos hact, hsh, shiftX_zero]
    have hgen : ∀ (K : AffHomKind) (hK : affHomKind A B = K)
        (x : (AffVec K).Carrier) (p : F2Poly),
        (K = .poly → p = affToPoly x) →
        (∀ m, K = .trunc m → ∀ k, k < m + 1 → p.1 k = (affToPoly x).1 k) →
        affOfPoly K p = x := by
      intro K _ x p hp ht
      cases K with
      | zero => funext i; exact Fin.elim0 i
      | poly => exact hp rfl
      | trunc m =>
        funext i; dsimp [affOfPoly]
        rw [ht m rfl i.1 i.2]; dsimp [affToPoly]; simp [i.2]
    apply hgen (affHomKind A B) rfl f _
    · intro hpoly
      have h1 : affToPoly (affId A) = polyOne := by
        apply Subtype.ext; funext k; exact (hid k).1 hpoly
      rw [h1, polyMul_one_left]
    · intro m hm k hk
      have h1 := polyMul_trunc_left (affToPoly (affId A)) polyOne (affToPoly f) (m + 1)
        (fun j hj => (hid j).2 m hm hj) k hk
      rw [h1, polyMul_one_left]

private theorem affComp_id_right_arith (A B : AffObj) (h : affHomKind A B ≠ .zero) :
    affCompActive A B B = true ∧ affCompShift A B B = 0 ∧
    (∀ k, (affHomKind A B = .poly → (affToPoly (affId B)).1 k = polyOne.1 k) ∧
          (∀ m, affHomKind A B = .trunc m → k < m + 1 → (affToPoly (affId B)).1 k = polyOne.1 k)) := by
  cases B with
  | O d₂ =>
    have hBB : affHomKind (.O d₂) (.O d₂) = .poly := affHomKind_self_O d₂
    have hact : affCompActive A (.O d₂) (.O d₂) = true := by
      dsimp [affCompActive]; rw [hBB]; cases hA : affHomKind A (.O d₂) with
      | zero => exact absurd hA h
      | poly => rfl
      | trunc _ => rfl
    have hsh : affCompShift A (.O d₂) (.O d₂) = 0 := by cases A <;> rfl
    refine ⟨hact, hsh, fun k => ?_⟩
    have hid : affToPoly (affId (.O d₂)) = polyOne := by
      have hcast : ∀ (K : AffHomKind) (hK : K = .poly), affToPoly (affOfPoly K polyOne) = polyOne := by
        intro K hK; cases hK; rfl
      exact hcast _ hBB
    rw [hid]
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | T n d₂ =>
    have hBB : affHomKind (.T n d₂) (.T n d₂) = .trunc n := affHomKind_self_T n d₂
    have hact : affCompActive A (.T n d₂) (.T n d₂) = true := by
      dsimp [affCompActive]; rw [hBB]; cases hA : affHomKind A (.T n d₂) with
      | zero => exact absurd hA h
      | poly => rfl
      | trunc _ => rfl
    have hsh : affCompShift A (.T n d₂) (.T n d₂) = 0 := by
      cases A with
      | O d₁ => dsimp [affCompShift]; omega
      | T m d₁ =>
        dsimp [affHomKind] at h
        have hd : d₂ = d₁ ∨ d₂ = d₁ + 1 := by
          by_cases h1 : d₂ = d₁ ∨ d₂ = d₁ + 1
          · exact h1
          · exfalso; apply h; rw [if_neg h1]
        dsimp [affCompShift]
        rcases hd with rfl | rfl
        · rw [if_pos ⟨rfl, rfl⟩]; omega
        · rw [if_neg (by omega), if_neg (by omega)]; omega
    refine ⟨hact, hsh, fun k => ⟨fun hpoly => ?_, fun r hr hkr => ?_⟩⟩
    · cases A <;> dsimp [affHomKind] at hpoly <;> split at hpoly <;> cases hpoly
    · have hrn : r ≤ n := by
        cases A with
        | O d₁ =>
          dsimp [affHomKind] at hr; split at hr
          · injection hr with hr'; omega
          · cases hr
        | T m d₁ =>
          dsimp [affHomKind] at hr; split at hr
          · injection hr with hr'; omega
          · cases hr
      have hcast : ∀ (K : AffHomKind) (hK : K = .trunc n),
          (affToPoly (affOfPoly K polyOne)).1 k = polyOne.1 k := by
        intro K hK; cases hK; exact affToPoly_ofPoly_trunc n polyOne k (by omega)
      exact hcast _ hBB

private theorem affComp_id_right {A B : AffObj} (f : (AffVec (affHomKind A B)).Carrier) :
    affComp f (affId B) = f := by
  by_cases h0 : affHomKind A B = .zero
  · have hgen : ∀ (K : AffHomKind) (hK : K = .zero) (x y : (AffVec K).Carrier), x = y := by
      intro K hK x y; cases hK; funext i; exact Fin.elim0 i
    exact hgen _ h0 _ _
  · rcases affComp_id_right_arith A B h0 with ⟨hact, hsh, hid⟩
    dsimp [affComp]
    rw [if_pos hact, hsh, shiftX_zero]
    have hgen : ∀ (K : AffHomKind) (hK : affHomKind A B = K)
        (x : (AffVec K).Carrier) (p : F2Poly),
        (K = .poly → p = affToPoly x) →
        (∀ m, K = .trunc m → ∀ k, k < m + 1 → p.1 k = (affToPoly x).1 k) →
        affOfPoly K p = x := by
      intro K _ x p hp ht
      cases K with
      | zero => funext i; exact Fin.elim0 i
      | poly => exact hp rfl
      | trunc m =>
        funext i; dsimp [affOfPoly]
        rw [ht m rfl i.1 i.2]; dsimp [affToPoly]; simp [i.2]
    apply hgen (affHomKind A B) rfl f _
    · intro hpoly
      have h1 : affToPoly (affId B) = polyOne := by
        apply Subtype.ext; funext k; exact (hid k).1 hpoly
      rw [h1, polyMul_one_right]
    · intro m hm k hk
      have h1 := polyMul_trunc_right (affToPoly f) (affToPoly (affId B)) polyOne (m + 1)
        (fun j hj => (hid j).2 m hm hj) k hk
      rw [h1, polyMul_one_right]

private theorem affComp_zero_left {A B C : AffObj} (g : (AffVec (affHomKind B C)).Carrier) :
    affComp (A := A) (AffVec (affHomKind A B)).zero g = (AffVec (affHomKind A C)).zero := by
  dsimp [affComp]
  by_cases hact : affCompActive A B C = true
  · rw [if_pos hact]
    have h0 : affToPoly (K := affHomKind A B) (AffVec (affHomKind A B)).zero = F2PolyVec.zero := by
      cases affHomKind A B with
      | zero => rfl
      | poly => rfl
      | trunc m =>
        apply Subtype.ext; funext k; dsimp [affToPoly, KFinVec, F2PolyVec]
        simp
    rw [h0, polyMul_zero_left]
    have hs : shiftX (affCompShift A B C) F2PolyVec.zero = F2PolyVec.zero := by
      apply Subtype.ext; funext k; dsimp [shiftX, F2PolyVec]
      by_cases hk : k < affCompShift A B C <;> simp [hk]
    rw [hs, affOfPoly_zero]
  · rw [if_neg hact]

private theorem affComp_zero_right {A B C : AffObj} (f : (AffVec (affHomKind A B)).Carrier) :
    affComp (C := C) f (AffVec (affHomKind B C)).zero = (AffVec (affHomKind A C)).zero := by
  dsimp [affComp]
  by_cases hact : affCompActive A B C = true
  · rw [if_pos hact]
    have h0 : affToPoly (K := affHomKind B C) (AffVec (affHomKind B C)).zero = F2PolyVec.zero := by
      cases affHomKind B C with
      | zero => rfl
      | poly => rfl
      | trunc m =>
        apply Subtype.ext; funext k; dsimp [affToPoly, KFinVec, F2PolyVec]
        simp
    rw [h0, polyMul_comm, polyMul_zero_left]
    have hs : shiftX (affCompShift A B C) F2PolyVec.zero = F2PolyVec.zero := by
      apply Subtype.ext; funext k; dsimp [shiftX, F2PolyVec]
      by_cases hk : k < affCompShift A B C <;> simp [hk]
    rw [hs, affOfPoly_zero]
  · rw [if_neg hact]

private def affEdge : AffObj → AffObj → Prop
  | .O d₁, .O d₂ => d₁ = d₂
  | .O d₁, .T _ d₂ => d₁ = d₂
  | .T _ d₁, .O d₂ => d₂ = d₁ + 1
  | .T _ d₁, .T _ d₂ => d₁ ≤ d₂ ∧ d₂ ≤ d₁ + 1

private theorem affHomKind_ne_zero (A B : AffObj) :
    (affHomKind A B ≠ .zero) ↔ affEdge A B := by
  cases A with
  | O d₁ =>
    cases B with
    | O d₂ =>
      dsimp [affHomKind, affEdge]
      by_cases h : d₁ = d₂ <;> simp [h]
    | T m d₂ =>
      dsimp [affHomKind, affEdge]
      by_cases h : d₁ = d₂ <;> simp [h]
  | T m d₁ =>
    cases B with
    | O d₂ =>
      dsimp [affHomKind, affEdge]
      by_cases h : d₂ = d₁ + 1 <;> simp [h]
    | T n d₂ =>
      dsimp [affHomKind, affEdge]
      by_cases h : d₂ = d₁ ∨ d₂ = d₁ + 1
      · simp [h]; omega
      · simp [h]; omega

private theorem affCompActive_eq_true (A B C : AffObj) :
    affCompActive A B C = true ↔ affEdge A B ∧ affEdge B C ∧ affEdge A C := by
  rw [← affHomKind_ne_zero A B, ← affHomKind_ne_zero B C, ← affHomKind_ne_zero A C]
  dsimp [affCompActive]
  cases affHomKind A B <;> cases affHomKind B C <;> cases affHomKind A C <;> simp

private theorem affCompActive_assoc (A B C D : AffObj) :
    (affCompActive A B C && affCompActive A C D) =
      (affCompActive B C D && affCompActive A B D) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, affCompActive_eq_true]
  cases A <;> cases B <;> cases C <;> cases D <;> dsimp [affEdge] <;> omega

private theorem affComp_assoc_arith (A B C D : AffObj) :
    (affCompActive A B C && affCompActive A C D) =
      (affCompActive B C D && affCompActive A B D) ∧
    (affCompActive A B C = true → affCompActive A C D = true →
      affCompShift A B C + affCompShift A C D = affCompShift B C D + affCompShift A B D ∧
      (∀ dAD, affHomKind A D = .trunc dAD →
        (∀ dAC, affHomKind A C = .trunc dAC → dAD ≤ dAC + affCompShift A C D) ∧
        (∀ dBD, affHomKind B D = .trunc dBD → dAD ≤ dBD + affCompShift A B D))) := by
  refine ⟨affCompActive_assoc A B C D, fun h1 h2 => ?_⟩
  have h1' := (affCompActive_eq_true A B C).mp h1
  have h2' := (affCompActive_eq_true A C D).mp h2
  cases A with
  | O d₁ =>
    cases B with
    | O d₂ =>
      cases C with
      | O d₃ =>
        cases D with
        | O d₄ =>
          dsimp [affEdge] at h1' h2'
          rcases h1' with ⟨rfl, rfl, _⟩; rcases h2' with ⟨_, rfl, _⟩
          simp [affCompShift, affHomKind]
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          rcases h1' with ⟨rfl, rfl, _⟩; rcases h2' with ⟨_, rfl, _⟩
          simp [affCompShift, affHomKind]
      | T n d₃ =>
        cases D with
        | O d₄ =>
          dsimp [affEdge] at h1' h2'; omega
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          have h12 : d₁ = d₂ := h1'.1
          have h23 : d₂ = d₃ := h1'.2.1
          have h14 : d₁ = d₄ := h2'.2.2
          subst h12; subst h23; subst h14
          simp [affCompShift, affHomKind]; omega
    | T m d₂ =>
      cases C with
      | O d₃ =>
        cases D with
        | O d₄ => dsimp [affEdge] at h1' h2'; omega
        | T k d₄ => dsimp [affEdge] at h1' h2'; omega
      | T n d₃ =>
        cases D with
        | O d₄ => dsimp [affEdge] at h1' h2'; omega
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          have h12 : d₁ = d₂ := h1'.1
          have h13 : d₁ = d₃ := h1'.2.2
          have h14 : d₁ = d₄ := h2'.2.2
          subst h12; subst h13; subst h14
          refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC)), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD))⟩⟩
  | T m d₁ =>
    cases B with
    | O d₂ =>
      cases C with
      | O d₃ =>
        cases D with
        | O d₄ =>
          dsimp [affEdge] at h1' h2'
          have h12 : d₂ = d₁ + 1 := h1'.1
          have h23 : d₂ = d₃ := h1'.2.1
          have h34 : d₃ = d₄ := h2'.2.1
          subst h23; subst h34; subst h12
          simp [affCompShift, affHomKind]
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          have h12 : d₂ = d₁ + 1 := h1'.1
          have h23 : d₂ = d₃ := h1'.2.1
          have h34 : d₃ = d₄ := h2'.2.1
          subst h23; subst h34; subst h12
          refine ⟨by rfl, fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC)), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD))⟩⟩
      | T n d₃ =>
        cases D with
        | O d₄ => dsimp [affEdge] at h1' h2'; omega
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          have h12 : d₂ = d₁ + 1 := h1'.1
          have h23 : d₂ = d₃ := h1'.2.1
          have h4 : d₄ = d₁ + 1 := by omega
          subst h23; subst h12; subst h4
          refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC) | split), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD))⟩⟩
    | T n d₂ =>
      cases C with
      | O d₃ =>
        cases D with
        | O d₄ =>
          dsimp [affEdge] at h1' h2'
          have h21 : d₂ = d₁ := by omega
          have h3 : d₃ = d₁ + 1 := by omega
          have h4 : d₄ = d₁ + 1 := by omega
          subst h21; subst h3; subst h4
          refine ⟨by dsimp [affCompShift]; omega, fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC)), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD))⟩⟩
        | T k d₄ =>
          dsimp [affEdge] at h1' h2'
          have h21 : d₂ = d₁ := by omega
          have h3 : d₃ = d₁ + 1 := by omega
          have h4 : d₄ = d₁ + 1 := by omega
          subst h21; subst h3; subst h4
          refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC)), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD) | split)⟩⟩
      | T k d₃ =>
        cases D with
        | O d₄ =>
          dsimp [affEdge] at h1' h2'
          have h4 : d₄ = d₁ + 1 := h2'.2.2
          have h21 : d₂ = d₁ := by omega
          have h31 : d₃ = d₁ := by omega
          subst h21; subst h31; subst h4
          refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC)), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD))⟩⟩
        | T l d₄ =>
          dsimp [affEdge] at h1' h2'
          have hcases :
              (d₂ = d₁ ∧ d₃ = d₁ ∧ d₄ = d₁) ∨
              (d₂ = d₁ ∧ d₃ = d₁ ∧ d₄ = d₁ + 1) ∨
              (d₂ = d₁ ∧ d₃ = d₁ + 1 ∧ d₄ = d₁ + 1) ∨
              (d₂ = d₁ + 1 ∧ d₃ = d₁ + 1 ∧ d₄ = d₁ + 1) := by omega
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC) | split), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD) | split)⟩⟩
          · refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC) | split), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD) | split)⟩⟩
          · refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC) | split), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD) | split)⟩⟩
          · refine ⟨by dsimp [affCompShift]; repeat' (first | omega | split), fun _ hAD => ⟨fun _ hAC => by dsimp [affCompShift, affHomKind] at hAD hAC ⊢; repeat' (first | omega | split at hAD | split at hAC | (cases hAD; cases hAC) | split), fun _ hBD => by dsimp [affCompShift, affHomKind] at hAD hBD ⊢; repeat' (first | omega | split at hAD | split at hBD | (cases hAD; cases hBD) | split)⟩⟩

private theorem affComp_assoc {A B C D : AffObj}
    (f : (AffVec (affHomKind A B)).Carrier)
    (g : (AffVec (affHomKind B C)).Carrier)
    (h : (AffVec (affHomKind C D)).Carrier) :
    affComp (affComp f g) h = affComp f (affComp g h) := by
  have ⟨hactEq, harith⟩ := affComp_assoc_arith A B C D
  by_cases h1 : affCompActive A B C = true
  · by_cases h2 : affCompActive A C D = true
    · have h34 : (affCompActive B C D && affCompActive A B D) = true := by
        rw [← hactEq, h1, h2]; rfl
      have h3 : affCompActive B C D = true := by
        cases hb : affCompActive B C D with
        | true => rfl
        | false => rw [hb] at h34; cases h34
      have h4 : affCompActive A B D = true := by
        cases hb : affCompActive A B D with
        | true => rfl
        | false => rw [hb, h3] at h34; cases h34
      rcases harith h1 h2 with ⟨hshEq, htrunc⟩
      dsimp [affComp]
      rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      cases hAD : affHomKind A D with
      | zero => funext i; exact Fin.elim0 i
      | poly =>
        have h1' := (affCompActive_eq_true A B C).mp h1
        have h2' := (affCompActive_eq_true A C D).mp h2
        have hAC : affHomKind A C = .poly := by
          cases A <;> cases C <;> cases D <;> dsimp [affHomKind, affEdge] at hAD h1' h2' ⊢
          all_goals try omega
          all_goals try (split at hAD <;> cases hAD)
          rw [if_pos (by omega)]
        have h3' := (affCompActive_eq_true B C D).mp h3
        have h4' := (affCompActive_eq_true A B D).mp h4
        have hBD : affHomKind B D = .poly := by
          cases A <;> cases B <;> cases D <;> dsimp [affHomKind, affEdge] at hAD h3' h4' ⊢
          all_goals try omega
          all_goals try (split at hAD <;> cases hAD)
          rw [if_pos (by omega)]
        have hL : affToPoly (K := affHomKind A C) (affOfPoly (affHomKind A C)
            (shiftX (affCompShift A B C) (polyMul (affToPoly f) (affToPoly g)))) =
            shiftX (affCompShift A B C) (polyMul (affToPoly f) (affToPoly g)) := by
          rw [hAC]; rfl
        have hR : affToPoly (K := affHomKind B D) (affOfPoly (affHomKind B D)
            (shiftX (affCompShift B C D) (polyMul (affToPoly g) (affToPoly h)))) =
            shiftX (affCompShift B C D) (polyMul (affToPoly g) (affToPoly h)) := by
          rw [hBD]; rfl
        change shiftX (affCompShift A C D) (polyMul (affToPoly (affOfPoly (affHomKind A C) _)) (affToPoly h)) =
          shiftX (affCompShift A B D) (polyMul (affToPoly f) (affToPoly (affOfPoly (affHomKind B D) _)))
        rw [hL, hR, shiftX_polyMul_left, shiftX_polyMul_right, shiftX_add, shiftX_add,
          Nat.add_comm (affCompShift A C D), Nat.add_comm (affCompShift A B D),
          hshEq, polyMul_assoc]
      | trunc dAD =>
        rcases htrunc dAD hAD with ⟨hACb, hBDb⟩
        funext i
        change (shiftX (affCompShift A C D) (polyMul (affToPoly (affOfPoly (affHomKind A C) _)) (affToPoly h))).1 i.1 =
          (shiftX (affCompShift A B D) (polyMul (affToPoly f) (affToPoly (affOfPoly (affHomKind B D) _)))).1 i.1
        have hL : (shiftX (affCompShift A C D) (polyMul
            (affToPoly (affOfPoly (affHomKind A C)
              (shiftX (affCompShift A B C) (polyMul (affToPoly f) (affToPoly g)))))
            (affToPoly h))).1 i.1 =
          (shiftX (affCompShift A C D) (polyMul
            (shiftX (affCompShift A B C) (polyMul (affToPoly f) (affToPoly g)))
            (affToPoly h))).1 i.1 := by
          apply shiftX_trunc (affCompShift A C D) _ _ (dAD + 1) _ i.1 i.2
          intro k hk
          apply polyMul_trunc_left _ _ _ (k + 1) _ k (Nat.lt_succ_self k)
          intro j hj
          cases hAC : affHomKind A C with
          | zero =>
            exact absurd hAC ((affHomKind_ne_zero A C).mpr ((affCompActive_eq_true A B C).mp h1).2.2)
          | poly => rfl
          | trunc dAC =>
            exact affToPoly_ofPoly_trunc dAC _ j (by have := hACb dAC hAC; omega)
        have hR : (shiftX (affCompShift A B D) (polyMul (affToPoly f)
            (affToPoly (affOfPoly (affHomKind B D)
              (shiftX (affCompShift B C D) (polyMul (affToPoly g) (affToPoly h))))))).1 i.1 =
          (shiftX (affCompShift A B D) (polyMul (affToPoly f)
            (shiftX (affCompShift B C D) (polyMul (affToPoly g) (affToPoly h))))).1 i.1 := by
          apply shiftX_trunc (affCompShift A B D) _ _ (dAD + 1) _ i.1 i.2
          intro k hk
          apply polyMul_trunc_right _ _ _ (k + 1) _ k (Nat.lt_succ_self k)
          intro j hj
          cases hBD : affHomKind B D with
          | zero =>
            exact absurd hBD ((affHomKind_ne_zero B D).mpr ((affCompActive_eq_true B C D).mp h3).2.2)
          | poly => rfl
          | trunc dBD =>
            exact affToPoly_ofPoly_trunc dBD _ j (by have := hBDb dBD hBD; omega)
        rw [hL, hR, shiftX_polyMul_left, shiftX_polyMul_right, shiftX_add, shiftX_add,
          Nat.add_comm (affCompShift A C D), Nat.add_comm (affCompShift A B D),
          hshEq, polyMul_assoc]
    · have h34 : (affCompActive B C D && affCompActive A B D) = false := by
        rw [← hactEq, h1, Bool.eq_false_iff.mpr h2]; rfl
      have hLHS : affComp (affComp f g) h = (AffVec (affHomKind A D)).zero := by
        dsimp [affComp]; rw [if_neg h2]
      have hRHS : affComp f (affComp g h) = (AffVec (affHomKind A D)).zero := by
        cases h3 : affCompActive B C D with
        | false =>
          have hgh : affComp g h = (AffVec (affHomKind B D)).zero := by
            dsimp [affComp]; rw [h3]; rfl
          rw [hgh, affComp_zero_right]
        | true =>
          have h4 : affCompActive A B D = false := by
            rw [h3] at h34; exact h34
          dsimp [affComp]; rw [h4]; rfl
      rw [hLHS, hRHS]
  · have h34 : (affCompActive B C D && affCompActive A B D) = false := by
      rw [← hactEq, Bool.eq_false_iff.mpr h1]; rfl
    have hLHS : affComp (affComp f g) h = (AffVec (affHomKind A D)).zero := by
      have hfg : affComp f g = (AffVec (affHomKind A C)).zero := by
        dsimp [affComp]; rw [if_neg h1]
      rw [hfg, affComp_zero_left]
    have hRHS : affComp f (affComp g h) = (AffVec (affHomKind A D)).zero := by
      cases h3 : affCompActive B C D with
      | false =>
        have hgh : affComp g h = (AffVec (affHomKind B D)).zero := by
          dsimp [affComp]; rw [h3]; rfl
        rw [hgh, affComp_zero_right]
      | true =>
        have h4 : affCompActive A B D = false := by
          rw [h3] at h34; exact h34
        dsimp [affComp]; rw [h4]; rfl
    rw [hLHS, hRHS]

private def CAff : KLinCat.{0} F2Field where
  Obj := AffObj
  Hom A B := AffVec (affHomKind A B)
  id := affId
  comp := affComp
  id_comp := affComp_id_left
  comp_id := affComp_id_right
  assoc := affComp_assoc
  comp_add_left {X Y Z} f₁ f₂ g := by
    dsimp [affComp]
    by_cases hact : affCompActive X Y Z = true
    · simp only [if_pos hact, affToPoly_add, polyMul_add_left, shiftX_poly_add, affOfPoly_add]
    · simp only [if_neg hact]; exact (kvec_add_zero _ _).symm
  comp_smul_left {X Y Z} a f g := by
    dsimp [affComp]
    by_cases hact : affCompActive X Y Z = true
    · simp only [if_pos hact, affToPoly_smul, polyMul_smul_left, shiftX_poly_smul, affOfPoly_smul]
    · simp only [if_neg hact]; exact (kvec_smul_zero _ _).symm
  comp_add_right {X Y Z} f g₁ g₂ := by
    dsimp [affComp]
    by_cases hact : affCompActive X Y Z = true
    · simp only [if_pos hact, affToPoly_add, polyMul_add_right, shiftX_poly_add, affOfPoly_add]
    · simp only [if_neg hact]; exact (kvec_add_zero _ _).symm
  comp_smul_right {X Y Z} a f g := by
    dsimp [affComp]
    by_cases hact : affCompActive X Y Z = true
    · simp only [if_pos hact, affToPoly_smul, polyMul_smul_right, shiftX_poly_smul, affOfPoly_smul]
    · simp only [if_neg hact]; exact (kvec_smul_zero _ _).symm

private def affShiftObj (k : Int) : AffObj → AffObj
  | .O d => .O (d + k)
  | .T m d => .T m (d + k)

private theorem affHomKind_shift (k : Int) (A B : AffObj) :
    affHomKind (affShiftObj k A) (affShiftObj k B) = affHomKind A B := by
  cases A with
  | O d₁ =>
    cases B with
    | O d₂ =>
      dsimp [affHomKind, affShiftObj]
      by_cases h : d₁ = d₂
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    | T m d₂ =>
      dsimp [affHomKind, affShiftObj]
      by_cases h : d₁ = d₂
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  | T m d₁ =>
    cases B with
    | O d₂ =>
      dsimp [affHomKind, affShiftObj]
      by_cases h : d₂ = d₁ + 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    | T n d₂ =>
      dsimp [affHomKind, affShiftObj]
      by_cases h : d₂ = d₁ ∨ d₂ = d₁ + 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]

private theorem affCompActive_shift (k : Int) (A B C : AffObj) :
    affCompActive (affShiftObj k A) (affShiftObj k B) (affShiftObj k C) = affCompActive A B C := by
  dsimp [affCompActive]; rw [affHomKind_shift, affHomKind_shift, affHomKind_shift]

private theorem affCompShift_shift (k : Int) (A B C : AffObj) :
    affCompShift (affShiftObj k A) (affShiftObj k B) (affShiftObj k C) = affCompShift A B C := by
  cases A with
  | O _ => cases B <;> cases C <;> rfl
  | T m d₁ =>
    cases B with
    | O _ => cases C <;> rfl
    | T n d₂ =>
      cases C with
      | O _ => rfl
      | T l d₃ =>
        dsimp [affCompShift, affShiftObj]
        by_cases h1 : d₂ = d₁ ∧ d₃ = d₁
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
          by_cases h2 : d₂ = d₁ ∧ d₃ = d₁ + 1
          · rw [if_pos (by omega), if_pos h2]
          · rw [if_neg (by omega), if_neg h2]

private def affCast {K₁ K₂ : AffHomKind} (h : K₁ = K₂) : KLinMap (AffVec K₁) (AffVec K₂) where
  toFun x := h ▸ x
  map_add x y := by cases h; rfl
  map_smul a x := by cases h; rfl

private theorem affToPoly_cast {K₁ K₂ : AffHomKind} (h : K₁ = K₂) (x : (AffVec K₁).Carrier) :
    affToPoly (h ▸ x) = affToPoly x := by
  cases h; rfl

private theorem affOfPoly_cast {K₁ K₂ : AffHomKind} (h : K₁ = K₂) (p : F2Poly) :
    h ▸ affOfPoly K₁ p = affOfPoly K₂ p := by
  cases h; rfl

private theorem affZero_cast {K₁ K₂ : AffHomKind} (h : K₁ = K₂) :
    h ▸ (AffVec K₁).zero = (AffVec K₂).zero := by
  cases h; rfl

private def affShiftFtr (k : Int) : KLinFtr CAff CAff where
  obj := affShiftObj k
  map := affCast (affHomKind_shift k _ _).symm
  map_id A := by
    dsimp [affCast, CAff, affId]
    exact affOfPoly_cast (affHomKind_shift k A A).symm polyOne
  map_comp {X Y Z} f g := by
    dsimp [affCast, CAff, affComp]
    rw [affCompActive_shift k X Y Z, affCompShift_shift k X Y Z]
    have hf : affToPoly ((affCast (affHomKind_shift k X Y).symm).toFun f) = affToPoly f :=
      affToPoly_cast (affHomKind_shift k X Y).symm f
    have hg : affToPoly ((affCast (affHomKind_shift k Y Z).symm).toFun g) = affToPoly g :=
      affToPoly_cast (affHomKind_shift k Y Z).symm g
    dsimp [affCast] at hf hg
    rw [hf, hg]
    by_cases hact : affCompActive X Y Z = true
    · rw [if_pos hact, if_pos hact, affOfPoly_cast]
    · rw [if_neg hact, if_neg hact]
      exact affZero_cast (affHomKind_shift k X Z).symm

private theorem affShiftObj_cancel (A : AffObj) : affShiftObj (-1) (affShiftObj 1 A) = A := by
  cases A <;> dsimp [affShiftObj] <;> congr 1 <;> omega

private theorem affShiftObj_cancel' (A : AffObj) : affShiftObj 1 (affShiftObj (-1) A) = A := by
  cases A <;> dsimp [affShiftObj] <;> congr 1 <;> omega

private def affIdCast {A B : AffObj} (h : A = B) : (CAff.Hom A B).Carrier :=
  h ▸ affId A

private theorem affIdCast_comp_symm {A B : AffObj} (h : A = B) :
    CAff.comp (affIdCast h) (affIdCast h.symm) = CAff.id A := by
  cases h; exact affComp_id_left (affId A)

private theorem affIdCast_nat {X Y X' Y' : AffObj} (hX : X = X') (hY : Y = Y')
    (f : (CAff.Hom X Y).Carrier) (g : (CAff.Hom X' Y').Carrier)
    (hfg : affToPoly g = affToPoly f) :
    CAff.comp f (affIdCast hY) = CAff.comp (affIdCast hX) g := by
  cases hX; cases hY
  dsimp [affIdCast, CAff]
  rw [affComp_id_right f, affComp_id_left g]
  rw [← affOfPoly_toPoly f, ← affOfPoly_toPoly g, hfg]

private def affShiftEquiv : KLinEquiv CAff CAff where
  toFtr := affShiftFtr 1
  invFtr := affShiftFtr (-1)
  unit X := affIdCast (affShiftObj_cancel X).symm
  unitInv X := affIdCast (affShiftObj_cancel X)
  unit_left X := affIdCast_comp_symm (affShiftObj_cancel X).symm
  unit_right X := affIdCast_comp_symm (affShiftObj_cancel X)
  unit_nat {X Y} f := by
    apply affIdCast_nat (affShiftObj_cancel X).symm (affShiftObj_cancel Y).symm
    dsimp [affShiftFtr, affCast]
    exact (affToPoly_cast _ _).trans (affToPoly_cast _ _)
  counit Y := affIdCast (affShiftObj_cancel' Y)
  counitInv Y := affIdCast (affShiftObj_cancel' Y).symm
  counit_left Y := affIdCast_comp_symm (affShiftObj_cancel' Y)
  counit_right Y := affIdCast_comp_symm (affShiftObj_cancel' Y).symm
  counit_nat {X Y} g := by
    apply affIdCast_nat (affShiftObj_cancel' X) (affShiftObj_cancel' Y)
    dsimp [affShiftFtr, affCast]
    exact ((affToPoly_cast _ _).trans (affToPoly_cast _ _)).symm

/-! ### Hom-Countability, Proper-Support Characterization, and Separation -/

private def encodeBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, v => (if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * encodeBits n (fun i => v i.succ)

private theorem encodeBits_inj : ∀ (n : Nat) (u v : Fin n → Bool),
    encodeBits n u = encodeBits n v → u = v
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | n + 1, u, v, heq => by
    dsimp [encodeBits] at heq
    have h0 : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at heq <;> first | rfl | omega
    have htail : encodeBits n (fun i => u i.succ) = encodeBits n (fun i => v i.succ) := by
      cases hu0 : u 0 <;> cases hv0 : v 0 <;> simp [hu0, hv0] at h0 heq <;> omega
    have ht := encodeBits_inj n _ _ htail
    funext j
    cases j with
    | mk jval hj =>
      cases jval with
      | zero => exact h0
      | succ m => exact congrFun ht ⟨m, Nat.lt_of_succ_lt_succ hj⟩

private noncomputable def encodePoly (p : F2Poly) : Nat :=
  let N := Classical.choose p.2
  encodeBits N (fun i => p.1 i.1)

private theorem encodeBits_pad (f : Nat → Bool) (N : Nat)
    (hN : ∀ n, N ≤ n → f n = false) :
    ∀ M, N ≤ M → encodeBits M (fun i => f i.1) = encodeBits N (fun i => f i.1) := by
  intro M hNM
  have hshift : ∀ (n d : Nat) (g : Nat → Bool), (∀ j, n ≤ j → g j = false) →
      encodeBits (n + d) (fun i => g i.1) = encodeBits n (fun i => g i.1) := by
    intro n d g hg
    induction n generalizing g with
    | zero =>
      dsimp [encodeBits]
      have hstep : ∀ k (g' : Nat → Bool), (∀ j, g' j = false) →
          encodeBits k (fun i => g' i.1) = 0 := by
        intro k g' hg'; induction k generalizing g' with
        | zero => rfl
        | succ k' ihk =>
          dsimp [encodeBits]
          have h0 : g' 0 = false := hg' 0
          have ih0 := ihk (fun j => g' (j + 1)) (fun j => hg' (j + 1))
          simp [h0, ih0]
      rw [Nat.zero_add]; exact hstep d g (fun j => hg j (Nat.zero_le j))
    | succ n' ihn =>
      have h1 : n' + 1 + d = (n' + d) + 1 := by omega
      rw [h1]; dsimp [encodeBits]
      have h2 := ihn (fun j => g (j + 1)) (fun j hj => hg (j + 1) (Nat.succ_le_succ hj))
      rw [h2]
  have heq : M = N + (M - N) := by omega
  rw [heq]
  exact hshift N (M - N) f hN

private theorem encodePoly_inj (p q : F2Poly) (h : encodePoly p = encodePoly q) : p = q := by
  let Np := Classical.choose p.2
  let Nq := Classical.choose q.2
  let M := max Np Nq
  have hp : encodePoly p = encodeBits M (fun i => p.1 i.1) :=
    (encodeBits_pad p.1 Np (Classical.choose_spec p.2) M (Nat.le_max_left _ _)).symm
  have hq : encodePoly q = encodeBits M (fun i => q.1 i.1) :=
    (encodeBits_pad q.1 Nq (Classical.choose_spec q.2) M (Nat.le_max_right _ _)).symm
  rw [hp, hq] at h
  have hbits := encodeBits_inj M _ _ h
  apply Subtype.ext; funext k
  by_cases hk : k < M
  · exact congrFun hbits ⟨k, hk⟩
  · have hge : M ≤ k := Nat.le_of_not_lt hk
    rw [Classical.choose_spec p.2 k (Nat.le_trans (Nat.le_max_left _ _) hge),
      Classical.choose_spec q.2 k (Nat.le_trans (Nat.le_max_right _ _) hge)]

private theorem caff_homCountable : IsHomCountable CAff := by
  intro A B
  dsimp [CAff]
  cases affHomKind A B with
  | zero => exact ⟨encodeBits 0, encodeBits_inj 0⟩
  | poly => exact ⟨encodePoly, encodePoly_inj⟩
  | trunc m => exact ⟨encodeBits (m + 1), encodeBits_inj (m + 1)⟩

private def decodeBits : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, x => fun i =>
    match i with
    | ⟨0, _⟩ => x % 2 == 1
    | ⟨r + 1, hr⟩ => decodeBits m (x / 2) ⟨r, Nat.lt_of_succ_lt_succ hr⟩

private theorem encodeBits_decodeBits : ∀ (m x : Nat), x < 2 ^ m → encodeBits m (decodeBits m x) = x
  | 0, x, hx => by dsimp [encodeBits]; omega
  | m' + 1, x, hx => by
    dsimp [encodeBits]
    have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : x / 2 < 2 ^ m' := by omega
    have ih' := encodeBits_decodeBits m' (x / 2) hdiv
    have hsub : (fun i : Fin m' => decodeBits (m' + 1) x i.succ) = decodeBits m' (x / 2) := by
      funext i; rfl
    rw [hsub, ih']
    have h0 : decodeBits (m' + 1) x ⟨0, Nat.zero_lt_succ m'⟩ = (x % 2 == 1) := rfl
    change (if decodeBits (m' + 1) x ⟨0, Nat.zero_lt_succ m'⟩ = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    by_cases hodd : x % 2 = 1
    · have ht : (x % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [ht]; simp; omega
    · have hf : (x % 2 == 1) = false := by
        cases h : (x % 2 == 1)
        · rfl
        · exfalso; exact hodd (beq_iff_eq.mp h)
      rw [hf]; simp; omega

private theorem finVec_not_iso_poly (n : Nat) : ¬ Nonempty (KLinIso F2PolyVec (KFinVec F2Field n)) := by
  rintro ⟨e⟩
  -- For any n, there are at most 2^n elements in KFinVec F2Field n,
  -- whereas F2PolyVec has 2^(n+1) distinct elements of degree ≤ n (via encodeBits (n+1)).
  have hbound : ∀ (m : Nat) (v : Fin m → Bool), encodeBits m v < 2 ^ m := by
    intro m; induction m with
    | zero => intro v; dsimp [encodeBits]; omega
    | succ m' ih =>
      intro v; dsimp [encodeBits]
      have h1 := ih (fun i => v i.succ)
      have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hv : v 0 = true
      · simp only [hv, ite_true]; omega
      · simp only [hv, Bool.false_eq_true, ite_false]; omega
  -- Pigeonhole on f : Fin (2^n + 1) → Fin (2^n)
  have hpigeon : ∀ (N : Nat) (f : Fin (N + 1) → Fin N), ∃ i j : Fin (N + 1), i ≠ j ∧ f i = f j := by
    intro N; induction N with
    | zero => intro f; exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
    | succ N' ih =>
      intro f
      by_cases hhit : ∃ i : Fin (N' + 1), f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f ⟨N' + 1, Nat.lt_succ_self _⟩
      · rcases hhit with ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨N' + 1, Nat.lt_succ_self _⟩, ?_, hi⟩
        intro heq; have hi2 : i.1 < N' + 1 := i.2; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · -- No i < N' + 1 maps to f (N' + 1); compress image into Fin N'
        let last := f ⟨N' + 1, Nat.lt_succ_self _⟩
        let g : Fin (N' + 1) → Fin N' := fun i =>
          let y := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          if hlt : y.1 < last.1 then ⟨y.1, by omega⟩
          else ⟨y.1 - 1, by
            have hne : y ≠ last := fun heq => hhit ⟨i, heq⟩
            have hneV : y.1 ≠ last.1 := fun h => hne (Fin.ext h)
            have hy : y.1 < N' + 1 := y.2
            have hl : last.1 < N' + 1 := last.2
            omega⟩
        rcases ih g with ⟨i, j, hij, hgj⟩
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, ?_⟩
        · intro heq; apply hij; exact Fin.ext (congrArg (fun z : Fin (N' + 2) => z.1) heq)
        · dsimp [g] at hgj
          have hnei : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ last.1 :=
            fun h => hhit ⟨i, Fin.ext h⟩
          have hnej : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 ≠ last.1 :=
            fun h => hhit ⟨j, Fin.ext h⟩
          by_cases hi : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < last.1 <;>
          by_cases hj : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 < last.1
          · rw [dif_pos hi, dif_pos hj] at hgj
            exact Fin.ext (congrArg (fun z : Fin N' => z.1) hgj)
          · rw [dif_pos hi, dif_neg hj] at hgj
            have hv := congrArg Fin.val hgj; dsimp at hv; omega
          · rw [dif_neg hi, dif_pos hj] at hgj
            have hv := congrArg Fin.val hgj; dsimp at hv; omega
          · rw [dif_neg hi, dif_neg hj] at hgj
            have hv := congrArg Fin.val hgj; dsimp at hv
            exact Fin.ext (by omega)
  let mkPoly : Fin (2 ^ n + 1) → F2Poly := fun idx =>
    ⟨fun k => if h : k < n + 1 then decodeBits (n + 1) idx.1 ⟨k, h⟩ else false,
      ⟨n + 1, fun _ hk => dif_neg (Nat.not_lt.mpr hk)⟩⟩
  let f : Fin (2 ^ n + 1) → Fin (2 ^ n) := fun idx =>
    ⟨encodeBits n (e.toMap.toFun (mkPoly idx)), hbound n _⟩
  rcases hpigeon (2 ^ n) f with ⟨i, j, hij, hfij⟩
  have hbits : encodeBits n (e.toMap.toFun (mkPoly i)) = encodeBits n (e.toMap.toFun (mkPoly j)) :=
    congrArg Fin.val hfij
  have heq1 := encodeBits_inj n _ _ hbits
  have heq2 := congrArg e.invMap.toFun heq1
  rw [e.left_inv, e.left_inv] at heq2
  have hdecEq : decodeBits (n + 1) i.1 = decodeBits (n + 1) j.1 := by
    funext k
    have hk := congrFun (congrArg Subtype.val heq2) k.1
    dsimp [mkPoly] at hk
    simp [k.2] at hk
    exact hk
  have hpow1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hi_lt : i.1 < 2 ^ (n + 1) := by omega
  have hj_lt : j.1 < 2 ^ (n + 1) := by omega
  have hvalEq : i.1 = j.1 := by
    rw [← encodeBits_decodeBits (n + 1) i.1 hi_lt, ← encodeBits_decodeBits (n + 1) j.1 hj_lt, hdecEq]
  exact hij (Fin.ext hvalEq)

private theorem caff_not_proper_O (d : Int) : ¬ IsProperObj CAff (.O d) := by
  intro hO
  rcases (hO (.O d)).1 with ⟨n, ⟨e⟩⟩
  dsimp [CAff] at e
  rw [affHomKind_self_O d] at e
  exact finVec_not_iso_poly n ⟨e⟩

private theorem caff_proper_T (m : Nat) (d : Int) : IsProperObj CAff (.T m d) := by
  intro B
  dsimp [CAff]
  constructor
  · cases hK : affHomKind B (.T m d) with
    | zero => exact ⟨0, ⟨{ toMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                           invMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                           left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩⟩
    | poly =>
      cases B <;> dsimp [affHomKind] at hK <;> split at hK <;> cases hK
    | trunc k => exact ⟨k + 1, ⟨{ toMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                                  invMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩⟩
  · cases hK : affHomKind (.T m d) B with
    | zero => exact ⟨0, ⟨{ toMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                           invMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                           left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩⟩
    | poly =>
      cases B <;> dsimp [affHomKind] at hK <;> split at hK <;> cases hK
    | trunc k => exact ⟨k + 1, ⟨{ toMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                                  invMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
                                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩⟩

private theorem caff_properSeparates : ProperSeparates CAff := by
  intro X Y f g hfg
  dsimp [CAff] at f g hfg ⊢
  cases X with
  | T m d =>
    have h := hfg (.T m d) (caff_proper_T m d) (affId (.T m d))
    rw [affComp_id_left f, affComp_id_left g] at h
    exact h
  | O d₁ =>
    cases Y with
    | O d₂ =>
      by_cases h12 : d₁ = d₂
      · subst h12
        rw [← affOfPoly_toPoly f, ← affOfPoly_toPoly g]
        apply congrArg (affOfPoly (affHomKind (.O d₁) (.O d₁)))
        apply Subtype.ext; funext k
        let testObj := AffObj.T k (d₁ - 1)
        let testHom : (AffVec (affHomKind testObj (.O d₁))).Carrier :=
          affOfPoly (affHomKind testObj (.O d₁)) polyOne
        have heq := hfg testObj (caff_proper_T k (d₁ - 1)) testHom
        have hval := congrFun (congrArg (fun x => (affToPoly x).1) heq) k
        have hcomp_eval : ∀ p : (AffVec (affHomKind (.O d₁) (.O d₁))).Carrier,
            (affToPoly (affComp testHom p)).1 k = (affToPoly p).1 k := by
          intro p
          have hact : affCompActive testObj (.O d₁) (.O d₁) = true := by
            apply (affCompActive_eq_true _ _ _).mpr
            dsimp [testObj, affEdge]; omega
          have hK : affHomKind testObj (.O d₁) = .trunc k := by
            dsimp [testObj, affHomKind]; rw [if_pos (by omega)]
          have hsh : affCompShift testObj (.O d₁) (.O d₁) = 0 := rfl
          dsimp [affComp]
          rw [if_pos hact, hsh, shiftX_zero]
          have hcast : ∀ (K : AffHomKind) (hK' : K = .trunc k) (q : F2Poly),
              (affToPoly (affOfPoly K q)).1 k = (affToPoly (affOfPoly (.trunc k) q)).1 k := by
            intro K hK' q; cases hK'; rfl
          have h1 := hcast _ hK (polyMul (affToPoly testHom) (affToPoly p))
          rw [h1, affToPoly_ofPoly_trunc k _ k (Nat.lt_succ_self k)]
          have htr := polyMul_trunc_left (affToPoly testHom) polyOne (affToPoly p) (k + 1)
            (fun j hj => by
              dsimp [testHom]
              have h2 : (affToPoly (affOfPoly (affHomKind testObj (.O d₁)) polyOne)).1 j =
                  (affToPoly (affOfPoly (.trunc k) polyOne)).1 j := by rw [hK]
              rw [h2, affToPoly_ofPoly_trunc k polyOne j hj])
            k (Nat.lt_succ_self k)
          rw [htr, polyMul_one_left]
        rw [hcomp_eval f, hcomp_eval g] at hval
        exact hval
      · have h0 : affHomKind (.O d₁) (.O d₂) = .zero := by dsimp [affHomKind]; rw [if_neg h12]
        have hgen : ∀ (K : AffHomKind) (hK : K = .zero) (x y : (AffVec K).Carrier), x = y := by
          intro K hK x y; cases hK; funext i; exact Fin.elim0 i
        exact hgen _ h0 f g
    | T m d₂ =>
      by_cases h12 : d₁ = d₂
      · subst h12
        rw [← affOfPoly_toPoly f, ← affOfPoly_toPoly g]
        have hK0 : affHomKind (.O d₁) (.T m d₁) = .trunc m := by
          dsimp [affHomKind]; rw [if_pos rfl]
        let testObj := AffObj.T m (d₁ - 1)
        let testHom : (AffVec (affHomKind testObj (.O d₁))).Carrier :=
          affOfPoly (affHomKind testObj (.O d₁)) polyOne
        have heq := hfg testObj (caff_proper_T m (d₁ - 1)) testHom
        have hcomp_eval : ∀ p : (AffVec (affHomKind (.O d₁) (.T m d₁))).Carrier,
            ∀ j, j < m + 1 → (affToPoly (affComp testHom p)).1 j = (affToPoly p).1 j := by
          intro p j hj
          have hact : affCompActive testObj (.O d₁) (.T m d₁) = true := by
            apply (affCompActive_eq_true _ _ _).mpr
            dsimp [testObj, affEdge]; omega
          have hK1 : affHomKind testObj (.O d₁) = .trunc m := by
            dsimp [testObj, affHomKind]; rw [if_pos (by omega)]
          have hK2 : affHomKind testObj (.T m d₁) = .trunc m := by
            dsimp [testObj, affHomKind]; rw [if_pos (Or.inr (by omega)), Nat.min_self]
          have hsh : affCompShift testObj (.O d₁) (.T m d₁) = 0 := rfl
          dsimp [affComp]
          rw [if_pos hact, hsh, shiftX_zero]
          have h1 : (affToPoly (affOfPoly (affHomKind testObj (.T m d₁))
              (polyMul (affToPoly testHom) (affToPoly p)))).1 j =
            (affToPoly (affOfPoly (.trunc m)
              (polyMul (affToPoly testHom) (affToPoly p)))).1 j := by rw [hK2]
          rw [h1, affToPoly_ofPoly_trunc m _ j hj]
          have htr := polyMul_trunc_left (affToPoly testHom) polyOne (affToPoly p) (m + 1)
            (fun r hr => by
              dsimp [testHom]
              have h2 : (affToPoly (affOfPoly (affHomKind testObj (.O d₁)) polyOne)).1 r =
                  (affToPoly (affOfPoly (.trunc m) polyOne)).1 r := by rw [hK1]
              rw [h2, affToPoly_ofPoly_trunc m polyOne r hr])
            j hj
          rw [htr, polyMul_one_left]
        have hEqPoly : ∀ j, j < m + 1 → (affToPoly f).1 j = (affToPoly g).1 j := by
          intro j hj
          rw [← hcomp_eval f j hj, ← hcomp_eval g j hj, heq]
        have hEqFull : affToPoly f = affToPoly g := by
          apply Subtype.ext; funext j
          by_cases hj : j < m + 1
          · exact hEqPoly j hj
          · have hf0 : (affToPoly f).1 j = false := by
              have hcast : ∀ (K : AffHomKind) (hK : K = .trunc m) (x : (AffVec K).Carrier),
                  (affToPoly x).1 j = false := by
                intro K hK x; cases hK; dsimp [affToPoly]; simp [hj]
              exact hcast _ hK0 f
            have hg0 : (affToPoly g).1 j = false := by
              have hcast : ∀ (K : AffHomKind) (hK : K = .trunc m) (x : (AffVec K).Carrier),
                  (affToPoly x).1 j = false := by
                intro K hK x; cases hK; dsimp [affToPoly]; simp [hj]
              exact hcast _ hK0 g
            rw [hf0, hg0]
        rw [hEqFull]
      · have h0 : affHomKind (.O d₁) (.T m d₂) = .zero := by dsimp [affHomKind]; rw [if_neg h12]
        have hgen : ∀ (K : AffHomKind) (hK : K = .zero) (x y : (AffVec K).Carrier), x = y := by
          intro K hK x y; cases hK; funext i; exact Fin.elim0 i
        exact hgen _ h0 f g

/-! ### Grothendieck Residue Pairing on `CAff` -/

private theorem affHomKind_serre (m : Nat) (d : Int) (B : AffObj) :
    affHomKind (.T m d) (affShiftObj 1 B) = affHomKind B (.T m d) := by
  cases B with
  | O d' =>
    dsimp [affHomKind, affShiftObj]
    by_cases h : d' = d
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  | T n d' =>
    dsimp [affHomKind, affShiftObj]
    rw [Nat.min_comm]
    by_cases h : d = d' ∨ d = d' + 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

private def residueIso : (K : AffHomKind) → (K ≠ .poly) →
    KLinIso (AffVec K) (KDual (AffVec K))
  | .zero, _ =>
    { toMap := { toFun := fun _ => (KDual (AffVec .zero)).zero,
                 map_add := fun _ _ => by apply kLinMap_ext; intro v; rfl,
                 map_smul := fun a _ => by apply kLinMap_ext; intro v; cases a <;> rfl }
      invMap := { toFun := fun _ => fun i => Fin.elim0 i,
                  map_add := fun _ _ => funext fun i => Fin.elim0 i,
                  map_smul := fun _ _ => funext fun i => Fin.elim0 i }
      left_inv := fun _ => funext fun i => Fin.elim0 i
      right_inv := fun φ => by
        apply kLinMap_ext; intro v
        have hv : v = (AffVec .zero).zero := funext fun i => Fin.elim0 i
        rw [hv]; exact (kLinMap_map_zero φ).symm }
  | .poly, h => absurd rfl h
  | .trunc k, _ =>
    { toMap :=
        { toFun := fun α =>
            { toFun := fun β => (polyMul (affToPoly (K := .trunc k) α) (affToPoly (K := .trunc k) β)).1 k
              map_add := fun β₁ β₂ => by
                rw [affToPoly_add, polyMul_add_right]; rfl
              map_smul := fun a β => by
                rw [affToPoly_smul, polyMul_smul_right]; rfl }
          map_add := fun α₁ α₂ => by
            apply kLinMap_ext; intro β
            dsimp only
            rw [affToPoly_add, polyMul_add_left]; rfl
          map_smul := fun a α => by
            apply kLinMap_ext; intro β
            dsimp only
            rw [affToPoly_smul, polyMul_smul_left]; rfl }
      invMap :=
        { toFun := fun φ i => φ.toFun (affOfPoly (.trunc k) (polyMonomial (k - i.1)))
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      left_inv := fun α => by
        funext i
        dsimp only
        have h1 := polyMul_trunc_right (affToPoly (K := .trunc k) α)
          (affToPoly (affOfPoly (.trunc k) (polyMonomial (k - i.1)))) (polyMonomial (k - i.1))
          (k + 1) (fun j hj => affToPoly_ofPoly_trunc k _ j hj) k (Nat.lt_succ_self k)
        rw [h1]
        dsimp [polyMul, polyMonomial]
        have hfun : (fun j => and ((affToPoly (K := .trunc k) α).1 j)
            (if k - j = k - i.1 then true else false)) =
            (fun j => if j = i.1 then α i else false) := by
          funext j
          by_cases hji : j = i.1
          · subst hji; rw [if_pos rfl, if_pos rfl]
            dsimp [affToPoly]; simp [i.2]
          · by_cases hkj : k - j = k - i.1
            · -- only possible if j > k, but we only evaluate for j ≤ k
              by_cases hjk : j ≤ k
              · exfalso; apply hji; omega
              · rw [if_pos hkj, if_neg hji]; dsimp [affToPoly]; rw [dif_neg (by omega)]; rfl
            · rw [if_neg hkj, if_neg hji]; cases (affToPoly (K := .trunc k) α).1 j <;> rfl
        rw [hfun]
        exact xorRange_delta (k + 1) i.1 i.2 (α i)
      right_inv := fun φ => by
        apply kLinMap_ext; intro β
        dsimp only
        have hsplit : ∀ (r : Nat) (g : Nat → Bool),
            xorRange (r + 1) g = xor (g 0) (xorRange r (fun i => g (i + 1))) := by
          intro r g
          induction r with
          | zero => dsimp [xorRange]; cases g 0 <;> rfl
          | succ r' ihr =>
            dsimp [xorRange] at ihr ⊢
            rw [ihr]
            cases g 0 <;> cases xorRange r' (fun i => g (i + 1)) <;> cases g (r' + 1) <;> rfl
        have hfin : ∀ (n : Nat) (f : Fin n → Bool),
            finSum F2Field n f = xorRange n (fun j => if h : j < n then f ⟨j, h⟩ else false) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ m ih =>
            intro f
            dsimp [finSum]
            rw [ih, hsplit m]
            rw [dif_pos (Nat.zero_lt_succ m)]
            apply congrArg (xor (f ⟨0, Nat.zero_lt_succ m⟩))
            have hfun : (fun j => if h : j < m then f (Fin.succ ⟨j, h⟩) else false) =
                (fun i => if h : i + 1 < m + 1 then f ⟨i + 1, h⟩ else false) := by
              funext i
              by_cases hi : i < m
              · rw [dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]; rfl
              · rw [dif_neg hi, dif_neg (by omega)]
            rw [hfun]
        have hstd : ∀ i : Fin (k + 1),
            stdBasis F2Field (k + 1) i = affOfPoly (.trunc k) (polyMonomial i.1) := by
          intro i; funext j
          dsimp [stdBasis, affOfPoly, polyMonomial]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, if_pos rfl]
          · have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            rw [if_neg hji, if_neg hne]
        have hdecomp := finVec_eval_decomp F2Field (k + 1) φ β
        rw [hfin] at hdecomp
        rw [hdecomp, ← xorRange_rev (k + 1)]
        dsimp [polyMul, affToPoly]
        have hmatch : ∀ r, r ≤ k + 1 →
            xorRange r (fun i =>
              and (if h : i < k + 1 then φ.toFun (affOfPoly (.trunc k) (polyMonomial (k - i))) else false)
                  (if h : k - i < k + 1 then β ⟨k - i, h⟩ else false)) =
            xorRange r (fun i =>
              if h : k + 1 - 1 - i < k + 1 then
                and (β ⟨k + 1 - 1 - i, h⟩) (φ.toFun (stdBasis F2Field (k + 1) ⟨k + 1 - 1 - i, h⟩))
              else false) := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r' ihr =>
            change xor (xorRange r' _) _ = xor (xorRange r' _) _
            rw [ihr (Nat.le_of_succ_le hr)]
            have hr1 : r' < k + 1 := by omega
            have hr2 : k - r' < k + 1 := by omega
            have hr3 : k + 1 - 1 - r' < k + 1 := by omega
            have hsub : k + 1 - 1 - r' = k - r' := by omega
            dsimp only
            rw [dif_pos hr1, dif_pos hr2, dif_pos hr3, hstd]
            have hfinEq : (⟨k + 1 - 1 - r', hr3⟩ : Fin (k + 1)) = ⟨k - r', hr2⟩ := Fin.ext hsub
            rw [hfinEq]
            cases φ.toFun (affOfPoly (.trunc k) (polyMonomial (k - r'))) <;> cases β ⟨k - r', hr2⟩ <;> rfl
        exact hmatch (k + 1) (Nat.le_refl _) }

private theorem affHomKind_T_ne_poly (m : Nat) (d : Int) (B : AffObj) :
    affHomKind B (.T m d) ≠ .poly := by
  cases B <;> dsimp [affHomKind] <;> split <;> intro h <;> cases h

private theorem affComp_serre_left_arith (m₁ m₂ : Nat) (d₁ d₂ : Int) (B : AffObj) :
    affCompActive (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B) = affCompActive B (.T m₂ d₂) (.T m₁ d₁) ∧
    (affCompActive (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B) = true →
      ∀ k₂ k₁, affHomKind (.T m₂ d₂) (affShiftObj 1 B) = .trunc k₂ →
        affHomKind (.T m₁ d₁) (affShiftObj 1 B) = .trunc k₁ →
        let sL := affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B)
        let sR := affCompShift B (.T m₂ d₂) (.T m₁ d₁)
        (k₂ < sL ∧ k₁ < sR) ∨ (sL ≤ k₂ ∧ sR ≤ k₁ ∧ k₂ - sL = k₁ - sR)) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [affCompActive_eq_true, affCompActive_eq_true]
    cases B <;> dsimp [affEdge, affShiftObj] <;> omega
  · intro hact k₂ k₁ hk₂ hk₁
    have hact' := (affCompActive_eq_true _ _ _).mp hact
    cases B with
    | O dB =>
      dsimp [affEdge, affShiftObj] at hact'
      have hd1 : d₁ = dB := by omega
      have hd2 : d₂ = dB := by omega
      subst hd1; subst hd2
      dsimp [affHomKind, affShiftObj] at hk₂ hk₁
      rw [if_pos (by omega)] at hk₂ hk₁
      injection hk₂ with hk₂'; injection hk₁ with hk₁'
      subst hk₂'; subst hk₁'
      dsimp [affCompShift, affShiftObj]
      right; omega
    | T n dB =>
      dsimp [affEdge, affShiftObj] at hact'
      have hcases :
          (d₂ = dB ∧ d₁ = dB) ∨
          (d₂ = dB ∧ d₁ = dB + 1) ∨
          (d₂ = dB + 1 ∧ d₁ = dB + 1) := by omega
      rcases hcases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
      · subst h2; subst h1
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        by_cases hlt : min m₂ n < m₂ - min m₂ m₁
        · left; omega
        · right; omega
      · subst h2; subst h1
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        by_cases hlt : min m₂ n < n - min m₁ n
        · left; omega
        · right; omega
      · subst h2; subst h1
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        by_cases hlt : min m₂ n < m₁ + min m₂ n - min m₂ m₁ - min m₁ n
        · left; omega
        · right; omega

private theorem affComp_serre_right_arith (m : Nat) (d : Int) (B₁ B₂ : AffObj) :
    affCompActive (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂) = affCompActive B₁ B₂ (.T m d) ∧
    (affCompActive (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂) = true →
      ∀ k₂ k₁, affHomKind (.T m d) (affShiftObj 1 B₂) = .trunc k₂ →
        affHomKind (.T m d) (affShiftObj 1 B₁) = .trunc k₁ →
        let sL := affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂)
        let sR := affCompShift B₁ B₂ (.T m d)
        (k₂ < sL ∧ k₁ < sR) ∨ (sL ≤ k₂ ∧ sR ≤ k₁ ∧ k₂ - sL = k₁ - sR)) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [affCompActive_eq_true, affCompActive_eq_true]
    cases B₁ <;> cases B₂ <;> dsimp [affEdge, affShiftObj] <;> omega
  · intro hact k₂ k₁ hk₂ hk₁
    have hact' := (affCompActive_eq_true _ _ _).mp hact
    cases B₁ with
    | O d₁ =>
      cases B₂ with
      | O d₂ =>
        dsimp [affEdge, affShiftObj] at hact'
        have hd1 : d₁ = d := by omega
        have hd2 : d₂ = d := by omega
        subst hd1; subst hd2
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        right; omega
      | T n₂ d₂ =>
        dsimp [affEdge, affShiftObj] at hact'
        have hd1 : d₁ = d := by omega
        have hd2 : d₂ = d := by omega
        subst hd1; subst hd2
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        right; omega
    | T n₁ d₁ =>
      cases B₂ with
      | O d₂ =>
        dsimp [affEdge, affShiftObj] at hact'
        have hd1 : d₁ = d - 1 := by omega
        have hd2 : d₂ = d := by omega
        subst hd1; subst hd2
        dsimp [affHomKind, affShiftObj] at hk₂ hk₁
        rw [if_pos (by omega)] at hk₂ hk₁
        injection hk₂ with hk₂'; injection hk₁ with hk₁'
        subst hk₂'; subst hk₁'
        dsimp [affCompShift, affShiftObj]
        right; omega
      | T n₂ d₂ =>
        dsimp [affEdge, affShiftObj] at hact'
        have hcases :
            (d₁ = d ∧ d₂ = d) ∨
            (d₁ = d - 1 ∧ d₂ = d) ∨
            (d₁ = d - 1 ∧ d₂ = d - 1) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2
          dsimp [affHomKind, affShiftObj] at hk₂ hk₁
          rw [if_pos (by omega)] at hk₂ hk₁
          injection hk₂ with hk₂'; injection hk₁ with hk₁'
          subst hk₂'; subst hk₁'
          dsimp [affCompShift, affShiftObj]
          repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          by_cases hlt : min m n₂ < n₂ - min n₁ n₂
          · left; omega
          · right; omega
        · subst h1; subst h2
          dsimp [affHomKind, affShiftObj] at hk₂ hk₁
          rw [if_pos (by omega)] at hk₂ hk₁
          injection hk₂ with hk₂'; injection hk₁ with hk₁'
          subst hk₂'; subst hk₁'
          dsimp [affCompShift, affShiftObj]
          repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          by_cases hlt : min m n₂ < m - min m n₁
          · left; omega
          · right; omega
        · subst h1; subst h2
          dsimp [affHomKind, affShiftObj] at hk₂ hk₁
          rw [if_pos (by omega)] at hk₂ hk₁
          injection hk₂ with hk₂'; injection hk₁ with hk₁'
          subst hk₂'; subst hk₁'
          dsimp [affCompShift, affShiftObj]
          repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          by_cases hlt : min m n₂ < n₁ + min m n₂ - min m n₁ - min n₁ n₂
          · left; omega
          · right; omega

private def affCastIso {K₁ K₂ : AffHomKind} (h : K₁ = K₂) : KLinIso (AffVec K₁) (AffVec K₂) where
  toMap := affCast h
  invMap := affCast h.symm
  left_inv x := by cases h; rfl
  right_inv y := by cases h; rfl

private def residueVal : AffHomKind → F2Poly → F2Poly → Bool
  | .zero, _, _ => false
  | .poly, _, _ => false
  | .trunc k, p, q => (polyMul p q).1 k

private theorem residue_eval_eq (K₁ K₂ : AffHomKind) (hEq : K₁ = K₂) (hne : K₂ ≠ .poly)
    (α : (AffVec K₁).Carrier) (β : (AffVec K₂).Carrier) :
    ((kLinIso_trans (affCastIso hEq) (residueIso K₂ hne)).toMap.toFun α).toFun β =
      residueVal K₂ (affToPoly α) (affToPoly β) := by
  cases hEq
  cases K₁ with
  | zero => rfl
  | poly => exact absurd rfl hne
  | trunc k => rfl

private theorem residueVal_zero_left (K : AffHomKind) (p : F2Poly) :
    residueVal K F2PolyVec.zero p = false := by
  cases K with
  | zero => rfl
  | poly => rfl
  | trunc k => dsimp [residueVal]; rw [polyMul_zero_left]; rfl

private theorem residueVal_zero_right (K : AffHomKind) (p : F2Poly) :
    residueVal K p F2PolyVec.zero = false := by
  cases K with
  | zero => rfl
  | poly => rfl
  | trunc k => dsimp [residueVal]; rw [polyMul_comm, polyMul_zero_left]; rfl

private theorem caff_relativeSerre : Nonempty (RelativeSerreData CAff affShiftEquiv.toFtr) := by
  refine ⟨{
    iso := fun A hA B =>
      match A, hA with
      | .O d, hO => absurd hO (caff_not_proper_O d)
      | .T m d, _ =>
        kLinIso_trans (affCastIso (affHomKind_serre m d B))
          (residueIso (affHomKind B (.T m d)) (affHomKind_T_ne_poly m d B))
    nat_left := fun {A₁ A₂} hA₁ hA₂ {B} u α β => by
      cases A₁ with
      | O d₁ => exact absurd hA₁ (caff_not_proper_O d₁)
      | T m₁ d₁ =>
        cases A₂ with
        | O d₂ => exact absurd hA₂ (caff_not_proper_O d₂)
        | T m₂ d₂ =>
          dsimp [CAff, affShiftEquiv, affShiftFtr] at u α β ⊢
          have hL_res := residue_eval_eq (affHomKind (.T m₂ d₂) (affShiftObj 1 B))
            (affHomKind B (.T m₂ d₂)) (affHomKind_serre m₂ d₂ B) (affHomKind_T_ne_poly m₂ d₂ B)
            (affComp u α) β
          have hR_res := residue_eval_eq (affHomKind (.T m₁ d₁) (affShiftObj 1 B))
            (affHomKind B (.T m₁ d₁)) (affHomKind_serre m₁ d₁ B) (affHomKind_T_ne_poly m₁ d₁ B)
            α (affComp β u)
          rw [hL_res, hR_res]
          have ⟨hactEq, harith⟩ := affComp_serre_left_arith m₁ m₂ d₁ d₂ B
          by_cases hact : affCompActive (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B) = true
          · have hactR : affCompActive B (.T m₂ d₂) (.T m₁ d₁) = true := hactEq ▸ hact
            have hk₂_ne : affHomKind B (.T m₂ d₂) ≠ .zero := by
              have h := (affCompActive_eq_true _ _ _).mp hactR
              exact (affHomKind_ne_zero _ _).mpr h.1
            have hk₁_ne : affHomKind B (.T m₁ d₁) ≠ .zero := by
              have h := (affCompActive_eq_true _ _ _).mp hactR
              exact (affHomKind_ne_zero _ _).mpr h.2.2
            have ⟨k₂, hK₂⟩ : ∃ k₂, affHomKind B (.T m₂ d₂) = .trunc k₂ := by
              cases h : affHomKind B (.T m₂ d₂) with
              | zero => exact absurd h hk₂_ne
              | poly => exact absurd h (affHomKind_T_ne_poly m₂ d₂ B)
              | trunc k₂ => exact ⟨k₂, rfl⟩
            have ⟨k₁, hK₁⟩ : ∃ k₁, affHomKind B (.T m₁ d₁) = .trunc k₁ := by
              cases h : affHomKind B (.T m₁ d₁) with
              | zero => exact absurd h hk₁_ne
              | poly => exact absurd h (affHomKind_T_ne_poly m₁ d₁ B)
              | trunc k₁ => exact ⟨k₁, rfl⟩
            have hres2 : residueVal (affHomKind B (.T m₂ d₂)) (affToPoly (affComp u α)) (affToPoly β) =
                (polyMul (affToPoly (affComp u α)) (affToPoly β)).1 k₂ :=
              congrArg (fun K => residueVal K (affToPoly (affComp u α)) (affToPoly β)) hK₂
            have hres1 : residueVal (affHomKind B (.T m₁ d₁)) (affToPoly α) (affToPoly (affComp β u)) =
                (polyMul (affToPoly α) (affToPoly (affComp β u))).1 k₁ :=
              congrArg (fun K => residueVal K (affToPoly α) (affToPoly (affComp β u))) hK₁
            rw [hres2, hres1]
            have hK₂' : affHomKind (.T m₂ d₂) (affShiftObj 1 B) = .trunc k₂ :=
              (affHomKind_serre m₂ d₂ B).trans hK₂
            have hK₁' : affHomKind (.T m₁ d₁) (affShiftObj 1 B) = .trunc k₁ :=
              (affHomKind_serre m₁ d₁ B).trans hK₁
            have hrel := harith hact k₂ k₁ hK₂' hK₁'
            have hL : (polyMul (affToPoly (affComp u α)) (affToPoly β)).1 k₂ =
                (shiftX (affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B))
                  (polyMul (polyMul (affToPoly u) (affToPoly α)) (affToPoly β))).1 k₂ := by
              dsimp [affComp]
              rw [if_pos hact]
              have htr := polyMul_trunc_left
                (affToPoly (affOfPoly (affHomKind (.T m₂ d₂) (affShiftObj 1 B))
                  (shiftX (affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B))
                    (polyMul (affToPoly u) (affToPoly α)))))
                (shiftX (affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B))
                  (polyMul (affToPoly u) (affToPoly α)))
                (affToPoly β) (k₂ + 1)
                (fun j hj => by
                  have : (affToPoly (affOfPoly (affHomKind (.T m₂ d₂) (affShiftObj 1 B))
                    (shiftX (affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B))
                      (polyMul (affToPoly u) (affToPoly α))))).1 j =
                    (affToPoly (affOfPoly (.trunc k₂)
                      (shiftX (affCompShift (.T m₂ d₂) (.T m₁ d₁) (affShiftObj 1 B))
                        (polyMul (affToPoly u) (affToPoly α))))).1 j := by
                    rw [hK₂']
                  rw [this, affToPoly_ofPoly_trunc k₂ _ j hj])
                k₂ (Nat.lt_succ_self k₂)
              rw [htr, shiftX_polyMul_left]
            have hR : (polyMul (affToPoly α) (affToPoly (affComp β u))).1 k₁ =
                (shiftX (affCompShift B (.T m₂ d₂) (.T m₁ d₁))
                  (polyMul (polyMul (affToPoly u) (affToPoly α)) (affToPoly β))).1 k₁ := by
              dsimp [affComp]
              rw [if_pos hactR]
              have htr := polyMul_trunc_right
                (affToPoly α)
                (affToPoly (affOfPoly (affHomKind B (.T m₁ d₁))
                  (shiftX (affCompShift B (.T m₂ d₂) (.T m₁ d₁))
                    (polyMul (affToPoly β) (affToPoly u)))))
                (shiftX (affCompShift B (.T m₂ d₂) (.T m₁ d₁))
                  (polyMul (affToPoly β) (affToPoly u)))
                (k₁ + 1)
                (fun j hj => by
                  have : (affToPoly (affOfPoly (affHomKind B (.T m₁ d₁))
                    (shiftX (affCompShift B (.T m₂ d₂) (.T m₁ d₁))
                      (polyMul (affToPoly β) (affToPoly u))))).1 j =
                    (affToPoly (affOfPoly (.trunc k₁)
                      (shiftX (affCompShift B (.T m₂ d₂) (.T m₁ d₁))
                        (polyMul (affToPoly β) (affToPoly u))))).1 j := by
                    rw [hK₁]
                  rw [this, affToPoly_ofPoly_trunc k₁ _ j hj])
                k₁ (Nat.lt_succ_self k₁)
              rw [htr, shiftX_polyMul_right]
              have hcomm : polyMul (affToPoly α) (polyMul (affToPoly β) (affToPoly u)) =
                  polyMul (polyMul (affToPoly u) (affToPoly α)) (affToPoly β) := by
                rw [polyMul_comm (affToPoly β) (affToPoly u), ← polyMul_assoc,
                  polyMul_comm (affToPoly α) (affToPoly u)]
              rw [hcomm]
            rw [hL, hR]
            dsimp [shiftX]
            rcases hrel with ⟨hlt1, hlt2⟩ | ⟨hle1, hle2, hsub⟩
            · rw [if_pos hlt1, if_pos hlt2]
            · rw [if_neg (Nat.not_lt.mpr hle1), if_neg (Nat.not_lt.mpr hle2), hsub]
          · have hactR : affCompActive B (.T m₂ d₂) (.T m₁ d₁) = false := by
              rw [← hactEq]; exact Bool.eq_false_iff.mpr hact
            have hL0 : affComp u α = (AffVec (affHomKind (.T m₂ d₂) (affShiftObj 1 B))).zero := by
              dsimp [affComp, affShiftEquiv, affShiftFtr]; rw [if_neg hact]
            have hR0 : affComp β u = (AffVec (affHomKind B (.T m₁ d₁))).zero := by
              dsimp [affComp]; rw [hactR]; rfl
            have hZ : ∀ K : AffHomKind, affToPoly (K := K) (AffVec K).zero = F2PolyVec.zero := by
              intro K; cases K with
              | zero => rfl
              | poly => rfl
              | trunc m =>
                apply Subtype.ext; funext k; dsimp [affToPoly, KFinVec, F2PolyVec]
                by_cases hk : k < m + 1 <;> simp [hk]
            have hLpoly : affToPoly (affComp u α) = F2PolyVec.zero := by
              rw [hL0]; exact hZ _
            have hRpoly : affToPoly (affComp β u) = F2PolyVec.zero := by
              rw [hR0]; exact hZ _
            rw [hLpoly, hRpoly, residueVal_zero_left, residueVal_zero_right]
    nat_right := fun {A} hA {B₁ B₂} v α β => by
      cases A with
      | O d => exact absurd hA (caff_not_proper_O d)
      | T m d =>
        dsimp [CAff, affShiftEquiv, affShiftFtr] at v α β ⊢
        have hL_res := residue_eval_eq (affHomKind (.T m d) (affShiftObj 1 B₂))
          (affHomKind B₂ (.T m d)) (affHomKind_serre m d B₂) (affHomKind_T_ne_poly m d B₂)
          (affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v)) β
        have hR_res := residue_eval_eq (affHomKind (.T m d) (affShiftObj 1 B₁))
          (affHomKind B₁ (.T m d)) (affHomKind_serre m d B₁) (affHomKind_T_ne_poly m d B₁)
          α (affComp v β)
        change ((kLinIso_trans (affCastIso (affHomKind_serre m d B₂))
            (residueIso (affHomKind B₂ (.T m d)) (affHomKind_T_ne_poly m d B₂))).toMap.toFun
            (affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v))).toFun β =
          ((kLinIso_trans (affCastIso (affHomKind_serre m d B₁))
            (residueIso (affHomKind B₁ (.T m d)) (affHomKind_T_ne_poly m d B₁))).toMap.toFun α).toFun
            (affComp v β)
        rw [hL_res, hR_res]
        have ⟨hactEq, harith⟩ := affComp_serre_right_arith m d B₁ B₂
        by_cases hact : affCompActive (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂) = true
        · have hactR : affCompActive B₁ B₂ (.T m d) = true := hactEq ▸ hact
          have hk₂_ne : affHomKind B₂ (.T m d) ≠ .zero := by
            have h := (affCompActive_eq_true _ _ _).mp hactR
            exact (affHomKind_ne_zero _ _).mpr h.2.1
          have hk₁_ne : affHomKind B₁ (.T m d) ≠ .zero := by
            have h := (affCompActive_eq_true _ _ _).mp hactR
            exact (affHomKind_ne_zero _ _).mpr h.2.2
          have ⟨k₂, hK₂⟩ : ∃ k₂, affHomKind B₂ (.T m d) = .trunc k₂ := by
            cases h : affHomKind B₂ (.T m d) with
            | zero => exact absurd h hk₂_ne
            | poly => exact absurd h (affHomKind_T_ne_poly m d B₂)
            | trunc k₂ => exact ⟨k₂, rfl⟩
          have ⟨k₁, hK₁⟩ : ∃ k₁, affHomKind B₁ (.T m d) = .trunc k₁ := by
            cases h : affHomKind B₁ (.T m d) with
            | zero => exact absurd h hk₁_ne
            | poly => exact absurd h (affHomKind_T_ne_poly m d B₁)
            | trunc k₁ => exact ⟨k₁, rfl⟩
          have hres2 : residueVal (affHomKind B₂ (.T m d))
              (affToPoly (affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v))) (affToPoly β) =
              (polyMul (affToPoly (affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v))) (affToPoly β)).1 k₂ :=
            congrArg (fun K => residueVal K _ _) hK₂
          have hres1 : residueVal (affHomKind B₁ (.T m d)) (affToPoly α) (affToPoly (affComp v β)) =
              (polyMul (affToPoly α) (affToPoly (affComp v β))).1 k₁ :=
            congrArg (fun K => residueVal K _ _) hK₁
          rw [hres2, hres1]
          have hK₂' : affHomKind (.T m d) (affShiftObj 1 B₂) = .trunc k₂ :=
            (affHomKind_serre m d B₂).trans hK₂
          have hK₁' : affHomKind (.T m d) (affShiftObj 1 B₁) = .trunc k₁ :=
            (affHomKind_serre m d B₁).trans hK₁
          have hrel := harith hact k₂ k₁ hK₂' hK₁'
          have hv_cast : affToPoly ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v) =
              affToPoly v := affToPoly_cast _ v
          have hL : (polyMul (affToPoly (affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v)))
              (affToPoly β)).1 k₂ =
              (shiftX (affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂))
                (polyMul (polyMul (affToPoly α) (affToPoly v)) (affToPoly β))).1 k₂ := by
            dsimp [affComp]
            rw [if_pos hact, hv_cast]
            have htr := polyMul_trunc_left
              (affToPoly (affOfPoly (affHomKind (.T m d) (affShiftObj 1 B₂))
                (shiftX (affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂))
                  (polyMul (affToPoly α) (affToPoly v)))))
              (shiftX (affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂))
                (polyMul (affToPoly α) (affToPoly v)))
              (affToPoly β) (k₂ + 1)
              (fun j hj => by
                have : (affToPoly (affOfPoly (affHomKind (.T m d) (affShiftObj 1 B₂))
                  (shiftX (affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂))
                    (polyMul (affToPoly α) (affToPoly v))))).1 j =
                  (affToPoly (affOfPoly (.trunc k₂)
                    (shiftX (affCompShift (.T m d) (affShiftObj 1 B₁) (affShiftObj 1 B₂))
                      (polyMul (affToPoly α) (affToPoly v))))).1 j := by
                  rw [hK₂']
                rw [this, affToPoly_ofPoly_trunc k₂ _ j hj])
              k₂ (Nat.lt_succ_self k₂)
            rw [htr, shiftX_polyMul_left]
          have hR : (polyMul (affToPoly α) (affToPoly (affComp v β))).1 k₁ =
              (shiftX (affCompShift B₁ B₂ (.T m d))
                (polyMul (polyMul (affToPoly α) (affToPoly v)) (affToPoly β))).1 k₁ := by
            dsimp [affComp]
            rw [if_pos hactR]
            have htr := polyMul_trunc_right
              (affToPoly α)
              (affToPoly (affOfPoly (affHomKind B₁ (.T m d))
                (shiftX (affCompShift B₁ B₂ (.T m d))
                  (polyMul (affToPoly v) (affToPoly β)))))
              (shiftX (affCompShift B₁ B₂ (.T m d))
                (polyMul (affToPoly v) (affToPoly β)))
              (k₁ + 1)
              (fun j hj => by
                have : (affToPoly (affOfPoly (affHomKind B₁ (.T m d))
                  (shiftX (affCompShift B₁ B₂ (.T m d))
                    (polyMul (affToPoly v) (affToPoly β))))).1 j =
                  (affToPoly (affOfPoly (.trunc k₁)
                    (shiftX (affCompShift B₁ B₂ (.T m d))
                      (polyMul (affToPoly v) (affToPoly β))))).1 j := by
                  rw [hK₁]
                rw [this, affToPoly_ofPoly_trunc k₁ _ j hj])
              k₁ (Nat.lt_succ_self k₁)
            rw [htr, shiftX_polyMul_right, polyMul_assoc]
          rw [hL, hR]
          dsimp [shiftX]
          rcases hrel with ⟨hlt1, hlt2⟩ | ⟨hle1, hle2, hsub⟩
          · rw [if_pos hlt1, if_pos hlt2]
          · rw [if_neg (Nat.not_lt.mpr hle1), if_neg (Nat.not_lt.mpr hle2), hsub]
        · have hactR : affCompActive B₁ B₂ (.T m d) = false := by
            rw [← hactEq]; exact Bool.eq_false_iff.mpr hact
          have hL0 : affComp α ((affCast (affHomKind_shift 1 B₁ B₂).symm).toFun v) =
              (AffVec (affHomKind (.T m d) (affShiftObj 1 B₂))).zero := by
            dsimp [affComp, affShiftEquiv, affShiftFtr]; rw [if_neg hact]
          have hR0 : affComp v β = (AffVec (affHomKind B₁ (.T m d))).zero := by
            dsimp [affComp]; rw [hactR]; rfl
          rw [hL0, hR0]
          have hZ : ∀ K : AffHomKind, affToPoly (K := K) (AffVec K).zero = F2PolyVec.zero := by
            intro K; cases K with
            | zero => rfl
            | poly => rfl
            | trunc m =>
              apply Subtype.ext; funext k; dsimp [affToPoly, KFinVec, F2PolyVec]
              by_cases hk : k < m + 1 <;> simp [hk]
          rw [hZ, hZ, residueVal_zero_left, residueVal_zero_right] }⟩

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_326547.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k C hC S
    exact part1_proper_iff hC S
  · intro k C S₁ S₂ d₁ d₂ hS
    exact part2a_prop_uniqueness d₁ d₂ hS
  · intro k C S₁ S₂ d₁ d₂ hSep θ₁ θ₂ h₁ h₂
    exact part2b_rigidity d₁ d₂ hSep θ₁ θ₂ h₁ h₂
  · intro k C S₁ S₂ d₁ d₂ hDet
    exact part2c_global_unique d₁ d₂ hDet
  · intro k C D F
    exact part2c_equiv_invariance F
  · intro C hCount hEnd S
    exact part3_nonproper_obstruction C hCount hEnd S
  · refine ⟨CAff, affShiftEquiv, AffObj.O, AffObj.T,
      caff_homCountable, ?_, caff_not_proper_O, caff_proper_T, caff_properSeparates,
      ?_, caff_relativeSerre⟩
    · refine ⟨{ toMap := affCast (affHomKind_self_O 0),
                invMap := affCast (affHomKind_self_O 0).symm,
                left_inv := fun _ => rfl,
                right_inv := fun _ => rfl }⟩
    · intro E
      apply part3_nonproper_obstruction CAff caff_homCountable
      exact ⟨AffObj.O 0, ⟨{ toMap := affCast (affHomKind_self_O 0),
                            invMap := affCast (affHomKind_self_O 0).symm,
                            left_inv := fun _ => rfl,
                            right_inv := fun _ => rfl }⟩⟩
