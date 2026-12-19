import OMAStatements.S_mo_403015

/-!
# Proof for MathOverflow #403015: Initial Semiring Category with a Commutative Semiring Object

We prove all three parts of `OMA.S_mo_403015.main`:
1. Canonical finite-coproduct-preserving functor `FinSetFunctor C X` via recursive `n`-fold
   coproducts `copow C X n` and universal `copair` maps.
2. Explicit bijection `FreeCSHom m S ≃ (Fin m → S.carrier)` via `Quot.lift` evaluation.
3. Existence and uniqueness of `LawvereCSModel S` for every `CommSemiringData S`.
-/

namespace OMA.S_mo_403015_Proof

open OMA.S_mo_403015

/-! ### 1. `FinSetFunctor C X` -/

private def copow (C : CocartesianCat) (X : C.Obj) : Nat → C.Obj
  | 0 => C.zero
  | n + 1 => C.sum (copow C X n) X

private def copowInj (C : CocartesianCat) (X : C.Obj) :
    ∀ {n : Nat}, Fin n → C.Hom X (copow C X n)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    if h : i.val < n then
      C.comp (copowInj C X ⟨i.val, h⟩) (C.inl (copow C X n) X)
    else
      C.inr (copow C X n) X

private def copowElim (C : CocartesianCat) (X : C.Obj) :
    ∀ {m : Nat} {Y : C.Obj}, (Fin m → C.Hom X Y) → C.Hom (copow C X m) Y
  | 0, _, _ => C.fromZero _
  | m + 1, _, f =>
    C.copair (copowElim C X fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (f ⟨m, Nat.lt_succ_self m⟩)

private lemma copowInj_elim (C : CocartesianCat) (X : C.Obj) {m : Nat} {Y : C.Obj}
    (f : Fin m → C.Hom X Y) (i : Fin m) :
    C.comp (copowInj C X i) (copowElim C X f) = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp only [copowInj, copowElim, copow]
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte]
      rw [C.assoc, C.copair_inl, ih]
    · simp only [h, ↓reduceDIte]
      rw [C.copair_inr]
      have hi : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = i := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi]

private lemma copowElim_uniq (C : CocartesianCat) (X : C.Obj) {m : Nat} {Y : C.Obj}
    (f : Fin m → C.Hom X Y) (h : C.Hom (copow C X m) Y)
    (hcompat : ∀ i : Fin m, C.comp (copowInj C X i) h = f i) :
    h = copowElim C X f := by
  induction m with
  | zero => exact C.fromZero_uniq h
  | succ m ih =>
    apply C.copair_uniq
    · apply ih
      intro i
      have hc := hcompat ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      dsimp only [copowInj] at hc
      simp only [i.isLt, ↓reduceDIte] at hc
      change C.comp (C.comp (copowInj C X i) (C.inl (copow C X m) X)) h =
        f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ at hc
      exact (C.assoc (copowInj C X i) (C.inl (copow C X m) X) h).symm.trans hc
    · have hc := hcompat ⟨m, Nat.lt_succ_self m⟩
      dsimp only [copowInj] at hc
      have hm : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hm, ↓reduceDIte] at hc
      exact hc

private def mkFinSetFunctor (C : CocartesianCat) (X : C.Obj) : FinSetFunctor C X where
  obj := copow C X
  obj_zero := rfl
  obj_succ _ := rfl
  obj_one_iso := by
    refine ⟨C.copair (C.fromZero X) (C.id X), C.inr C.zero X, ?_, C.copair_inr _ _⟩
    refine (C.copair_uniq (C.inl C.zero X) (C.inr C.zero X) _
      ((C.fromZero_uniq _).trans (C.fromZero_uniq _).symm) ?_).trans
      (C.copair_uniq (C.inl C.zero X) (C.inr C.zero X) (C.id _)
        (C.comp_id _) (C.comp_id _)).symm
    exact (C.assoc (C.inr C.zero X) (C.copair (C.fromZero X) (C.id X)) (C.inr C.zero X)).symm.trans
      (by rw [C.copair_inr, C.id_comp])
  map {m n} f := copowElim C X (fun i => copowInj C X (f i))
  map_id n := by
    symm
    apply copowElim_uniq
    intro i
    rw [C.comp_id]
  map_comp {k m n} f g := by
    symm
    apply copowElim_uniq
    intro i
    rw [← C.assoc, copowInj_elim, copowInj_elim]
    rfl

/-! ### 2. Free Commutative Semiring Universal Property -/

private def csExprEval {m : Nat} (S : CommSemiringData) (v : Fin m → S.carrier) :
    CSExpr m → S.carrier
  | .var i => v i
  | .zero => S.zero
  | .one => S.one
  | .add a b => S.add (csExprEval S v a) (csExprEval S v b)
  | .mul a b => S.mul (csExprEval S v a) (csExprEval S v b)

private def freeCSEval {m : Nat} (S : CommSemiringData) (v : Fin m → S.carrier) :
    FreeCS m → S.carrier :=
  Quot.lift (csExprEval S v) (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => exact congrArg₂ S.add ih1 ih2
    | mul_congr _ _ ih1 ih2 => exact congrArg₂ S.mul ih1 ih2
    | add_assoc a b c => exact S.add_assoc _ _ _
    | add_comm a b => exact S.add_comm _ _
    | zero_add a => exact S.zero_add _
    | mul_assoc a b c => exact S.mul_assoc _ _ _
    | mul_comm a b => exact S.mul_comm _ _
    | one_mul a => exact S.one_mul _
    | zero_mul a => exact S.zero_mul _
    | left_distrib a b c => exact S.left_distrib _ _ _)

private lemma freeCSHom_ext {m : Nat} {S : CommSemiringData} {φ ψ : FreeCSHom m S}
    (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

private def freeCSEquiv (m : Nat) (S : CommSemiringData) :
    FreeCSHom m S ≃ (Fin m → S.carrier) where
  toFun φ i := φ.toFun (Quot.mk _ (.var i))
  invFun v :=
    { toFun := freeCSEval S v
      map_zero := rfl
      map_one := rfl
      map_add := fun a b => by
        induction a using Quot.ind with | _ a' =>
        induction b using Quot.ind with | _ b' => rfl
      map_mul := fun a b => by
        induction a using Quot.ind with | _ a' =>
        induction b using Quot.ind with | _ b' => rfl }
  left_inv φ := by
    apply freeCSHom_ext
    funext p
    induction p using Quot.ind with
    | _ e =>
      induction e with
      | var i => rfl
      | zero => exact φ.map_zero.symm
      | one => exact φ.map_one.symm
      | add a b iha ihb =>
        let pa : FreeCS m := Quot.mk CSEq a
        let pb : FreeCS m := Quot.mk CSEq b
        change S.add (freeCSEval S (fun i => φ.toFun (Quot.mk CSEq (.var i))) pa)
            (freeCSEval S (fun i => φ.toFun (Quot.mk CSEq (.var i))) pb) =
          φ.toFun (freeCSAdd pa pb)
        rw [φ.map_add pa pb]
        exact congrArg₂ S.add iha ihb
      | mul a b iha ihb =>
        let pa : FreeCS m := Quot.mk CSEq a
        let pb : FreeCS m := Quot.mk CSEq b
        change S.mul (freeCSEval S (fun i => φ.toFun (Quot.mk CSEq (.var i))) pa)
            (freeCSEval S (fun i => φ.toFun (Quot.mk CSEq (.var i))) pb) =
          φ.toFun (freeCSMul pa pb)
        rw [φ.map_mul pa pb]
        exact congrArg₂ S.mul iha ihb
  right_inv v := rfl

/-! ### 3. Initiality of `LawvereCSModel S` -/

private lemma freeCSEval_subst {k m : Nat} (S : CommSemiringData)
    (f : Fin m → FreeCS k) (v : Fin k → S.carrier) (p : FreeCS m) :
    freeCSEval S (fun i => freeCSEval S v (f i)) p =
      freeCSEval S v (freeCSSubst f p) := by
  induction p using Quot.ind with
  | _ e =>
    induction e with
    | var i => rfl
    | zero => rfl
    | one => rfl
    | add a b iha ihb =>
      change S.add (freeCSEval S (fun i => freeCSEval S v (f i)) (Quot.mk CSEq a : FreeCS m))
          (freeCSEval S (fun i => freeCSEval S v (f i)) (Quot.mk CSEq b : FreeCS m)) =
        freeCSEval S v (freeCSAdd (csExprSubst f a) (csExprSubst f b))
      rw [iha, ihb]
      change S.add (freeCSEval S v (csExprSubst f a)) (freeCSEval S v (csExprSubst f b)) =
        freeCSEval S v (freeCSAdd (csExprSubst f a) (csExprSubst f b))
      induction csExprSubst f a using Quot.ind with | _ a' =>
      induction csExprSubst f b using Quot.ind with | _ b' => rfl
    | mul a b iha ihb =>
      change S.mul (freeCSEval S (fun i => freeCSEval S v (f i)) (Quot.mk CSEq a : FreeCS m))
          (freeCSEval S (fun i => freeCSEval S v (f i)) (Quot.mk CSEq b : FreeCS m)) =
        freeCSEval S v (freeCSMul (csExprSubst f a) (csExprSubst f b))
      rw [iha, ihb]
      change S.mul (freeCSEval S v (csExprSubst f a)) (freeCSEval S v (csExprSubst f b)) =
        freeCSEval S v (freeCSMul (csExprSubst f a) (csExprSubst f b))
      induction csExprSubst f a using Quot.ind with | _ a' =>
      induction csExprSubst f b using Quot.ind with | _ b' => rfl

private def mkLawvereCSModel (S : CommSemiringData) : LawvereCSModel S where
  mapHom f v j := freeCSEval S v (f j)
  mapHom_proj _ _ _ := rfl
  mapHom_tuple _ _ _ := rfl
  mapHom_zero _ _ := rfl
  mapHom_one _ _ := rfl
  mapHom_add m a b v := by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' => rfl
  mapHom_mul m a b v := by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' => rfl
  mapHom_comp f g v := by
    funext j
    exact freeCSEval_subst S f v (g j)

private lemma lawvereCSModel_uniq (S : CommSemiringData) (M : LawvereCSModel S) :
    M = mkLawvereCSModel S := by
  have h1 : ∀ {m : Nat} (p : FreeCS m) (v : Fin m → S.carrier),
      M.mapHom (fun _ : Fin 1 => p) v 0 = freeCSEval S v p := by
    intro m p v
    induction p using Quot.ind with
    | _ e =>
      induction e with
      | var i => exact M.mapHom_proj m i v
      | zero => exact M.mapHom_zero m v
      | one => exact M.mapHom_one m v
      | add a b iha ihb =>
        let pa : FreeCS m := Quot.mk CSEq a
        let pb : FreeCS m := Quot.mk CSEq b
        change M.mapHom (fun _ : Fin 1 => freeCSAdd pa pb) v 0 =
          S.add (freeCSEval S v pa) (freeCSEval S v pb)
        rw [M.mapHom_add m pa pb v, iha, ihb]
      | mul a b iha ihb =>
        let pa : FreeCS m := Quot.mk CSEq a
        let pb : FreeCS m := Quot.mk CSEq b
        change M.mapHom (fun _ : Fin 1 => freeCSMul pa pb) v 0 =
          S.mul (freeCSEval S v pa) (freeCSEval S v pb)
        rw [M.mapHom_mul m pa pb v, iha, ihb]
  have hmap : @M.mapHom = @(mkLawvereCSModel S).mapHom := by
    funext m n f v j
    rw [M.mapHom_tuple f v j]
    exact h1 (f j) v
  cases M
  cases hmap
  rfl

end OMA.S_mo_403015_Proof

theorem OMA.solution : type_of% @OMA.S_mo_403015.main :=
  ⟨fun C X => ⟨OMA.S_mo_403015_Proof.mkFinSetFunctor C X⟩,
   fun m S => ⟨OMA.S_mo_403015_Proof.freeCSEquiv m S⟩,
   fun S => ⟨OMA.S_mo_403015_Proof.mkLawvereCSModel S, trivial,
     fun M _ => OMA.S_mo_403015_Proof.lawvereCSModel_uniq S M⟩⟩
