import OMAStatements.S_mo_386981

/-!
# Proof of OMA.S_mo_386981.main (Birkhoff's HSP Theorem in Categories Other Than Set)
Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`).
-/

open OMA.S_mo_386981

namespace OMA.P_mo_386981

private theorem proj_tuple.{u} (C : FinProdCat.{u}) {X : C.Obj} (A : C.Obj) :
    ∀ (n : Nat) (fs : Fin n → C.Hom X A) (i : Fin n), C.comp (C.proj A n i) (C.tuple A n fs) = fs i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => C.fst_pair _ _
  | n + 1, fs, ⟨k + 1, hk⟩ =>
    (C.assoc _ _ _).trans
      ((congrArg (C.comp _) (C.snd_pair _ _)).trans
        (proj_tuple C A n (fun j => fs j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩))
private theorem tuple_comp.{u} (C : FinProdCat.{u}) {Y X : C.Obj} (A : C.Obj) :
    ∀ (n : Nat) (fs : Fin n → C.Hom X A) (g : C.Hom Y X),
      C.comp (C.tuple A n fs) g = C.tuple A n (fun i => C.comp (fs i) g)
  | 0, _, _ => C.toTerm_unique _
  | n + 1, fs, g =>
    C.pair_unique _
      ((C.assoc _ _ _).symm.trans (congrArg (fun k => C.comp k g) (C.fst_pair _ _)))
      ((C.assoc _ _ _).symm.trans
        ((congrArg (fun k => C.comp k g) (C.snd_pair _ _)).trans
          (tuple_comp C A n (fun i => fs i.succ) g)))
private theorem powMap_tuple.{u} (C : FinProdCat.{u}) {X A B : C.Obj}
    (h : C.Hom A B) (n : Nat) (fs : Fin n → C.Hom X A) :
    C.comp (C.powMap h n) (C.tuple A n fs) = C.tuple B n (fun i => C.comp h (fs i)) := by
  dsimp [FinProdCat.powMap]; rw [tuple_comp]; congr 1; funext i; rw [C.assoc, proj_tuple]
private theorem evalTerm_hom.{u} {C : FinProdCat.{u}} {L : Signature}
    {A B : Alg C L} (h : AlgHom A B) (n : Nat) :
    ∀ t : Term L n, C.comp h.toHom (evalTerm A n t) = C.comp (evalTerm B n t) (C.powMap h.toHom n)
  | .var _ => by dsimp [evalTerm, FinProdCat.powMap]; rw [proj_tuple]
  | .op f args => by
    dsimp [evalTerm]; rw [← C.assoc, h.comm f, C.assoc, powMap_tuple]
    have hargs : (fun i => C.comp h.toHom (evalTerm A n (args i))) =
        (fun i => C.comp (evalTerm B n (args i)) (C.powMap h.toHom n)) :=
      funext (fun i => evalTerm_hom h n (args i))
    rw [hargs, ← tuple_comp, ← C.assoc]
private theorem evalTerm_subst.{u} {C : FinProdCat.{u}} {L : Signature}
    (A : Alg C L) {n m : Nat} (σ : Fin n → Term L m) :
    ∀ t : Term L n, evalTerm A m (Term.subst σ t) =
      C.comp (evalTerm A n t) (C.tuple A.carrier n (fun i => evalTerm A m (σ i)))
  | .var _ => by dsimp [Term.subst, evalTerm]; rw [proj_tuple]
  | .op f args => by
    dsimp [Term.subst, evalTerm]
    have hargs : (fun i => evalTerm A m (Term.subst σ (args i))) =
        (fun i => C.comp (evalTerm A n (args i)) (C.tuple A.carrier n (fun j => evalTerm A m (σ j)))) :=
      funext (fun i => evalTerm_subst A σ (args i))
    rw [hargs, ← tuple_comp, ← C.assoc]
private def prodFstHom.{u} {C : FinProdCat.{u}} {L : Signature} (A B : Alg C L) : AlgHom (prodAlg A B) A :=
  { toHom := C.fst A.carrier B.carrier, comm := fun _ => C.fst_pair _ _ }
private def prodSndHom.{u} {C : FinProdCat.{u}} {L : Signature} (A B : Alg C L) : AlgHom (prodAlg A B) B :=
  { toHom := C.snd A.carrier B.carrier, comm := fun _ => C.snd_pair _ _ }
private theorem galois_and_hsp.{u} (C : FinProdCat.{u}) (L : Signature)
    (K : Alg C L → Prop) (E : Identity L → Prop) :
    ((∀ A, K A → Mod C L E A) ↔ (∀ e, E e → Th C L K e)) ∧ IsHSPClosed C L (Mod C L E) := by
  refine ⟨⟨fun h e he A hA => h A hA e he, fun h A hA e he => h e he A hA⟩, ?_, ?_, ?_, ?_⟩
  · intro A B h hepi hA e he
    apply hepi e.n; rw [← evalTerm_hom h e.n e.lhs, ← evalTerm_hom h e.n e.rhs, hA e he]
  · intro A B m hmono hB e he
    apply hmono; rw [evalTerm_hom m e.n e.lhs, evalTerm_hom m e.n e.rhs, hB e he]
  · intro _ _; exact (C.toTerm_unique _).trans (C.toTerm_unique _).symm
  · intro A B hA hB e he
    have hf : C.comp (C.fst A.carrier B.carrier) (evalTerm (prodAlg A B) e.n e.lhs) =
        C.comp (C.fst A.carrier B.carrier) (evalTerm (prodAlg A B) e.n e.rhs) :=
      (evalTerm_hom (prodFstHom A B) e.n e.lhs).trans
        ((congrArg (fun k => C.comp k _) (hA e he)).trans (evalTerm_hom (prodFstHom A B) e.n e.rhs).symm)
    have hs : C.comp (C.snd A.carrier B.carrier) (evalTerm (prodAlg A B) e.n e.lhs) =
        C.comp (C.snd A.carrier B.carrier) (evalTerm (prodAlg A B) e.n e.rhs) :=
      (evalTerm_hom (prodSndHom A B) e.n e.lhs).trans
        ((congrArg (fun k => C.comp k _) (hB e he)).trans (evalTerm_hom (prodSndHom A B) e.n e.rhs).symm)
    exact (C.pair_unique _ hf hs).trans (C.pair_unique (evalTerm (prodAlg A B) e.n e.rhs) rfl rfl).symm
private def indiscTwo : TopSpace where
  Carrier := Bool; IsOpen U := ∀ x y, U x → U y
  isOpen_univ _ _ _ := trivial
  isOpen_inter _ _ h₁ h₂ x y hx := ⟨h₁ x y hx.1, h₂ x y hx.2⟩
  isOpen_sUnion _ hS x y hx := let ⟨U, hSU, hUx⟩ := hx; ⟨U, hSU, hS U hSU x y hUx⟩
private def discTwo : TopSpace := { Carrier := Bool, IsOpen := fun _ => True, isOpen_univ := trivial, isOpen_inter := fun _ _ _ _ => trivial, isOpen_sUnion := fun _ _ => trivial }
private def falsePow : ∀ n : Nat, (topCat.pow indiscTwo n).Carrier | 0 => PUnit.unit | n + 1 => (false, falsePow n)
private def choosePoint : ∀ n : Nat, Fin n → (topCat.pow indiscTwo n).Carrier
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => (true, falsePow n)
  | n + 1, ⟨k + 1, hk⟩ => (false, choosePoint n ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
private theorem proj_falsePow : ∀ (n : Nat) (j : Fin n), (topCat.proj indiscTwo n j).toFun (falsePow n) = false
  | 0, j => Fin.elim0 j | _ + 1, ⟨0, _⟩ => rfl | n + 1, ⟨k + 1, hk⟩ => proj_falsePow n ⟨k, Nat.lt_of_succ_lt_succ hk⟩
private theorem proj_choosePoint_self : ∀ (n : Nat) (i : Fin n), (topCat.proj indiscTwo n i).toFun (choosePoint n i) = true
  | 0, i => Fin.elim0 i | _ + 1, ⟨0, _⟩ => rfl | n + 1, ⟨k + 1, hk⟩ => proj_choosePoint_self n ⟨k, Nat.lt_of_succ_lt_succ hk⟩
private theorem proj_choosePoint_eq :
    ∀ (n : Nat) (i j : Fin n), (topCat.proj indiscTwo n j).toFun (choosePoint n i) = true → j = i
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | n + 1, ⟨0, _⟩, ⟨k + 1, hk⟩, h =>
    Bool.noConfusion ((proj_falsePow n ⟨k, Nat.lt_of_succ_lt_succ hk⟩).symm.trans h)
  | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, h => Bool.noConfusion h
  | n + 1, ⟨k + 1, hk⟩, ⟨m + 1, hm⟩, h =>
    congrArg Fin.succ (proj_choosePoint_eq n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨m, Nat.lt_of_succ_lt_succ hm⟩ h)
private theorem top_hsp_failure :
    (∀ (X Y : TopSpace) (f : ContMap X Y), (∀ y, ∃ x, f.toFun x = y) → IsIndiscrete X → IsIndiscrete Y) ∧
    (∀ (X : TopSpace) (P : X.Carrier → Prop), IsIndiscrete X → IsIndiscrete (topSubspace X P)) ∧
    (∀ (I : Type 0) (F : I → TopSpace), (∀ i, IsIndiscrete (F i)) → IsIndiscrete (topPi I F)) ∧
    ¬ ∃ E : Identity emptySig → Prop, ∀ A, indiscreteAlgs A ↔ Mod topCat emptySig E A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f hsurj hX V hV y₁ y₂ hy₁
    let ⟨x₁, hx₁⟩ := hsurj y₁; let ⟨x₂, hx₂⟩ := hsurj y₂
    exact hx₂ ▸ hX _ (f.continuous V hV) x₁ x₂ (hx₁.symm ▸ hy₁)
  · intro X P hX _ ⟨U, hU, hiff⟩ x y hx
    exact (hiff y).2 (hX U hU x.1 y.1 ((hiff x).1 hx))
  · intro I F hF _ hW f g hf
    let ⟨B, hBo, hBf, hsub⟩ := hW f hf
    exact hsub g (fun p hp => hF p.1 p.2 (hBo p hp) (f p.1) (g p.1) (hBf p hp))
  · intro ⟨E, hE⟩
    let Aind : Alg topCat emptySig := { carrier := indiscTwo, interp := fun e => PEmpty.elim e }
    let Adis : Alg topCat emptySig := { carrier := discTwo, interp := fun e => PEmpty.elim e }
    have hmodInd : Mod topCat emptySig E Aind := (hE Aind).1 (fun _ h => h)
    have hmodDis : Mod topCat emptySig E Adis := by
      intro e he; have hsat : Satisfies Aind e := hmodInd e he; dsimp [Satisfies] at hsat ⊢
      cases hl : e.lhs with
      | op f _ => exact PEmpty.elim f
      | var i =>
        cases hr : e.rhs with
        | op f _ => exact PEmpty.elim f
        | var j =>
          rw [hl, hr] at hsat
          have hpt := congrArg (fun k => k.toFun (choosePoint e.n i)) hsat
          dsimp [evalTerm, Aind] at hpt; rw [proj_choosePoint_self e.n i] at hpt
          rw [proj_choosePoint_eq e.n i j hpt.symm]
    exact Bool.noConfusion ((hE Adis).2 hmodDis (fun b => b = true) trivial true false rfl)
private theorem eqClosed_th.{u} (C : FinProdCat.{u}) (L : Signature) (K : Alg C L → Prop) :
    EqClosed (Th C L K) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ h A hA => (h A hA).symm,
   fun _ _ _ _ h₁ h₂ A hA => (h₁ A hA).trans (h₂ A hA),
   fun n f args₁ args₂ hargs A hA =>
     congrArg (fun g => C.comp (A.interp f) (C.tuple A.carrier (L.arity f) g))
       (funext (fun i => hargs i A hA)),
   fun _ _ s t σ h A hA => by dsimp [Satisfies]; rw [evalTerm_subst A σ s, evalTerm_subst A σ t, h A hA]⟩
private def forgetPow (X : TopSpace) : ∀ n : Nat, (topCat.pow X n).Carrier → setCat.pow X.Carrier n | 0, u => u | n + 1, p => (p.1, forgetPow X n p.2)
private def forgetPowInv (X : TopSpace) : ∀ n : Nat, setCat.pow X.Carrier n → (topCat.pow X n).Carrier | 0, u => u | n + 1, p => (p.1, forgetPowInv X n p.2)
private theorem forgetPow_inv (X : TopSpace) : ∀ (n : Nat) (v : setCat.pow X.Carrier n), forgetPow X n (forgetPowInv X n v) = v
  | 0, _ => rfl | n + 1, (_, b) => by dsimp [forgetPow, forgetPowInv]; rw [forgetPow_inv X n b]
private theorem inv_forgetPow (X : TopSpace) : ∀ (n : Nat) (v : (topCat.pow X n).Carrier), forgetPowInv X n (forgetPow X n v) = v
  | 0, _ => rfl | n + 1, (_, b) => by dsimp [forgetPow, forgetPowInv]; rw [inv_forgetPow X n b]
private theorem forgetPow_proj (X : TopSpace) :
    ∀ (n : Nat) (i : Fin n) (v : (topCat.pow X n).Carrier),
      (topCat.proj X n i).toFun v = setCat.proj X.Carrier n i (forgetPow X n v)
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, _ => rfl
  | n + 1, ⟨k + 1, hk⟩, p => forgetPow_proj X n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p.2
private theorem forgetPow_tuple {Z X : TopSpace} :
    ∀ (k : Nat) (gs : Fin k → ContMap Z X) (v : Z.Carrier),
      forgetPow X k ((topCat.tuple X k gs).toFun v) = setCat.tuple X.Carrier k (fun i => (gs i).toFun) v
  | 0, _, _ => rfl
  | k + 1, gs, v => Prod.ext rfl (forgetPow_tuple k (fun i => gs i.succ) v)
private theorem contMap_ext {X Y : TopSpace} {f g : ContMap X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl
private theorem setTuple_eq (A : Type 0) {Z₁ Z₂ : Type 0} (z₁ : Z₁) (z₂ : Z₂) :
    ∀ (k : Nat) (f₁ : Fin k → Z₁ → A) (f₂ : Fin k → Z₂ → A),
      (∀ i, f₁ i z₁ = f₂ i z₂) → setCat.tuple A k f₁ z₁ = setCat.tuple A k f₂ z₂
  | 0, _, _, _ => rfl
  | k + 1, f₁, f₂, h =>
    Prod.ext (h ⟨0, Nat.zero_lt_succ k⟩) (setTuple_eq A z₁ z₂ k (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun i => h i.succ))
private def forgetAlg {L : Signature} (A : Alg topCat L) : Alg setCat L :=
  { carrier := A.carrier.Carrier, interp := fun f v => (A.interp f).toFun (forgetPowInv A.carrier (L.arity f) v) }
private def discSpace (A : Type 0) : TopSpace := { Carrier := A, IsOpen := fun _ => True, isOpen_univ := trivial, isOpen_inter := fun _ _ _ _ => trivial, isOpen_sUnion := fun _ _ => trivial }
private theorem discSpace_pow_isOpen (A : Type 0) :
    ∀ (n : Nat) (W : (topCat.pow (discSpace A) n).Carrier → Prop), (topCat.pow (discSpace A) n).IsOpen W
  | 0, _ => trivial
  | n + 1, W => fun p hp =>
    ⟨fun x => x = p.1, fun y => y = p.2, trivial, discSpace_pow_isOpen A n _, rfl, rfl,
      fun q hq1 hq2 => by cases q; dsimp at hq1 hq2; cases hq1; cases hq2; exact hp⟩
private def discAlg {L : Signature} (B : Alg setCat L) : Alg topCat L :=
  { carrier := discSpace B.carrier, interp := fun f => { toFun := fun v => B.interp f (forgetPow (discSpace B.carrier) (L.arity f) v), continuous := fun _ _ => discSpace_pow_isOpen B.carrier (L.arity f) _ } }
private theorem evalTerm_forgetAlg {L : Signature} (A : Alg topCat L) (n : Nat) :
    ∀ (t : Term L n) (v : (topCat.pow A.carrier n).Carrier),
      (evalTerm A n t).toFun v = evalTerm (forgetAlg A) n t (forgetPow A.carrier n v)
  | .var i, v => forgetPow_proj A.carrier n i v
  | .op f args, v =>
    congrArg (A.interp f).toFun
      ((inv_forgetPow A.carrier (L.arity f) ((topCat.tuple A.carrier (L.arity f) (fun i => evalTerm A n (args i))).toFun v)).symm.trans
        (congrArg (forgetPowInv A.carrier (L.arity f))
          ((forgetPow_tuple (L.arity f) (fun i => evalTerm A n (args i)) v).trans
            (setTuple_eq A.carrier.Carrier v (forgetPow A.carrier n v) (L.arity f)
              (fun i => (evalTerm A n (args i)).toFun)
              (fun i => evalTerm (forgetAlg A) n (args i))
              (fun i => evalTerm_forgetAlg A n (args i) v)))))
private theorem satisfies_forgetAlg {L : Signature} (A : Alg topCat L) (e : Identity L) :
    Satisfies A e ↔ Satisfies (forgetAlg A) e := by
  constructor
  · intro h; funext v
    rw [← forgetPow_inv A.carrier e.n v, ← evalTerm_forgetAlg A e.n e.lhs, ← evalTerm_forgetAlg A e.n e.rhs, h]
  · intro h
    exact contMap_ext (funext fun v =>
      (evalTerm_forgetAlg A e.n e.lhs v).trans
        ((congrFun h (forgetPow A.carrier e.n v)).trans (evalTerm_forgetAlg A e.n e.rhs v).symm))
private theorem forgetAlg_discAlg {L : Signature} (B : Alg setCat L) : forgetAlg (discAlg B) = B := by
  cases B with | mk _ _ => dsimp [forgetAlg, discAlg]; congr 1; funext f v; rw [forgetPow_inv]
private theorem top_set_theories (L : Signature) (E : Identity L → Prop) :
    (∃ K : Alg topCat L → Prop, ∀ e, E e ↔ Th topCat L K e) ↔
    (∃ K' : Alg setCat L → Prop, ∀ e, E e ↔ Th setCat L K' e) := by
  constructor
  · intro ⟨K, hK⟩
    refine ⟨fun B => ∃ A, K A ∧ B = forgetAlg A, fun e => ⟨fun he B ⟨A, hA, hB⟩ => ?_, fun h => ?_⟩⟩
    · exact hB ▸ (satisfies_forgetAlg A e).1 ((hK e).1 he A hA)
    · exact (hK e).2 (fun A hA => (satisfies_forgetAlg A e).2 (h (forgetAlg A) ⟨A, hA, rfl⟩))
  · intro ⟨K', hK'⟩
    refine ⟨fun A => ∃ B, K' B ∧ A = discAlg B, fun e => ⟨fun he A ⟨B, hB, hA⟩ => ?_, fun h => ?_⟩⟩
    · have hsat : Satisfies (forgetAlg (discAlg B)) e := by rw [forgetAlg_discAlg]; exact (hK' e).1 he B hB
      exact hA ▸ (satisfies_forgetAlg (discAlg B) e).2 hsat
    · refine (hK' e).2 (fun B hB => ?_)
      have hsat := (satisfies_forgetAlg (discAlg B) e).1 (h (discAlg B) ⟨B, hB, rfl⟩)
      rw [forgetAlg_discAlg] at hsat; exact hsat
private theorem unit_incompleteness :
    EqClosed (reflIdentities emptySig) ∧
    ¬ ∃ K : Alg unitFinProdCat emptySig → Prop, ∀ e, reflIdentities emptySig e ↔ Th unitFinProdCat emptySig K e := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ h => h.symm, fun _ _ _ _ h₁ h₂ => h₁.trans h₂,
    fun _ f => PEmpty.elim f, fun _ _ _ _ _ h => congrArg _ h⟩, ?_⟩
  intro ⟨K, hK⟩
  let e₀ : Identity emptySig := ⟨2, .var ⟨0, Nat.zero_lt_succ 1⟩, .var ⟨1, Nat.lt_succ_self 1⟩⟩
  have hrefl : Term.var (L := emptySig) (k := 2) ⟨0, Nat.zero_lt_succ 1⟩ = Term.var ⟨1, Nat.lt_succ_self 1⟩ :=
    (hK e₀).2 (fun _ _ => rfl)
  injection hrefl with hfin; injection hfin with hnat; exact Nat.noConfusion hnat

end OMA.P_mo_386981

theorem OMA.solution : type_of% @OMA.S_mo_386981.main :=
  ⟨OMA.P_mo_386981.galois_and_hsp, OMA.P_mo_386981.top_hsp_failure,
   OMA.P_mo_386981.eqClosed_th, OMA.P_mo_386981.top_set_theories, OMA.P_mo_386981.unit_incompleteness⟩
