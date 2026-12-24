import OMAReductions.R_mo_289274_R1

/- Credit: @bigdegenenergy. -/

namespace OMA.TernarySignature

open OMA.S_mo_289274 FirstOrder Encodable

private abbrev Symbol := Σ n, TernLang.Functions n
private abbrev Token := ℕ ⊕ Symbol
private abbrev Term := TernLang.Term ℕ
private abbrev Raw := List ℕ × ℕ × ℕ × ℕ
private abbrev Signature := Finset ℕ × ℕ × ℕ × ℕ

local instance : Primcodable Symbol where
  toEncodable := inferInstance
  prim := (Primcodable.prim Unit).of_eq (by intro n; cases n <;> rfl)

private def rawVar (i : ℕ) : Raw := ([i], i, i, i)

private def rawOp (x y z : Raw) : Raw :=
  ((x.1 ++ y.1) ++ z.1, x.2.1, y.2.2.1, z.2.2.2)

private def sigOp (x y z : Signature) : Signature :=
  (x.1 ∪ y.1 ∪ z.1, x.2.1, y.2.2.1, z.2.2.2)

private def toSig (x : Raw) : Signature := (x.1.toFinset, x.2)

private theorem sd : IsTernarySD sigOp := by
  intro u v x y z
  change (u.1 ∪ v.1 ∪ (x.1 ∪ y.1 ∪ z.1), u.2.1, v.2.2.1, z.2.2.2) =
    (((u.1 ∪ v.1 ∪ x.1) ∪ (u.1 ∪ v.1 ∪ y.1)) ∪ (u.1 ∪ v.1 ∪ z.1),
      u.2.1, v.2.2.1, z.2.2.2)
  congr 1
  ext a
  simp only [Finset.mem_union]
  tauto

private def rawRealize (s : Term) : Raw :=
  letI : TernLang.Structure Raw := ternStructure rawOp
  s.realize rawVar

private def signature (s : Term) : Signature :=
  letI : TernLang.Structure Signature := ternStructure sigOp
  s.realize (fun i => ({i}, i, i, i))

private theorem toSig_realize (s : Term) : toSig (rawRealize s) = signature s := by
  induction s with
  | var i =>
    change toSig (rawVar i) = ({i}, i, i, i)
    simp [toSig, rawVar]
  | @func n f ts ih =>
    obtain ⟨rfl⟩ := f
    change toSig (rawOp (rawRealize (ts 0)) (rawRealize (ts 1)) (rawRealize (ts 2))) =
      sigOp (signature (ts 0)) (signature (ts 1)) (signature (ts 2))
    rw [← ih 0, ← ih 1, ← ih 2]
    simp [toSig, rawOp, sigOp, List.toFinset_append]

-- Read a prefix word from right to left, keeping evaluated subterms on a stack.
private def step (tok : Token) (stk : List Raw) : List Raw :=
  tok.elim (fun i => rawVar i :: stk) (fun _ =>
    rawOp (stk.getD 0 default) (stk.getD 1 default) (stk.getD 2 default) :: stk.drop 3)

private theorem fold_term (s : Term) (stk : List Raw) :
    s.listEncode.foldr step stk = rawRealize s :: stk := by
  induction s generalizing stk with
  | var i => rfl
  | @func n f ts ih =>
    obtain ⟨rfl⟩ := f
    have hr : List.finRange 3 = [0, 1, 2] := by decide
    change (Sum.inr (⟨3, ⟨rfl⟩⟩ : Symbol) ::
      (List.finRange 3).flatMap (fun i => (ts i).listEncode)).foldr step stk = _
    rw [hr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldr_cons, List.foldr_append, ih]
    rfl

private theorem prim_step : Primrec₂ step := by
  have varRec : Primrec rawVar :=
    ((Primrec.list_cons.comp Primrec.id (Primrec.const [])).pair
      (Primrec.id.pair (Primrec.id.pair Primrec.id)))
  have nodeRec : Primrec (fun p : Raw × Raw × Raw => rawOp p.1 p.2.1 p.2.2) :=
    ((Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.fst.comp Primrec.snd)))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.snd)))))))
  have getRec (i : ℕ) : Primrec (fun l : List Raw => l.getD i default) :=
    (Primrec.list_getD default).comp Primrec.id (Primrec.const i)
  have pushNode : Primrec (fun stk : List Raw =>
      rawOp (stk.getD 0 default) (stk.getD 1 default) (stk.getD 2 default) :: stk.drop 3) :=
    Primrec.list_cons.comp (nodeRec.comp ((getRec 0).pair ((getRec 1).pair (getRec 2))))
      (Primrec.list_drop.comp (Primrec.const 3) Primrec.id)
  apply Primrec₂.mk
  exact (Primrec.sumCasesOn Primrec.fst
    (Primrec.list_cons.comp (varRec.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂
    (pushNode.comp (Primrec.snd.comp Primrec.fst)).to₂).of_eq (by
      rintro ⟨i | f, stk⟩ <;> rfl)

private def evaluateCode (n : ℕ) : Raw :=
  (((decode (α := List Token) n).getD []).foldr step []).headI

private theorem prim_evaluateCode : Primrec evaluateCode :=
  Primrec.list_headI.comp (Primrec.list_foldr
    (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
    (Primrec.const []) (Primrec.comp₂
      (show Primrec (fun p : Token × List Raw => step p.1 p.2) from prim_step)
      Primrec₂.right))

private theorem evaluate_encode (s : Term) : evaluateCode (encode s) = rawRealize s := by
  change evaluateCode (encode s.listEncode) = rawRealize s
  simp [evaluateCode, fold_term]

private def same (x y : Raw) : Prop :=
  (∀ a ∈ x.1, a ∈ y.1) ∧ (∀ a ∈ y.1, a ∈ x.1) ∧ x.2 = y.2

private theorem same_iff (x y : Raw) : same x y ↔ toSig x = toSig y := by
  rw [toSig, toSig, Prod.mk.injEq]
  unfold same
  rw [← and_assoc]
  apply and_congr_left'
  constructor
  · rintro ⟨h, k⟩
    ext a
    simpa using (show a ∈ x.1 ↔ a ∈ y.1 from ⟨h a, k a⟩)
  · intro h
    have hmem (a : ℕ) : a ∈ x.1 ↔ a ∈ y.1 := by
      simpa only [List.mem_toFinset] using (show a ∈ x.1.toFinset ↔ a ∈ y.1.toFinset by rw [h])
    exact ⟨fun a => (hmem a).mp, fun a => (hmem a).mpr⟩

private theorem prim_same : PrimrecRel same := by
  have memRec : PrimrecRel (fun (l : List ℕ) a => a ∈ l) :=
    (PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (@Eq ℕ))).of_eq (by
      intro l a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro ha
        exact ⟨a, ha, rfl⟩)
  have subRec : PrimrecRel (fun (l r : List ℕ) => ∀ a ∈ l, a ∈ r) :=
    PrimrecRel.forall_mem_list memRec.swap
  have leftRec : PrimrecPred (fun p : Raw × Raw => ∀ a ∈ p.1.1, a ∈ p.2.1) :=
    subRec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have rightRec : PrimrecPred (fun p : Raw × Raw => ∀ a ∈ p.2.1, a ∈ p.1.1) :=
    subRec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  exact leftRec.and (rightRec.and
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

local instance (x y : Raw) : Decidable (same x y) := by
  unfold same
  infer_instance

private def test (n : ℕ) : Bool :=
  decide (same (evaluateCode n.unpair.1) (evaluateCode n.unpair.2))

private theorem prim_test : Primrec test := by
  apply PrimrecPred.decide
  exact prim_same.comp (prim_evaluateCode.comp (Primrec.fst.comp Primrec.unpair))
    (prim_evaluateCode.comp (Primrec.snd.comp Primrec.unpair))

private theorem test_encode (s r : Term) :
    test (encode (s, r)) = true ↔ signature s = signature r := by
  unfold test
  rw [decide_eq_true_eq, Encodable.encode_prod_val, Nat.unpair_pair, evaluate_encode,
    evaluate_encode, same_iff, toSig_realize, toSig_realize]

end OMA.TernarySignature

open OMA.S_mo_289274 OMA.TernarySignature in
theorem OMA.solution : OMA.R_mo_289274_R1.H1 := by
  refine ⟨test, prim_test, ?_⟩
  rintro ⟨s, r⟩
  exact ⟨test_encode s r, fun hne h => hne (h _ sigOp sd (fun i => ({i}, i, i, i)))⟩
