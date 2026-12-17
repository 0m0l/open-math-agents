import OMAStatements.S_mo_343619
open OMA.S_mo_343619

private lemma primrec_foldr_pair {α β : Type} [Primcodable α] [Primcodable β]
    {f : α × β → β} (hf : Primrec f) (init : β) :
    Primrec (List.foldr (fun a b => f (a, b)) init) := by
  exact Primrec.list_foldr (h := fun _ p => f p) Primrec.id (Primrec.const init)
    (hf.comp Primrec.snd)

private def compileProductStep (p : ℕ × Circuit) : Circuit :=
  (1, (0, p.1)) :: (p.2 ++ [(4, (0, 0))])

private def compileProduct (vs : List ℕ) : Circuit :=
  vs.foldr (fun v code => compileProductStep (v, code)) [(0, (1, 0))]

private lemma compileProduct_primrec : Primrec compileProduct := by
  apply primrec_foldr_pair
  unfold compileProductStep
  exact Primrec.list_cons.comp
    ((Primrec.const 1).pair ((Primrec.const 0).pair Primrec.fst))
    (Primrec.list_append.comp Primrec.snd (Primrec.const _))

private def compilePolynomialStep (p : (ℤ × List ℕ) × Circuit) : Circuit :=
  (0, (p.1.1, 0)) :: (compileProduct p.1.2 ++ ((4, (0, 0)) :: (p.2 ++ [(2, (0, 0))])))

private def compilePolynomial (p : SparsePolynomial) : Circuit :=
  p.foldr (fun term code => compilePolynomialStep (term, code)) [(0, (0, 0))]

private lemma compilePolynomial_primrec : Primrec compilePolynomial := by
  apply primrec_foldr_pair
  unfold compilePolynomialStep
  exact Primrec.list_cons.comp
    ((Primrec.const 0).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    (Primrec.list_append.comp
      (compileProduct_primrec.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_append.comp Primrec.snd (Primrec.const _))))

private lemma compileProduct_correct (x : ℕ → ℤ) (vs : List ℕ) (s : List ℤ) :
    (compileProduct vs).foldl (step x) s = (vs.map x).prod :: s := by
  induction vs generalizing s with
  | nil => simp [compileProduct, step]
  | cons v vs ih =>
      change (compileProductStep (v, compileProduct vs)).foldl (step x) s = _
      simp [compileProductStep, List.foldl_append, step, ih]

private lemma compilePolynomial_correct (x : ℕ → ℤ) (p : SparsePolynomial) (s : List ℤ) :
    (compilePolynomial p).foldl (step x) s = evalPolynomial x p :: s := by
  induction p generalizing s with
  | nil => simp [compilePolynomial, step, evalPolynomial]
  | cons term p ih =>
      change (compilePolynomialStep (term, compilePolynomial p)).foldl (step x) s = _
      simp [compilePolynomialStep, List.foldl_append, step, compileProduct_correct, ih,
        evalPolynomial]

theorem OMA.solution : type_of% @OMA.S_mo_343619.main := by
  refine ⟨compilePolynomial, compilePolynomial_primrec.to_comp, ?_⟩
  intro p
  simp [compilePolynomial_correct]
