import OMAReductions.R_mo_328165_R1

-- Credit: @Typelin

namespace OMA.MO328165_R1_H2

open OMA.S_mo_328165

/-! ## Part A: Compiling any `Computable (g : ℕ → Bool)` into a `Turing.TM2ComputableAux` -/

section PartA

open Turing Turing.PartrecToTM2

private def symCode : Computability.Γ' → ℕ
  | .blank => 0
  | .bit false => 1
  | .bit true => 2
  | .bra => 3
  | .ket => 4
  | .comma => 5

private def boolToBit : Bool → PartrecToTM2.Γ'
  | false => .bit0
  | true => .bit1

private def symBit0 (c : Computability.Γ') : PartrecToTM2.Γ' :=
  boolToBit (decide (symCode c % 2 = 1))

private def symBit1 (c : Computability.Γ') : PartrecToTM2.Γ' :=
  boolToBit (decide ((symCode c / 2) % 2 = 1))

private def symBit2 (c : Computability.Γ') : PartrecToTM2.Γ' :=
  boolToBit (decide ((symCode c / 4) % 2 = 1))

private def encWordAux : ℕ → List Computability.Γ' → ℕ
  | acc, [] => acc
  | acc, c :: cs => encWordAux (8 * acc + symCode c) cs

private def encWord (w : List Computability.Γ') : ℕ :=
  encWordAux 1 w

private lemma encWordAux_pos (acc : ℕ) (hacc : 0 < acc) (w : List Computability.Γ') :
    0 < encWordAux acc w := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons c cs ih => exact ih _ (by omega)

private lemma trNat_posNum (p : PosNum) : trNat (p : ℕ) = trPosNum p := by
  unfold trNat
  have h : ((p : ℕ) : Num) = Num.pos p := by
    have h1 : (p : ℕ) = ((Num.pos p : Num) : ℕ) := rfl
    rw [h1, Num.of_to_nat]
  rw [h]
  rfl

private lemma trNat_bit (acc : ℕ) (hacc : 0 < acc) (b : Bool) :
    boolToBit b :: trNat acc = trNat (2 * acc + if b then 1 else 0) := by
  have hnum : ∃ p : PosNum, (p : ℕ) = acc := by
    cases h : (acc : Num) with
    | zero =>
      have : acc = 0 := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      omega
    | pos p =>
      refine ⟨p, ?_⟩
      have := congrArg ((↑) : Num → ℕ) h
      simpa using this.symm
  rcases hnum with ⟨p, rfl⟩
  rw [trNat_posNum]
  cases b with
  | false =>
    change PartrecToTM2.Γ'.bit0 :: trPosNum p = trNat (2 * (p : ℕ) + 0)
    have h2 : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) + 0 := by
      rw [PosNum.cast_bit0]; omega
    rw [← h2, trNat_posNum]
    rfl
  | true =>
    change PartrecToTM2.Γ'.bit1 :: trPosNum p = trNat (2 * (p : ℕ) + 1)
    have h2 : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      rw [PosNum.cast_bit1]; omega
    rw [← h2, trNat_posNum]
    rfl

private lemma trNat_symBits (acc : ℕ) (hacc : 0 < acc) (c : Computability.Γ') :
    symBit0 c :: symBit1 c :: symBit2 c :: trNat acc = trNat (8 * acc + symCode c) := by
  cases c with
  | blank =>
    change boolToBit false :: boolToBit false :: boolToBit false :: trNat acc = trNat (8 * acc + 0)
    rw [trNat_bit acc hacc false, trNat_bit _ (by dsimp; omega) false, trNat_bit _ (by dsimp; omega) false]
    congr 1; dsimp; omega
  | bit b =>
    cases b with
    | false =>
      change boolToBit true :: boolToBit false :: boolToBit false :: trNat acc = trNat (8 * acc + 1)
      rw [trNat_bit acc hacc false, trNat_bit _ (by dsimp; omega) false, trNat_bit _ (by dsimp; omega) true]
      congr 1; dsimp; omega
    | true =>
      change boolToBit false :: boolToBit true :: boolToBit false :: trNat acc = trNat (8 * acc + 2)
      rw [trNat_bit acc hacc false, trNat_bit _ (by dsimp; omega) true, trNat_bit _ (by dsimp; omega) false]
      congr 1; dsimp; omega
  | bra =>
    change boolToBit true :: boolToBit true :: boolToBit false :: trNat acc = trNat (8 * acc + 3)
    rw [trNat_bit acc hacc false, trNat_bit _ (by dsimp; omega) true, trNat_bit _ (by dsimp; omega) true]
    congr 1; dsimp; omega
  | ket =>
    change boolToBit false :: boolToBit false :: boolToBit true :: trNat acc = trNat (8 * acc + 4)
    rw [trNat_bit acc hacc true, trNat_bit _ (by dsimp; omega) false, trNat_bit _ (by dsimp; omega) false]
    congr 1; dsimp; omega
  | comma =>
    change boolToBit true :: boolToBit false :: boolToBit true :: trNat acc = trNat (8 * acc + 5)
    rw [trNat_bit acc hacc true, trNat_bit _ (by dsimp; omega) false, trNat_bit _ (by dsimp; omega) true]
    congr 1; dsimp; omega

private inductive WrapK
  | inp
  | out
  | inner (k : K')
  deriving DecidableEq

private def wrapKEquivFin6 : WrapK ≃ Fin 6 where
  toFun
    | .inp => 0
    | .out => 1
    | .inner .main => 2
    | .inner .rev => 3
    | .inner .aux => 4
    | .inner .stack => 5
  invFun
    | ⟨0, _⟩ => .inp
    | ⟨1, _⟩ => .out
    | ⟨2, _⟩ => .inner .main
    | ⟨3, _⟩ => .inner .rev
    | ⟨4, _⟩ => .inner .aux
    | ⟨5, _⟩ => .inner .stack
  left_inv k := by cases k with | inp => rfl | out => rfl | inner k' => cases k' <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype WrapK := Fintype.ofEquiv (Fin 6) wrapKEquivFin6.symm

private abbrev WrapΓ : WrapK → Type
  | .inp => Computability.Γ'
  | .out => Bool
  | .inner _ => PartrecToTM2.Γ'

private abbrev Wrapσ := Option Computability.Γ' × Option PartrecToTM2.Γ'

private inductive WrapΛ (S : Finset Λ')
  | start
  | readLoop
  | sim (q : {q : Λ' // q ∈ S})
  | epilogue

private def wrapΛEquiv (S : Finset Λ') :
    WrapΛ S ≃ Unit ⊕ Unit ⊕ Unit ⊕ {q : Λ' // q ∈ S} where
  toFun
    | .start => Sum.inl ()
    | .readLoop => Sum.inr (Sum.inl ())
    | .epilogue => Sum.inr (Sum.inr (Sum.inl ()))
    | .sim q => Sum.inr (Sum.inr (Sum.inr q))
  invFun
    | Sum.inl () => .start
    | Sum.inr (Sum.inl ()) => .readLoop
    | Sum.inr (Sum.inr (Sum.inl ())) => .epilogue
    | Sum.inr (Sum.inr (Sum.inr q)) => .sim q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | q <;> rfl

private instance (S : Finset Λ') : Fintype (WrapΛ S) :=
  Fintype.ofEquiv _ (wrapΛEquiv S).symm

private def wrapStk (inL : List Computability.Γ') (outL : List Bool)
    (stk : K' → List PartrecToTM2.Γ') : ∀ k : WrapK, List (WrapΓ k)
  | .inp => inL
  | .out => outL
  | .inner k => stk k

private lemma update_wrapStk_inp (inL inL' : List Computability.Γ') (outL : List Bool)
    (stk : K' → List PartrecToTM2.Γ') :
    Function.update (wrapStk inL outL stk) WrapK.inp inL' = wrapStk inL' outL stk := by
  funext k; cases k <;> simp [Function.update, wrapStk]

private lemma update_wrapStk_out (inL : List Computability.Γ') (outL outL' : List Bool)
    (stk : K' → List PartrecToTM2.Γ') :
    Function.update (wrapStk inL outL stk) WrapK.out outL' = wrapStk inL outL' stk := by
  funext k; cases k <;> simp [Function.update, wrapStk]

private lemma update_wrapStk_inner (inL : List Computability.Γ') (outL : List Bool)
    (stk : K' → List PartrecToTM2.Γ') (k₀ : K') (l : List PartrecToTM2.Γ') :
    Function.update (wrapStk inL outL stk) (WrapK.inner k₀) l =
      wrapStk inL outL (Function.update stk k₀ l) := by
  funext k
  cases k with
  | inp => simp [Function.update, wrapStk]
  | out => simp [Function.update, wrapStk]
  | inner k' =>
    by_cases h : k' = k₀
    · subst h; simp [Function.update, wrapStk]
    · simp [Function.update, wrapStk, h]

private def liftStmt (S : Finset Λ') :
    (stmt : TM2.Stmt (fun _ : K' => PartrecToTM2.Γ') Λ' (Option PartrecToTM2.Γ')) →
    TM2.SupportsStmt S stmt → TM2.Stmt WrapΓ (WrapΛ S) Wrapσ
  | .push k f q, h => .push (.inner k) (fun v => f v.2) (liftStmt S q h)
  | .peek k f q, h => .peek (.inner k) (fun v o => (v.1, f v.2 o)) (liftStmt S q h)
  | .pop k f q, h => .pop (.inner k) (fun v o => (v.1, f v.2 o)) (liftStmt S q h)
  | .load f q, h => .load (fun v => (v.1, f v.2)) (liftStmt S q h)
  | .branch f q₁ q₂, h => .branch (fun v => f v.2) (liftStmt S q₁ h.1) (liftStmt S q₂ h.2)
  | .goto f, h => .goto (fun v => .sim ⟨f v.2, h v.2⟩)
  | .halt, _ => .halt

private lemma stepAux_liftStmt (S : Finset Λ')
    (stmt : TM2.Stmt (fun _ : K' => PartrecToTM2.Γ') Λ' (Option PartrecToTM2.Γ'))
    (h : TM2.SupportsStmt S stmt)
    (v₁ : Option Computability.Γ') (v₂ : Option PartrecToTM2.Γ')
    (inL : List Computability.Γ') (outL : List Bool) (stk : K' → List PartrecToTM2.Γ') :
    let res := TM2.stepAux stmt v₂ stk
    let lifted := TM2.stepAux (liftStmt S stmt h) (v₁, v₂) (wrapStk inL outL stk)
    (∀ q', res.l = some q' → ∃ hq' : q' ∈ S, lifted.l = some (.sim ⟨q', hq'⟩)) ∧
    (res.l = none → lifted.l = none) ∧
    lifted.var = (v₁, res.var) ∧
    lifted.stk = wrapStk inL outL res.stk := by
  induction stmt generalizing v₂ stk with
  | push k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, wrapStk]
    rw [update_wrapStk_inner]
    exact ih h v₂ (Function.update stk k (f v₂ :: stk k))
  | peek k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, wrapStk]
    exact ih h (f v₂ (stk k).head?) stk
  | pop k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, wrapStk]
    rw [update_wrapStk_inner]
    exact ih h (f v₂ (stk k).head?) (Function.update stk k (stk k).tail)
  | load f q ih =>
    dsimp only [liftStmt, TM2.stepAux]
    exact ih h (f v₂) stk
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmt, TM2.stepAux]
    cases hb : f v₂
    · exact ih₂ h.2 v₂ stk
    · exact ih₁ h.1 v₂ stk
  | goto f =>
    refine ⟨fun q' hq' => ?_, by simp [liftStmt, TM2.stepAux], rfl, rfl⟩
    simp only [TM2.stepAux, Option.some.injEq] at hq'
    subst hq'
    exact ⟨h v₂, rfl⟩
  | halt =>
    simp [liftStmt, TM2.stepAux]

private lemma tr_stepAux_l_ne_none {q : Λ'} (hq : q ≠ Λ'.ret Cont'.halt)
    (v : Option PartrecToTM2.Γ') (stk : K' → List PartrecToTM2.Γ') :
    (TM2.stepAux (tr q) v stk).l ≠ none := by
  cases q with
  | move p k₁ k₂ q' =>
    simp only [tr_move, pop', push', TM2.stepAux]
    cases (stk k₁).head?.elim true p <;> simp
  | push k f q' =>
    simp only [tr, TM2.stepAux]
    cases (f v).isSome <;> simp
  | read f =>
    simp [tr, TM2.stepAux]
  | clear p k q' =>
    simp only [tr, pop', TM2.stepAux]
    cases (stk k).head?.elim true p <;> simp
  | copy q' =>
    simp only [tr, pop', push', TM2.stepAux]
    cases (stk K'.rev).head?.isSome <;> simp
  | succ q' =>
    simp only [tr, pop', TM2.stepAux]
    cases decide ((stk K'.main).head? = some PartrecToTM2.Γ'.bit1)
    · cases decide ((stk K'.main).head? = some PartrecToTM2.Γ'.cons) <;> simp
    · simp
  | pred q₁ q₂ =>
    simp only [tr, pop', peek', TM2.stepAux]
    cases decide ((stk K'.main).head? = some PartrecToTM2.Γ'.bit0)
    · cases natEnd ((stk K'.main).head?.getD default)
      · cases natEnd ((Function.update stk K'.main (stk K'.main).tail K'.main).head?.getD default) <;> simp
      · simp
    · simp
  | ret k =>
    cases k with
    | halt => exact absurd rfl hq
    | cons₁ fs k' => simp [tr, TM2.stepAux]
    | cons₂ k' => simp [tr, TM2.stepAux]
    | comp f k' => simp [tr, TM2.stepAux]
    | fix f k' => simp [tr, pop', TM2.stepAux]

private def wrapM (c : ToPartrec.Code) :
    WrapΛ (codeSupp c Cont'.halt) → TM2.Stmt WrapΓ (WrapΛ (codeSupp c Cont'.halt)) Wrapσ
  | .start =>
    .push (.inner .main) (fun _ => .cons) <|
    .push (.inner .main) (fun _ => .bit1) <|
    .goto (fun _ => .readLoop)
  | .readLoop =>
    .pop .inp (fun _ o => (o, none)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inner .main) (fun v => symBit2 (v.1.getD .blank)) <|
       .push (.inner .main) (fun v => symBit1 (v.1.getD .blank)) <|
       .push (.inner .main) (fun v => symBit0 (v.1.getD .blank)) <|
       .goto (fun _ => .readLoop))
      (.goto (fun _ => .sim ⟨trNormal c Cont'.halt, (tr_supports c Cont'.halt).1⟩))
  | .sim ⟨q, hq⟩ =>
    if q = Λ'.ret Cont'.halt then
      .load (fun _ => (none, none)) <| .goto (fun _ => .epilogue)
    else
      liftStmt (codeSupp c Cont'.halt) (tr q) ((tr_supports c Cont'.halt).2 q hq)
  | .epilogue =>
    .pop (.inner .main) (fun _ o => (none, o)) <|
    .branch (fun v => decide (v.2 = some .bit1))
      (.pop (.inner .main) (fun _ _ => (none, none)) <|
       .push .out (fun _ => true) <|
       .halt)
      (.load (fun _ => (none, none)) <|
       .push .out (fun _ => false) <|
       .halt)

private abbrev wrapTM (c : ToPartrec.Code) : FinTM2 where
  K := WrapK
  k₀ := .inp
  k₁ := .out
  Γ := WrapΓ
  Λ := WrapΛ (codeSupp c Cont'.halt)
  main := .start
  σ := Wrapσ
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Computability.Γ')
  m := wrapM c

private lemma initList_wrapTM (c : ToPartrec.Code) (word : List Computability.Γ') :
    initList (wrapTM c) word =
      ⟨some .start, (none, none), wrapStk word [] (K'.elim [] [] [] [])⟩ := by
  simp only [initList, wrapTM]
  congr 1
  funext k
  cases k with
  | inp => rfl
  | out => rfl
  | inner k' => cases k' <;> rfl

private lemma haltList_wrapTM (c : ToPartrec.Code) (b : Bool) :
    haltList (wrapTM c) [b] =
      ⟨none, (none, none), wrapStk [] [b] (K'.elim [] [] [] [])⟩ := by
  simp only [haltList, wrapTM]
  congr 1
  funext k
  cases k with
  | inp => rfl
  | out => rfl
  | inner k' => cases k' <;> rfl

private lemma wrapTM_step_eq (c : ToPartrec.Code)
    (cfg : TM2.Cfg WrapΓ (WrapΛ (codeSupp c Cont'.halt)) Wrapσ) :
    (wrapTM c).step cfg = TM2.step (wrapM c) cfg := rfl

private lemma reaches_readLoop (c : ToPartrec.Code) (w : List Computability.Γ') (acc : ℕ)
    (hacc : 0 < acc) (v : Wrapσ) :
    StateTransition.Reaches (wrapTM c).step
      ⟨some .readLoop, v, wrapStk w [] (K'.elim (trList [acc]) [] [] [])⟩
      ⟨some (.sim ⟨trNormal c Cont'.halt, (tr_supports c Cont'.halt).1⟩), (none, none),
        wrapStk [] [] (K'.elim (trList [encWordAux acc w]) [] [] [])⟩ := by
  induction w generalizing acc v with
  | nil =>
    refine Relation.ReflTransGen.single ?_
    rw [wrapTM_step_eq]
    show _ ∈ some (TM2.stepAux (wrapM c .readLoop) v (wrapStk [] [] (K'.elim (trList [acc]) [] [] [])))
    dsimp only [wrapM, TM2.stepAux, wrapStk, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, encWordAux]
    rw [update_wrapStk_inp]
    exact Option.mem_some_self _
  | cons a rest ih =>
    have hstep :
        (wrapTM c).step ⟨some .readLoop, v, wrapStk (a :: rest) [] (K'.elim (trList [acc]) [] [] [])⟩ =
          some ⟨some .readLoop, (some a, none),
            wrapStk rest [] (K'.elim (trList [8 * acc + symCode a]) [] [] [])⟩ := by
      rw [wrapTM_step_eq]
      dsimp only [TM2.step, wrapM, TM2.stepAux, wrapStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some]
      rw [update_wrapStk_inp]
      dsimp only [wrapStk, K'.elim_main]
      rw [update_wrapStk_inner, K'.elim_update_main]
      dsimp only [wrapStk, K'.elim_main]
      rw [update_wrapStk_inner, K'.elim_update_main]
      dsimp only [wrapStk, K'.elim_main]
      rw [update_wrapStk_inner, K'.elim_update_main]
      congr 2
      funext k
      cases k with
      | inp => rfl
      | out => rfl
      | inner k' =>
        cases k' with
        | main =>
          simp only [wrapStk, K'.elim_main, trList]
          rw [← List.cons_append, ← List.cons_append, ← List.cons_append, trNat_symBits acc hacc a]
        | rev => rfl
        | aux => rfl
        | stack => rfl
    exact Relation.ReflTransGen.head hstep (ih (8 * acc + symCode a) (by omega) (some a, none))

private lemma reaches_sim_to_epilogue (c : ToPartrec.Code) :
    ∀ (cfg : Cfg') (stk_f : K' → List PartrecToTM2.Γ'),
      StateTransition.Reaches (TM2.step tr) cfg ⟨none, none, stk_f⟩ →
      ∀ (q : Λ') (hq : q ∈ codeSupp c Cont'.halt),
        cfg.l = some q →
        StateTransition.Reaches (wrapTM c).step
          ⟨some (.sim ⟨q, hq⟩), (none, cfg.var), wrapStk [] [] cfg.stk⟩
          ⟨some .epilogue, (none, none), wrapStk [] [] stk_f⟩ := by
  intro cfg stk_f hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q _ hq_eq
    simp at hq_eq
  | @head cfg₁ cfg₂ hstep hrest ih =>
    intro q hq hq_eq
    cases cfg₁ with
    | mk l₁ v₁ stk₁ =>
      simp only at hq_eq
      subst hq_eq
      simp only [TM2.step] at hstep
      have hstep' : cfg₂ = TM2.stepAux (tr q) v₁ stk₁ := (Option.mem_some_iff.mp hstep).symm
      by_cases hret : q = Λ'.ret Cont'.halt
      · subst hret
        have hcfg₂ : cfg₂ = ⟨none, none, stk₁⟩ := by
          simpa [tr_ret_halt, TM2.stepAux] using hstep'
        subst hcfg₂
        have hstk_eq : stk₁ = stk_f := by
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hbad _ => simp [TM2.step] at hbad
        subst hstk_eq
        refine Relation.ReflTransGen.single ?_
        rw [wrapTM_step_eq]
        dsimp only [TM2.step, wrapM, ↓reduceIte, TM2.stepAux]
        exact Option.mem_some_self _
      · have hlne : (TM2.stepAux (tr q) v₁ stk₁).l ≠ none := tr_stepAux_l_ne_none hret v₁ stk₁
        obtain ⟨q₂, hq₂_eq⟩ := Option.ne_none_iff_exists'.mp hlne
        have hlift := stepAux_liftStmt (codeSupp c Cont'.halt) (tr q)
          ((tr_supports c Cont'.halt).2 q hq) none v₁ [] [] stk₁
        obtain ⟨hq₂_mem, hlifted_l⟩ := hlift.1 q₂ hq₂_eq
        have hstep_wrap :
            (wrapTM c).step ⟨some (.sim ⟨q, hq⟩), (none, v₁), wrapStk [] [] stk₁⟩ =
              some ⟨some (.sim ⟨q₂, hq₂_mem⟩), (none, cfg₂.var), wrapStk [] [] cfg₂.stk⟩ := by
          rw [wrapTM_step_eq]
          dsimp only [TM2.step, wrapM]
          rw [if_neg hret]
          congr 1
          cases hlifted : TM2.stepAux (liftStmt (codeSupp c Cont'.halt) (tr q)
            ((tr_supports c Cont'.halt).2 q hq)) (none, v₁) (wrapStk [] [] stk₁) with
          | mk l' var' stk' =>
            have h1 : l' = some (.sim ⟨q₂, hq₂_mem⟩) := by simpa [hlifted] using hlifted_l
            have h2 : var' = (none, cfg₂.var) := by
              rw [hstep']; simpa [hlifted] using hlift.2.2.1
            have h3 : stk' = wrapStk [] [] cfg₂.stk := by
              rw [hstep']; simpa [hlifted] using hlift.2.2.2
            simp [h1, h2, h3]
        have hcfg₂_l : cfg₂.l = some q₂ := by rw [hstep']; exact hq₂_eq
        exact Relation.ReflTransGen.head hstep_wrap (ih q₂ hq₂_mem hcfg₂_l)

private lemma reaches_to_evalsToInTime {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : StateTransition.Reaches f a b) :
    ∃ time : ℕ, Nonempty (StateTransition.EvalsToInTime f a (some b) time) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, ⟨StateTransition.EvalsToInTime.refl f b⟩⟩
  | @head x y hxy _ ih =>
    rcases ih with ⟨t, ⟨ht⟩⟩
    refine ⟨t + 1, ⟨⟨⟨ht.steps + 1, ?_⟩, Nat.add_le_add_right ht.steps_le_m 1⟩⟩⟩
    rw [Function.iterate_succ_apply]
    have hfx : f x = some y := hxy
    change (flip bind f)^[ht.steps] (f x) = some b
    rw [hfx]
    exact ht.evals_in_steps

private theorem exists_tm2_of_computable_nat (g : ℕ → Bool) (hg : Computable g) :
    ∃ (machine : Turing.TM2ComputableAux Computability.Γ' Bool),
      ∀ word : List Computability.Γ', ∃ time : ℕ, Nonempty
        (Turing.TM2OutputsInTime machine.tm
          (word.map machine.inputAlphabet.symm)
          (some ([g (encWord word)].map machine.outputAlphabet.symm)) time) := by
  let gNat : ℕ → ℕ := fun n => cond (g n) 1 0
  have hgNat : Computable gNat :=
    Computable.cond hg (Computable.const 1) (Computable.const 0)
  let fVec : List.Vector ℕ 1 →. ℕ := fun v => Part.some (gNat v.head)
  have hfVec : Partrec fVec :=
    (hgNat.comp Primrec.vector_head.to_comp).partrec
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part hfVec)
  refine ⟨⟨wrapTM c, Equiv.refl _, Equiv.refl _⟩, fun word => ?_⟩
  have hceval : c.eval [encWord word] = Part.some [gNat (encWord word)] := by
    have h1 := hc ⟨[encWord word], rfl⟩
    simpa [fVec, List.Vector.head, pure] using h1
  have htreval : PartrecToTM2.halt [gNat (encWord word)] ∈
      StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [encWord word]) := by
    rw [PartrecToTM2.tr_eval, hceval]
    exact (Part.mem_map_iff _).mpr ⟨[gNat (encWord word)], Part.mem_some _, rfl⟩
  have hinner : StateTransition.Reaches (TM2.step tr)
      (PartrecToTM2.init c [encWord word]) (PartrecToTM2.halt [gNat (encWord word)]) :=
    (StateTransition.mem_eval.mp htreval).1
  have hstep_start :
      (wrapTM c).step (initList (wrapTM c) word) =
        some ⟨some .readLoop, (none, none),
          wrapStk word [] (K'.elim (trList [1]) [] [] [])⟩ := by
    rw [initList_wrapTM, wrapTM_step_eq]
    dsimp only [TM2.step, wrapM, TM2.stepAux, wrapStk, K'.elim_main]
    rw [update_wrapStk_inner, K'.elim_update_main]
    dsimp only [wrapStk, K'.elim_main]
    rw [update_wrapStk_inner, K'.elim_update_main]
    rfl
  have h1 : StateTransition.Reaches (wrapTM c).step
      (initList (wrapTM c) word)
      ⟨some (.sim ⟨trNormal c Cont'.halt, (tr_supports c Cont'.halt).1⟩), (none, none),
        wrapStk [] [] (K'.elim (trList [encWord word]) [] [] [])⟩ :=
    Relation.ReflTransGen.head hstep_start (reaches_readLoop c word 1 (by omega) (none, none))
  have h2 : StateTransition.Reaches (wrapTM c).step
      ⟨some (.sim ⟨trNormal c Cont'.halt, (tr_supports c Cont'.halt).1⟩), (none, none),
        wrapStk [] [] (K'.elim (trList [encWord word]) [] [] [])⟩
      ⟨some .epilogue, (none, none),
        wrapStk [] [] (K'.elim (trList [gNat (encWord word)]) [] [] [])⟩ :=
    reaches_sim_to_epilogue c (PartrecToTM2.init c [encWord word])
      (K'.elim (trList [gNat (encWord word)]) [] [] []) hinner
      (trNormal c Cont'.halt) (tr_supports c Cont'.halt).1 rfl
  have h3 : StateTransition.Reaches (wrapTM c).step
      ⟨some .epilogue, (none, none),
        wrapStk [] [] (K'.elim (trList [gNat (encWord word)]) [] [] [])⟩
      (haltList (wrapTM c) [g (encWord word)]) := by
    refine Relation.ReflTransGen.single ?_
    rw [haltList_wrapTM, wrapTM_step_eq]
    cases hgb : g (encWord word) with
    | false =>
      have hg0 : gNat (encWord word) = 0 := by simp [gNat, hgb]
      rw [hg0]
      show _ ∈ some (TM2.stepAux (wrapM c .epilogue) (none, none) (wrapStk [] [] (K'.elim [.cons] [] [] [])))
      dsimp only [wrapM, TM2.stepAux, wrapStk, K'.elim_main, List.head?_cons, List.tail_cons]
      rw [update_wrapStk_inner, K'.elim_update_main]
      have hcond : decide (some PartrecToTM2.Γ'.cons = some PartrecToTM2.Γ'.bit1) = false := rfl
      rw [hcond, cond_false]
      dsimp only [wrapStk]
      rw [update_wrapStk_out]
      exact Option.mem_some_self _
    | true =>
      have hg1 : gNat (encWord word) = 1 := by simp [gNat, hgb]
      rw [hg1]
      show _ ∈ some (TM2.stepAux (wrapM c .epilogue) (none, none) (wrapStk [] [] (K'.elim [.bit1, .cons] [] [] [])))
      dsimp only [wrapM, TM2.stepAux, wrapStk, K'.elim_main, List.head?_cons, List.tail_cons]
      rw [update_wrapStk_inner, K'.elim_update_main]
      have hcond : decide (some PartrecToTM2.Γ'.bit1 = some PartrecToTM2.Γ'.bit1) = true := rfl
      rw [hcond, cond_true]
      dsimp only [wrapStk, K'.elim_main, List.tail_cons]
      rw [update_wrapStk_inner, K'.elim_update_main]
      dsimp only [wrapStk]
      rw [update_wrapStk_out]
      exact Option.mem_some_self _
  have hmap_in : word.map (Equiv.refl Computability.Γ').symm = word := by simp
  have hmap_out : [g (encWord word)].map (Equiv.refl Bool).symm = [g (encWord word)] := by simp
  rw [hmap_in, hmap_out]
  exact reaches_to_evalsToInTime (h1.trans (h2.trans h3))

end PartA

/-! ## Part B: Primitive-recursive decoding, integer matrix algebra, and bounded free-group search -/

section PartB

/-! ### B1: Inverting `encWord` into `List ℕ` symbol codes -/

private lemma symCode_lt_eight (c : Computability.Γ') : symCode c < 8 := by
  cases c with
  | blank => decide
  | bit b => cases b <;> decide
  | bra => decide
  | ket => decide
  | comma => decide

private lemma encWordAux_append (acc : ℕ) (xs ys : List Computability.Γ') :
    encWordAux acc (xs ++ ys) = encWordAux (encWordAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih => exact ih (8 * acc + symCode c)

private lemma encWord_concat (xs : List Computability.Γ') (c : Computability.Γ') :
    encWord (xs ++ [c]) = 8 * encWord xs + symCode c := by
  simp [encWord, encWordAux_append, encWordAux]

private lemma encWord_pos (w : List Computability.Γ') : 0 < encWord w :=
  encWordAux_pos 1 (by omega) w

private lemma length_lt_encWord (w : List Computability.Γ') : w.length < encWord w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton xs c ih =>
    rw [List.length_append, List.length_singleton, encWord_concat]
    have hpos := encWord_pos xs
    omega

private lemma encWord_div_pow_succ (xs : List Computability.Γ') (c : Computability.Γ') (k : ℕ) :
    encWord (xs ++ [c]) / 8 ^ (k + 1) = encWord xs / 8 ^ k := by
  rw [encWord_concat, pow_succ', ← Nat.div_div_eq_div_mul]
  have hlt : symCode c < 8 := symCode_lt_eight c
  have h1 : (8 * encWord xs + symCode c) / 8 = encWord xs := by omega
  rw [h1]

private lemma one_lt_encWord_div_iff (w : List Computability.Γ') (k : ℕ) :
    1 < encWord w / 8 ^ k ↔ k < w.length := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    change 1 < 1 / 8 ^ k ↔ k < 0
    have hpow : 1 ≤ 8 ^ k := Nat.one_le_pow k 8 (by omega)
    have hdiv : 1 / 8 ^ k ≤ 1 := Nat.div_le_self 1 _
    omega
  | append_singleton xs c ih =>
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, encWord_concat, List.length_append, List.length_singleton]
      have hpos := encWord_pos xs
      omega
    | succ k' =>
      rw [encWord_div_pow_succ, ih k', List.length_append, List.length_singleton]
      omega

private def decCodes (m : ℕ) : List ℕ :=
  ((List.range m).filterMap fun k =>
    if 1 < m / 8 ^ k then some ((m / 8 ^ k) % 8) else none).reverse

private lemma filterMap_range_lt {N L : ℕ} (hLN : L ≤ N) {f : ℕ → ℕ} {p : ℕ → Prop}
    [DecidablePred p] (hp : ∀ k, p k ↔ k < L) :
    (List.range N).filterMap (fun k => if p k then some (f k) else none) =
      (List.range L).map f := by
  induction N with
  | zero =>
    have hL0 : L = 0 := by omega
    subst hL0; rfl
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    by_cases hL : L ≤ N
    · have hnot : ¬ p N := by rw [hp]; omega
      rw [if_neg hnot, List.append_nil]
      exact ih hL
    · have hEq : L = N + 1 := by omega
      subst hEq
      have hyes : p N := by rw [hp]; omega
      rw [if_pos hyes, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      have hlt : ∀ k ∈ List.range N, (if p k then some (f k) else none) = some (f k) := by
        intro k hk
        rw [List.mem_range] at hk
        rw [if_pos ((hp k).mpr (by omega))]
      rw [List.filterMap_congr hlt]
      simp

private lemma map_encWord_digits (w : List Computability.Γ') :
    ((List.range w.length).map fun k => (encWord w / 8 ^ k) % 8).reverse = w.map symCode := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs c ih =>
    rw [List.length_append, List.length_singleton, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.reverse_cons, List.map_append, List.map_singleton]
    have h0 : (encWord (xs ++ [c]) / 8 ^ 0) % 8 = symCode c := by
      rw [pow_zero, Nat.div_one, encWord_concat]
      have hlt := symCode_lt_eight c
      omega
    rw [h0]
    congr 1
    have hfn : ((fun k => (encWord (xs ++ [c]) / 8 ^ k) % 8) ∘ Nat.succ) =
        (fun k => (encWord xs / 8 ^ k) % 8) := by
      funext k
      exact congrArg (· % 8) (encWord_div_pow_succ xs c k)
    rw [hfn, ih]

private lemma decCodes_encWord (w : List Computability.Γ') :
    decCodes (encWord w) = w.map symCode := by
  unfold decCodes
  rw [filterMap_range_lt (Nat.le_of_lt (length_lt_encWord w)) (one_lt_encWord_div_iff w)]
  exact map_encWord_digits w

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_decCodes : Primrec decCodes := by
  unfold decCodes
  have hdiv : Primrec₂ (fun m k : ℕ => m / 8 ^ k) :=
    Primrec.nat_div.comp₂ Primrec₂.left (primrec_nat_pow.comp₂ (Primrec₂.const 8) Primrec₂.right)
  have hcond : PrimrecRel (fun m k : ℕ => 1 < m / 8 ^ k) :=
    Primrec.nat_lt.comp₂ (Primrec₂.const 1) hdiv
  have hbody : Primrec₂ (fun m k : ℕ => if 1 < m / 8 ^ k then some ((m / 8 ^ k) % 8) else none) :=
    Primrec.ite hcond
      (Primrec.option_some.comp (Primrec.nat_mod.comp hdiv (Primrec.const 8)))
      (Primrec.const none)
  exact Primrec.list_reverse.comp (Primrec.listFilterMap Primrec.list_range hbody)

/-! ### B2: Primitive-recursive integer arithmetic on `ℤ` -/

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

private lemma primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp (Primrec.nat_double.of_eq fun n => (encode_int_ofNat n).symm)

private lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp (Primrec.nat_double_succ.of_eq fun n => (encode_int_negSucc n).symm)

private lemma primrec_int_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) := by
  have h1 : Primrec (fun z : ℤ =>
      cond (Nat.bodd (Encodable.encode z))
        (Sum.inr (Nat.div2 (Encodable.encode z)))
        (Sum.inl (Nat.div2 (Encodable.encode z)))) :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (Primrec.sumInr.comp (Primrec.nat_div2.comp Primrec.encode))
      (Primrec.sumInl.comp (Primrec.nat_div2.comp Primrec.encode))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    have hb : (2 * n).bodd = false := by rw [Nat.bodd_mul]; rfl
    have hd : (2 * n).div2 = n := by rw [Nat.div2_val]; omega
    rw [hb, hd]
    rfl
  | negSucc n =>
    rw [encode_int_negSucc]
    have hb : (2 * n + 1).bodd = true := by rw [Nat.bodd_succ, Nat.bodd_mul]; rfl
    have hd : (2 * n + 1).div2 = n := by rw [Nat.div2_val]; omega
    rw [hb, hd]
    rfl

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h1 : Primrec (fun z : ℤ =>
      Sum.casesOn (motive := fun _ => ℤ) (Equiv.intEquivNatSumNat z)
        (fun n => Nat.casesOn (motive := fun _ => ℤ) n (0 : ℤ) Int.negSucc)
        (fun n => Int.ofNat (n + 1))) :=
    Primrec.sumCasesOn primrec_int_toSum
      (Primrec.nat_casesOn (α := ℤ × ℕ) Primrec.snd (Primrec.const (0 : ℤ))
        (primrec_int_negSucc.comp₂ Primrec₂.right))
      (primrec_int_ofNat.comp₂ (Primrec.succ.comp₂ Primrec₂.right))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

private def intAddFromSums (a b : ℕ ⊕ ℕ) : ℤ :=
  Sum.casesOn a
    (fun x => Sum.casesOn b
      (fun y => Int.ofNat (x + y))
      (fun y => if y < x then Int.ofNat (x - (y + 1)) else Int.negSucc (y - x)))
    (fun x => Sum.casesOn b
      (fun y => if x < y then Int.ofNat (y - (x + 1)) else Int.negSucc (x - y))
      (fun y => Int.negSucc (x + y + 1)))

private lemma primrec_intAddFromSums : Primrec₂ intAddFromSums := by
  change Primrec fun p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) => intAddFromSums p.1 p.2
  unfold intAddFromSums
  refine Primrec.sumCasesOn Primrec.fst ?_ ?_
  · refine Primrec.sumCasesOn (α := ((ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) × ℕ) (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact primrec_int_ofNat.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    · exact Primrec.ite
        (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (primrec_int_ofNat.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
        (primrec_int_negSucc.comp
          (Primrec.nat_sub.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  · refine Primrec.sumCasesOn (α := ((ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) × ℕ) (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact Primrec.ite
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (primrec_int_ofNat.comp
          (Primrec.nat_sub.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
        (primrec_int_negSucc.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact primrec_int_negSucc.comp
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_intAddFromSums.comp₂
    (primrec_int_toSum.comp₂ Primrec₂.left)
    (primrec_int_toSum.comp₂ Primrec₂.right)).of_eq fun a b => ?_
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => rfl
    | negSucc y =>
      change (if y < x then Int.ofNat (x - (y + 1)) else Int.negSucc (y - x)) =
        Int.ofNat x + Int.negSucc y
      split_ifs <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  | negSucc x =>
    cases b with
    | ofNat y =>
      change (if x < y then Int.ofNat (y - (x + 1)) else Int.negSucc (x - y)) =
        Int.negSucc x + Int.ofNat y
      split_ifs <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
    | negSucc y =>
      change Int.negSucc (x + y + 1) = Int.negSucc x + Int.negSucc y
      simp only [Int.negSucc_eq]; omega

private def intMulFromSums (a b : ℕ ⊕ ℕ) : ℤ :=
  Sum.casesOn a
    (fun x => Sum.casesOn b
      (fun y => Int.ofNat (x * y))
      (fun y => -(Int.ofNat (x * (y + 1)))))
    (fun x => Sum.casesOn b
      (fun y => -(Int.ofNat ((x + 1) * y)))
      (fun y => Int.ofNat ((x + 1) * (y + 1))))

private lemma primrec_intMulFromSums : Primrec₂ intMulFromSums := by
  change Primrec fun p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) => intMulFromSums p.1 p.2
  unfold intMulFromSums
  refine Primrec.sumCasesOn Primrec.fst ?_ ?_
  · refine Primrec.sumCasesOn (α := ((ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) × ℕ) (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    · exact primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  · refine Primrec.sumCasesOn (α := ((ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) × ℕ) (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    · exact primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd))

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_intMulFromSums.comp₂
    (primrec_int_toSum.comp₂ Primrec₂.left)
    (primrec_int_toSum.comp₂ Primrec₂.right)).of_eq fun a b => ?_
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => rfl
    | negSucc y =>
      change -(Int.ofNat (x * (y + 1))) = Int.ofNat x * Int.negSucc y
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
  | negSucc x =>
    cases b with
    | ofNat y =>
      change -(Int.ofNat ((x + 1) * y)) = Int.negSucc x * Int.ofNat y
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
    | negSucc y =>
      change Int.ofNat ((x + 1) * (y + 1)) = Int.negSucc x * Int.negSucc y
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring

/-! ### B3: Decoding comma-separated segments into `(n, flatA, flatB)` -/

private def splitComma (l : List ℕ) : List (List ℕ) :=
  l.foldr (fun x acc =>
    if x = 5 then [] :: acc
    else List.casesOn acc [[x]] (fun hd tl => (x :: hd) :: tl)) []

private lemma splitComma_append_comma (seg rest : List ℕ) (h : 5 ∉ seg) :
    splitComma (seg ++ 5 :: rest) = seg :: splitComma rest := by
  induction seg with
  | nil => simp [splitComma]
  | cons a s ih =>
    have ha : a ≠ 5 := fun heq => h (by simp [heq])
    have hs : 5 ∉ s := fun hmem => h (List.mem_cons_of_mem a hmem)
    simp only [List.cons_append, splitComma, List.foldr_cons]
    have hrec : (s ++ 5 :: rest).foldr (fun x acc =>
      if x = 5 then [] :: acc
      else List.casesOn acc [[x]] (fun hd tl => (x :: hd) :: tl)) [] = s :: splitComma rest :=
      ih hs
    rw [hrec, if_neg ha]
    rfl

private lemma primrec_splitComma : Primrec splitComma := by
  unfold splitComma
  refine Primrec.list_foldr
    (h := fun (_ : List ℕ) (p : ℕ × List (List ℕ)) =>
      if p.1 = 5 then [] :: p.2
      else List.casesOn p.2 [[p.1]] (fun hd tl => (p.1 :: hd) :: tl))
    Primrec.id (Primrec.const []) ?_
  change Primrec fun p : List ℕ × ℕ × List (List ℕ) =>
    if p.2.1 = 5 then [] :: p.2.2
    else List.casesOn p.2.2 [[p.2.1]] (fun hd tl => (p.2.1 :: hd) :: tl)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 5))
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.snd.comp Primrec.snd))
    (Primrec.list_casesOn
      (h := fun (p : List ℕ × ℕ × List (List ℕ)) (q : List ℕ × List (List ℕ)) =>
        (p.2.1 :: q.1) :: q.2)
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.const []))
      (Primrec.list_cons.comp
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))

private def decBitsNat (l : List ℕ) : ℕ :=
  l.foldr (fun x acc => 2 * acc + if x = 2 then 1 else 0) 0

private lemma primrec_decBitsNat : Primrec decBitsNat := by
  unfold decBitsNat
  refine Primrec.list_foldr
    (h := fun (_ : List ℕ) (p : ℕ × ℕ) => 2 * p.2 + if p.1 = 2 then 1 else 0)
    Primrec.id (Primrec.const 0) ?_
  change Primrec fun p : List ℕ × ℕ × ℕ => 2 * p.2.2 + if p.2.1 = 2 then 1 else 0
  exact Primrec.nat_add.comp
    (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
      (Primrec.const 1) (Primrec.const 0))

private lemma decBitsNat_encodePosNum (p : PosNum) :
    decBitsNat ((Computability.encodePosNum p).map (fun b => symCode (.bit b))) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    simp only [Computability.encodePosNum, List.map_cons, decBitsNat, List.foldr_cons]
    change 2 * decBitsNat ((Computability.encodePosNum q).map (fun b => symCode (.bit b))) + 0 = _
    rw [ih, PosNum.cast_bit0]; omega
  | bit1 q ih =>
    simp only [Computability.encodePosNum, List.map_cons, decBitsNat, List.foldr_cons]
    change 2 * decBitsNat ((Computability.encodePosNum q).map (fun b => symCode (.bit b))) + 1 = _
    rw [ih, PosNum.cast_bit1]; omega

private lemma decBitsNat_encodeNat (n : ℕ) :
    decBitsNat ((Computability.encodeNat n).map (fun b => symCode (.bit b))) = n := by
  unfold Computability.encodeNat
  conv_rhs => rw [← Num.to_of_nat n]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact decBitsNat_encodePosNum p

private def decIntSeg (l : List ℕ) : ℤ :=
  List.casesOn l 0 fun s rest =>
    if s = 2 then -(Int.ofNat (decBitsNat rest)) else Int.ofNat (decBitsNat rest)

private lemma primrec_decIntSeg : Primrec decIntSeg := by
  unfold decIntSeg
  refine Primrec.list_casesOn
    (h := fun (_ : List ℕ) (p : ℕ × List ℕ) =>
      if p.1 = 2 then -(Int.ofNat (decBitsNat p.2)) else Int.ofNat (decBitsNat p.2))
    Primrec.id (Primrec.const (0 : ℤ)) ?_
  change Primrec fun p : List ℕ × ℕ × List ℕ =>
    if p.2.1 = 2 then -(Int.ofNat (decBitsNat p.2.2)) else Int.ofNat (decBitsNat p.2.2)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
    (primrec_int_neg.comp (primrec_int_ofNat.comp (primrec_decBitsNat.comp (Primrec.snd.comp Primrec.snd))))
    (primrec_int_ofNat.comp (primrec_decBitsNat.comp (Primrec.snd.comp Primrec.snd)))

private def natBitsSeg (n : ℕ) : List ℕ :=
  (Computability.encodeNat n).map (fun b => symCode (.bit b))

private lemma five_not_mem_natBitsSeg (n : ℕ) : 5 ∉ natBitsSeg n := by
  simp only [natBitsSeg, List.mem_map, not_exists, not_and]
  intro b _
  cases b <;> decide

private lemma encodeNat_map_symCode (n : ℕ) :
    (encodeNat n).map symCode = natBitsSeg n ++ [5] := by
  simp [encodeNat, natBitsSeg, symCode, Function.comp_def]

private def intSeg (z : ℤ) : List ℕ :=
  symCode (.bit (decide (z < 0))) :: natBitsSeg z.natAbs

private lemma five_not_mem_intSeg (z : ℤ) : 5 ∉ intSeg z := by
  simp only [intSeg, List.mem_cons, not_or]
  refine ⟨?_, five_not_mem_natBitsSeg z.natAbs⟩
  cases decide (z < 0) <;> decide

private lemma encodeInt_map_symCode (z : ℤ) :
    (encodeInt z).map symCode = intSeg z ++ [5] := by
  simp [encodeInt, intSeg, encodeNat_map_symCode]

private lemma decIntSeg_intSeg (z : ℤ) : decIntSeg (intSeg z) = z := by
  simp only [decIntSeg, intSeg]
  have hbits : decBitsNat (natBitsSeg z.natAbs) = z.natAbs := decBitsNat_encodeNat z.natAbs
  rw [hbits]
  by_cases hz : z < 0
  · simp only [hz, decide_true, symCode, ↓reduceIte, Int.ofNat_eq_natCast]
    omega
  · simp only [hz, decide_false, symCode, OfNat.one_ne_ofNat, ↓reduceIte, Int.ofNat_eq_natCast]
    omega

private def flatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List ℤ :=
  (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => M i j).flatten

private def flatMatSegs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List ℕ) :=
  (flatMat M).map intSeg

private lemma length_flatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (flatMat M).length = n * n := by
  unfold flatMat
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def]

private lemma encodeMatrix_map_symCode {n : ℕ} (A : IntegralGL n) :
    (encodeMatrix A).map symCode = ((flatMat A.val).map fun z => intSeg z ++ [5]).flatten := by
  unfold encodeMatrix flatMat
  rw [List.map_flatten, List.map_ofFn, List.map_flatten, List.map_ofFn, List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def, List.map_flatten, List.map_ofFn, encodeInt_map_symCode]

private lemma splitComma_flatten_intSegs (zs : List ℤ) (rest : List ℕ) :
    splitComma ((zs.map fun z => intSeg z ++ [5]).flatten ++ rest) =
      zs.map intSeg ++ splitComma rest := by
  induction zs with
  | nil => simp
  | cons z tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [splitComma_append_comma (intSeg z) _ (five_not_mem_intSeg z), ih]

private lemma splitComma_word {n : ℕ} (A B : IntegralGL n) :
    splitComma ((encodeNat n ++ encodeMatrix A ++ encodeMatrix B).map symCode) =
      natBitsSeg n :: (flatMatSegs A.val ++ flatMatSegs B.val) := by
  simp only [List.map_append, encodeNat_map_symCode, encodeMatrix_map_symCode, List.append_assoc,
    List.singleton_append]
  rw [splitComma_append_comma (natBitsSeg n) _ (five_not_mem_natBitsSeg n)]
  rw [splitComma_flatten_intSegs (flatMat A.val)]
  have hnil : ((flatMat B.val).map (fun z => intSeg z ++ [5])).flatten =
      ((flatMat B.val).map (fun z => intSeg z ++ [5])).flatten ++ [] := (List.append_nil _).symm
  rw [hnil, splitComma_flatten_intSegs (flatMat B.val) []]
  simp [splitComma, flatMatSegs]

/-! ### B4: Flat integer matrix algebra (`matId`, `matMul`, `matDet`, `matInv`) -/

private def matGet (n : ℕ) (L : List ℤ) (i j : ℕ) : ℤ :=
  L.getD (i * n + j) 0

private lemma getElem?_flatten_of_same_len {α : Type*} (L : List (List α)) (n : ℕ)
    (hlen : ∀ r ∈ L, r.length = n) (i j : ℕ) (hi : i < L.length) (hj : j < n) :
    L.flatten[i * n + j]? = some (L[i][j]'(by rw [hlen _ (List.getElem_mem hi)]; exact hj)) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hr : r.length = n := hlen r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => hlen x (List.mem_cons_of_mem r hx)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
      exact List.getElem?_eq_getElem (by omega)
    | succ i' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hidx : (i' + 1) * n + j = r.length + (i' * n + j) := by rw [hr]; ring
      rw [hidx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih hrs i' (by simpa using hi)

private lemma matGet_flatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    matGet n (flatMat M) i.1 j.1 = M i j := by
  unfold matGet flatMat
  rw [List.getD_eq_getElem?_getD]
  have hlen : ∀ r ∈ List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n => M i j), r.length = n := by
    intro r hr
    rw [List.mem_ofFn] at hr
    rcases hr with ⟨i', rfl⟩
    exact List.length_ofFn
  have hi : i.1 < (List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n => M i j)).length := by
    rw [List.length_ofFn]; exact i.2
  rw [getElem?_flatten_of_same_len _ n hlen i.1 j.1 hi j.2]
  simp

private lemma flatMat_injective {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : flatMat M = flatMat N) : M = N := by
  ext i j
  rw [← matGet_flatMat M i j, ← matGet_flatMat N i j, h]

private lemma flatMat_eq_flatMap_range {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ i j : Fin n, f i.1 j.1 = M i j) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j) = flatMat M := by
  unfold flatMat
  rw [List.flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact hf ⟨i, by simpa using hi1⟩ ⟨j, by simpa using hj1⟩

private lemma foldl_add_map_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).foldl (· + ·) 0 = ∑ k : Fin n, f k.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

private def matId (n : ℕ) : List ℤ :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j => if i = j then (1 : ℤ) else 0

private lemma matId_eq_flatMat (n : ℕ) :
    matId n = flatMat (1 : Matrix (Fin n) (Fin n) ℤ) := by
  apply flatMat_eq_flatMap_range
  intro i j
  by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun hval => h (Fin.ext hval)
    simp [h, hne]

private def matMul (n : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      ((List.range n).map fun k => matGet n A i k * matGet n B k j).foldl (· + ·) 0

private lemma matMul_flatMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matMul n (flatMat A) (flatMat B) = flatMat (A * B) := by
  apply flatMat_eq_flatMap_range
  intro i j
  rw [foldl_add_map_range]
  simp only [Matrix.mul_apply, matGet_flatMat]

private def matSubmatrix (n : ℕ) (M : List ℤ) (r c : ℕ) : List ℤ :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      matGet (n + 1) M (if i < r then i else i + 1) (if j < c then j else j + 1)

private lemma succAbove_val {n : ℕ} (r : Fin (n + 1)) (i : Fin n) :
    (r.succAbove i : ℕ) = if i.1 < r.1 then i.1 else i.1 + 1 := by
  unfold Fin.succAbove
  by_cases h : i.castSucc < r
  · have hlt : i.1 < r.1 := h
    rw [if_pos h, if_pos hlt]; rfl
  · have hnlt : ¬ i.1 < r.1 := h
    rw [if_neg h, if_neg hnlt]; rfl

private lemma matSubmatrix_flatMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (r c : Fin (n + 1)) :
    matSubmatrix n (flatMat A) r.1 c.1 = flatMat (A.submatrix r.succAbove c.succAbove) := by
  apply flatMat_eq_flatMap_range
  intro i j
  rw [← succAbove_val r i, ← succAbove_val c j, matGet_flatMat]
  rfl

private def matDet : ℕ × List ℤ → ℤ
  | (0, _) => 1
  | (n + 1, M) =>
    ((List.range (n + 1)).map fun j =>
      (if j % 2 = 0 then (1 : ℤ) else -1) * matGet (n + 1) M 0 j *
        matDet (n, matSubmatrix n M 0 j)).foldl (· + ·) 0
termination_by p => p.1

private lemma neg_one_pow_eq_ite (j : ℕ) :
    ((-1 : ℤ) ^ j) = if j % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [if_pos hmod, ← two_mul, pow_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod, pow_add, pow_mul]
    norm_num

private lemma matDet_flatMat : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ),
    matDet (n, flatMat A) = A.det
  | 0, A => by simp [matDet]
  | n + 1, A => by
    rw [matDet, foldl_add_map_range, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : matGet (n + 1) (flatMat A) 0 j.1 = A 0 j := matGet_flatMat A 0 j
    have hsub : matSubmatrix n (flatMat A) 0 j.1 = flatMat (A.submatrix Fin.succ j.succAbove) := by
      have h1 : matSubmatrix n (flatMat A) (0 : Fin (n + 1)).1 j.1 =
          flatMat (A.submatrix (0 : Fin (n + 1)).succAbove j.succAbove) :=
        matSubmatrix_flatMat A 0 j
      simpa [Fin.succAbove_zero] using h1
    rw [← neg_one_pow_eq_ite j.1, hget, hsub, matDet_flatMat]

private def matUpdateRowSingle (n : ℕ) (M : List ℤ) (r c : ℕ) : List ℤ :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      if i = r then (if j = c then (1 : ℤ) else 0) else matGet n M i j

private lemma matUpdateRowSingle_flatMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n) :
    matUpdateRowSingle n (flatMat A) r.1 c.1 = flatMat (A.updateRow r (Pi.single c 1)) := by
  apply flatMat_eq_flatMap_range
  intro i j
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, Matrix.updateRow_self]
    by_cases hjc : j = c
    · subst hjc; simp
    · have hne : j.1 ≠ c.1 := fun h => hjc (Fin.ext h)
      simp [hne, Pi.single_eq_of_ne hjc]
  · have hne : i.1 ≠ r.1 := fun h => hir (Fin.ext h)
    simp [hne, Matrix.updateRow_ne hir, matGet_flatMat]

private def matInv (n : ℕ) (M : List ℤ) : List ℤ :=
  let d := matDet (n, M)
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      d * matDet (n, matUpdateRowSingle n M j i)

private lemma integralGL_inv_eq {n : ℕ} (A : IntegralGL n) :
    (A⁻¹).val = A.val.det • A.val.adjugate := by
  have hunit : IsUnit A.val.det := Matrix.isUnit_det_of_invertible A.val
  obtain ⟨u, hu⟩ := hunit
  have hsq : A.val.det * A.val.det = 1 := by
    rw [← hu]
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  have hmul : A.val * (A.val.det • A.val.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  have hinv_left : (A⁻¹).val * A.val = 1 := congrArg Units.val (inv_mul_cancel A)
  calc
    (A⁻¹).val = (A⁻¹).val * 1 := (Matrix.mul_one _).symm
    _ = (A⁻¹).val * (A.val * (A.val.det • A.val.adjugate)) := by rw [hmul]
    _ = ((A⁻¹).val * A.val) * (A.val.det • A.val.adjugate) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * (A.val.det • A.val.adjugate) := by rw [hinv_left]
    _ = A.val.det • A.val.adjugate := Matrix.one_mul _

private lemma matInv_flatMat {n : ℕ} (A : IntegralGL n) :
    matInv n (flatMat A.val) = flatMat (A⁻¹).val := by
  rw [integralGL_inv_eq]
  apply flatMat_eq_flatMap_range
  intro i j
  rw [matDet_flatMat, matUpdateRowSingle_flatMat, matDet_flatMat, ← Matrix.adjugate_apply]
  rfl

/-! #### Primrec proofs for B4 -/

private lemma primrec_matGet : Primrec fun p : (ℕ × List ℤ) × (ℕ × ℕ) => matGet p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold matGet
  exact (Primrec.list_getD (0 : ℤ)).comp
    (Primrec.snd.comp Primrec.fst)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_matId : Primrec matId := by
  unfold matId
  refine Primrec.list_flatMap Primrec.list_range ?_
  change Primrec fun p : ℕ × ℕ => (List.range p.1).map fun j => if p.2 = j then (1 : ℤ) else 0
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  change Primrec fun q : (ℕ × ℕ) × ℕ => if q.1.2 = q.2 then (1 : ℤ) else 0
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ))

private lemma primrec_list_sum_int : Primrec fun l : List ℤ => l.foldl (· + ·) 0 :=
  Primrec.list_foldl (h := fun (_ : List ℤ) (ab : ℤ × ℤ) => ab.1 + ab.2)
    Primrec.id (Primrec.const (0 : ℤ))
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

private def matDot (p : (ℕ × List ℤ × List ℤ) × (ℕ × ℕ)) : ℤ :=
  ((List.range p.1.1).map fun k => matGet p.1.1 p.1.2.1 p.2.1 k * matGet p.1.1 p.1.2.2 k p.2.2).foldl (· + ·) 0

private lemma primrec_matDot : Primrec matDot := by
  have hfn : Primrec (fun p : (ℕ × List ℤ × List ℤ) × (ℕ × ℕ) => List.range p.1.1) :=
    Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)
  have hbody : Primrec₂ (fun (p : (ℕ × List ℤ × List ℤ) × (ℕ × ℕ)) (k : ℕ) =>
      matGet p.1.1 p.1.2.1 p.2.1 k * matGet p.1.1 p.1.2.2 k p.2.2) := by
    change Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ =>
      matGet q.1.1.1 q.1.1.2.1 q.1.2.1 q.2 * matGet q.1.1.1 q.1.1.2.2 q.2 q.1.2.2
    have hn : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hA : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.1.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hB : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.1.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hj : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ × ℕ) × ℕ => q.2 :=
      Primrec.snd
    have hp1 := Primrec.pair (Primrec.pair hn hA) (Primrec.pair hi hk)
    have hp2 := Primrec.pair (Primrec.pair hn hB) (Primrec.pair hk hj)
    have hg1 := primrec_matGet.comp hp1
    have hg2 := primrec_matGet.comp hp2
    have hmul := primrec_int_mul.comp hg1 hg2
    exact hmul.of_eq fun _ => rfl
  have hmap := Primrec.list_map hfn hbody
  have hsum := primrec_list_sum_int.comp hmap
  exact hsum.of_eq fun _ => rfl

private def matMulRow (p : (ℕ × List ℤ × List ℤ) × ℕ) : List ℤ :=
  (List.range p.1.1).map fun j => matDot (p.1, p.2, j)

private lemma primrec_matMulRow : Primrec matMulRow := by
  unfold matMulRow
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  change Primrec fun q : ((ℕ × List ℤ × List ℤ) × ℕ) × ℕ => matDot (q.1.1, q.1.2, q.2)
  exact primrec_matDot.comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

private lemma primrec_matMul : Primrec fun p : ℕ × List ℤ × List ℤ => matMul p.1 p.2.1 p.2.2 := by
  have h : Primrec fun p : ℕ × List ℤ × List ℤ => (List.range p.1).flatMap fun i => matMulRow (p, i) :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) primrec_matMulRow
  exact h.of_eq fun _ => rfl

private lemma primrec_matSubmatrix :
    Primrec fun p : (ℕ × List ℤ) × (ℕ × ℕ) => matSubmatrix p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold matSubmatrix
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  change Primrec fun p : ((ℕ × List ℤ) × ℕ × ℕ) × ℕ =>
    (List.range p.1.1.1).map fun j =>
      matGet (p.1.1.1 + 1) p.1.1.2 (if p.2 < p.1.2.1 then p.2 else p.2 + 1)
        (if j < p.1.2.2 then j else j + 1)
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  change Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ =>
    matGet (q.1.1.1.1 + 1) q.1.1.1.2 (if q.1.2 < q.1.1.2.1 then q.1.2 else q.1.2 + 1)
      (if q.2 < q.1.1.2.2 then q.2 else q.2 + 1)
  have hn : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hM : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hr : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.2 :=
    Primrec.snd
  exact primrec_matGet.comp (Primrec.pair
    (Primrec.pair (Primrec.succ.comp hn) hM)
    (Primrec.pair
      (Primrec.ite (Primrec.nat_lt.comp hi hr) hi (Primrec.succ.comp hi))
      (Primrec.ite (Primrec.nat_lt.comp hj hc) hj (Primrec.succ.comp hj))))

private lemma primrec_matDet : Primrec matDet := by
  let l : ℕ × List ℤ → List (ℕ × List ℤ) := fun p =>
    Nat.casesOn p.1 [] fun n =>
      (List.range (n + 1)).map fun j => (n, matSubmatrix n p.2 0 j)
  let g : (ℕ × List ℤ) → List ℤ → Option ℤ := fun p ds =>
    some (Nat.casesOn p.1 (1 : ℤ) fun n =>
      ((List.range (n + 1)).map fun j =>
        (if j % 2 = 0 then (1 : ℤ) else -1) * matGet (n + 1) p.2 0 j * ds.getD j 0).foldl (· + ·) 0)
  have hl : Primrec l := by
    refine Primrec.nat_casesOn Primrec.fst (Primrec.const []) ?_
    change Primrec fun p : (ℕ × List ℤ) × ℕ =>
      (List.range (p.2 + 1)).map fun j => (p.2, matSubmatrix p.2 p.1.2 0 j)
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
    change Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ => (q.1.2, matSubmatrix q.1.2 q.1.1.2 0 q.2)
    exact Primrec.pair (Primrec.snd.comp Primrec.fst)
      (primrec_matSubmatrix.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.const 0) Primrec.snd)))
  have hg : Primrec₂ g := by
    change Primrec fun p : (ℕ × List ℤ) × List ℤ => g p.1 p.2
    refine Primrec.option_some.comp ?_
    refine Primrec.nat_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const (1 : ℤ)) ?_
    change Primrec fun p : ((ℕ × List ℤ) × List ℤ) × ℕ =>
      ((List.range (p.2 + 1)).map fun j =>
        (if j % 2 = 0 then (1 : ℤ) else -1) * matGet (p.2 + 1) p.1.1.2 0 j * p.1.2.getD j 0).foldl (· + ·) 0
    refine primrec_list_sum_int.comp ?_
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
    change Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ =>
      (if q.2 % 2 = 0 then (1 : ℤ) else -1) * matGet (q.1.2 + 1) q.1.1.1.2 0 q.2 * q.1.1.2.getD q.2 0
    have hn : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hM : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ => q.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hds : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hj : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ => q.2 :=
      Primrec.snd
    have hsign : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ =>
        if q.2 % 2 = 0 then (1 : ℤ) else -1 :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hj (Primrec.const 2)) (Primrec.const 0))
        (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))
    have hentry : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ =>
        matGet (q.1.2 + 1) q.1.1.1.2 0 q.2 :=
      primrec_matGet.comp (Primrec.pair (Primrec.pair (Primrec.succ.comp hn) hM)
        (Primrec.pair (Primrec.const 0) hj))
    have hminor : Primrec fun q : (((ℕ × List ℤ) × List ℤ) × ℕ) × ℕ => q.1.1.2.getD q.2 0 :=
      (Primrec.list_getD (0 : ℤ)).comp hds hj
    exact primrec_int_mul.comp (primrec_int_mul.comp hsign hentry) hminor
  refine Primrec.nat_omega_rec' matDet (m := Prod.fst) (l := l) (g := g) Primrec.fst hl hg ?_ ?_
  · rintro ⟨n, M⟩ ⟨n', M'⟩ hmem
    cases n with
    | zero => simp [l] at hmem
    | succ n =>
      simp only [l, List.mem_map, Prod.mk.injEq] at hmem
      rcases hmem with ⟨j, _, rfl, _⟩
      omega
  · rintro ⟨n, M⟩
    cases n with
    | zero => simp [g, matDet]
    | succ n =>
      simp only [g, l, Option.some.injEq]
      rw [matDet]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hget : (((List.range (n + 1)).map fun j => (n, matSubmatrix n M 0 j)).map matDet).getD j 0 =
          matDet (n, matSubmatrix n M 0 j) := by
        rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
        rfl
      rw [hget]

private lemma primrec_matUpdateRowSingle :
    Primrec fun p : (ℕ × List ℤ) × (ℕ × ℕ) => matUpdateRowSingle p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold matUpdateRowSingle
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  change Primrec fun p : ((ℕ × List ℤ) × ℕ × ℕ) × ℕ =>
    (List.range p.1.1.1).map fun j =>
      if p.2 = p.1.2.1 then (if j = p.1.2.2 then (1 : ℤ) else 0) else matGet p.1.1.1 p.1.1.2 p.2 j
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  change Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ =>
    if q.1.2 = q.1.1.2.1 then (if q.2 = q.1.1.2.2 then (1 : ℤ) else 0) else matGet q.1.1.1.1 q.1.1.1.2 q.1.2 q.2
  have hn : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hM : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hr : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : (((ℕ × List ℤ) × ℕ × ℕ) × ℕ) × ℕ => q.2 :=
    Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hi hr)
    (Primrec.ite (Primrec.eq.comp hj hc) (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ)))
    (primrec_matGet.comp (Primrec.pair (Primrec.pair hn hM) (Primrec.pair hi hj)))

private lemma primrec_matInv : Primrec₂ matInv := by
  change Primrec fun p : ℕ × List ℤ => matInv p.1 p.2
  unfold matInv
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
  change Primrec fun p : (ℕ × List ℤ) × ℕ =>
    (List.range p.1.1).map fun j =>
      matDet (p.1.1, p.1.2) * matDet (p.1.1, matUpdateRowSingle p.1.1 p.1.2 j p.2)
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  change Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ =>
    matDet (q.1.1.1, q.1.1.2) * matDet (q.1.1.1, matUpdateRowSingle q.1.1.1 q.1.1.2 q.2 q.1.2)
  have hn : Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hM : Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : ((ℕ × List ℤ) × ℕ) × ℕ => q.2 :=
    Primrec.snd
  exact primrec_int_mul.comp
    (primrec_matDet.comp (Primrec.pair hn hM))
    (primrec_matDet.comp (Primrec.pair hn
      (primrec_matUpdateRowSingle.comp (Primrec.pair (Primrec.pair hn hM) (Primrec.pair hj hi)))))

/-! ### B5: Free group word enumeration, reduction, evaluation, and full relation checker -/

private def gens : List (Fin 2 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true)]

private lemma mem_gens (g : Fin 2 × Bool) : g ∈ gens := by
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

private def wordsOfLen : ℕ → List (List (Fin 2 × Bool))
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).flatMap fun w => gens.map fun g => g :: w

private lemma mem_wordsOfLen (k : ℕ) (w : List (Fin 2 × Bool)) :
    w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w', hw', g, _, rfl⟩
      simp [(ih w').mp hw']
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons g w' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨w', (ih w').mpr hlen, g, mem_gens g, rfl⟩

private def wordsUpTo (L : ℕ) : List (List (Fin 2 × Bool)) :=
  (List.range (L + 1)).flatMap wordsOfLen

private lemma mem_wordsUpTo (L : ℕ) (w : List (Fin 2 × Bool)) :
    w ∈ wordsUpTo L ↔ w.length ≤ L := by
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hle; exact ⟨w.length, by omega, rfl⟩

private lemma primrec_wordsOfLen : Primrec wordsOfLen := by
  have h1 : Primrec (Nat.rec ([[]] : List (List (Fin 2 × Bool))) fun _ ih =>
      ih.flatMap fun w => gens.map fun g => g :: w) := by
    refine Primrec.nat_rec₁ ([[]] : List (List (Fin 2 × Bool))) ?_
    change Primrec fun p : ℕ × List (List (Fin 2 × Bool)) =>
      p.2.flatMap fun w => gens.map fun g => g :: w
    refine Primrec.list_flatMap Primrec.snd ?_
    change Primrec fun p : (ℕ × List (List (Fin 2 × Bool))) × List (Fin 2 × Bool) =>
      gens.map fun g => g :: p.2
    exact Primrec.list_map (Primrec.const gens)
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  refine h1.of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [wordsOfLen, ← ih]

private lemma primrec_wordsUpTo : Primrec wordsUpTo :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (primrec_wordsOfLen.comp₂ Primrec₂.right)

private lemma primrec_freeGroup_reduce :
    Primrec (FreeGroup.reduce : List (Fin 2 × Bool) → List (Fin 2 × Bool)) := by
  change Primrec fun L : List (Fin 2 × Bool) =>
    List.recOn (motive := fun _ => List (Fin 2 × Bool)) L [] fun hd1 _tl1 ih =>
      List.casesOn (motive := fun _ => List (Fin 2 × Bool)) ih [hd1] fun hd2 tl2 =>
        if hd1.1 = hd2.1 ∧ hd1.2 = !hd2.2 then tl2 else hd1 :: hd2 :: tl2
  refine Primrec.list_rec
    (h := fun (_ : List (Fin 2 × Bool))
      (p : (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool)) =>
      List.casesOn (motive := fun _ => List (Fin 2 × Bool)) p.2.2 [p.1] fun hd2 tl2 =>
        if p.1.1 = hd2.1 ∧ p.1.2 = !hd2.2 then tl2 else p.1 :: hd2 :: tl2)
    Primrec.id (Primrec.const []) ?_
  change Primrec fun p : List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool) =>
    List.casesOn (motive := fun _ => List (Fin 2 × Bool)) p.2.2.2 [p.2.1] fun hd2 tl2 =>
      if p.2.1.1 = hd2.1 ∧ p.2.1.2 = !hd2.2 then tl2 else p.2.1 :: hd2 :: tl2
  refine Primrec.list_casesOn
    (h := fun (p : List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool))
      (q : (Fin 2 × Bool) × List (Fin 2 × Bool)) =>
      if p.2.1.1 = q.1.1 ∧ p.2.1.2 = !q.1.2 then q.2 else p.2.1 :: q.1 :: q.2)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])) ?_
  change Primrec fun q : (List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool)) ×
      (Fin 2 × Bool) × List (Fin 2 × Bool) =>
    if q.1.2.1.1 = q.2.1.1 ∧ q.1.2.1.2 = !q.2.1.2 then q.2.2 else q.1.2.1 :: q.2.1 :: q.2.2
  have hd1 : Primrec fun q : (List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool)) ×
      (Fin 2 × Bool) × List (Fin 2 × Bool) => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hd2 : Primrec fun q : (List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool)) ×
      (Fin 2 × Bool) × List (Fin 2 × Bool) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have tl2 : Primrec fun q : (List (Fin 2 × Bool) × (Fin 2 × Bool) × List (Fin 2 × Bool) × List (Fin 2 × Bool)) ×
      (Fin 2 × Bool) × List (Fin 2 × Bool) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.ite
    ((Primrec.eq.comp (Primrec.fst.comp hd1) (Primrec.fst.comp hd2)).and
      (Primrec.eq.comp (Primrec.snd.comp hd1) (Primrec.not.comp (Primrec.snd.comp hd2))))
    tl2
    (Primrec.list_cons.comp hd1 (Primrec.list_cons.comp hd2 tl2))

private lemma freeGroup_mk_ne_one_iff (w : List (Fin 2 × Bool)) :
    FreeGroup.mk w ≠ 1 ↔ FreeGroup.reduce w ≠ [] := by
  refine not_congr ?_
  rw [← FreeGroup.toWord_injective.eq_iff, FreeGroup.toWord_mk, FreeGroup.toWord_one]

private def stepMat (A Ainv B Binv : List ℤ) (g : Fin 2 × Bool) : List ℤ :=
  if g.1 = 0 then cond g.2 A Ainv else cond g.2 B Binv

private def evalWord (n : ℕ) (A Ainv B Binv : List ℤ) (w : List (Fin 2 × Bool)) : List ℤ :=
  w.foldl (fun acc g => matMul n acc (stepMat A Ainv B Binv g)) (matId n)

private lemma evalWord_flatMat_aux {n : ℕ} (A B : IntegralGL n) (M : IntegralGL n)
    (w : List (Fin 2 × Bool)) :
    w.foldl (fun acc g => matMul n acc (stepMat (flatMat A.val) (flatMat (A⁻¹).val)
      (flatMat B.val) (flatMat (B⁻¹).val) g)) (flatMat M.val) =
      flatMat (M * (w.map fun x => cond x.2 (if x.1 = 0 then A else B)
        (if x.1 = 0 then A else B)⁻¹).prod).val := by
  induction w generalizing M with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have hstep : stepMat (flatMat A.val) (flatMat (A⁻¹).val)
        (flatMat B.val) (flatMat (B⁻¹).val) g =
        flatMat (cond g.2 (if g.1 = 0 then A else B) (if g.1 = 0 then A else B)⁻¹).val := by
      rcases g with ⟨i, b⟩
      fin_cases i <;> cases b <;> rfl
    rw [hstep, matMul_flatMat]
    have hmul : M.val * (cond g.2 (if g.1 = 0 then A else B) (if g.1 = 0 then A else B)⁻¹).val =
        (M * cond g.2 (if g.1 = 0 then A else B) (if g.1 = 0 then A else B)⁻¹).val := rfl
    rw [hmul, ih, mul_assoc]

private lemma evalWord_flatMat {n : ℕ} (A B : IntegralGL n) (w : List (Fin 2 × Bool)) :
    evalWord n (flatMat A.val) (matInv n (flatMat A.val))
      (flatMat B.val) (matInv n (flatMat B.val)) w =
      flatMat (FreeGroup.lift (fun i : Fin 2 => if i = 0 then A else B) (FreeGroup.mk w)).val := by
  unfold evalWord
  rw [matInv_flatMat, matInv_flatMat, matId_eq_flatMat]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℤ) = (1 : IntegralGL n).val := rfl
  rw [h1, evalWord_flatMat_aux A B 1 w, one_mul, FreeGroup.lift_mk]

private def stepMatTuple (p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool)) : List ℤ :=
  stepMat p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2

private lemma primrec_stepMatTuple : Primrec stepMatTuple := by
  unfold stepMatTuple stepMat
  have hA : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hAi : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hB : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hBi : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hg1 : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hg2 : Primrec fun p : ((List ℤ × List ℤ) × (List ℤ × List ℤ)) × (Fin 2 × Bool) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hg1 (Primrec.const (0 : Fin 2)))
    (Primrec.cond hg2 hA hAi)
    (Primrec.cond hg2 hB hBi)

private def evalStep
    (q : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × (List ℤ × Fin 2 × Bool)) : List ℤ :=
  matMul q.1.1 q.2.1 (stepMatTuple (q.1.2, q.2.2))

private lemma primrec_evalStep : Primrec evalStep := by
  have hn : Primrec fun q : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × (List ℤ × Fin 2 × Bool) => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec fun q : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × (List ℤ × Fin 2 × Bool) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hmats : Primrec fun q : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × (List ℤ × Fin 2 × Bool) => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hg : Primrec fun q : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × (List ℤ × Fin 2 × Bool) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hstep := primrec_stepMatTuple.comp (Primrec.pair hmats hg)
  have hres := primrec_matMul.comp (Primrec.pair hn (Primrec.pair hacc hstep))
  exact hres.of_eq fun _ => rfl

private lemma primrec_evalWord :
    Primrec fun p : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × List (Fin 2 × Bool) =>
      evalWord p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 p.2 := by
  have hinit : Primrec fun p : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × List (Fin 2 × Bool) =>
      matId p.1.1 :=
    primrec_matId.comp (Primrec.fst.comp Primrec.fst)
  have hstep : Primrec₂ (fun (p : (ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × List (Fin 2 × Bool))
      (sg : List ℤ × Fin 2 × Bool) => evalStep (p.1, sg)) := by
    have hp1 : Primrec fun q : ((ℕ × (List ℤ × List ℤ) × (List ℤ × List ℤ)) × List (Fin 2 × Bool)) ×
        (List ℤ × Fin 2 × Bool) => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hr := primrec_evalStep.comp (Primrec.pair hp1 Primrec.snd)
    exact hr.of_eq fun _ => rfl
  have hfold := Primrec.list_foldl Primrec.snd hinit hstep
  exact hfold.of_eq fun _ => rfl

private def checkWordAux (codes : List ℕ) (L : ℕ) : Bool :=
  let segs := splitComma codes
  let n := decBitsNat (segs.getD 0 [])
  let flatA := ((segs.drop 1).take (n * n)).map decIntSeg
  let flatB := ((segs.drop (1 + n * n)).take (n * n)).map decIntSeg
  let invA := matInv n flatA
  let invB := matInv n flatB
  let idM := matId n
  !((wordsUpTo L).foldl
      (fun acc w => acc || (decide (FreeGroup.reduce w ≠ []) &&
        decide (evalWord n flatA invA flatB invB w = idM)))
      false)

private lemma foldl_or_eq_true_iff {α : Type*} (L : List α) (p : α → Bool) :
    ∀ b : Bool, L.foldl (fun acc x => acc || p x) b = true ↔ b = true ∨ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => intro b; simp
  | cons a tl ih =>
    intro b
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]

private lemma primrec_checkWordAux : Primrec₂ checkWordAux := by
  change Primrec fun p : List ℕ × ℕ => checkWordAux p.1 p.2
  unfold checkWordAux
  have hsegs : Primrec fun p : List ℕ × ℕ => splitComma p.1 :=
    primrec_splitComma.comp Primrec.fst
  have hn : Primrec fun p : List ℕ × ℕ => decBitsNat ((splitComma p.1).getD 0 []) :=
    primrec_decBitsNat.comp ((Primrec.list_getD ([] : List ℕ)).comp hsegs (Primrec.const 0))
  have hnn : Primrec fun p : List ℕ × ℕ =>
      decBitsNat ((splitComma p.1).getD 0 []) * decBitsNat ((splitComma p.1).getD 0 []) :=
    Primrec.nat_mul.comp hn hn
  have hflatA : Primrec fun p : List ℕ × ℕ =>
      (((splitComma p.1).drop 1).take (decBitsNat ((splitComma p.1).getD 0 []) *
        decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg :=
    Primrec.list_map (Primrec.list_take.comp hnn (Primrec.list_drop.comp (Primrec.const 1) hsegs))
      (primrec_decIntSeg.comp₂ Primrec₂.right)
  have hflatB : Primrec fun p : List ℕ × ℕ =>
      (((splitComma p.1).drop (1 + decBitsNat ((splitComma p.1).getD 0 []) *
        decBitsNat ((splitComma p.1).getD 0 []))).take (decBitsNat ((splitComma p.1).getD 0 []) *
        decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg :=
    Primrec.list_map
      (Primrec.list_take.comp hnn
        (Primrec.list_drop.comp (Primrec.nat_add.comp (Primrec.const 1) hnn) hsegs))
      (primrec_decIntSeg.comp₂ Primrec₂.right)
  have hinvA : Primrec fun p : List ℕ × ℕ =>
      matInv (decBitsNat ((splitComma p.1).getD 0 []))
        ((((splitComma p.1).drop 1).take (decBitsNat ((splitComma p.1).getD 0 []) *
          decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg) :=
    primrec_matInv.comp hn hflatA
  have hinvB : Primrec fun p : List ℕ × ℕ =>
      matInv (decBitsNat ((splitComma p.1).getD 0 []))
        ((((splitComma p.1).drop (1 + decBitsNat ((splitComma p.1).getD 0 []) *
          decBitsNat ((splitComma p.1).getD 0 []))).take (decBitsNat ((splitComma p.1).getD 0 []) *
          decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg) :=
    primrec_matInv.comp hn hflatB
  have hidM : Primrec fun p : List ℕ × ℕ => matId (decBitsNat ((splitComma p.1).getD 0 [])) :=
    primrec_matId.comp hn
  refine Primrec.not.comp ?_
  refine Primrec.list_foldl
    (h := fun (p : List ℕ × ℕ) (bw : Bool × List (Fin 2 × Bool)) =>
      bw.1 || (decide (FreeGroup.reduce bw.2 ≠ []) &&
        decide (evalWord (decBitsNat ((splitComma p.1).getD 0 []))
          ((((splitComma p.1).drop 1).take (decBitsNat ((splitComma p.1).getD 0 []) *
            decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg)
          (matInv (decBitsNat ((splitComma p.1).getD 0 []))
            ((((splitComma p.1).drop 1).take (decBitsNat ((splitComma p.1).getD 0 []) *
              decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg))
          ((((splitComma p.1).drop (1 + decBitsNat ((splitComma p.1).getD 0 []) *
            decBitsNat ((splitComma p.1).getD 0 []))).take (decBitsNat ((splitComma p.1).getD 0 []) *
            decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg)
          (matInv (decBitsNat ((splitComma p.1).getD 0 []))
            ((((splitComma p.1).drop (1 + decBitsNat ((splitComma p.1).getD 0 []) *
              decBitsNat ((splitComma p.1).getD 0 []))).take (decBitsNat ((splitComma p.1).getD 0 []) *
              decBitsNat ((splitComma p.1).getD 0 []))).map decIntSeg))
          bw.2 = matId (decBitsNat ((splitComma p.1).getD 0 [])))))
    (primrec_wordsUpTo.comp Primrec.snd) (Primrec.const false) ?_
  change Primrec fun q : (List ℕ × ℕ) × Bool × List (Fin 2 × Bool) =>
    q.2.1 || (decide (FreeGroup.reduce q.2.2 ≠ []) &&
      decide (evalWord (decBitsNat ((splitComma q.1.1).getD 0 []))
        ((((splitComma q.1.1).drop 1).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg)
        (matInv (decBitsNat ((splitComma q.1.1).getD 0 []))
          ((((splitComma q.1.1).drop 1).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg))
        ((((splitComma q.1.1).drop (1 + decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg)
        (matInv (decBitsNat ((splitComma q.1.1).getD 0 []))
          ((((splitComma q.1.1).drop (1 + decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg))
        q.2.2 = matId (decBitsNat ((splitComma q.1.1).getD 0 []))))
  have hred : Primrec fun q : (List ℕ × ℕ) × Bool × List (Fin 2 × Bool) =>
      decide (FreeGroup.reduce q.2.2 ≠ []) :=
    (Primrec.eq.comp (primrec_freeGroup_reduce.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const [])).not.decide
  have heval : Primrec fun q : (List ℕ × ℕ) × Bool × List (Fin 2 × Bool) =>
      decide (evalWord (decBitsNat ((splitComma q.1.1).getD 0 []))
        ((((splitComma q.1.1).drop 1).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg)
        (matInv (decBitsNat ((splitComma q.1.1).getD 0 []))
          ((((splitComma q.1.1).drop 1).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg))
        ((((splitComma q.1.1).drop (1 + decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
          decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg)
        (matInv (decBitsNat ((splitComma q.1.1).getD 0 []))
          ((((splitComma q.1.1).drop (1 + decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).take (decBitsNat ((splitComma q.1.1).getD 0 []) *
            decBitsNat ((splitComma q.1.1).getD 0 []))).map decIntSeg))
        q.2.2 = matId (decBitsNat ((splitComma q.1.1).getD 0 []))) :=
    (Primrec.eq.comp
      (primrec_evalWord.comp (Primrec.pair
        (Primrec.pair (hn.comp Primrec.fst)
          (Primrec.pair
            (Primrec.pair (hflatA.comp Primrec.fst) (hinvA.comp Primrec.fst))
            (Primrec.pair (hflatB.comp Primrec.fst) (hinvB.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd)))
      (hidM.comp Primrec.fst)).decide
  exact Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.and.comp hred heval)

private lemma checkWordAux_correct {n : ℕ} (A B : IntegralGL n) (L : ℕ) :
    let word := encodeNat n ++ encodeMatrix A ++ encodeMatrix B
    checkWordAux (word.map symCode) L = false ↔
      ∃ w : List (Fin 2 × Bool), w.length ≤ L ∧
        FreeGroup.mk w ≠ 1 ∧
        FreeGroup.lift (fun i : Fin 2 => if i = 0 then A else B) (FreeGroup.mk w) = 1 := by
  intro word
  unfold checkWordAux
  rw [splitComma_word A B]
  have hn_eq : decBitsNat ((natBitsSeg n :: (flatMatSegs A.val ++ flatMatSegs B.val)).getD 0 []) = n :=
    decBitsNat_encodeNat n
  have hlenA : (flatMatSegs A.val).length = n * n := by
    simp [flatMatSegs, length_flatMat]
  have hlenB : (flatMatSegs B.val).length = n * n := by
    simp [flatMatSegs, length_flatMat]
  have hA_eq : (((natBitsSeg n :: (flatMatSegs A.val ++ flatMatSegs B.val)).drop 1).take (n * n)).map decIntSeg =
      flatMat A.val := by
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' hlenA, flatMatSegs, List.map_map]
    simp [Function.comp_def, decIntSeg_intSeg]
  have hB_eq : (((natBitsSeg n :: (flatMatSegs A.val ++ flatMatSegs B.val)).drop (1 + n * n)).take (n * n)).map decIntSeg =
      flatMat B.val := by
    rw [← List.drop_drop, List.drop_succ_cons, List.drop_zero, List.drop_left' hlenA,
      List.take_of_length_le (by rw [hlenB]), flatMatSegs, List.map_map]
    simp [Function.comp_def, decIntSeg_intSeg]
  simp only [hn_eq, hA_eq, hB_eq, Bool.not_eq_false']
  rw [foldl_or_eq_true_iff]
  simp only [Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq, mem_wordsUpTo]
  constructor
  · rintro ⟨w, hlen, hred, heval⟩
    refine ⟨w, hlen, (freeGroup_mk_ne_one_iff w).mpr hred, ?_⟩
    rw [evalWord_flatMat A B w, matId_eq_flatMat] at heval
    have hval := flatMat_injective heval
    exact Units.ext hval
  · rintro ⟨w, hlen, hne, hlift⟩
    refine ⟨w, hlen, (freeGroup_mk_ne_one_iff w).mp hne, ?_⟩
    rw [evalWord_flatMat A B w, matId_eq_flatMat, hlift]
    rfl

end PartB

end OMA.MO328165_R1_H2

theorem OMA.solution : OMA.R_mo_328165_R1.H2 := by
  intro bound hbound
  let g : ℕ → Bool := fun m =>
    OMA.MO328165_R1_H2.checkWordAux (OMA.MO328165_R1_H2.decCodes m)
      (bound (OMA.MO328165_R1_H2.decCodes m).length)
  have hg : Computable g :=
    OMA.MO328165_R1_H2.primrec_checkWordAux.to_comp.comp
      OMA.MO328165_R1_H2.primrec_decCodes.to_comp
      (hbound.comp (Primrec.list_length.comp OMA.MO328165_R1_H2.primrec_decCodes).to_comp)
  obtain ⟨machine, hmachine⟩ := OMA.MO328165_R1_H2.exists_tm2_of_computable_nat g hg
  refine ⟨machine, fun n A B => g (OMA.MO328165_R1_H2.encWord
    (OMA.S_mo_328165.encodeNat n ++ OMA.S_mo_328165.encodeMatrix A ++ OMA.S_mo_328165.encodeMatrix B)),
    fun n A B => ?_⟩
  refine ⟨?_, hmachine _⟩
  dsimp only [g]
  rw [OMA.MO328165_R1_H2.decCodes_encWord, List.length_map]
  exact OMA.MO328165_R1_H2.checkWordAux_correct A B _

