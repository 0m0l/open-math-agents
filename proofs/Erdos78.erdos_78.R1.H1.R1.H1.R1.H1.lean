import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1_H1_R1

-- Step Erdos78.erdos_78.R1.H1.R1.H1.R1.H1
-- Credit: @derek1403

namespace OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H1

open Computability BitstringEncoding Turing StateTransition ComplexityTheory

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma encodeNat_zero : encodeNat 0 = [] := rfl

/-- Binary increment on little-endian `List Bool` matching `encodeNat`. -/
private def binInc : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: binInc t

private lemma binInc_encodePosNum (p : PosNum) :
    binInc (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 q _ => rfl
  | bit1 q ih =>
    simp only [encodePosNum, binInc, PosNum.succ, ih]

private lemma binInc_encodeNat (n : ℕ) :
    binInc (encodeNat n) = encodeNat (n + 1) := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by simpa [h] using (Num.to_of_nat n).symm
    subst hn
    rfl
  | pos p =>
    have hn : (p : ℕ) = n := by simpa [h] using Num.to_of_nat n
    have hsucc : ((n + 1 : ℕ) : Num) = Num.pos p.succ := by
      have hcast : ((Num.pos p.succ : Num) : ℕ) = n + 1 := by
        simp [PosNum.cast_succ, hn]
      rw [← hcast, Num.of_to_nat]
    rw [hsucc]
    exact binInc_encodePosNum p

private lemma length_encodePosNum_eq_log2_succ (p : PosNum) :
    (encodePosNum p).length = Nat.log2 (p : ℕ) + 1 := by
  induction p with
  | one => decide
  | bit0 q ih =>
    have hq : (q : ℕ) ≠ 0 := (PosNum.cast_pos q).ne'
    have h2 : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    rw [h2, encodePosNum, List.length_cons, ih]
    have hlog : Nat.log2 (2 * (q : ℕ)) = Nat.log2 (q : ℕ) + 1 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.mul_comm]
      rw [Nat.log_mul_base (by decide) hq]
    omega
  | bit1 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have h2 : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
      simp [PosNum.cast_bit1, two_mul]
    rw [h2, encodePosNum, List.length_cons, ih]
    have hlog : Nat.log2 (2 * (q : ℕ) + 1) = Nat.log2 (q : ℕ) + 1 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      rw [Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ 2 * (q : ℕ) + 1)]
      have hdiv : (2 * (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
      rw [hdiv]
    omega

private lemma encodeNat_length_tail (n : ℕ) :
    (encodeNat n).tail.length = Nat.log2 n := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by simpa [h] using (Num.to_of_nat n).symm
    subst hn
    rfl
  | pos p =>
    have hn : (p : ℕ) = n := by simpa [h] using Num.to_of_nat n
    simp only [encodeNum, List.length_tail, length_encodePosNum_eq_log2_succ, hn]
    omega

private lemma length_encodeNat_le (n : ℕ) : (encodeNat n).length ≤ n := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p =>
    have hn : (p : ℕ) = n := by simpa [h] using Num.to_of_nat n
    have hpos : 0 < n := by rw [← hn]; exact PosNum.cast_pos p
    simp only [encodeNum, length_encodePosNum_eq_log2_succ, hn]
    have hlt : Nat.log2 n < n := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_self 2 (by omega)
    omega

private lemma bitEncode_listBool_cons (c : Bool) (t : List Bool) :
    bitEncode (c :: t) = [true, c, false] ++ bitEncode t := rfl

private lemma delimit_append (a b : List Bool) :
    delimit (a ++ b) = (a.flatMap fun x => [true, x]) ++ delimit b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [delimit, ih]

private lemma delimit_bitEncode_cons (c : Bool) (t : List Bool) :
    delimit (bitEncode (c :: t)) = [true, true, true, c, true, false] ++ delimit (bitEncode t) := by
  rw [bitEncode_listBool_cons, delimit_append]
  rfl

private lemma length_bitEncode_listBool (s : List Bool) :
    (bitEncode s).length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    rw [bitEncode_listBool_cons, List.length_append, ih]
    simp
    omega

private lemma length_bitEncode_log2_le (s : List Bool) (uv : ℕ × ℕ) :
    (bitEncode (Nat.log2 s.length, uv)).length ≤ (bitEncode (s, uv)).length := by
  change (delimit (bitEncode (Nat.log2 s.length)) ++ bitEncode uv).length ≤
    (delimit (bitEncode s) ++ bitEncode uv).length
  simp only [List.length_append, length_delimit, length_bitEncode_listBool]
  have h1 : (encodeNat (Nat.log2 s.length)).length ≤ Nat.log2 s.length := length_encodeNat_le _
  have h2 : Nat.log2 s.length ≤ s.length := Nat.log2_le_self _
  change 2 * (encodeNat (Nat.log2 s.length)).length + 1 + (bitEncode uv).length ≤
    2 * (3 * s.length) + 1 + (bitEncode uv).length
  omega

private def evalSingle {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

private def evalTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h1 : EvalsToInTime f a (some b) m₁) (h2 : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  ⟨⟨h2.steps + h1.steps, by rw [Function.iterate_add_apply, h1.evals_in_steps, h2.evals_in_steps]⟩,
    Nat.add_comm m₁ m₂ ▸ Nat.add_le_add h2.steps_le_m h1.steps_le_m⟩

private def evalMono {α : Type*} {f : α → Option α} {a : α} {c : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private inductive PreLabel : Type
  | scan
  | incCnt
  | restoreCnt
  | logDrop
  | logLoop
  | incRes
  | restoreRes
  | revRes
  | writeDelimit
  deriving DecidableEq

private instance : Fintype PreLabel :=
  ⟨⟨([PreLabel.scan, .incCnt, .restoreCnt, .logDrop, .logLoop, .incRes, .restoreRes, .revRes,
    .writeDelimit] : List PreLabel), by decide⟩, fun x => by cases x <;> simp⟩

section Machine

variable {b : ℕ × ℕ × ℕ → Bool}
variable (M : TM2ComputableInPolyTime (bitEncode : ℕ × ℕ × ℕ → List Bool) bitEncode b)

private abbrev K' := Sum (Fin 3) M.tm.K
private abbrev kCnt : K' M := Sum.inl 0
private abbrev kAux : K' M := Sum.inl 1
private abbrev kRes : K' M := Sum.inl 2
private abbrev kIn : K' M := Sum.inr M.tm.k₀

private abbrev Γ' : K' M → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.tm.Γ k

private abbrev Λ' := Sum PreLabel M.tm.Λ
private abbrev σ' := Option Bool × M.tm.σ

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (Γ' M) (Λ' M) (σ' M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .load f q => .load (fun v => (v.1, f v.2)) (liftStmt q)
  | .branch f q1 q2 => .branch (fun v => f v.2) (liftStmt q1) (liftStmt q2)
  | .goto f => .goto (fun v => Sum.inr (f v.2))
  | .halt => .halt

private def preProg : PreLabel → TM2.Stmt (Γ' M) (Λ' M) (σ' M)
  | .scan =>
      .pop (kIn M) (fun v o => (o.map M.inputAlphabet.toFun, v.2))
        (.branch (fun v => v.1 == some true)
          (.pop (kIn M) (fun v _ => v)
            (.pop (kIn M) (fun v _ => v)
              (.pop (kIn M) (fun v _ => v)
                (.pop (kIn M) (fun v _ => v)
                  (.pop (kIn M) (fun v _ => (none, v.2))
                    (.goto (fun _ => Sum.inl .incCnt)))))))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .logDrop))))
  | .incCnt =>
      .pop (kCnt M) (fun v o => (o, v.2))
        (.branch (fun v => v.1 == some true)
          (.push (kAux M) (fun _ => false) (.goto (fun _ => Sum.inl .incCnt)))
          (.push (kCnt M) (fun _ => true) (.goto (fun _ => Sum.inl .restoreCnt))))
  | .restoreCnt =>
      .pop (kAux M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (kCnt M) (fun v => v.1.getD false) (.goto (fun _ => Sum.inl .restoreCnt)))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .scan))))
  | .logDrop =>
      .pop (kCnt M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .logLoop)))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .revRes))))
  | .logLoop =>
      .pop (kCnt M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .incRes)))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .revRes))))
  | .incRes =>
      .pop (kRes M) (fun v o => (o, v.2))
        (.branch (fun v => v.1 == some true)
          (.push (kAux M) (fun _ => false) (.goto (fun _ => Sum.inl .incRes)))
          (.push (kRes M) (fun _ => true) (.goto (fun _ => Sum.inl .restoreRes))))
  | .restoreRes =>
      .pop (kAux M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (kRes M) (fun v => v.1.getD false) (.goto (fun _ => Sum.inl .restoreRes)))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .logLoop))))
  | .revRes =>
      .pop (kRes M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (kAux M) (fun v => v.1.getD false) (.goto (fun _ => Sum.inl .revRes)))
          (.push (kIn M) (fun _ => M.inputAlphabet.invFun false)
            (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inl .writeDelimit)))))
  | .writeDelimit =>
      .pop (kAux M) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (kIn M) (fun v => M.inputAlphabet.invFun (v.1.getD false))
            (.push (kIn M) (fun _ => M.inputAlphabet.invFun true)
              (.goto (fun _ => Sum.inl .writeDelimit))))
          (.load (fun v => (none, v.2)) (.goto (fun _ => Sum.inr M.tm.main))))

private abbrev combinedTM : FinTM2 where
  K := K' M
  kDecidableEq := inferInstance
  kFin := @instFintypeSum (Fin 3) M.tm.K inferInstance M.tm.kFin
  k₀ := Sum.inr M.tm.k₀
  k₁ := Sum.inr M.tm.k₁
  Γ := Γ' M
  Λ := Λ' M
  main := Sum.inl .scan
  ΛFin := @instFintypeSum PreLabel M.tm.Λ inferInstance M.tm.ΛFin
  σ := σ' M
  initialState := (none, M.tm.initialState)
  σFin := @instFintypeProd (Option Bool) M.tm.σ inferInstance M.tm.σFin
  Γk₀Fin := M.tm.Γk₀Fin
  m := Sum.elim (preProg M) (fun l => liftStmt M (M.tm.m l))

private def mkStk (cnt aux res : List Bool) (inp : List (M.tm.Γ M.tm.k₀)) :
    ∀ k : K' M, List (Γ' M k)
  | Sum.inl 0 => cnt
  | Sum.inl 1 => aux
  | Sum.inl 2 => res
  | Sum.inr k =>
      if h : k = M.tm.k₀ then h ▸ inp else []

private def mkCfg (l : PreLabel) (v : Option Bool) (cnt aux res : List Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) : (combinedTM M).Cfg where
  l := some (Sum.inl l)
  var := (v, M.tm.initialState)
  stk := mkStk M cnt aux res inp

private lemma mkStk_cnt (cnt aux res : List Bool) (inp : List (M.tm.Γ M.tm.k₀)) :
    mkStk M cnt aux res inp (Sum.inl 0) = cnt := rfl

private lemma mkStk_aux (cnt aux res : List Bool) (inp : List (M.tm.Γ M.tm.k₀)) :
    mkStk M cnt aux res inp (Sum.inl 1) = aux := rfl

private lemma mkStk_res (cnt aux res : List Bool) (inp : List (M.tm.Γ M.tm.k₀)) :
    mkStk M cnt aux res inp (Sum.inl 2) = res := rfl

private lemma mkStk_in (cnt aux res : List Bool) (inp : List (M.tm.Γ M.tm.k₀)) :
    mkStk M cnt aux res inp (Sum.inr M.tm.k₀) = inp := by
  simp [mkStk]

private lemma mkStk_update_cnt [DecidableEq (K' M)] (cnt cnt' aux res : List Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkStk M cnt aux res inp) (Sum.inl 0) cnt' = mkStk M cnt' aux res inp := by
  funext k
  rcases k with i | k
  · fin_cases i
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_of_ne (by simp) _ _
  · exact Function.update_of_ne (by simp) _ _

private lemma mkStk_update_aux [DecidableEq (K' M)] (cnt aux aux' res : List Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkStk M cnt aux res inp) (Sum.inl 1) aux' = mkStk M cnt aux' res inp := by
  funext k
  rcases k with i | k
  · fin_cases i
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by simp) _ _
  · exact Function.update_of_ne (by simp) _ _

private lemma mkStk_update_res [DecidableEq (K' M)] (cnt aux res res' : List Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkStk M cnt aux res inp) (Sum.inl 2) res' = mkStk M cnt aux res' inp := by
  funext k
  rcases k with i | k
  · fin_cases i
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by simp) _ _

private lemma mkStk_update_in [DecidableEq (K' M)] (cnt aux res : List Bool)
    (inp inp' : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkStk M cnt aux res inp) (Sum.inr M.tm.k₀) inp' = mkStk M cnt aux res inp' := by
  funext k
  rcases k with i | k
  · fin_cases i <;> exact Function.update_of_ne (by simp) _ _
  · by_cases h : k = M.tm.k₀
    · subst h
      rw [Function.update_self]
      simp [mkStk]
    · rw [Function.update_of_ne (by simp [h])]
      simp [mkStk, h]

private lemma mkStk_initList (inp : List (M.tm.Γ M.tm.k₀)) :
    mkCfg M .scan none [] [] [] inp = initList (combinedTM M) inp := by
  unfold mkCfg initList
  congr 1
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · by_cases h : k = M.tm.k₀
    · subst h; simp [mkStk, combinedTM]
    · simp [mkStk, combinedTM, h]

private def run_restoreCnt (aux cnt res : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .restoreCnt v cnt aux res inp)
      (some (mkCfg M .scan none (aux.reverse ++ cnt) [] res inp))
      (aux.length + 1) := by
  induction aux generalizing cnt v with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .restoreCnt v cnt [] res inp) =
        some (mkCfg M .scan none cnt [] res inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux,
        mkStk_aux, mkStk_update_aux]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons b bs ih =>
    have hs : (combinedTM M).step (mkCfg M .restoreCnt v cnt (b :: bs) res inp) =
        some (mkCfg M .restoreCnt (some b) (b :: cnt) bs res inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux, kCnt,
        mkStk_aux, mkStk_cnt, mkStk_update_aux, mkStk_update_cnt]; rfl
    have hrest := ih (b :: cnt) (some b)
    have hEq : bs.reverse ++ b :: cnt = (b :: bs).reverse ++ cnt := by simp
    rw [hEq] at hrest
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private def run_incCnt (cnt aux res : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .incCnt v cnt aux res inp)
      (some (mkCfg M .scan none (aux.reverse ++ binInc cnt) [] res inp))
      (2 * cnt.length + aux.length + 2) := by
  induction cnt generalizing aux v with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .incCnt v [] aux res inp) =
        some (mkCfg M .restoreCnt none [true] aux res inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
        mkStk_cnt, mkStk_update_cnt]; rfl
    have hrest := run_restoreCnt M aux [true] res none inp
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)
  | cons b bs ih =>
    cases b with
    | false =>
      have hs : (combinedTM M).step (mkCfg M .incCnt v (false :: bs) aux res inp) =
          some (mkCfg M .restoreCnt (some false) (true :: bs) aux res inp) := by
        simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
          mkStk_cnt, mkStk_update_cnt]; rfl
      have hrest := run_restoreCnt M aux (true :: bs) res (some false) inp
      exact evalMono (evalTrans (evalSingle hs) hrest) (by simp [binInc]; omega)
    | true =>
      have hs : (combinedTM M).step (mkCfg M .incCnt v (true :: bs) aux res inp) =
          some (mkCfg M .incCnt (some true) bs (false :: aux) res inp) := by
        simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt, kAux,
          mkStk_cnt, mkStk_aux, mkStk_update_cnt, mkStk_update_aux]; rfl
      have hrest := ih (false :: aux) (some true)
      have hEq : (false :: aux).reverse ++ binInc bs = aux.reverse ++ binInc (true :: bs) := by
        simp [binInc]
      rw [hEq] at hrest
      exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private def run_scan (s : List Bool) (k : ℕ) (rest : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .scan none (encodeNat k) [] []
        (List.map M.inputAlphabet.invFun (delimit (bitEncode s)) ++ rest))
      (some (mkCfg M .logDrop none (encodeNat (k + s.length)) [] [] rest))
      (s.length * (2 * (k + s.length) + 3) + 1) := by
  induction s generalizing k with
  | nil =>
    have hnil : delimit (bitEncode ([] : List Bool)) = [false] := rfl
    have hs : (combinedTM M).step
        (mkCfg M .scan none (encodeNat k) [] []
          (List.map M.inputAlphabet.invFun (delimit (bitEncode ([] : List Bool))) ++ rest)) =
        some (mkCfg M .logDrop none (encodeNat k) [] [] rest) := by
      rw [hnil]
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kIn,
        mkStk_in, mkStk_update_in]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons c t ih =>
    rw [delimit_bitEncode_cons, List.map_append, List.append_assoc]
    have hs : (combinedTM M).step
        (mkCfg M .scan none (encodeNat k) [] []
          (List.map M.inputAlphabet.invFun [true, true, true, c, true, false] ++
            (List.map M.inputAlphabet.invFun (delimit (bitEncode t)) ++ rest))) =
        some (mkCfg M .incCnt none (encodeNat k) [] []
          (List.map M.inputAlphabet.invFun (delimit (bitEncode t)) ++ rest)) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kIn,
        mkStk_in, mkStk_update_in]; rfl
    have hinc := run_incCnt M (encodeNat k) [] [] none
      (List.map M.inputAlphabet.invFun (delimit (bitEncode t)) ++ rest)
    rw [List.reverse_nil, List.nil_append, binInc_encodeNat] at hinc
    have hrest := ih (k + 1)
    have hEq : k + 1 + t.length = k + (c :: t).length := by simp; omega
    rw [hEq] at hrest
    refine evalMono (evalTrans (evalTrans (evalSingle hs) hinc) hrest) ?_
    have hlen : (encodeNat k).length ≤ k := length_encodeNat_le k
    simp only [List.length_cons, List.length_nil]
    nlinarith

private def run_restoreRes (aux cnt res : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .restoreRes v cnt aux res inp)
      (some (mkCfg M .logLoop none cnt [] (aux.reverse ++ res) inp))
      (aux.length + 1) := by
  induction aux generalizing res v with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .restoreRes v cnt [] res inp) =
        some (mkCfg M .logLoop none cnt [] res inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux,
        mkStk_aux, mkStk_update_aux]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons b bs ih =>
    have hs : (combinedTM M).step (mkCfg M .restoreRes v cnt (b :: bs) res inp) =
        some (mkCfg M .restoreRes (some b) cnt bs (b :: res) inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux, kRes,
        mkStk_aux, mkStk_res, mkStk_update_aux, mkStk_update_res]; rfl
    have hrest := ih (b :: res) (some b)
    have hEq : bs.reverse ++ b :: res = (b :: bs).reverse ++ res := by simp
    rw [hEq] at hrest
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private def run_incRes (cnt aux res : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .incRes v cnt aux res inp)
      (some (mkCfg M .logLoop none cnt [] (aux.reverse ++ binInc res) inp))
      (2 * res.length + aux.length + 2) := by
  induction res generalizing aux v with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .incRes v cnt aux [] inp) =
        some (mkCfg M .restoreRes none cnt aux [true] inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kRes,
        mkStk_res, mkStk_update_res]; rfl
    have hrest := run_restoreRes M aux cnt [true] none inp
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp [binInc]; omega)
  | cons b bs ih =>
    cases b with
    | false =>
      have hs : (combinedTM M).step (mkCfg M .incRes v cnt aux (false :: bs) inp) =
          some (mkCfg M .restoreRes (some false) cnt aux (true :: bs) inp) := by
        simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kRes,
          mkStk_res, mkStk_update_res]; rfl
      have hrest := run_restoreRes M aux cnt (true :: bs) (some false) inp
      exact evalMono (evalTrans (evalSingle hs) hrest) (by simp [binInc]; omega)
    | true =>
      have hs : (combinedTM M).step (mkCfg M .incRes v cnt aux (true :: bs) inp) =
          some (mkCfg M .incRes (some true) cnt (false :: aux) bs inp) := by
        simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kRes, kAux,
          mkStk_res, mkStk_aux, mkStk_update_res, mkStk_update_aux]; rfl
      have hrest := ih (false :: aux) (some true)
      have hEq : (false :: aux).reverse ++ binInc bs = aux.reverse ++ binInc (true :: bs) := by
        simp [binInc]
      rw [hEq] at hrest
      exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private def run_logLoop (cnt : List Bool) (k : ℕ) (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .logLoop none cnt [] (encodeNat k) inp)
      (some (mkCfg M .revRes none [] [] (encodeNat (k + cnt.length)) inp))
      (cnt.length * (2 * (k + cnt.length) + 3) + 1) := by
  induction cnt generalizing k with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .logLoop none [] [] (encodeNat k) inp) =
        some (mkCfg M .revRes none [] [] (encodeNat k) inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
        mkStk_cnt, mkStk_update_cnt]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons b bs ih =>
    have hs : (combinedTM M).step (mkCfg M .logLoop none (b :: bs) [] (encodeNat k) inp) =
        some (mkCfg M .incRes none bs [] (encodeNat k) inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
        mkStk_cnt, mkStk_update_cnt]; rfl
    have hinc := run_incRes M bs [] (encodeNat k) none inp
    rw [List.reverse_nil, List.nil_append, binInc_encodeNat] at hinc
    have hrest := ih (k + 1)
    have hEq : k + 1 + bs.length = k + (b :: bs).length := by simp; omega
    rw [hEq] at hrest
    refine evalMono (evalTrans (evalTrans (evalSingle hs) hinc) hrest) ?_
    have hlen : (encodeNat k).length ≤ k := length_encodeNat_le k
    simp only [List.length_cons, List.length_nil]
    nlinarith

private def run_logDrop (n : ℕ) (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .logDrop none (encodeNat n) [] [] inp)
      (some (mkCfg M .revRes none [] [] (encodeNat (Nat.log2 n)) inp))
      (n * (2 * n + 3) + 2) := by
  cases h : encodeNat n with
  | nil =>
    have hlog : Nat.log2 n = 0 := by
      have ht := encodeNat_length_tail n
      rw [h] at ht
      simpa using ht.symm
    have hs : (combinedTM M).step (mkCfg M .logDrop none [] [] [] inp) =
        some (mkCfg M .revRes none [] [] [] inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
        mkStk_cnt, mkStk_update_cnt]; rfl
    rw [hlog, encodeNat_zero]
    exact evalMono (evalSingle hs) (by omega)
  | cons b bs =>
    have hlog : bs.length = Nat.log2 n := by
      have ht := encodeNat_length_tail n
      rw [h] at ht
      simpa using ht
    have hs : (combinedTM M).step (mkCfg M .logDrop none (b :: bs) [] [] inp) =
        some (mkCfg M .logLoop none bs [] [] inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kCnt,
        mkStk_cnt, mkStk_update_cnt]; rfl
    have hloop := run_logLoop M bs 0 inp
    rw [zero_add, hlog] at hloop
    refine evalMono (evalTrans (evalSingle hs) hloop) ?_
    have hle : bs.length ≤ n := by
      have := length_encodeNat_le n
      rw [h, List.length_cons] at this
      omega
    nlinarith

private def run_revRes (res aux : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .revRes v [] aux res inp)
      (some (mkCfg M .writeDelimit none [] (res.reverse ++ aux) []
        (M.inputAlphabet.invFun false :: inp)))
      (res.length + 1) := by
  induction res generalizing aux v with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .revRes v [] aux [] inp) =
        some (mkCfg M .writeDelimit none [] aux [] (M.inputAlphabet.invFun false :: inp)) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kRes, kIn,
        mkStk_res, mkStk_in, mkStk_update_res, mkStk_update_in]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons b bs ih =>
    have hs : (combinedTM M).step (mkCfg M .revRes v [] aux (b :: bs) inp) =
        some (mkCfg M .revRes (some b) [] (b :: aux) bs inp) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kRes, kAux,
        mkStk_res, mkStk_aux, mkStk_update_res, mkStk_update_aux]; rfl
    have hrest := ih (b :: aux) (some b)
    have hEq : bs.reverse ++ b :: aux = (b :: bs).reverse ++ aux := by simp
    rw [hEq] at hrest
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private def embedStk (S : ∀ k, List (M.tm.Γ k)) :
    ∀ k : K' M, List (Γ' M k)
  | Sum.inl _ => []
  | Sum.inr k => S k

private def embedCfg (c : M.tm.Cfg) : (combinedTM M).Cfg where
  l := c.l.map Sum.inr
  var := (none, c.var)
  stk := embedStk M c.stk

private lemma embedCfg_initList (inp : List (M.tm.Γ M.tm.k₀)) :
    embedCfg M (initList M.tm inp) =
      { l := some (Sum.inr M.tm.main), var := (none, M.tm.initialState),
        stk := mkStk M [] [] [] inp } := by
  unfold embedCfg initList
  congr 1
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · by_cases h : k = M.tm.k₀
    · subst h; simp [embedStk, mkStk]
    · simp [embedStk, mkStk, h]

private lemma embedCfg_haltList (out : List (M.tm.Γ M.tm.k₁)) :
    embedCfg M (haltList M.tm out) = haltList (combinedTM M) out := by
  unfold embedCfg haltList
  congr 1
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · by_cases h : k = M.tm.k₁
    · subst h; simp [embedStk, combinedTM]
    · simp [embedStk, combinedTM, h]

private def run_writeDelimit (bits : List Bool) (v : Option Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M .writeDelimit v [] bits [] inp)
      (some (embedCfg M (initList M.tm
        (List.map M.inputAlphabet.invFun (bits.reverse.flatMap fun b => [true, b]) ++ inp))))
      (bits.length + 1) := by
  induction bits generalizing v inp with
  | nil =>
    have hs : (combinedTM M).step (mkCfg M .writeDelimit v [] [] [] inp) =
        some (embedCfg M (initList M.tm inp)) := by
      rw [embedCfg_initList]
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux,
        mkStk_aux, mkStk_update_aux]; rfl
    exact evalMono (evalSingle hs) (by simp)
  | cons b bs ih =>
    have hs : (combinedTM M).step (mkCfg M .writeDelimit v [] (b :: bs) [] inp) =
        some (mkCfg M .writeDelimit (some b) [] bs []
          (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun b :: inp)) := by
      simp [FinTM2.step, TM2.step, combinedTM, preProg, TM2.stepAux, mkCfg, kAux, kIn,
        mkStk_aux, mkStk_in, mkStk_update_aux, mkStk_update_in]; rfl
    have hrest := ih (some b) (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun b :: inp)
    have hEq :
        List.map M.inputAlphabet.invFun (bs.reverse.flatMap fun x => [true, x]) ++
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun b :: inp =
        List.map M.inputAlphabet.invFun ((b :: bs).reverse.flatMap fun x => [true, x]) ++ inp := by
      simp [List.reverse_cons, List.flatMap_append]
    rw [hEq] at hrest
    exact evalMono (evalTrans (evalSingle hs) hrest) (by simp; omega)

private lemma embedStk_update [DecidableEq (K' M)] (S : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (l : List (M.tm.Γ k)) :
    Function.update (embedStk M S) (Sum.inr k) l = embedStk M (Function.update S k l) := by
  funext x
  rcases x with i | j
  · exact Function.update_of_ne (by simp) _ _
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      change l = Function.update S j l j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      change S j = Function.update S k l j
      rw [Function.update_of_ne h]

private lemma stepAux_liftStmt [DecidableEq (K' M)] (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (liftStmt M q) (none, v) (embedStk M S) =
      embedCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    change TM2.stepAux (liftStmt M q) (none, v) (Function.update (embedStk M S) (Sum.inr k) (f v :: S k)) = _
    rw [embedStk_update]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    change TM2.stepAux (liftStmt M q) (none, f v (S k).head?) (Function.update (embedStk M S) (Sum.inr k) (S k).tail) = _
    rw [embedStk_update]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q1 q2 ih1 ih2 =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f => rfl
  | halt => rfl

private lemma step_embedCfg (c : M.tm.Cfg) :
    (combinedTM M).step (embedCfg M c) = (M.tm.step c).map (embedCfg M) := by
  rcases c with ⟨l, var, stk⟩
  cases l with
  | none => rfl
  | some l =>
    exact congrArg some (stepAux_liftStmt M (M.tm.m l) var stk)

private lemma iterate_step_embedCfg (n : ℕ) (o : Option M.tm.Cfg) :
    (flip bind (combinedTM M).step)^[n] (o.map (embedCfg M)) =
      ((flip bind M.tm.step)^[n] o).map (embedCfg M) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases o with
    | none =>
      exact ih none
    | some c =>
      have h1 : flip bind (combinedTM M).step (some (embedCfg M c)) =
          (flip bind M.tm.step (some c)).map (embedCfg M) := step_embedCfg M c
      rw [Option.map_some, h1]
      exact ih (flip bind M.tm.step (some c))

private def evalsToInTime_embedCfg {c c' : M.tm.Cfg} {t : ℕ}
    (h : EvalsToInTime M.tm.step c (some c') t) :
    EvalsToInTime (combinedTM M).step (embedCfg M c) (some (embedCfg M c')) t :=
  ⟨⟨h.steps, by
    have := iterate_step_embedCfg M h.steps (some c)
    rw [h.evals_in_steps] at this
    simpa using this⟩, h.steps_le_m⟩

private noncomputable def polyBound : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 6 + M.time

private noncomputable def combinedComputable :
    TM2ComputableInPolyTime
      (bitEncode : List Bool × ℕ × ℕ → List Bool) bitEncode
      (fun x : List Bool × ℕ × ℕ => b (Nat.log2 x.1.length, x.2.1, x.2.2)) where
  tm := combinedTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := polyBound M
  outputsFun := fun ⟨s, u, v⟩ => by
    unfold TM2OutputsInTime
    set rest := List.map M.inputAlphabet.invFun (bitEncode (u, v)) with hrest_def
    have hinp : List.map M.inputAlphabet.invFun (bitEncode (s, u, v)) =
        List.map M.inputAlphabet.invFun (delimit (bitEncode s)) ++ rest := by
      change List.map M.inputAlphabet.invFun (delimit (bitEncode s) ++ bitEncode (u, v)) = _
      rw [List.map_append]
    have hinit : initList (combinedTM M) (List.map M.inputAlphabet.invFun (bitEncode (s, u, v))) =
        mkCfg M .scan none [] [] [] (List.map M.inputAlphabet.invFun (delimit (bitEncode s)) ++ rest) := by
      rw [mkStk_initList M]
      exact congrArg (initList (combinedTM M)) hinp
    change EvalsToInTime (combinedTM M).step
      (initList (combinedTM M) (List.map M.inputAlphabet.invFun (bitEncode (s, u, v))))
      (some (haltList (combinedTM M) (List.map M.outputAlphabet.invFun (bitEncode (b (Nat.log2 s.length, u, v))))))
      ((polyBound M).eval (bitEncode (s, u, v)).length)
    rw [hinit]
    have h1 := run_scan M s 0 rest
    rw [zero_add] at h1
    have h2 := run_logDrop M s.length rest
    have h3 := run_revRes M (encodeNat (Nat.log2 s.length)) [] none rest
    rw [List.append_nil] at h3
    have h4 := run_writeDelimit M (encodeNat (Nat.log2 s.length)).reverse none
      (M.inputAlphabet.invFun false :: rest)
    rw [List.reverse_reverse] at h4
    have hdel :
        List.map M.inputAlphabet.invFun ((encodeNat (Nat.log2 s.length)).flatMap fun x => [true, x]) ++
          M.inputAlphabet.invFun false :: rest =
        List.map M.inputAlphabet.invFun (bitEncode (Nat.log2 s.length, u, v)) := by
      change _ = List.map M.inputAlphabet.invFun (delimit (encodeNat (Nat.log2 s.length)) ++ bitEncode (u, v))
      have hd : delimit (encodeNat (Nat.log2 s.length)) =
          ((encodeNat (Nat.log2 s.length)).flatMap fun x => [true, x]) ++ [false] := by
        simpa [delimit] using delimit_append (encodeNat (Nat.log2 s.length)) []
      rw [hd, List.append_assoc, List.map_append, List.map_append]
      rfl
    rw [hdel] at h4
    have h5 := evalsToInTime_embedCfg M (M.outputsFun (Nat.log2 s.length, u, v))
    rw [embedCfg_haltList] at h5
    have hall :=
      evalTrans
        (evalTrans
          (evalTrans
            (evalTrans h1 h2) h3) h4) h5
    refine evalMono hall ?_
    set L := (bitEncode (s, u, v)).length with hL_def
    have hsL : s.length ≤ L := by
      change s.length ≤ (delimit (bitEncode s) ++ bitEncode (u, v)).length
      simp only [List.length_append, length_delimit, length_bitEncode_listBool]
      omega
    have hlogL : (encodeNat (Nat.log2 s.length)).length ≤ L := by
      have ha := length_encodeNat_le (Nat.log2 s.length)
      have hb := Nat.log2_le_self s.length
      omega
    have htime : M.time.eval (bitEncode (Nat.log2 s.length, u, v)).length ≤ M.time.eval L :=
      eval_mono_nat M.time (length_bitEncode_log2_le s (u, v))
    simp only [polyBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, List.length_reverse]
    nlinarith

end Machine

end OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1.H1 := by
  rintro b ⟨M⟩
  exact ⟨OMA.P_Erdos78_erdos_78_R1_H1_R1_H1_R1_H1.combinedComputable M⟩
