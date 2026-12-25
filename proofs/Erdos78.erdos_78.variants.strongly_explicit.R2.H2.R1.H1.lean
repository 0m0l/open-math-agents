import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1

/-! Dyadic padding by a two-pass stack machine followed by the original program. -/
open ComplexityTheory Turing TM2 Computability BitstringEncoding Polynomial
namespace DyadicPad

lemma width (p : PosNum) : ∃ k : ℕ, (encodePosNum p).length = k + 1 ∧
    2 ^ k ≤ (p : ℕ) ∧ (p : ℕ) < 2 ^ (k + 1) := by
  induction p with
  | one => exact ⟨0, by decide⟩
  | bit0 p ih | bit1 p ih =>
    obtain ⟨k,h,a,b⟩ := ih
    refine ⟨k+1, by simp [encodePosNum,h], ?_⟩
    rw [pow_succ _ (k+1), pow_succ]
    rw [pow_succ] at b
    simp only [PosNum.cast_bit0, PosNum.cast_bit1]
    omega

lemma bits (n : ℕ) : Nat.log 2 n + 1 = max (encodeNat n).length 1 := by
  rw [← Num.to_of_nat n]
  unfold encodeNat
  rw [Num.of_to_nat]
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    obtain ⟨k,h,a,b⟩ := width p
    change Nat.log 2 (p : ℕ) + 1 = max (encodePosNum p).length 1
    rw [Nat.log_eq_of_pow_le_of_lt_pow a b,h,max_eq_left (by omega)]

lemma power (k : ℕ) : encodeNat (2^k) = List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨p,h⟩ : ∃ p : PosNum, (p : ℕ) = 2^k := by
      have e := Num.to_of_nat (2^k)
      generalize ((2^k : ℕ) : Num) = z at e
      cases z with
      | zero => exact False.elim ((Nat.ne_of_gt (by positivity : 0 < (2:ℕ)^k)) e.symm)
      | pos p => exact ⟨p,e⟩
    rw [pow_succ, mul_two, ← h, ← PosNum.cast_bit0]
    rw [← h] at ih
    unfold encodeNat at *
    rw [PosNum.of_to_nat] at ih ⊢
    change false :: encodeNum (.pos p) = _
    rw [ih,List.replicate_succ]; rfl

variable (t : FinTM2)

abbrev alph : Option t.K → Type
  | none => Unit
  | some k => t.Γ k

abbrev Code := Stmt (alph t) (Bool ⊕ t.Λ) (t.σ × Bool)

def liftCode : Stmt t.Γ t.Λ t.σ → Code t
  | .push k f q => .push (some k) (fun v => f v.1) (liftCode q)
  | .pop k f q => .pop (some k) (fun v b => (f v.1 b,false)) (liftCode q)
  | .peek k f q => .peek (some k) (fun v b => (f v.1 b,false)) (liftCode q)
  | .load f q => .load (fun v => (f v.1,false)) (liftCode q)
  | .branch f q r => .branch (fun v => f v.1) (liftCode q) (liftCode r)
  | .goto f => .goto (fun v => .inr (f v.1))
  | .halt => .halt

def extStk (s : ∀ k, List (t.Γ k)) (u : List Unit) : ∀ k, List (alph t k)
  | none => u
  | some k => s k

lemma upd (s : ∀ k, List (t.Γ k)) (u : List Unit) (k : t.K) (l : List (t.Γ k)) :
    Function.update (extStk t s u) (some k) l =
      extStk t (Function.update s k l) u := by
  funext i
  cases i with
  | none => simp [Function.update,extStk]
  | some j =>
    by_cases h : j = k
    · subst j; simp [Function.update,extStk]
    · simp [Function.update,extStk,h]

def embed (c : Cfg t.Γ t.Λ t.σ) : Cfg (alph t) (Bool ⊕ t.Λ) (t.σ × Bool) :=
  ⟨c.l.map Sum.inr,(c.var,false),extStk t c.stk []⟩

lemma simAux (q : Stmt t.Γ t.Λ t.σ) (v : t.σ) (s : ∀ k, List (t.Γ k)) :
    stepAux (liftCode t q) (v,false) (extStk t s []) = embed t (stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r a b => cases h : f v <;> simp [liftCode,h,a,b]
  | goto | halt => rfl
  | push k f q ih =>
    simp only [liftCode, stepAux]
    erw [upd]; exact ih _ _
  | pop k f q ih =>
    simp only [liftCode, stepAux]
    erw [upd]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _

variable (e : t.Γ t.k₀ ≃ Bool)

def prog : Bool ⊕ t.Λ → Code t
  | .inr l => liftCode t (t.m l)
  | .inl false =>
    .pop (some t.k₀) (fun v b => (v.1,(b.map e).getD false)) <|
    .branch Prod.snd
      (.pop (some t.k₀) (fun v _ => (v.1,false)) <|
       .push none (fun _ => ()) (.goto (fun _ => .inl false)))
      (.push (some t.k₀) (fun _ => e.symm false) <|
       .push (some t.k₀) (fun _ => e.symm true) <|
       .push (some t.k₀) (fun _ => e.symm true) <|
       .peek none (fun v b => (v.1,b.isSome)) <|
       .branch Prod.snd
         (.load (fun v => (v.1,false)) (.goto (fun _ => .inl true)))
         (.push none (fun _ => ()) (.goto (fun _ => .inl true))))
  | .inl true =>
    .pop none (fun v b => (v.1,b.isSome)) <|
    .branch Prod.snd
      (.push (some t.k₀) (fun _ => e.symm false) <|
       .push (some t.k₀) (fun _ => e.symm true) <|
       .load (fun v => (v.1,false)) (.goto (fun _ => .inl true)))
      (.goto (fun _ => .inr t.main))

def machine : FinTM2 where
  K := Option t.K
  k₀ := some t.k₀
  k₁ := some t.k₁
  Γ := alph t
  Λ := Bool ⊕ t.Λ
  main := .inl false
  σ := t.σ × Bool
  initialState := (t.initialState,false)
  kFin := by letI := t.kFin; infer_instance
  ΛFin := by letI := t.ΛFin; infer_instance
  σFin := by letI := t.σFin; infer_instance
  Γk₀Fin := t.Γk₀Fin
  m := prog t e

lemma auxUpd (s : ∀ k, List (t.Γ k)) (u w : List Unit) :
    Function.update (extStk t s u) none w = extStk t s w := by
  funext i
  cases i <;> rfl

def inp (l : List (t.Γ t.k₀)) := (initList t l).stk

lemma getInp (l : List (t.Γ t.k₀)) : inp t l t.k₀ = l := by
  simp [inp,initList]

lemma setInp (l w : List (t.Γ t.k₀)) :
    Function.update (inp t l) t.k₀ w = inp t w := by
  funext i
  by_cases h : i = t.k₀
  · subst i; rw [Function.update_self,getInp]
  · simp [Function.update,inp,initList,h]

def stage (b : Bool) (l : List Bool) (n : ℕ) : Cfg (alph t) (Bool ⊕ t.Λ) (t.σ × Bool) :=
  ⟨some (.inl b),(t.initialState,false),
    extStk t (inp t (l.map e.symm)) (List.replicate n ())⟩

lemma consume (b : Bool) (l : List Bool) (n : ℕ) :
    step (prog t e) (stage t e false (true::b::l) n) =
      some (stage t e false l (n+1)) := by
  simp [stage,prog,step,stepAux,extStk,getInp,upd,setInp,auxUpd,List.replicate_succ]

lemma switch (l : List Bool) (n : ℕ) :
    step (prog t e) (stage t e false (false::l) n) =
      some (stage t e true (true::true::false::l) (max n 1)) := by
  cases n <;>
    simp [stage,prog,step,stepAux,extStk,getInp,upd,setInp,auxUpd,List.replicate_succ]

lemma writeBit (l : List Bool) (n : ℕ) :
    step (prog t e) (stage t e true l (n+1)) =
      some (stage t e true (true::false::l) n) := by
  simp [stage,prog,step,stepAux,extStk,getInp,upd,setInp,auxUpd,List.replicate_succ]

lemma finish (l : List Bool) :
    step (prog t e) (stage t e true l 0) =
      some (embed t (initList t (l.map e.symm))) := by
  simp [stage,prog,step,stepAux,extStk,auxUpd,embed,inp,initList]

lemma start (l : List Bool) :
    initList (machine t e) (l.map e.symm) = stage t e false l 0 := by
  unfold initList stage
  congr 1
  funext i
  cases i with
  | none => rfl
  | some k =>
    by_cases h : k = t.k₀
    · subst k; simp [machine,initList,extStk,inp]; rfl
    · simp [machine,initList,extStk,inp,h]

lemma stop (l : List (t.Γ t.k₁)) :
    embed t (haltList t l) = haltList (machine t e) l := by
  unfold embed haltList
  congr 1
  funext i
  cases i with
  | none => rfl
  | some k =>
    by_cases h : k = t.k₁
    · subst k; simp [machine,extStk]; rfl
    · simp [machine,extStk,h]

abbrev advance {α : Type} (f : α → Option α) (x : Option α) := x.bind f

lemma simulate (n : ℕ) (c : Option t.Cfg) :
    (advance (step (prog t e)))^[n] (c.map (embed t)) =
    ((advance t.step)^[n] c).map (embed t) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have h : advance (step (prog t e)) (c.map (embed t)) =
        (advance t.step c).map (embed t) := by
      rcases c with _ | ⟨_ | l,v,s⟩
      · rfl
      · rfl
      · exact congrArg some (simAux t (t.m l) v s)
    rw [h,ih]

abbrev run := advance (step (prog t e))

lemma scan (l r : List Bool) (n : ℕ) :
    (run t e)^[l.length] (some (stage t e false (delimit l ++ r) n)) =
      some (stage t e false (false::r) (n+l.length)) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have h : run t e (some (stage t e false (delimit (b::l) ++ r) n)) =
        some (stage t e false (delimit l ++ r) (n+1)) :=
      consume t e b (delimit l ++ r) n
    rw [h,ih,show n+1+l.length = n+(l.length+1) by omega]

lemma writeAll (rest : List Bool) (n : ℕ) (l : List Bool) :
    (run t e)^[n] (some (stage t e true (delimit l ++ rest) n)) =
      some (stage t e true (delimit (List.replicate n false ++ l) ++ rest) 0) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h : run t e (some (stage t e true (delimit l ++ rest) (n+1))) =
        some (stage t e true (delimit (false::l) ++ rest) n) :=
      writeBit t e _ n
    rw [h,ih,List.replicate_succ',List.append_assoc]
    rfl

def pack (l r : List Bool) := delimit l ++ r

lemma prep (l r : List Bool) :
    (run t e)^[1 + (max l.length 1 + (1 + l.length))]
      (some (initList (machine t e) ((pack l r).map e.symm))) =
    some (embed t (initList t ((pack (List.replicate (max l.length 1) false ++ [true]) r).map e.symm))) := by
  unfold pack
  rw [start,Function.iterate_add_apply,Function.iterate_add_apply,
    Function.iterate_add_apply,scan,Nat.zero_add,Function.iterate_one]
  have h : run t e (some (stage t e false (false::r) l.length)) =
      some (stage t e true (delimit [true] ++ r) (max l.length 1)) :=
    switch t e r l.length
  rw [h,writeAll]
  exact finish t e _

lemma monoEval (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end DyadicPad

open DyadicPad

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1.H1 := by
  rintro a ⟨M⟩
  refine ⟨{ tm := machine M.tm M.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            time := M.time.comp (X + C 4) + (X + C 3)
            outputsFun := ?_ }⟩
  intro x
  let l := encodeNat x.1
  let r := bitEncode x.2
  let y : ℕ × ℕ × ℕ := (2 ^ (Nat.log 2 x.1 + 1), x.2)
  let d := List.replicate (max l.length 1) false ++ [true]
  have hy : bitEncode y = pack d r := by
    change pack (encodeNat (2 ^ (Nat.log 2 x.1 + 1))) r = _
    rw [power,bits]
  let h := M.outputsFun y
  refine { steps := h.steps + (1 + (max l.length 1 + (1 + l.length)))
           evals_in_steps := ?_
           steps_le_m := ?_ }
  · change (run M.tm M.inputAlphabet)^[h.steps + (1 + (max l.length 1 + (1 + l.length)))]
      (some (initList (machine M.tm M.inputAlphabet) ((pack l r).map M.inputAlphabet.symm))) =
        some (haltList (machine M.tm M.inputAlphabet) ((bitEncode (a y)).map M.outputAlphabet.symm))
    rw [Function.iterate_add_apply,prep,← hy]
    have hs := simulate M.tm M.inputAlphabet h.steps
      (some (initList M.tm ((bitEncode y).map M.inputAlphabet.symm)))
    refine hs.trans ?_
    have he : (advance M.tm.step)^[h.steps]
        (some (initList M.tm ((bitEncode y).map M.inputAlphabet.symm))) =
        some (haltList M.tm ((bitEncode (a y)).map M.outputAlphabet.symm)) := h.evals_in_steps
    rw [he]
    exact congrArg some (stop M.tm M.inputAlphabet ((bitEncode (a y)).map M.outputAlphabet.symm))
  · change _ ≤ Polynomial.eval (pack l r).length _
    rw [eval_add,eval_comp,eval_add,eval_X,eval_C,eval_add,eval_X,eval_C]
    refine Nat.add_le_add (h.steps_le_m.trans (monoEval M.time ?_)) ?_
    · change (bitEncode y).length ≤ _
      rw [hy]
      simp [pack,d]
      <;> omega
    · simp [pack]
      <;> omega
