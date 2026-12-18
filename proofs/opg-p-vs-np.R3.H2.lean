import OMAReductions.R_opg_p_vs_np_R3

-- Credit: @longvvy

open Turing Turing.TM2 Turing.TM2.Stmt Computability OMA.S_opg_p_vs_np
namespace PaddedVerifier

/- The four extra stacks store the unprocessed input, the reversed prefix,
one token for each padding bit, and the reversed certificate. The original
machine starts only after these four stacks have been emptied. -/
inductive Tape
  | src | pre | tokens | cert
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.src, .pre, .tokens, .cert}, by intro k; cases k <;> simp⟩

inductive Phase
  | parse | padding | check | writeCert | writePre | dropSrc | dropCert | reject
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.parse, .padding, .check, .writeCert, .writePre, .dropSrc, .dropCert, .reject},
    by intro k; cases k <;> simp⟩

variable (B : TM2ComputableAux Bool Bool)

abbrev alphabet : Tape ⊕ B.tm.K → Type
  | .inl _ => Bool
  | .inr k => B.tm.Γ k

abbrev Code := Stmt (alphabet B) (Phase ⊕ B.tm.Λ) (Bool × B.tm.σ)
abbrev Config := Cfg (alphabet B) (Phase ⊕ B.tm.Λ) (Bool × B.tm.σ)
abbrev Store := ∀ k, List (B.tm.Γ k)

/-- Renaming the original instructions into the right summands costs no steps. -/
def liftCode : Stmt B.tm.Γ B.tm.Λ B.tm.σ → Code B
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftCode q)
  | .pop k f q => .pop (.inr k) (fun v b => (false, f v.2 b)) (liftCode q)
  | .peek k f q => .peek (.inr k) (fun v b => (false, f v.2 b)) (liftCode q)
  | .load f q => .load (fun v => (false, f v.2)) (liftCode q)
  | .branch f q r => .branch (fun v => f v.2) (liftCode q) (liftCode r)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

def jump (l : Phase) : Code B :=
  .load (fun v => (false, v.2)) (.goto fun _ => .inl l)

def readBit (k : Tape) (q : Code B) : Code B :=
  .pop (.inl k) (fun v b => (b.getD false, v.2)) q

def more (k : Tape) (yes no : Code B) : Code B :=
  .peek (.inl k) (fun v b => (b.isSome, v.2)) (.branch Prod.fst yes no)

def putBit (f : Bool → Bool) (q : Code B) : Code B :=
  .push (.inr B.tm.k₀) (fun v => B.inputAlphabet.symm (f v.1)) q

/-- In the outer encoding each bit is preceded by true. Thus the inner
pair true,b is read as true,true,true,b, and the delimiter as true,false. -/
def front : Phase → Code B
  | .parse =>
    readBit B .src (.branch Prod.fst
      (readBit B .src (.branch Prod.fst
        (readBit B .src (.branch Prod.fst
          (readBit B .src (.push (.inl .pre) Prod.fst (jump B .parse)))
          (jump B .check)))
        (jump B .padding)))
      (jump B .check))
  | .padding =>
    readBit B .src (.branch Prod.fst
      (readBit B .src (.push (.inl .tokens) (fun _ => true) (jump B .padding)))
      (jump B .check))
  | .check =>
    more B .src
      (more B .tokens
        (readBit B .tokens (readBit B .src (.push (.inl .cert) Prod.fst (jump B .check))))
        (jump B .dropSrc))
      (more B .tokens (readBit B .tokens (jump B .check)) (jump B .writeCert))
  | .writeCert =>
    more B .cert
      (readBit B .cert (putBit B id (jump B .writeCert)))
      (putBit B (fun _ => false) (jump B .writePre))
  | .writePre =>
    more B .pre
      (readBit B .pre (putBit B id (putBit B (fun _ => true) (jump B .writePre))))
      (.load (fun v => (false, v.2)) (.goto fun _ => .inr B.tm.main))
  | .dropSrc =>
    more B .src (readBit B .src (jump B .dropSrc)) (jump B .dropCert)
  | .dropCert =>
    more B .cert (readBit B .cert (jump B .dropCert)) (jump B .reject)
  | .reject =>
    more B .pre (readBit B .pre (jump B .reject))
      (.load (fun v => (false, v.2))
        (.push (.inr B.tm.k₁) (fun _ => B.outputAlphabet.symm false) .halt))

def program : Phase ⊕ B.tm.Λ → Code B
  | .inl l => front B l
  | .inr l => liftCode B (B.tm.m l)

def machine : FinTM2 :=
  letI := B.tm.kFin
  letI := B.tm.ΛFin
  letI := B.tm.σFin
  { K := Tape ⊕ B.tm.K
    k₀ := .inl .src
    k₁ := .inr B.tm.k₁
    Γ := alphabet B
    Λ := Phase ⊕ B.tm.Λ
    main := .inl .parse
    σ := Bool × B.tm.σ
    initialState := (false, B.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := program B }

def wrapper : TM2ComputableAux Bool Bool :=
  ⟨machine B, Equiv.refl Bool, B.outputAlphabet⟩

@[simp] def mix (s x p w : List Bool) (S : Store B) : ∀ k, List (alphabet B k)
  | .inl .src => s
  | .inl .pre => x
  | .inl .tokens => p
  | .inl .cert => w
  | .inr k => S k

def blank : Store B := fun _ => []

def cfg (l : Phase) (s x p w : List Bool) (S : Store B) : Config B :=
  ⟨some (.inl l), (false, B.tm.initialState), mix B s x p w S⟩

def Runs (a b : Config B) (n : ℕ) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (TM2.step (program B)) a (some b) n)

variable {B}

theorem Runs.mono {a b : Config B} {m n : ℕ} (h : Runs B a b m) (hm : m ≤ n) :
    Runs B a b n := by
  obtain ⟨t⟩ := h
  exact ⟨t.toEvalsTo, t.steps_le_m.trans hm⟩

theorem Runs.seq {a b c : Config B} {m n : ℕ} (h : Runs B a b m) (g : Runs B b c n) :
    Runs B a c (m + n) := by
  obtain ⟨t⟩ := h
  obtain ⟨u⟩ := g
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ t u⟩

theorem once {a b : Config B} (h : TM2.step (program B) a = some b) :
    Runs B a b 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

variable (B)

@[simp] theorem mix_src (s x p w : List Bool) (S : Store B) (v : List Bool) :
    Function.update (mix B s x p w S) (.inl .src) v = mix B v x p w S := by
  funext k
  match k with
  | .inl i => cases i <;> rfl
  | .inr i => rfl

@[simp] theorem mix_pre (s x p w : List Bool) (S : Store B) (v : List Bool) :
    Function.update (mix B s x p w S) (.inl .pre) v = mix B s v p w S := by
  funext k
  match k with
  | .inl i => cases i <;> rfl
  | .inr i => rfl

@[simp] theorem mix_tokens (s x p w : List Bool) (S : Store B) (v : List Bool) :
    Function.update (mix B s x p w S) (.inl .tokens) v = mix B s x v w S := by
  funext k
  match k with
  | .inl i => cases i <;> rfl
  | .inr i => rfl

@[simp] theorem mix_cert (s x p w : List Bool) (S : Store B) (v : List Bool) :
    Function.update (mix B s x p w S) (.inl .cert) v = mix B s x p v S := by
  funext k
  match k with
  | .inl i => cases i <;> rfl
  | .inr i => rfl

@[simp] theorem mix_old (s x p w : List Bool) (S : Store B) (k : B.tm.K)
    (v : List (B.tm.Γ k)) :
    Function.update (mix B s x p w S) (.inr k) v = mix B s x p w (Function.update S k v) := by
  funext i
  match i with
  | .inl j => cases j <;> rfl
  | .inr j =>
    by_cases h : j = k
    · subst j; simp [mix, Function.update]
    · simp [mix, Function.update, h]



def embed (c : Cfg B.tm.Γ B.tm.Λ B.tm.σ) : Config B :=
  ⟨c.l.map Sum.inr, (false, c.var), mix B [] [] [] [] c.stk⟩

theorem lift_aux (q : Stmt B.tm.Γ B.tm.Λ B.tm.σ) (v : B.tm.σ) (S : Store B) :
    stepAux (liftCode B q) (false, v) (mix B [] [] [] [] S) =
      embed B (stepAux q v S) := by
  induction q generalizing v S with
  | branch f q r hq hr => cases h : f v <;> simp [liftCode, h, hq, hr]
  | goto | halt => rfl
  | _ => simp [liftCode, *]

theorem lift_step (c : Option (Cfg B.tm.Γ B.tm.Λ B.tm.σ)) :
    (c.bind (TM2.step B.tm.m)).map (embed B) =
      (c.map (embed B)).bind (TM2.step (program B)) := by
  rcases c with _ | ⟨_ | l, v, S⟩
  · rfl
  · rfl
  · exact congrArg some (lift_aux B (B.tm.m l) v S).symm

/-- Every old transition, including the last one, is simulated in one step. -/
theorem simulate {a b : Cfg B.tm.Γ B.tm.Λ B.tm.σ} {n : ℕ}
    (t : StateTransition.EvalsToInTime (TM2.step B.tm.m) a (some b) n) :
    Runs B (embed B a) (embed B b) n := by
  have commute : Function.Semiconj (Option.map (embed B))
      (flip bind (TM2.step B.tm.m)) (flip bind (TM2.step (program B))) := lift_step B
  refine ⟨⟨t.steps, ?_⟩, t.steps_le_m⟩
  exact ((commute.iterate_right t.steps) (some a)).symm.trans
    (congrArg (Option.map (embed B)) t.evals_in_steps)

def seed (z : List Bool) : Store B :=
  Function.update (blank B) B.tm.k₀ (z.map B.inputAlphabet.symm)

def start (z : List Bool) : Config B :=
  ⟨some (.inr B.tm.main), (false, B.tm.initialState), mix B [] [] [] [] (seed B z)⟩

def outStore (b : Bool) : Store B :=
  Function.update (blank B) B.tm.k₁ [B.outputAlphabet.symm b]

def done (b : Bool) : Config B :=
  ⟨none, (false, B.tm.initialState), mix B [] [] [] [] (outStore B b)⟩

theorem embed_init (z : List Bool) :
    embed B (initList B.tm (z.map B.inputAlphabet.invFun)) = start B z := by
  have h : (initList B.tm (z.map B.inputAlphabet.invFun) :
      Cfg B.tm.Γ B.tm.Λ B.tm.σ).stk = seed B z := by
    funext k
    by_cases hk : k = B.tm.k₀
    · subst k; simp [seed, initList]
    · simp [seed, initList, hk, blank]
  simp only [embed, h, start]
  rfl

theorem embed_halt (b : Bool) :
    embed B (haltList B.tm ((encodeBool b).map B.outputAlphabet.invFun)) = done B b := by
  have h : (haltList B.tm ((encodeBool b).map B.outputAlphabet.invFun) :
      Cfg B.tm.Γ B.tm.Λ B.tm.σ).stk = outStore B b := by
    funext k
    by_cases hk : k = B.tm.k₁
    · subst k; simp [outStore, haltList, encodeBool]
    · simp [outStore, haltList, hk, blank]
  simp only [embed, h, done]
  rfl

theorem simulate_verifier {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x w : List Bool) :
    Runs c.toTM2ComputableAux (start c.toTM2ComputableAux (encodeBitPair (x,w)))
      (done c.toTM2ComputableAux (R (x,w))) (c.time.eval (encodeBitPair (x,w)).length) := by
  rw [← embed_init, ← embed_halt]
  exact simulate _ (c.outputsFun (x,w))


/-- On a missing delimiter use all complete pairs and zero padding.
This makes the verifier total even off the range of the padding map. -/
def splitInput : List Bool → List Bool × ℕ
  | [] => ([], 0)
  | false :: p => ([], p.length)
  | [true] => ([], 0)
  | true :: b :: t => (b :: (splitInput t).1, (splitInput t).2)

theorem split_code (x p : List Bool) :
    splitInput (encodeBitsWithEnd x ++ p) = (x, p.length) := by
  induction x with
  | nil => rfl
  | cons b t ih => simp [encodeBitsWithEnd, splitInput, ih]

theorem split_bound (y : List Bool) :
    (splitInput y).1.length + (splitInput y).2 ≤ y.length := by
  induction y using splitInput.induct <;> simp [splitInput]
  omega

theorem count_pad (p s x : List Bool) (n : ℕ) :
    Runs B (cfg B .padding (encodeBitsWithEnd p ++ s) x (List.replicate n true) [] (blank B))
      (cfg B .check s x (List.replicate (p.length + n) true) [] (blank B)) (p.length + 1) := by
  induction p generalizing n with
  | nil =>
    simp only [List.length_nil, zero_add]
    apply once
    simp [cfg, program, front, readBit, jump, encodeBitsWithEnd]
  | cons b p ih =>
    have h : Runs B
        (cfg B .padding (encodeBitsWithEnd (b :: p) ++ s) x (List.replicate n true) [] (blank B))
        (cfg B .padding (encodeBitsWithEnd p ++ s) x (List.replicate (n+1) true) [] (blank B)) 1 := by
      apply once
      simp [cfg, program, front, readBit, jump, encodeBitsWithEnd, List.replicate_succ]
    rw [List.length_cons, show p.length + 1 + n = p.length + (n+1) by omega]
    exact (h.seq (ih (n+1))).mono (by omega)

theorem parse (y s x : List Bool) :
    Runs B (cfg B .parse (encodeBitsWithEnd y ++ s) x [] [] (blank B))
      (cfg B .check s ((splitInput y).1.reverse ++ x)
        (List.replicate (splitInput y).2 true) [] (blank B)) (y.length + 2) := by
  induction y using splitInput.induct generalizing x with
  | case1 =>
    refine Runs.mono (m := 1) (once ?_) (by simp)
    simp [cfg, program, front, readBit, jump, encodeBitsWithEnd, splitInput]
  | case2 p =>
    have h : Runs B (cfg B .parse (encodeBitsWithEnd (false :: p) ++ s) x [] [] (blank B))
        (cfg B .padding (encodeBitsWithEnd p ++ s) x [] [] (blank B)) 1 := by
      apply once
      simp [cfg, program, front, readBit, jump, encodeBitsWithEnd]
    simpa [splitInput] using
      (h.seq (count_pad B p s x 0)).mono (n := (false :: p).length + 2)
        (by simp only [List.length_cons]; omega)
  | case3 =>
    refine Runs.mono (m := 1) (once ?_) (by simp)
    simp [cfg, program, front, readBit, jump, encodeBitsWithEnd, splitInput]
  | case4 b t ih =>
    have h : Runs B (cfg B .parse (encodeBitsWithEnd (true :: b :: t) ++ s) x [] [] (blank B))
        (cfg B .parse (encodeBitsWithEnd t ++ s) (b :: x) [] [] (blank B)) 1 := by
      apply once
      simp [cfg, program, front, readBit, jump, encodeBitsWithEnd]
    simp only [splitInput, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact (h.seq (ih (b :: x))).mono (by omega)


theorem seed_nil : seed B [] = blank B := by
  funext k
  by_cases hk : k = B.tm.k₀
  · subst k; simp [seed, blank]
  · simp [seed, hk]

def pairs (x : List Bool) : List Bool := x.flatMap fun b => [true, b]

theorem end_bit (x : List Bool) :
    pairs x ++ [false] = encodeBitsWithEnd x := by
  unfold pairs
  induction x with
  | nil => rfl
  | cons a x ih => simp [encodeBitsWithEnd, ih]

/-- Pop the prefix in reverse order. A pair is written data bit first
so its leading true will be on top. -/
theorem write_pre (x z : List Bool) :
    Runs B (cfg B .writePre [] x [] [] (seed B z))
      (start B (pairs x.reverse ++ z)) (x.length + 1) := by
  induction x generalizing z with
  | nil =>
    apply once
    simp [cfg, program, front, more, start, pairs]
  | cons b x ih =>
    have h : Runs B (cfg B .writePre [] (b :: x) [] [] (seed B z))
        (cfg B .writePre [] x [] [] (seed B (true :: b :: z))) 1 := by
      apply once
      simp [cfg, program, front, more, readBit, jump, putBit, seed]
    simp only [List.reverse_cons, pairs, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    exact (h.seq (ih (true :: b :: z))).mono (by simp only [List.length_cons]; omega)

theorem write_cert (x w z : List Bool) :
    Runs B (cfg B .writeCert [] x [] w (seed B z))
      (start B (encodeBitsWithEnd x.reverse ++ (w.reverse ++ z))) (w.length + x.length + 2) := by
  induction w generalizing z with
  | nil =>
    have h : Runs B (cfg B .writeCert [] x [] [] (seed B z))
        (cfg B .writePre [] x [] [] (seed B (false :: z))) 1 := by
      apply once
      simp [cfg, program, front, more, putBit, jump, seed]
    have t := h.seq (write_pre B x (false :: z))
    rw [← List.singleton_append, ← List.append_assoc, end_bit] at t
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using t
  | cons b w ih =>
    have h : Runs B (cfg B .writeCert [] x [] (b :: w) (seed B z))
        (cfg B .writeCert [] x [] w (seed B (b :: z))) 1 := by
      apply once
      simp [cfg, program, front, more, putBit, readBit, jump, seed]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (h.seq (ih (b :: z))).mono (by omega)

/-- On overflow the three remaining work areas must be cleaned before halting. -/
theorem clear_pre (x : List Bool) :
    Runs B (cfg B .reject [] x [] [] (blank B)) (done B false) (x.length + 1) := by
  induction x with
  | nil =>
    apply once
    simp [cfg, program, front, more, done, outStore, blank]
  | cons b x ih =>
    have h : Runs B (cfg B .reject [] (b :: x) [] [] (blank B))
        (cfg B .reject [] x [] [] (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, readBit, jump]
    exact (h.seq ih).mono (by simp only [List.length_cons]; omega)

theorem clear_cert (x w : List Bool) :
    Runs B (cfg B .dropCert [] x [] w (blank B)) (done B false)
      (w.length + x.length + 2) := by
  induction w with
  | nil =>
    have h : Runs B (cfg B .dropCert [] x [] [] (blank B))
        (cfg B .reject [] x [] [] (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, jump]
    exact (h.seq (clear_pre B x)).mono (by simp only [List.length_nil]; omega)
  | cons b w ih =>
    have h : Runs B (cfg B .dropCert [] x [] (b :: w) (blank B))
        (cfg B .dropCert [] x [] w (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, readBit, jump]
    exact (h.seq ih).mono (by simp only [List.length_cons]; omega)

theorem clear_src (s x w : List Bool) :
    Runs B (cfg B .dropSrc s x [] w (blank B)) (done B false)
      (s.length + w.length + x.length + 3) := by
  induction s with
  | nil =>
    have h : Runs B (cfg B .dropSrc [] x [] w (blank B))
        (cfg B .dropCert [] x [] w (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, jump]
    exact (h.seq (clear_cert B x w)).mono (by simp only [List.length_nil]; omega)
  | cons b s ih =>
    have h : Runs B (cfg B .dropSrc (b :: s) x [] w (blank B))
        (cfg B .dropSrc s x [] w (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, readBit, jump]
    exact (h.seq ih).mono (by simp only [List.length_cons]; omega)


theorem check_empty (x p w : List Bool) :
    Runs B (cfg B .check [] x p w (blank B))
      (start B (encodeBitPair (x.reverse, w.reverse)))
      (p.length + w.length + x.length + 3) := by
  induction p with
  | nil =>
    have h : Runs B (cfg B .check [] x [] w (blank B))
        (cfg B .writeCert [] x [] w (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, jump]
    have t := write_cert B x w []
    rw [seed_nil, List.append_nil] at t
    exact (h.seq t).mono (by simp only [List.length_nil]; omega)
  | cons b p ih =>
    have h : Runs B (cfg B .check [] x (b :: p) w (blank B))
        (cfg B .check [] x p w (blank B)) 1 := by
      apply once
      simp [cfg, program, front, more, readBit, jump]
    exact (h.seq ih).mono (by simp only [List.length_cons]; omega)

/-- Throughout the comparison the full witness is w.reverse ++ s.
Moving a bit from s to w preserves that word and uses up one token. -/
theorem compare_run (s x p w : List Bool) (b : Bool) (n : ℕ)
    (hr : Runs B (start B (encodeBitPair (x.reverse, w.reverse ++ s))) (done B b) n) :
    Runs B (cfg B .check s x p w (blank B))
      (done B (decide (s.length ≤ p.length) && b))
      (2 * s.length + x.length + p.length + w.length + 6 + n) := by
  induction s generalizing p w with
  | nil =>
    rw [List.append_nil] at hr
    simp only [List.length_nil, Nat.zero_le, decide_true, Bool.true_and]
    exact ((check_empty B x p w).seq hr).mono (by omega)
  | cons a s ih =>
    cases p with
    | nil =>
      have h : Runs B (cfg B .check (a :: s) x [] w (blank B))
          (cfg B .dropSrc (a :: s) x [] w (blank B)) 1 := by
        apply once
        simp [cfg, program, front, more, jump]
      simp only [List.length_cons, List.length_nil]
      exact (h.seq (clear_src B (a :: s) x w)).mono (by simp only [List.length_cons]; omega)
    | cons t p =>
      have h : Runs B (cfg B .check (a :: s) x (t :: p) w (blank B))
          (cfg B .check s x p (a :: w) (blank B)) 1 := by
        apply once
        simp [cfg, program, front, more, readBit, jump]
      have h' := ih p (a :: w) (by simpa using hr)
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      exact (h.seq h').mono (by simp only [List.length_cons]; omega)


theorem initial (z : List Bool) :
    (initList (machine B) z : Config B) = cfg B .parse z [] [] [] (blank B) := by
  unfold initList cfg
  congr 1
  funext k
  cases k with
  | inl i => cases i <;> rfl
  | inr j => rfl

theorem final_cfg (b : Bool) :
    (haltList (machine B) [B.outputAlphabet.symm b] : Config B) = done B b := by
  unfold haltList done
  congr 1
  funext k
  cases k with
  | inl i => cases i <;> rfl
  | inr j =>
    by_cases hj : j = B.tm.k₁
    · subst j
      simp [machine, outStore, Function.update]
      rfl
    · simp [machine, outStore, Function.update, hj, blank]

theorem code_len (x : List Bool) : (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [encodeBitsWithEnd, List.length_cons, ih]; omega

theorem pair_len (x w : List Bool) :
    (encodeBitPair (x,w)).length = 2 * x.length + 1 + w.length := by
  simp [encodeBitPair, code_len]

theorem eval_le (q : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : q.eval m ≤ q.eval n := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def verify (R : List Bool × List Bool → Bool) (a : List Bool × List Bool) : Bool :=
  decide (a.2.length ≤ (splitInput a.1).2) && R ((splitInput a.1).1, a.2)

noncomputable def overhead (q : Polynomial ℕ) : Polynomial ℕ :=
  q + Polynomial.C 4 * Polynomial.X + Polynomial.C 8

/-- We charge the old polynomial at the outer input length. Since the
new prefix contains at most as many bits as the first component, the
original verifier never receives a longer input. -/
theorem full_run {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool R) (y w : List Bool) :
    Runs c.toTM2ComputableAux
      (cfg c.toTM2ComputableAux .parse (encodeBitPair (y,w)) [] [] [] (blank c.toTM2ComputableAux))
      (done c.toTM2ComputableAux (verify R (y,w)))
      ((overhead c.time).eval (encodeBitPair (y,w)).length) := by
  let x := (splitInput y).1
  let p := (splitInput y).2
  have bound : x.length + p ≤ y.length := split_bound y
  have old := simulate_verifier c x w
  have cmp := compare_run c.toTM2ComputableAux w x.reverse (List.replicate p true) []
    (R (x,w)) (c.time.eval (encodeBitPair (x,w)).length) (by simpa using old)
  simp only [List.length_replicate, List.length_reverse, List.length_nil] at cmp
  have first := parse c.toTM2ComputableAux y w []
  rw [List.append_nil] at first
  refine (first.seq cmp).mono ?_
  have h := eval_le c.time (m := (encodeBitPair (x,w)).length)
      (n := (encodeBitPair (y,w)).length) (by rw [pair_len, pair_len]; omega)
  simp only [overhead, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, pair_len] at h ⊢
  omega

noncomputable def computer {R : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (verify R) where
  toTM2ComputableAux := wrapper c.toTM2ComputableAux
  time := overhead c.time
  outputsFun := by
    rintro ⟨y, w⟩
    let A := c.toTM2ComputableAux
    have t := full_run c y w
    rw [← initial, ← final_cfg] at t
    change StateTransition.EvalsToInTime (TM2.step (program A))
      (initList (machine A) (@List.map Bool Bool id (encodeBitPair (y,w))))
      (some (haltList (machine A) [A.outputAlphabet.symm (verify R (y,w))]))
      ((overhead c.time).eval (encodeBitPair (y,w)).length)
    erw [List.map_id (encodeBitPair (y,w))]
    exact Classical.choice t

end PaddedVerifier

open PaddedVerifier in
theorem OMA.solution : OMA.R_opg_p_vs_np_R3.H2 := by
  rintro R ⟨c⟩
  refine ⟨verify R, ⟨computer c⟩, ?_⟩
  intro x pad w
  simp only [verify, split_code]
