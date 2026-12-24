import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H2`:
wraps any polynomial-time `FinTM2` computing `G : List Bool -> Bool` with a
linear-time preprocessor that splits the input `z` into its first half
`z.take (z.length / 2)` and second half `z.drop (z.length / 2)`, computes their
bitwise XOR `List.zipWith xor`, and passes the result to `G`.
-/

open Turing Computability ComplexityTheory

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H2

/- Bounded-step reachability and polynomial monotonicity. -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/- Wrapper Turing Machine `N M e`. -/

inductive Aux
  | inp | revAll | halfCnt | xFwd | yFwd | revXor
  deriving DecidableEq

instance : Fintype Aux :=
  ⟨{.inp, .revAll, .halfCnt, .xFwd, .yFwd, .revXor}, by intro k; cases k <;> simp⟩

inductive Ph
  | countCopy | splitY | splitX | zipXor | clearY | emitInp
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.countCopy, .splitY, .splitX, .zipXor, .clearY, .emitInp},
    by intro x; cases x <;> simp⟩

abbrev Reg := Option Bool × Option Bool × Bool

def defaultReg : Reg := (none, none, false)

section Machine
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def resetGoto (t : M.Λ ⊕ Ph) : TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg) :=
  .load (fun v => (v.1, defaultReg)) (.goto fun _ => t)

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .countCopy =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, none, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl .revAll) (fun v => v.2.1.getD false) <|
         .branch (fun v => !v.2.2.2)
           (.push (Sum.inl .halfCnt) (fun _ => true) <|
            .load (fun v => (v.1, none, none, true)) (.goto fun _ => Sum.inr .countCopy))
           (.load (fun v => (v.1, none, none, false)) (.goto fun _ => Sum.inr .countCopy)))
        (resetGoto M (Sum.inr .splitY))
  | Sum.inr .splitY =>
    .pop (Sum.inl .halfCnt) (fun v o => (v.1, o, none, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.pop (Sum.inl .revAll) (fun v o => (v.1, v.2.1, o, false)) <|
         .push (Sum.inl .yFwd) (fun v => v.2.2.1.getD false)
         (resetGoto M (Sum.inr .splitY)))
        (resetGoto M (Sum.inr .splitX))
  | Sum.inr .splitX =>
    .pop (Sum.inl .revAll) (fun v o => (v.1, o, none, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl .xFwd) (fun v => v.2.1.getD false)
         (resetGoto M (Sum.inr .splitX)))
        (resetGoto M (Sum.inr .zipXor))
  | Sum.inr .zipXor =>
    .pop (Sum.inl .xFwd) (fun v o => (v.1, o, none, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.pop (Sum.inl .yFwd) (fun v o => (v.1, v.2.1, o, false)) <|
         .branch (fun v => v.2.2.1.isSome)
           (.push (Sum.inl .revXor) (fun v => xor (v.2.1.getD false) (v.2.2.1.getD false))
            (resetGoto M (Sum.inr .zipXor)))
           (resetGoto M (Sum.inr .clearY)))
        (resetGoto M (Sum.inr .clearY))
  | Sum.inr .clearY =>
    .pop (Sum.inl .yFwd) (fun v o => (v.1, o, none, false)) <|
      .branch (fun v => v.2.1.isSome)
        (resetGoto M (Sum.inr .clearY))
        (resetGoto M (Sum.inr .emitInp))
  | Sum.inr .emitInp =>
    .pop (Sum.inl .revXor) (fun v o => (v.1, o, none, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.1.getD false))
         (resetGoto M (Sum.inr .emitInp)))
        (resetGoto M (Sum.inl M.main))

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := Sum.inl .inp
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .countCopy
    σ := M.σ × Reg
    initialState := (M.initialState, defaultReg)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i ra hc xf yf rx : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | Sum.inl .inp => i
  | Sum.inl .revAll => ra
  | Sum.inl .halfCnt => hc
  | Sum.inl .xFwd => xf
  | Sum.inl .yFwd => yf
  | Sum.inl .revXor => rx
  | Sum.inr k => S k

variable {M} {e}

@[simp] lemma upd_inp (i ra hc xf yf rx i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .inp) i' =
      mk M i' ra hc xf yf rx S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_revAll (i ra hc xf yf rx ra' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .revAll) ra' =
      mk M i ra' hc xf yf rx S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_halfCnt (i ra hc xf yf rx hc' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .halfCnt) hc' =
      mk M i ra hc' xf yf rx S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_xFwd (i ra hc xf yf rx xf' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .xFwd) xf' =
      mk M i ra hc xf' yf rx S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_yFwd (i ra hc xf yf rx yf' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .yFwd) yf' =
      mk M i ra hc xf yf' rx S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_revXor (i ra hc xf yf rx rx' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inl .revXor) rx' =
      mk M i ra hc xf yf rx' S := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_inr (i ra hc xf yf rx : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (G M (Sum.inr k))) :
    Function.update (mk M i ra hc xf yf rx S) (Sum.inr k) v =
      mk M i ra hc xf yf rx (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _ | _ | _ | _ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h; simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, defaultReg), mk M [] [] [] [] [] [] c.stk⟩

def cfg (l : Ph) (t : Bool) (i ra hc xf yf rx : List Bool)
    (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, (none, none, t)), mk M i ra hc xf yf rx S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, defaultReg) (mk M [] [] [] [] [] [] S) =
      liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, defaultReg) (mk M [] [] [] [] [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

lemma liftCfg_haltList (out : List (M.Γ M.k₁)) :
    liftCfg (e := e) (haltList M out) = haltList (N M e) out := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne; exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq; exact absurd (Sum.inr.inj heq) h
      · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  change (flip bind (N M e).step)^[n] (Option.map (liftCfg (M := M) (e := e)) (some (initList M s))) =
    some (haltList (N M e) out)
  rw [iterate_lift]
  erw [hn]
  exact congrArg some (liftCfg_haltList out)

lemma initList_N (inp : List Bool) :
    initList (N M e) inp = cfg (M := M) (e := e) .countCopy false inp [] [] [] [] [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) | k <;> rfl

lemma liftCfg_initList (inp : List (M.Γ M.k₀)) :
    liftCfg (e := e) (initList M inp) =
      ⟨some (Sum.inl M.main), (M.initialState, defaultReg),
        mk M [] [] [] [] [] [] (fun k => if h : k = M.k₀ then h ▸ inp else [])⟩ := by
  simp only [liftCfg, initList]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) | k
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp only [mk]
    split
    · rename_i h; subst h; rfl
    · rfl

/- Phase simulation lemmas. -/

def emptyStk (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

def toggleCount (n : ℕ) (t : Bool) : ℕ :=
  if t then n / 2 else (n + 1) / 2

lemma toggleCount_zero (t : Bool) : toggleCount 0 t = 0 := by
  cases t <;> simp [toggleCount]

lemma toggleCount_succ_false (n : ℕ) : toggleCount (n + 1) false = 1 + toggleCount n true := by
  simp [toggleCount]
  omega

lemma toggleCount_succ_true (n : ℕ) : toggleCount (n + 1) true = toggleCount n false := by
  simp [toggleCount]

lemma countCopy_run (z : List Bool) (t : Bool) (ra hc : List Bool) :
    RIn (N M e).step
      (cfg .countCopy t z ra hc [] [] [] (emptyStk M))
      (some (cfg .splitY false [] (z.reverse ++ ra)
        (List.replicate (toggleCount z.length t) true ++ hc) [] [] [] (emptyStk M)))
      (z.length + 1) := by
  induction z generalizing t ra hc with
  | nil =>
    rw [List.length_nil, toggleCount_zero]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .countCopy)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b z ih =>
    cases t with
    | false =>
      have hstep : (N M e).step
          (cfg .countCopy false (b :: z) ra hc [] [] [] (emptyStk M)) =
          some (cfg .countCopy true z (b :: ra) (true :: hc) [] [] [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .countCopy)) _ _) = _
        simp [prog, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih true (b :: ra) (true :: hc)
      rw [List.length_cons, toggleCount_succ_false, List.reverse_cons, List.append_assoc,
        List.singleton_append, show List.replicate (1 + toggleCount z.length true) true ++ hc =
          List.replicate (toggleCount z.length true) true ++ (true :: hc) by
          rw [add_comm, List.replicate_add, List.append_assoc]; rfl]
      exact ((RIn.single hstep).trans hrest).mono (by omega)
    | true =>
      have hstep : (N M e).step
          (cfg .countCopy true (b :: z) ra hc [] [] [] (emptyStk M)) =
          some (cfg .countCopy false z (b :: ra) hc [] [] [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .countCopy)) _ _) = _
        simp [prog, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih false (b :: ra) hc
      rw [List.length_cons, toggleCount_succ_true, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ((RIn.single hstep).trans hrest).mono (by omega)

lemma splitY_run (r1 r2 yAcc : List Bool) :
    RIn (N M e).step
      (cfg .splitY false [] (r1 ++ r2) (List.replicate r1.length true) [] yAcc [] (emptyStk M))
      (some (cfg .splitX false [] r2 [] [] (r1.reverse ++ yAcc) [] (emptyStk M)))
      (r1.length + 1) := by
  induction r1 generalizing yAcc with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .splitY)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b r1 ih =>
    have hstep : (N M e).step
        (cfg .splitY false [] ((b :: r1) ++ r2) (List.replicate (b :: r1).length true)
          [] yAcc [] (emptyStk M)) =
        some (cfg .splitY false [] (r1 ++ r2) (List.replicate r1.length true)
          [] (b :: yAcc) [] (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .splitY)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have hrest := ih (b :: yAcc)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)

lemma splitX_run (r xAcc y : List Bool) :
    RIn (N M e).step
      (cfg .splitX false [] r [] xAcc y [] (emptyStk M))
      (some (cfg .zipXor false [] [] [] (r.reverse ++ xAcc) y [] (emptyStk M)))
      (r.length + 1) := by
  induction r generalizing xAcc with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .splitX)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b r ih =>
    have hstep : (N M e).step
        (cfg .splitX false [] (b :: r) [] xAcc y [] (emptyStk M)) =
        some (cfg .splitX false [] r [] (b :: xAcc) y [] (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .splitX)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have hrest := ih (b :: xAcc)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)

lemma zipXor_run (x y rxAcc : List Bool) (hxy : x.length ≤ y.length) :
    RIn (N M e).step
      (cfg .zipXor false [] [] [] x y rxAcc (emptyStk M))
      (some (cfg .clearY false [] [] [] [] (y.drop x.length)
        ((List.zipWith xor x y).reverse ++ rxAcc) (emptyStk M)))
      (x.length + 1) := by
  induction x generalizing y rxAcc with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .zipXor)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons a x ih =>
    rcases y with _ | ⟨b, y⟩
    · simp at hxy
    · have hstep : (N M e).step
          (cfg .zipXor false [] [] [] (a :: x) (b :: y) rxAcc (emptyStk M)) =
          some (cfg .zipXor false [] [] [] x y (xor a b :: rxAcc) (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .zipXor)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih y (xor a b :: rxAcc) (by simp only [List.length_cons] at hxy; omega)
      simp only [List.zipWith_cons_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.length_cons, List.drop_succ_cons]
      exact ((RIn.single hstep).trans hrest).mono (by omega)

lemma clearY_run (y rx : List Bool) :
    RIn (N M e).step
      (cfg .clearY false [] [] [] [] y rx (emptyStk M))
      (some (cfg .emitInp false [] [] [] [] [] rx (emptyStk M)))
      (y.length + 1) := by
  induction y with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .clearY)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b y ih =>
    have hstep : (N M e).step
        (cfg .clearY false [] [] [] [] (b :: y) rx (emptyStk M)) =
        some (cfg .clearY false [] [] [] [] y rx (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .clearY)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    exact ((RIn.single hstep).trans ih).mono (by simp only [List.length_cons]; omega)

lemma emitInp_run (rx acc : List Bool) :
    RIn (N M e).step
      ⟨some (Sum.inr .emitInp), (M.initialState, defaultReg),
        mk M [] [] [] [] [] rx (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
      (some (liftCfg (e := e) (initList M ((rx.reverse ++ acc).map e.symm))))
      (rx.length + 1) := by
  induction rx generalizing acc with
  | nil =>
    rw [liftCfg_initList]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .emitInp)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
    rfl
  | cons b rx ih =>
    have hstep : (N M e).step
        ⟨some (Sum.inr .emitInp), (M.initialState, defaultReg),
          mk M [] [] [] [] [] (b :: rx) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩ =
        some ⟨some (Sum.inr .emitInp), (M.initialState, defaultReg),
          mk M [] [] [] [] [] rx (fun k => if h : k = M.k₀ then h ▸ (b :: acc).map e.symm else [])⟩ := by
      show some (TM2.stepAux (prog M e (Sum.inr .emitInp)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
      congr 2
      funext k
      rcases k with (_ | _ | _ | _ | _ | _) | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · by_cases h : k = M.k₀
        · subst h; simp [Function.update, mk]
        · simp [Function.update, mk, h]
    have hrest := ih (b :: acc)
    have h1 : RIn (N M e).step
        ⟨some (Sum.inr .emitInp), (M.initialState, defaultReg),
          mk M [] [] [] [] [] (b :: rx) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
        (some (liftCfg (e := e) (initList M ((rx.reverse ++ (b :: acc)).map e.symm))))
        ((b :: rx).length + 1) :=
      ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h1

lemma preprocess_run (z : List Bool) :
    let xz := List.zipWith xor (z.take (z.length / 2)) (z.drop (z.length / 2))
    RIn (N M e).step
      (initList (N M e) z)
      (some (liftCfg (e := e) (initList M (xz.map e.symm))))
      (4 * z.length + 7) := by
  intro xz
  rw [initList_N]
  have hsplit : z.take (z.length / 2) ++ z.drop (z.length / 2) = z := List.take_append_drop _ _
  have hrev : z.reverse = (z.drop (z.length / 2)).reverse ++ (z.take (z.length / 2)).reverse := by
    conv_lhs => rw [← hsplit, List.reverse_append]
  have hlen1 : (z.drop (z.length / 2)).reverse.length = toggleCount z.length false := by
    simp [toggleCount]
    omega
  have hlen2 : (z.take (z.length / 2)).length ≤ (z.drop (z.length / 2)).length := by
    simp
    omega
  have h1 := countCopy_run (M := M) (e := e) z false [] []
  simp only [List.append_nil] at h1
  rw [hrev, ← hlen1] at h1
  have h2 := splitY_run (M := M) (e := e)
    (z.drop (z.length / 2)).reverse (z.take (z.length / 2)).reverse []
  simp only [List.reverse_reverse, List.append_nil] at h2
  have h3 := splitX_run (M := M) (e := e)
    (z.take (z.length / 2)).reverse [] (z.drop (z.length / 2))
  simp only [List.reverse_reverse, List.append_nil] at h3
  have h4 := zipXor_run (M := M) (e := e)
    (z.take (z.length / 2)) (z.drop (z.length / 2)) [] hlen2
  simp only [List.append_nil] at h4
  have h5 := clearY_run (M := M) (e := e)
    ((z.drop (z.length / 2)).drop (z.take (z.length / 2)).length) xz.reverse
  have h6 := emitInp_run (M := M) (e := e) xz.reverse []
  simp only [List.map_nil, List.reverse_reverse, List.append_nil] at h6
  have h6' : cfg (M := M) (e := e) .emitInp false [] [] [] [] [] xz.reverse (emptyStk M) =
      ⟨some (Sum.inr .emitInp), (M.initialState, defaultReg),
        mk M [] [] [] [] [] xz.reverse (fun k => if h : k = M.k₀ then h ▸ ([] : List Bool).map e.symm else [])⟩ := by
    simp only [cfg, defaultReg]
    congr 1
    funext k
    rcases k with (_ | _ | _ | _ | _ | _) | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [mk, emptyStk]
      split
      · rename_i h; subst h; rfl
      · rfl
  rw [h6'] at h5
  have hcomb := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  have hxzlen : xz.length ≤ z.length / 2 := by
    simp [xz]
  have htc : toggleCount z.length false = (z.length + 1) / 2 := rfl
  have hdrop : ((z.drop (z.length / 2)).drop (z.take (z.length / 2)).length).length ≤ 1 := by
    simp
    omega
  have hrev1 : (z.drop (z.length / 2)).reverse.length ≤ (z.length + 1) / 2 := by
    simp
    omega
  have hrev2 : (z.take (z.length / 2)).reverse.length ≤ z.length / 2 := by simp
  have htake : (z.take (z.length / 2)).length ≤ z.length / 2 := by simp
  have hrx : xz.reverse.length ≤ z.length / 2 := by
    rw [List.length_reverse]
    exact hxzlen
  exact hcomb.mono (by omega)

end Machine

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H2 Turing Computability ComplexityTheory in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1.H2 := by
  intro G hG
  obtain ⟨M⟩ := hG
  let P : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 7 + M.time
  refine ⟨{
    tm := N M.tm M.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := P
    outputsFun := ?_ }⟩
  intro z
  set xz := List.zipWith xor (z.take (z.length / 2)) (z.drop (z.length / 2))
  have hpre := preprocess_run (M := M.tm) (e := M.inputAlphabet) z
  have hM := M.outputsFun xz
  change TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun xz) _ _ at hM
  have hrun := hpre.trans (run_M (M := M.tm) (e := M.inputAlphabet) hM)
  have hxzlen : xz.length ≤ z.length := by simp [xz]
  have htime : 4 * z.length + 7 + M.time.eval xz.length ≤ P.eval z.length := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hm := eval_mono M.time hxzlen
    omega
  have hrun' := hrun.mono htime
  have hmap : List.map ((Equiv.refl Bool :
      (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃ Bool).invFun) z = z :=
    List.map_id z
  have key : ∀ l : List Bool, l = z →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun [G xz])) (P.eval z.length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hn, hexec⟩ := hrun'
      exact ⟨⟨⟨n, hexec⟩, hn⟩⟩)
  exact key _ hmap
