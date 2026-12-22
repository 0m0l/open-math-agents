import OMAReductions.R_Erdos78_erdos_78_R3

/-!
# Polynomial-time Boolean inner product for Erdős problem 78, R3.H2
Two copies of the supplied TM2 are simulated after splitting the input.
The output stacks are scanned in parallel and completely cleared before halting.
-/

namespace OMA.Proof_Erdos78_erdos_78_R3_H2
open Turing StateTransition ComplexityTheory Computability
open BitstringEncoding


-- The actual list encoding has THREE bits per Boolean: true, b, false.
-- The following size estimates are taken from the accepted R1.H2 proof.
private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q1 q2 => max (stmtPushes q1) (stmtPushes q2)
  | .goto _ => 0
  | .halt => 0

private def totalLen {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k : K, (S k).length

private lemma totalLen_update {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    totalLen (Function.update S k l) + (S k).length = totalLen S + l.length := by
  unfold totalLen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hsum : ∑ i ∈ Finset.univ.erase k, (Function.update S k l i).length =
      ∑ i ∈ Finset.univ.erase k, (S i).length := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, hsum]
  omega

private lemma totalLen_stepAux_le {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    totalLen (TM2.stepAux q v S).stk ≤ totalLen S + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have hupd := totalLen_update S k (f v :: S k)
    simp only [List.length_cons] at hupd
    have h1 := ih v (Function.update S k (f v :: S k))
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have hupd := totalLen_update S k (S k).tail
    have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch f q1 q2 ih1 ih2 =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · simp only [cond_false]
      exact (ih2 v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [cond_true]
      exact (ih1 v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp only [TM2.stepAux, stmtPushes, add_zero, le_refl]
  | halt =>
    simp only [TM2.stepAux, stmtPushes, add_zero, le_refl]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma totalLen_iterate_le (tm : FinTM2) (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c') :
    @totalLen tm.K tm.kFin tm.Γ c'.stk ≤ @totalLen tm.K tm.kFin tm.Γ c.stk + n * maxPushes tm := by
  letI := tm.kFin
  letI := tm.ΛFin
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hmid : (flip bind tm.step)^[n] (some c) with
    | none =>
      rw [hmid] at h
      change none = some c' at h
      cases h
    | some cmid =>
      rw [hmid] at h
      rcases cmid with ⟨l, v, S⟩
      cases l with
      | none =>
        change none = some c' at h
        cases h
      | some lbl =>
        change some (TM2.stepAux (tm.m lbl) v S) = some c' at h
        injection h with h
        subst h
        have h1 : totalLen S ≤ totalLen c.stk + n * maxPushes tm := ih ⟨some lbl, v, S⟩ hmid
        have h2 : totalLen (TM2.stepAux (tm.m lbl) v S).stk ≤
            totalLen S + stmtPushes (tm.m lbl) := totalLen_stepAux_le (tm.m lbl) v S
        have h3 : stmtPushes (tm.m lbl) ≤ maxPushes tm :=
          Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ lbl)
        calc totalLen (TM2.stepAux (tm.m lbl) v S).stk
            ≤ totalLen S + stmtPushes (tm.m lbl) := h2
          _ ≤ totalLen c.stk + n * maxPushes tm + maxPushes tm := by omega
          _ = totalLen c.stk + (n + 1) * maxPushes tm := by ring

private lemma totalLen_initList (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    @totalLen tm.K tm.kFin tm.Γ (initList tm l).stk = l.length := by
  letI := tm.kFin
  unfold totalLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

private lemma totalLen_haltList (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    @totalLen tm.K tm.kFin tm.Γ (haltList tm l).stk = l.length := by
  letI := tm.kFin
  unfold totalLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private abbrev K (tm : FinTM2) := tm.K ⊕ tm.K ⊕ Fin 3
private abbrev L (tm : FinTM2) := tm.Λ ⊕ tm.Λ ⊕ Fin 8
private abbrev G (tm : FinTM2) (k : K tm) : Type :=
  match k with
  | .inl j => tm.Γ j
  | .inr (.inl j) => tm.Γ j
  | .inr (.inr _) => Bool
private abbrev V (tm : FinTM2) := tm.σ × tm.σ × Bool × Option Bool × Option Bool
private abbrev S (tm : FinTM2) := ∀ k : tm.K, List (tm.Γ k)
private abbrev St (tm : FinTM2) := TM2.Stmt (G tm) (L tm) (V tm)
private abbrev aux {tm : FinTM2} (k : Fin 3) : K tm := .inr (.inr k)
private abbrev lab {tm : FinTM2} (k : Fin 8) : L tm := .inr (.inr k)
private def nilS (tm : FinTM2) : S tm := fun _ => []
private def sv (tm : FinTM2) (p : Bool) : V tm :=
  (tm.initialState, tm.initialState, p, none, none)
private def wipe {tm : FinTM2} (v : V tm) : V tm :=
  (v.1, v.2.1, v.2.2.1, none, none)
private def putA {tm : FinTM2} (v : V tm) (o : Option Bool) : V tm :=
  (v.1, v.2.1, v.2.2.1, o, v.2.2.2.2)
private def putB {tm : FinTM2} (v : V tm) (o : Option Bool) : V tm :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o)
private def aBit {tm : FinTM2} (v : V tm) := v.2.2.2.1.getD false
private def bBit {tm : FinTM2} (v : V tm) := v.2.2.2.2.getD false
private def hasA {tm : FinTM2} (v : V tm) := v.2.2.2.1.isSome
private def hasB {tm : FinTM2} (v : V tm) := v.2.2.2.2.isSome
private def toggle (p a b : Bool) : Bool := if a && b then !p else p
private def next {tm : FinTM2} (l : L tm) : St tm := .load wipe (.goto fun _ => l)

private def lift1 (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → St tm
  | .push k fn q => .push (.inl k) (fun v => fn v.1) (lift1 tm q)
  | .peek k fn q => .peek (.inl k) (fun v o => (fn v.1 o, v.2)) (lift1 tm q)
  | .pop k fn q => .pop (.inl k) (fun v o => (fn v.1 o, v.2)) (lift1 tm q)
  | .load fn q => .load (fun v => (fn v.1, v.2)) (lift1 tm q)
  | .branch fn q r => .branch (fun v => fn v.1) (lift1 tm q) (lift1 tm r)
  | .goto fn => .goto fun v => .inl (fn v.1)
  | .halt => .goto fun _ => .inr (.inl tm.main)
private def lift2 (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → St tm
  | .push k fn q => .push (.inr (.inl k)) (fun v => fn v.2.1) (lift2 tm q)
  | .peek k fn q => .peek (.inr (.inl k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (lift2 tm q)
  | .pop k fn q => .pop (.inr (.inl k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (lift2 tm q)
  | .load fn q => .load (fun v => (v.1, fn v.2.1, v.2.2)) (lift2 tm q)
  | .branch fn q r => .branch (fun v => fn v.2.1) (lift2 tm q) (lift2 tm r)
  | .goto fn => .goto fun v => .inr (.inl (fn v.2.1))
  | .halt => .goto fun _ => lab (tm := tm) 5

section Machine
variable {f : List Bool × ℕ → List Bool}
variable (h : TM2ComputableInPolyTime bitEncode bitEncode f)

-- I = 0, A = 1, B = 2. A and B are reverse accumulators.
private def parseS : St h.tm :=
  .pop (aux 0) putA
    (.branch aBit
      (.pop (aux 0) putA
        (.push (aux 1) (fun _ => true)
          (.push (aux 1) aBit
            (.push (aux 2) (fun _ => true)
              (.push (aux 2) aBit (next (lab 0)))))))
      (.push (aux 1) (fun _ => false)
        (.push (aux 2) (fun _ => false) (next (lab 1)))))
private def parseX : St h.tm :=
  .pop (aux 0) putA
    (.branch aBit
      (.pop (aux 0) putA (.push (aux 1) aBit (next (lab 1))))
      (next (lab 2)))
private def copyY : St h.tm :=
  .pop (aux 0) putA
    (.branch hasA (.push (aux 2) aBit (next (lab 2))) (next (lab 3)))
private def revA : St h.tm :=
  .pop (aux 1) putA
    (.branch hasA
      (.push (.inl h.tm.k₀) (fun v => h.inputAlphabet.symm (aBit v)) (next (lab 3)))
      (next (lab 4)))
private def revB : St h.tm :=
  .pop (aux 2) putA
    (.branch hasA
      (.push (.inr (.inl h.tm.k₀)) (fun v => h.inputAlphabet.symm (aBit v)) (next (lab 4)))
      (next (.inl h.tm.main)))
private def popOut1 (q : St h.tm) : St h.tm :=
  .pop (.inl h.tm.k₁) (fun v o => putA v (o.map h.outputAlphabet)) q
private def popOut2 (q : St h.tm) : St h.tm :=
  .pop (.inr (.inl h.tm.k₁)) (fun v o => putB v (o.map h.outputAlphabet)) q
private def scan : St h.tm :=
  .peek (.inl h.tm.k₁) (fun v o => putA v (o.map h.outputAlphabet))
    (.peek (.inr (.inl h.tm.k₁)) (fun v o => putB v (o.map h.outputAlphabet))
      (.branch (fun v => hasA v && hasB v)
        (popOut1 h (popOut2 h (popOut1 h (popOut2 h
          (.load (fun v => (v.1, v.2.1, toggle v.2.2.1 (aBit v) (bBit v), none, none))
            (popOut1 h (popOut2 h (next (lab 5)))))))))
        (next (lab 6))))
private def drainA : St h.tm :=
  popOut1 h (.branch hasA (next (lab 6)) (next (lab 7)))
private def drainB : St h.tm :=
  popOut2 h (.branch hasB (next (lab 7))
    (.push (aux 0) (fun v => v.2.2.1) (.load (fun _ => sv h.tm false) .halt)))
private def control (l : Fin 8) : St h.tm :=
  match l.val with
  | 0 => parseS h
  | 1 => parseX h
  | 2 => copyY h
  | 3 => revA h
  | 4 => revB h
  | 5 => scan h
  | 6 => drainA h
  | _ => drainB h
private def machine : FinTM2 :=
  { K := K h.tm
    kDecidableEq := inferInstance
    kFin := @instFintypeSum _ _ h.tm.kFin (@instFintypeSum _ _ h.tm.kFin inferInstance)
    k₀ := aux 0
    k₁ := aux 0
    Γ := G h.tm
    Λ := L h.tm
    main := lab 0
    ΛFin := @instFintypeSum _ _ h.tm.ΛFin (@instFintypeSum _ _ h.tm.ΛFin inferInstance)
    σ := V h.tm
    initialState := sv h.tm false
    σFin := @instFintypeProd _ _ h.tm.σFin (@instFintypeProd _ _ h.tm.σFin inferInstance)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun
      | .inl l => lift1 h.tm (h.tm.m l)
      | .inr (.inl l) => lift2 h.tm (h.tm.m l)
      | .inr (.inr l) => control h l }

private def stkOf (U W : S h.tm) (i a b : List Bool) : ∀ k : K h.tm, List (G h.tm k)
  | .inl k => U k
  | .inr (.inl k) => W k
  | .inr (.inr k) => if k = 0 then i else if k = 1 then a else b

-- Pointwise proofs use the actual dependent update, not simp matching on an
-- inferred family.  The final rfl also eliminates transports along reflexive proofs.
@[simp] private lemma upd1 (U W : S h.tm) (i a b : List Bool) (k : h.tm.K)
    (xs : List (h.tm.Γ k)) :
    Function.update (stkOf h U W i a b) (.inl k) xs =
      stkOf h (Function.update U k xs) W i a b := by
  funext j
  rcases j with j | j | j
  · by_cases e : j = k
    · subst j
      change Function.update (stkOf h U W i a b) (.inl k) xs (.inl k) =
        Function.update U k xs k
      first
      | rw [Function.update_self, Function.update_self] <;> rfl
      | simp [Function.update, stkOf] <;> rfl
    · have ne : (Sum.inl j : K h.tm) ≠ .inl k := fun he => e (Sum.inl.inj he)
      change Function.update (stkOf h U W i a b) (.inl k) xs (.inl j) =
        Function.update U k xs j
      first
      | rw [Function.update_of_ne ne, Function.update_of_ne e] <;> rfl
      | simp [Function.update, stkOf, ne, e] <;> rfl
  · have ne : (Sum.inr (.inl j) : K h.tm) ≠ .inl k := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, ne] <;> rfl
  · have ne : (Sum.inr (.inr j) : K h.tm) ≠ .inl k := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, ne] <;> rfl

@[simp] private lemma upd2 (U W : S h.tm) (i a b : List Bool) (k : h.tm.K)
    (xs : List (h.tm.Γ k)) :
    Function.update (stkOf h U W i a b) (.inr (.inl k)) xs =
      stkOf h U (Function.update W k xs) i a b := by
  funext j
  rcases j with j | j | j
  · have ne : (Sum.inl j : K h.tm) ≠ .inr (.inl k) := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, ne] <;> rfl
  · by_cases e : j = k
    · subst j
      change Function.update (stkOf h U W i a b) (.inr (.inl k)) xs (.inr (.inl k)) =
        Function.update W k xs k
      first
      | rw [Function.update_self, Function.update_self] <;> rfl
      | simp [Function.update, stkOf] <;> rfl
    · have ne : (Sum.inr (.inl j) : K h.tm) ≠ .inr (.inl k) :=
        fun he => e (Sum.inl.inj (Sum.inr.inj he))
      change Function.update (stkOf h U W i a b) (.inr (.inl k)) xs (.inr (.inl j)) =
        Function.update W k xs j
      first
      | rw [Function.update_of_ne ne, Function.update_of_ne e] <;> rfl
      | simp [Function.update, stkOf, ne, e] <;> rfl
  · have ne : (Sum.inr (.inr j) : K h.tm) ≠ .inr (.inl k) := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, ne] <;> rfl

@[simp] private lemma updI (U W : S h.tm) (i a b xs : List Bool) :
    Function.update (stkOf h U W i a b) (aux 0) xs = stkOf h U W xs a b := by
  funext j
  rcases j with j | j | j
  · have ne : (Sum.inl j : K h.tm) ≠ aux 0 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · have ne : (Sum.inr (.inl j) : K h.tm) ≠ aux 0 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · fin_cases j <;> simp [aux, stkOf, Function.update] <;> rfl

@[simp] private lemma updA (U W : S h.tm) (i a b xs : List Bool) :
    Function.update (stkOf h U W i a b) (aux 1) xs = stkOf h U W i xs b := by
  funext j
  rcases j with j | j | j
  · have ne : (Sum.inl j : K h.tm) ≠ aux 1 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · have ne : (Sum.inr (.inl j) : K h.tm) ≠ aux 1 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · fin_cases j <;> simp [aux, stkOf, Function.update] <;> rfl

@[simp] private lemma updB (U W : S h.tm) (i a b xs : List Bool) :
    Function.update (stkOf h U W i a b) (aux 2) xs = stkOf h U W i a xs := by
  funext j
  rcases j with j | j | j
  · have ne : (Sum.inl j : K h.tm) ≠ aux 2 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · have ne : (Sum.inr (.inl j) : K h.tm) ≠ aux 2 := by intro he; cases he
    first
    | rw [Function.update_of_ne ne] <;> rfl
    | simp [Function.update, stkOf, aux, ne] <;> rfl
  · fin_cases j <;> simp [aux, stkOf, Function.update] <;> rfl

-- A stack map containing exactly one potentially nonempty stack.
private def oneS (k : h.tm.K) (xs : List (h.tm.Γ k)) : S h.tm :=
  fun j => @dite (List (h.tm.Γ j)) (j = k) (h.tm.kDecidableEq j k)
    (fun e => by rw [e]; exact xs) (fun _ => [])
@[simp] private lemma oneS_at (k : h.tm.K) (xs : List (h.tm.Γ k)) : oneS h k xs k = xs := by
  simp [oneS] <;> rfl
private lemma oneS_nil (k : h.tm.K) : oneS h k [] = nilS h.tm := by
  funext j
  by_cases e : j = k
  · subst j; simp [oneS, nilS] <;> rfl
  · simp [oneS, nilS, e] <;> rfl
@[simp] private lemma update_oneS (k : h.tm.K) (xs ys : List (h.tm.Γ k)) :
    Function.update (oneS h k xs) k ys = oneS h k ys := by
  funext j
  by_cases e : j = k
  · subst j; simp <;> rfl
  · simp [Function.update_of_ne, e, oneS] <;> rfl

private def C (l : Option (L h.tm)) (p : Bool) (U W : S h.tm) (i a b : List Bool) :
    (machine h).Cfg := ⟨l, sv h.tm p, stkOf h U W i a b⟩
private def CC (l : Fin 8) (p : Bool) (U W : S h.tm) (i a b : List Bool) :
    (machine h).Cfg := C h (some (lab l)) p U W i a b
private def Runs (n : ℕ) (c d : (machine h).Cfg) : Prop :=
  (flip bind (machine h).step)^[n] (some c) = some d
private lemma runs_one {c d : (machine h).Cfg} (e : (machine h).step c = some d) :
    Runs h 1 c d := by
  unfold Runs
  rw [Function.iterate_one]
  change (machine h).step c = some d
  exact e
private lemma runs_add {n m : ℕ} {c d e : (machine h).Cfg}
    (a : Runs h n c d) (b : Runs h m d e) : Runs h (m + n) c e := by
  unfold Runs at *
  rw [Function.iterate_add_apply, a, b]
private lemma runs_refl (c : (machine h).Cfg) : Runs h 0 c c := rfl

-- Expose one control step without unfolding the bundled machine in simp.
private lemma step_CC (l : Fin 8) (p : Bool) (U W : S h.tm) (i a b : List Bool) :
    (machine h).step (CC h l p U W i a b) =
      some (TM2.stepAux (control h l) (sv h.tm p) (stkOf h U W i a b)) := rfl

-- Embed a simulation with the other machine's complete stack map held fixed.
private def emb1 (W : S h.tm) (c : h.tm.Cfg) : (machine h).Cfg :=
  ⟨match c.l with | some l => some (.inl l) | none => some (.inr (.inl h.tm.main)),
    (c.var, h.tm.initialState, false, none, none), stkOf h c.stk W [] [] []⟩
private def emb2 (U : S h.tm) (c : h.tm.Cfg) : (machine h).Cfg :=
  ⟨match c.l with | some l => some (.inr (.inl l)) | none => some (lab 5),
    (h.tm.initialState, c.var, false, none, none), stkOf h U c.stk [] [] []⟩

-- Fixed-stack lookup facts. Keep stkOf opaque until an actual lookup is needed.
@[simp] private lemma get1 (U W : S h.tm) (i a b : List Bool) (k : h.tm.K) :
    stkOf h U W i a b (.inl k) = U k := rfl
@[simp] private lemma get2 (U W : S h.tm) (i a b : List Bool) (k : h.tm.K) :
    stkOf h U W i a b (.inr (.inl k)) = W k := rfl
@[simp] private lemma getI (U W : S h.tm) (i a b : List Bool) :
    stkOf h U W i a b (aux 0) = i := by
  simp [stkOf, aux] <;> rfl
@[simp] private lemma getA (U W : S h.tm) (i a b : List Bool) :
    stkOf h U W i a b (aux 1) = a := by
  simp [stkOf, aux] <;> rfl
@[simp] private lemma getB (U W : S h.tm) (i a b : List Bool) :
    stkOf h U W i a b (aux 2) = b := by
  simp [stkOf, aux] <;> rfl

-- Local operational equations. Every mutation is justified by a single
-- explicit stack update equality, so later reductions never have to match
-- Function.update underneath a branch of a large statement.
private lemma eval_popI (fn : V h.tm → Option (Bool) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.pop (aux 0) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v i.head?) (stkOf h U W i.tail a b) := by
  change TM2.stepAux q (fn v i.head?)
    (Function.update (stkOf h U W i a b) (aux 0) i.tail) = _
  exact congrArg (TM2.stepAux q (fn v i.head?)) (updI h U W i a b i.tail)

private lemma eval_popA (fn : V h.tm → Option (Bool) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.pop (aux 1) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v a.head?) (stkOf h U W i a.tail b) := by
  change TM2.stepAux q (fn v a.head?)
    (Function.update (stkOf h U W i a b) (aux 1) a.tail) = _
  exact congrArg (TM2.stepAux q (fn v a.head?)) (updA h U W i a b a.tail)

private lemma eval_popB (fn : V h.tm → Option (Bool) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.pop (aux 2) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v b.head?) (stkOf h U W i a b.tail) := by
  change TM2.stepAux q (fn v b.head?)
    (Function.update (stkOf h U W i a b) (aux 2) b.tail) = _
  exact congrArg (TM2.stepAux q (fn v b.head?)) (updB h U W i a b b.tail)

private lemma eval_pop1 (k : h.tm.K) (fn : V h.tm → Option (h.tm.Γ k) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.pop (Sum.inl k) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v (U k).head?) (stkOf h (Function.update U k (U k).tail) W i a b) := by
  change TM2.stepAux q (fn v (U k).head?)
    (Function.update (stkOf h U W i a b) (Sum.inl k) (U k).tail) = _
  exact congrArg (TM2.stepAux q (fn v (U k).head?)) (upd1 h U W i a b k (U k).tail)

private lemma eval_pop2 (k : h.tm.K) (fn : V h.tm → Option (h.tm.Γ k) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.pop (Sum.inr (Sum.inl k)) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v (W k).head?) (stkOf h U (Function.update W k (W k).tail) i a b) := by
  change TM2.stepAux q (fn v (W k).head?)
    (Function.update (stkOf h U W i a b) (Sum.inr (Sum.inl k)) (W k).tail) = _
  exact congrArg (TM2.stepAux q (fn v (W k).head?)) (upd2 h U W i a b k (W k).tail)

private lemma eval_pushI (fn : V h.tm → (Bool))
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.push (aux 0) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q v (stkOf h U W (fn v :: i) a b) := by
  change TM2.stepAux q v (Function.update (stkOf h U W i a b) (aux 0) (fn v :: i)) = _
  exact congrArg (TM2.stepAux q v) (updI h U W i a b (fn v :: i))

private lemma eval_pushA (fn : V h.tm → (Bool))
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.push (aux 1) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q v (stkOf h U W i (fn v :: a) b) := by
  change TM2.stepAux q v (Function.update (stkOf h U W i a b) (aux 1) (fn v :: a)) = _
  exact congrArg (TM2.stepAux q v) (updA h U W i a b (fn v :: a))

private lemma eval_pushB (fn : V h.tm → (Bool))
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.push (aux 2) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q v (stkOf h U W i a (fn v :: b)) := by
  change TM2.stepAux q v (Function.update (stkOf h U W i a b) (aux 2) (fn v :: b)) = _
  exact congrArg (TM2.stepAux q v) (updB h U W i a b (fn v :: b))

private lemma eval_push1 (k : h.tm.K) (fn : V h.tm → (h.tm.Γ k))
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.push (Sum.inl k) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q v (stkOf h (Function.update U k (fn v :: U k)) W i a b) := by
  change TM2.stepAux q v (Function.update (stkOf h U W i a b) (Sum.inl k) (fn v :: U k)) = _
  exact congrArg (TM2.stepAux q v) (upd1 h U W i a b k (fn v :: U k))

private lemma eval_push2 (k : h.tm.K) (fn : V h.tm → (h.tm.Γ k))
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.push (Sum.inr (Sum.inl k)) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q v (stkOf h U (Function.update W k (fn v :: W k)) i a b) := by
  change TM2.stepAux q v (Function.update (stkOf h U W i a b) (Sum.inr (Sum.inl k)) (fn v :: W k)) = _
  exact congrArg (TM2.stepAux q v) (upd2 h U W i a b k (fn v :: W k))

private lemma eval_peek1 (k : h.tm.K) (fn : V h.tm → Option (h.tm.Γ k) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.peek (Sum.inl k) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v (U k).head?) (stkOf h U W i a b) := rfl

private lemma eval_peek2 (k : h.tm.K) (fn : V h.tm → Option (h.tm.Γ k) → V h.tm)
    (q : St h.tm) (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.peek (Sum.inr (Sum.inl k)) fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v (W k).head?) (stkOf h U W i a b) := rfl

private lemma eval_load (fn : V h.tm → V h.tm) (q : St h.tm)
    (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.load fn q) v (stkOf h U W i a b) =
      TM2.stepAux q (fn v) (stkOf h U W i a b) := rfl

private lemma eval_branch (fn : V h.tm → Bool) (q r : St h.tm)
    (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.branch fn q r) v (stkOf h U W i a b) =
      cond (fn v) (TM2.stepAux q v (stkOf h U W i a b))
        (TM2.stepAux r v (stkOf h U W i a b)) := rfl

private lemma eval_goto (fn : V h.tm → L h.tm)
    (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.goto fn) v (stkOf h U W i a b) =
      ⟨some (fn v), v, stkOf h U W i a b⟩ := rfl

private lemma eval_halt (v : V h.tm) (U W : S h.tm) (i a b : List Bool) :
    TM2.stepAux (.halt : St h.tm) v (stkOf h U W i a b) =
      ⟨none, v, stkOf h U W i a b⟩ := rfl

private lemma lift1_correct (W : S h.tm) (q : TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ)
    (v : h.tm.σ) (U : S h.tm) :
    TM2.stepAux (lift1 h.tm q) (v, h.tm.initialState, false, none, none)
      (stkOf h U W [] [] []) = emb1 h W (TM2.stepAux q v U) := by
  induction q generalizing v U with
  | push k fn q ih =>
    simp only [lift1, TM2.stepAux, get1]
    rw [← ih v (Function.update U k (fn v :: U k))]
    exact congrArg (TM2.stepAux (lift1 h.tm q) (v, h.tm.initialState, false, none, none))
      (upd1 h U W [] [] [] k (fn v :: U k))
  | peek k fn q ih =>
    simp only [lift1, TM2.stepAux, get1]
    exact ih _ _
  | pop k fn q ih =>
    simp only [lift1, TM2.stepAux, get1]
    rw [← ih (fn v (U k).head?) (Function.update U k (U k).tail)]
    exact congrArg (TM2.stepAux (lift1 h.tm q) ((fn v (U k).head?), h.tm.initialState, false, none, none))
      (upd1 h U W [] [] [] k (U k).tail)
  | load fn q ih => exact ih _ _
  | branch fn q r ihq ihr =>
    simp only [lift1, TM2.stepAux]
    cases fn v
    · simp only [cond_false]; exact ihr _ _
    · simp only [cond_true]; exact ihq _ _
  | goto fn => rfl
  | halt => rfl

private lemma lift2_correct (U : S h.tm) (q : TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ)
    (v : h.tm.σ) (W : S h.tm) :
    TM2.stepAux (lift2 h.tm q) (h.tm.initialState, v, false, none, none)
      (stkOf h U W [] [] []) = emb2 h U (TM2.stepAux q v W) := by
  induction q generalizing v W with
  | push k fn q ih =>
    simp only [lift2, TM2.stepAux, get2]
    rw [← ih v (Function.update W k (fn v :: W k))]
    exact congrArg (TM2.stepAux (lift2 h.tm q) (h.tm.initialState, v, false, none, none))
      (upd2 h U W [] [] [] k (fn v :: W k))
  | peek k fn q ih =>
    simp only [lift2, TM2.stepAux, get2]
    exact ih _ _
  | pop k fn q ih =>
    simp only [lift2, TM2.stepAux, get2]
    rw [← ih (fn v (W k).head?) (Function.update W k (W k).tail)]
    exact congrArg (TM2.stepAux (lift2 h.tm q) (h.tm.initialState, (fn v (W k).head?), false, none, none))
      (upd2 h U W [] [] [] k (W k).tail)
  | load fn q ih => exact ih _ _
  | branch fn q r ihq ihr =>
    simp only [lift2, TM2.stepAux]
    cases fn v
    · simp only [cond_false]; exact ihr _ _
    · simp only [cond_true]; exact ihq _ _
  | goto fn => rfl
  | halt => rfl

private lemma sim1_run (W : S h.tm) (n : ℕ) (c d : h.tm.Cfg)
    (e : (flip bind h.tm.step)^[n] (some c) = some d) :
    Runs h n (emb1 h W c) (emb1 h W d) := by
  unfold Runs
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at e
    subst d
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at e ⊢
    cases hm : (flip bind h.tm.step)^[n] (some c) with
    | none =>
      rw [hm] at e
      change none = some d at e
      cases e
    | some cm =>
      rw [hm] at e
      rw [ih cm hm]
      rcases cm with ⟨l, v, T⟩
      cases l with
      | none =>
        change none = some d at e
        cases e
      | some lbl =>
        change some (TM2.stepAux (h.tm.m lbl) v T) = some d at e
        injection e with e
        subst d
        exact congrArg some (lift1_correct h W (h.tm.m lbl) v T)

private lemma sim2_run (U : S h.tm) (n : ℕ) (c d : h.tm.Cfg)
    (e : (flip bind h.tm.step)^[n] (some c) = some d) :
    Runs h n (emb2 h U c) (emb2 h U d) := by
  unfold Runs
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at e
    subst d
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at e ⊢
    cases hm : (flip bind h.tm.step)^[n] (some c) with
    | none =>
      rw [hm] at e
      change none = some d at e
      cases e
    | some cm =>
      rw [hm] at e
      rw [ih cm hm]
      rcases cm with ⟨l, v, T⟩
      cases l with
      | none =>
        change none = some d at e
        cases e
      | some lbl =>
        change some (TM2.stepAux (h.tm.m lbl) v T) = some d at e
        injection e with e
        subst d
        exact congrArg some (lift2_correct h U (h.tm.m lbl) v T)

-- All preparatory loops are proved for arbitrary accumulator contents.
-- The first loop copies the complete first delimited block into A and B.
set_option maxHeartbeats 1000000 in
private lemma parseS_run (s r a b : List Bool) (U W : S h.tm) :
    Runs h (s.length + 1)
      (CC h 0 false U W (delimit s ++ r) a b)
      (CC h 1 false U W r ((delimit s).reverse ++ a) ((delimit s).reverse ++ b)) := by
  induction s generalizing a b with
  | nil =>
    apply runs_one
    rw [step_CC]
    change some (TM2.stepAux (parseS h) _ _) = _
    first
    | simp [CC, C, lab, parseS, eval_popI, eval_pushA, eval_pushB, eval_load, eval_branch, eval_goto,
      delimit, sv, putA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      oneS_at, update_oneS] <;> rfl
    | simp [CC, C, lab, parseS, TM2.stepAux,
      delimit, sv, putA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
      oneS_at, update_oneS] <;> rfl
  | cons x s ih =>
    have e : Runs h 1 (CC h 0 false U W (delimit (x :: s) ++ r) a b)
        (CC h 0 false U W (delimit s ++ r) (x :: true :: a) (x :: true :: b)) := by
      apply runs_one
      rw [step_CC]
      change some (TM2.stepAux (parseS h) _ _) = _
      first
      | simp [CC, C, lab, parseS, eval_popI, eval_pushA, eval_pushB, eval_load, eval_branch, eval_goto,
        delimit, sv, putA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        oneS_at, update_oneS] <;> rfl
      | simp [CC, C, lab, parseS, TM2.stepAux,
        delimit, sv, putA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
        oneS_at, update_oneS] <;> rfl
    simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_add h e (ih (x :: true :: a) (x :: true :: b))

-- The second delimited block is copied without its markers.
set_option maxHeartbeats 1000000 in
private lemma parseX_run (x r a b : List Bool) (U W : S h.tm) :
    Runs h (x.length + 1)
      (CC h 1 false U W (delimit x ++ r) a b)
      (CC h 2 false U W r (x.reverse ++ a) b) := by
  induction x generalizing a with
  | nil =>
    apply runs_one
    rw [step_CC]
    change some (TM2.stepAux (parseX h) _ _) = _
    first
    | simp [CC, C, lab, parseX, eval_popI, eval_pushA, eval_load, eval_branch, eval_goto,
      delimit, sv, putA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      oneS_at, update_oneS] <;> rfl
    | simp [CC, C, lab, parseX, TM2.stepAux,
      delimit, sv, putA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
      oneS_at, update_oneS] <;> rfl
  | cons x xs ih =>
    have e : Runs h 1 (CC h 1 false U W (delimit (x :: xs) ++ r) a b)
        (CC h 1 false U W (delimit xs ++ r) (x :: a) b) := by
      apply runs_one
      rw [step_CC]
      change some (TM2.stepAux (parseX h) _ _) = _
      first
      | simp [CC, C, lab, parseX, eval_popI, eval_pushA, eval_load, eval_branch, eval_goto,
        delimit, sv, putA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        oneS_at, update_oneS] <;> rfl
      | simp [CC, C, lab, parseX, TM2.stepAux,
        delimit, sv, putA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
        oneS_at, update_oneS] <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_add h e (ih (x :: a))

set_option maxHeartbeats 1000000 in
private lemma copyY_run (y a b : List Bool) (U W : S h.tm) :
    Runs h (y.length + 1) (CC h 2 false U W y a b)
      (CC h 3 false U W [] a (y.reverse ++ b)) := by
  induction y generalizing b with
  | nil =>
    apply runs_one
    rw [step_CC]
    change some (TM2.stepAux (copyY h) _ _) = _
    first
    | simp [CC, C, lab, copyY, eval_popI, eval_pushB, eval_load, eval_branch, eval_goto,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      oneS_at, update_oneS] <;> rfl
    | simp [CC, C, lab, copyY, TM2.stepAux,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
      oneS_at, update_oneS] <;> rfl
  | cons x xs ih =>
    have e : Runs h 1 (CC h 2 false U W (x :: xs) a b)
        (CC h 2 false U W xs a (x :: b)) := by
      apply runs_one
      rw [step_CC]
      change some (TM2.stepAux (copyY h) _ _) = _
      first
      | simp [CC, C, lab, copyY, eval_popI, eval_pushB, eval_load, eval_branch, eval_goto,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        oneS_at, update_oneS] <;> rfl
      | simp [CC, C, lab, copyY, TM2.stepAux,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
        oneS_at, update_oneS] <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_add h e (ih (x :: b))

set_option maxHeartbeats 1000000 in
private lemma revA_run (a b : List Bool) (xs : List (h.tm.Γ h.tm.k₀)) (W : S h.tm) :
    Runs h (a.length + 1) (CC h 3 false (oneS h h.tm.k₀ xs) W [] a b)
      (CC h 4 false (oneS h h.tm.k₀ ((a.map h.inputAlphabet.symm).reverse ++ xs)) W [] [] b) := by
  induction a generalizing xs with
  | nil =>
    apply runs_one
    rw [step_CC]
    change some (TM2.stepAux (revA h) _ _) = _
    first
    | simp [CC, C, lab, revA, eval_popA, eval_push1, eval_load, eval_branch, eval_goto,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      oneS_at, update_oneS] <;> rfl
    | simp [CC, C, lab, revA, TM2.stepAux,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
      oneS_at, update_oneS] <;> rfl
  | cons x a ih =>
    have e : Runs h 1 (CC h 3 false (oneS h h.tm.k₀ xs) W [] (x :: a) b)
        (CC h 3 false (oneS h h.tm.k₀ (h.inputAlphabet.symm x :: xs)) W [] a b) := by
      apply runs_one
      rw [step_CC]
      change some (TM2.stepAux (revA h) _ _) = _
      first
      | simp [CC, C, lab, revA, eval_popA, eval_push1, eval_load, eval_branch, eval_goto,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        oneS_at, update_oneS] <;> rfl
      | simp [CC, C, lab, revA, TM2.stepAux,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
        oneS_at, update_oneS] <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_add h e (ih (h.inputAlphabet.symm x :: xs))

set_option maxHeartbeats 1000000 in
private lemma revB_run (b : List Bool) (ys : List (h.tm.Γ h.tm.k₀)) (U : S h.tm) :
    Runs h (b.length + 1) (CC h 4 false U (oneS h h.tm.k₀ ys) [] [] b)
      (C h (some (.inl h.tm.main)) false U
        (oneS h h.tm.k₀ ((b.map h.inputAlphabet.symm).reverse ++ ys)) [] [] []) := by
  induction b generalizing ys with
  | nil =>
    apply runs_one
    rw [step_CC]
    change some (TM2.stepAux (revB h) _ _) = _
    first
    | simp [CC, C, lab, revB, eval_popB, eval_push2, eval_load, eval_branch, eval_goto,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      oneS_at, update_oneS] <;> rfl
    | simp [CC, C, lab, revB, TM2.stepAux,
      sv, putA, hasA, aBit, next, wipe,
      List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
      upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
      oneS_at, update_oneS] <;> rfl
  | cons x b ih =>
    have e : Runs h 1 (CC h 4 false U (oneS h h.tm.k₀ ys) [] [] (x :: b))
        (CC h 4 false U (oneS h h.tm.k₀ (h.inputAlphabet.symm x :: ys)) [] [] b) := by
      apply runs_one
      rw [step_CC]
      change some (TM2.stepAux (revB h) _ _) = _
      first
      | simp [CC, C, lab, revB, eval_popB, eval_push2, eval_load, eval_branch, eval_goto,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        oneS_at, update_oneS] <;> rfl
      | simp [CC, C, lab, revB, TM2.stepAux,
        sv, putA, hasA, aBit, next, wipe,
        List.head?, List.tail, Option.getD, Option.isSome, cond_true, cond_false,
        upd1, upd2, updI, updA, updB, get1, get2, getI, getA, getB,
        oneS_at, update_oneS] <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_add h e (ih (h.inputAlphabet.symm x :: ys))

-- The literal encoding equations follow from the instances in the prompt.
private lemma enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
private lemma enc_nil : bitEncode ([] : List Bool) = [] := rfl
private lemma enc_cons (x : Bool) (xs : List Bool) :
    bitEncode (x :: xs) = true :: x :: false :: bitEncode xs := rfl
private lemma enc_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [enc_cons]; simp only [List.length_cons]; omega
private def inp (s x : List Bool) : List (h.tm.Γ h.tm.k₀) :=
  (delimit s ++ x).map h.inputAlphabet.symm
private def out (u : List Bool) : List (h.tm.Γ h.tm.k₁) :=
  (bitEncode u).map h.outputAlphabet.symm
@[simp] private lemma out_nil : out h [] = [] := rfl
private lemma out_cons (x : Bool) (xs : List Bool) :
    out h (x :: xs) = h.outputAlphabet.symm true :: h.outputAlphabet.symm x ::
      h.outputAlphabet.symm false :: out h xs := by
  simp [out, enc_cons]
private lemma out_len (u : List Bool) : (out h u).length = 3 * u.length := by
  simp [out, enc_len]

private lemma start_eq (xs : List Bool) :
    initList (machine h) xs = CC h 0 false (nilS h.tm) (nilS h.tm) xs [] [] := by
  simp only [initList, CC, C, machine]
  congr 1
  funext k
  rcases k with k | k | k
  · simp [aux, stkOf, nilS] <;> rfl
  · simp [aux, stkOf, nilS] <;> rfl
  · fin_cases k <;> simp [aux, stkOf] <;> rfl
private lemma finish_eq (p : Bool) :
    C h none false (nilS h.tm) (nilS h.tm) [p] [] [] = haltList (machine h) [p] := by
  simp only [haltList, C, machine]
  congr 1
  funext k
  rcases k with k | k | k
  · simp [aux, stkOf, nilS] <;> rfl
  · simp [aux, stkOf, nilS] <;> rfl
  · fin_cases k <;> simp [aux, stkOf] <;> rfl
private lemma init_stk (xs : List (h.tm.Γ h.tm.k₀)) :
    (initList h.tm xs).stk = oneS h h.tm.k₀ xs := by
  funext k
  by_cases e : k = h.tm.k₀
  · subst k; simp [initList, oneS] <;> rfl
  · simp [initList, oneS, e] <;> rfl
private lemma halt_stk (xs : List (h.tm.Γ h.tm.k₁)) :
    (haltList h.tm xs).stk = oneS h h.tm.k₁ xs := by
  funext k
  by_cases e : k = h.tm.k₁
  · subst k; simp [haltList, oneS] <;> rfl
  · simp [haltList, oneS, e] <;> rfl

private def preN (s x y : List Bool) : ℕ :=
  (s.length + 1) + (x.length + 1) + (y.length + 1) +
  ((x.reverse ++ (delimit s).reverse).length + 1) +
  ((y.reverse ++ (delimit s).reverse).length + 1)
private lemma preN_eq (s x y : List Bool) :
    preN s x y = 5 * s.length + 2 * x.length + 2 * y.length + 7 := by
  simp [preN, length_delimit] <;> omega
private lemma preN_bound (s x y : List Bool) :
    preN s x y ≤ 3 * (delimit s ++ delimit x ++ y).length + 1 := by
  rw [preN_eq]
  simp [length_delimit] <;> omega

-- List.reverse_append was accepted by the v3 compiler.
set_option maxHeartbeats 1000000 in
private lemma pre_run (s x y : List Bool) :
    Runs h (preN s x y) (initList (machine h) (delimit s ++ delimit x ++ y))
      (emb1 h (oneS h h.tm.k₀ (inp h s y)) (initList h.tm (inp h s x))) := by
  let N := nilS h.tm
  let A := x.reverse ++ (delimit s).reverse
  let B := y.reverse ++ (delimit s).reverse
  have e1 := parseS_run h s (delimit x ++ y) [] [] N N
  have e2 := parseX_run h x y (delimit s).reverse (delimit s).reverse N N
  have e3 := copyY_run h y A (delimit s).reverse N N
  have e4 := revA_run h A B [] N
  have e5 := revB_run h B [] (oneS h h.tm.k₀ (inp h s x))
  have ar : (A.map h.inputAlphabet.symm).reverse ++ [] = inp h s x := by
    simp [A, inp, List.map_append, List.map_reverse, List.reverse_append]
  have br : (B.map h.inputAlphabet.symm).reverse ++ [] = inp h s y := by
    simp [B, inp, List.map_append, List.map_reverse, List.reverse_append]
  rw [ar] at e4
  rw [br] at e5
  have e1' : Runs h (s.length + 1)
      (CC h 0 false N N (delimit s ++ delimit x ++ y) [] [])
      (CC h 1 false N N (delimit x ++ y) (delimit s).reverse (delimit s).reverse) := by
    simpa [List.append_assoc] using e1
  have e4' : Runs h (A.length + 1) (CC h 3 false N N [] A B)
      (CC h 4 false (oneS h h.tm.k₀ (inp h s x)) N [] [] B) := by
    simpa [N, oneS_nil] using e4
  have e5' : Runs h (B.length + 1)
      (CC h 4 false (oneS h h.tm.k₀ (inp h s x)) N [] [] B)
      (C h (some (.inl h.tm.main)) false (oneS h h.tm.k₀ (inp h s x))
        (oneS h h.tm.k₀ (inp h s y)) [] [] []) := by
    simpa [N, oneS_nil] using e5
  have e := runs_add h (runs_add h (runs_add h (runs_add h e1' e2) e3) e4') e5'
  rw [start_eq]
  have hemb : emb1 h (oneS h h.tm.k₀ (inp h s y)) (initList h.tm (inp h s x)) =
      C h (some (.inl h.tm.main)) false (oneS h h.tm.k₀ (inp h s x))
        (oneS h h.tm.k₀ (inp h s y)) [] [] [] := by
    change (⟨some (.inl h.tm.main), sv h.tm false,
      stkOf h (initList h.tm (inp h s x)).stk (oneS h h.tm.k₀ (inp h s y)) [] [] []⟩ :
      (machine h).Cfg) = _
    rw [init_stk] <;> rfl
  rw [hemb]
  change Runs h (preN s x y) _ (C h (some (.inl h.tm.main)) false
    (oneS h h.tm.k₀ (inp h s x)) (oneS h h.tm.k₀ (inp h s y)) [] [] [])
  convert e using 1 <;> simp [preN, A, B] <;> omega

-- A scan iteration consumes exactly one encoded Boolean from each output.
private def OC (l : Fin 8) (p : Bool) (xs ys : List (h.tm.Γ h.tm.k₁)) : (machine h).Cfg :=
  CC h l p (oneS h h.tm.k₁ xs) (oneS h h.tm.k₁ ys) [] [] []
set_option maxHeartbeats 1000000 in
private lemma scan_step (p a b : Bool) (u v : List Bool) :
    Runs h 1 (OC h 5 p (out h (a :: u)) (out h (b :: v)))
      (OC h 5 (toggle p a b) (out h u) (out h v)) := by
  apply runs_one
  unfold OC
  rw [step_CC]
  change some (TM2.stepAux (scan h) _ _) = _
  first
  | simp [CC, C, scan, popOut1, popOut2, eval_peek1, eval_peek2, eval_pop1, eval_pop2, eval_load, eval_branch, eval_goto, out_cons, sv, putA, putB,
    hasA, hasB, aBit, bBit, next, wipe, List.head?, List.tail, Option.map, Option.isSome,
    Option.getD, cond_true, cond_false, Equiv.apply_symm_apply,
    get1, get2, upd1, upd2, oneS_at, update_oneS] <;> rfl
  | simp [CC, C, scan, popOut1, popOut2, TM2.stepAux, out_cons, sv, putA, putB,
    hasA, hasB, aBit, bBit, next, wipe, List.head?, List.tail, Option.map, Option.isSome,
    Option.getD, cond_true, cond_false, Equiv.apply_symm_apply,
    get1, get2, upd1, upd2, oneS_at, update_oneS] <;> rfl
set_option maxHeartbeats 1000000 in
private lemma scan_stop (p : Bool) (xs ys : List (h.tm.Γ h.tm.k₁))
    (e : xs = [] ∨ ys = []) : Runs h 1 (OC h 5 p xs ys) (OC h 6 p xs ys) := by
  apply runs_one
  unfold OC
  rw [step_CC]
  change some (TM2.stepAux (scan h) _ _) = _
  rcases e with e | e
  · subst xs
    cases ys <;>
      first
      | simp [CC, C, scan, eval_peek1, eval_peek2, eval_branch, eval_load, eval_goto,
          sv, putA, putB, hasA, hasB, next, wipe, List.head?, Option.map, Option.isSome,
          cond_false, get1, get2, oneS_at] <;> rfl
      | simp [CC, C, scan, TM2.stepAux, sv, putA, putB, hasA, hasB, next, wipe,
          List.head?, Option.map, Option.isSome, cond_false, get1, get2, oneS_at] <;> rfl
  · subst ys
    cases xs <;>
      first
      | simp [CC, C, scan, eval_peek1, eval_peek2, eval_branch, eval_load, eval_goto,
          sv, putA, putB, hasA, hasB, next, wipe, List.head?, Option.map, Option.isSome,
          cond_false, get1, get2, oneS_at] <;> rfl
      | simp [CC, C, scan, TM2.stepAux, sv, putA, putB, hasA, hasB, next, wipe,
          List.head?, Option.map, Option.isSome, cond_false, get1, get2, oneS_at] <;> rfl
set_option maxHeartbeats 1000000 in
private lemma drainA_run (p : Bool) (xs ys : List (h.tm.Γ h.tm.k₁)) :
    Runs h (xs.length + 1) (OC h 6 p xs ys) (OC h 7 p [] ys) := by
  induction xs with
  | nil =>
    apply runs_one
    unfold OC
    rw [step_CC]
    change some (TM2.stepAux (drainA h) _ _) = _
    first
    | simp [CC, C, drainA, popOut1, eval_pop1, eval_load, eval_branch, eval_goto, sv, putA, hasA, next, wipe,
      List.head?, List.tail, Option.map, Option.isSome, cond_false,
      get1, upd1, oneS_at, update_oneS] <;> rfl
    | simp [CC, C, drainA, popOut1, TM2.stepAux, sv, putA, hasA, next, wipe,
      List.head?, List.tail, Option.map, Option.isSome, cond_false,
      get1, upd1, oneS_at, update_oneS] <;> rfl
  | cons x xs ih =>
    have e : Runs h 1 (OC h 6 p (x :: xs) ys) (OC h 6 p xs ys) := by
      apply runs_one
      unfold OC
      rw [step_CC]
      change some (TM2.stepAux (drainA h) _ _) = _
      first
      | simp [CC, C, drainA, popOut1, eval_pop1, eval_load, eval_branch, eval_goto, sv, putA, hasA, next, wipe,
        List.head?, List.tail, Option.map, Option.isSome, cond_true,
        get1, upd1, oneS_at, update_oneS] <;> rfl
      | simp [CC, C, drainA, popOut1, TM2.stepAux, sv, putA, hasA, next, wipe,
        List.head?, List.tail, Option.map, Option.isSome, cond_true,
        get1, upd1, oneS_at, update_oneS] <;> rfl
    simpa [Nat.add_assoc] using runs_add h e ih
set_option maxHeartbeats 1000000 in
private lemma drainB_run (p : Bool) (ys : List (h.tm.Γ h.tm.k₁)) :
    Runs h (ys.length + 1) (OC h 7 p [] ys) (haltList (machine h) [p]) := by
  induction ys with
  | nil =>
    apply runs_one
    rw [← finish_eq h p, ← oneS_nil h h.tm.k₁]
    unfold OC
    rw [step_CC]
    change some (TM2.stepAux (drainB h) _ _) = _
    first
    | simp [C, drainB, popOut2, eval_pop2, eval_pushI, eval_load, eval_branch, eval_goto, eval_halt, sv, putB, hasB, List.head?, List.tail,
      Option.map, Option.isSome, cond_false, get2, getI, upd2, updI, oneS_at, update_oneS] <;> rfl
    | simp [C, drainB, popOut2, TM2.stepAux, sv, putB, hasB, List.head?, List.tail,
      Option.map, Option.isSome, cond_false, get2, getI, upd2, updI, oneS_at, update_oneS] <;> rfl
  | cons y ys ih =>
    have e : Runs h 1 (OC h 7 p [] (y :: ys)) (OC h 7 p [] ys) := by
      apply runs_one
      unfold OC
      rw [step_CC]
      change some (TM2.stepAux (drainB h) _ _) = _
      first
      | simp [CC, C, drainB, popOut2, eval_pop2, eval_pushI, eval_load, eval_branch, eval_goto, eval_halt, sv, putB, hasB, next, wipe,
        List.head?, List.tail, Option.map, Option.isSome, cond_true,
        get2, upd2, oneS_at, update_oneS] <;> rfl
      | simp [CC, C, drainB, popOut2, TM2.stepAux, sv, putB, hasB, next, wipe,
        List.head?, List.tail, Option.map, Option.isSome, cond_true,
        get2, upd2, oneS_at, update_oneS] <;> rfl
    simpa [Nat.add_assoc] using runs_add h e ih

private def par : Bool → List Bool → List Bool → Bool
  | p, a :: u, b :: v => par (toggle p a b) u v
  | p, _, _ => p
private def postN : List Bool → List Bool → ℕ
  | [], v => 3 * v.length + 3
  | u, [] => 3 * u.length + 3
  | _ :: u, _ :: v => postN u v + 1
private lemma postN_bound (u v : List Bool) :
    postN u v ≤ 3 * u.length + 3 * v.length + 3 := by
  induction u generalizing v with
  | nil => simp [postN]
  | cons a u ih =>
    cases v with
    | nil => simp [postN]
    | cons b v => have e := ih v; simp only [postN, List.length_cons]; omega
private lemma stop_run (p : Bool) (xs ys : List (h.tm.Γ h.tm.k₁))
    (e : xs = [] ∨ ys = []) :
    Runs h (xs.length + ys.length + 3) (OC h 5 p xs ys) (haltList (machine h) [p]) := by
  have r := runs_add h (runs_add h (scan_stop h p xs ys e) (drainA_run h p xs ys))
    (drainB_run h p ys)
  convert r using 1 <;> omega
private lemma post_run (p : Bool) (u v : List Bool) :
    Runs h (postN u v) (OC h 5 p (out h u) (out h v))
      (haltList (machine h) [par p u v]) := by
  induction u generalizing v p with
  | nil =>
    simpa [postN, par, out_len] using stop_run h p [] (out h v) (Or.inl rfl)
  | cons a u ih =>
    cases v with
    | nil =>
      simpa [postN, par, out_len] using stop_run h p (out h (a :: u)) [] (Or.inr rfl)
    | cons b v =>
      exact runs_add h (scan_step h p a b u v) (ih (toggle p a b) v)

-- Arithmetic on the parity bit, independent of the Turing machine.
private lemma parity_succ (n : ℕ) : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with e | e
  · have en : (n + 1) % 2 = 1 := by omega
    rw [en, e] <;> rfl
  · have en : (n + 1) % 2 = 0 := by omega
    rw [en, e] <;> rfl

private lemma parity_succ_left (n : ℕ) : ((1 + n) % 2 == 1) = !(n % 2 == 1) := by
  rw [Nat.add_comm 1 n]
  exact parity_succ n

-- The v3 compiler accepted this parity proof (List.count_cons is available).
private lemma par_correct (p : Bool) (u v : List Bool) :
    par p u v = (if p then !((List.zipWith (fun a b => a && b) u v).count true % 2 == 1)
      else (List.zipWith (fun a b => a && b) u v).count true % 2 == 1) := by
  induction u generalizing v p with
  | nil => cases p <;> simp [par, List.zipWith]
  | cons a u ih =>
    cases v with
    | nil => cases p <;> simp [par, List.zipWith]
    | cons b v =>
      rw [par, ih]
      cases a <;> cases b <;> cases p <;>
        simp [toggle, List.zipWith, List.count_cons, parity_succ, parity_succ_left]

private lemma middle1 (xs : List (h.tm.Γ h.tm.k₁)) (z : List (h.tm.Γ h.tm.k₀)) :
    emb1 h (oneS h h.tm.k₀ z) (haltList h.tm xs) =
      emb2 h (oneS h h.tm.k₁ xs) (initList h.tm z) := by
  change (⟨some (.inr (.inl h.tm.main)), sv h.tm false,
      stkOf h (haltList h.tm xs).stk (oneS h h.tm.k₀ z) [] [] []⟩ : (machine h).Cfg) =
    ⟨some (.inr (.inl h.tm.main)), sv h.tm false,
      stkOf h (oneS h h.tm.k₁ xs) (initList h.tm z).stk [] [] []⟩
  rw [halt_stk, init_stk]
private lemma middle2 (xs ys : List (h.tm.Γ h.tm.k₁)) :
    emb2 h (oneS h h.tm.k₁ xs) (haltList h.tm ys) = OC h 5 false xs ys := by
  change (⟨some (lab 5), sv h.tm false,
      stkOf h (oneS h h.tm.k₁ xs) (haltList h.tm ys).stk [] [] []⟩ : (machine h).Cfg) = _
  rw [halt_stk] <;> rfl

private lemma output_bound (a : List Bool × ℕ) :
    (bitEncode (f a)).length ≤ (bitEncode a).length +
      maxPushes h.tm * h.time.eval (bitEncode a).length := by
  have ho := h.outputsFun a
  have ht := totalLen_iterate_le h.tm ho.steps
    (initList h.tm ((bitEncode a).map h.inputAlphabet.invFun))
    (haltList h.tm ((bitEncode (f a)).map h.outputAlphabet.invFun)) ho.evals_in_steps
  rw [totalLen_initList, totalLen_haltList] at ht
  simp only [List.length_map] at ht
  calc
    _ ≤ (bitEncode a).length + ho.steps * maxPushes h.tm := ht
    _ = (bitEncode a).length + maxPushes h.tm * ho.steps := by rw [mul_comm ho.steps]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ ho.steps_le_m) _

private def target (f : List Bool × ℕ → List Bool) (p : List Bool × ℕ × ℕ) : Bool :=
  (List.zipWith (fun a b => a && b) (f (p.1, p.2.1)) (f (p.1, p.2.2))).count true % 2 == 1

set_option maxHeartbeats 1000000 in
private noncomputable def computeTarget : TM2ComputableInPolyTime bitEncode bitEncode (target f) :=
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C (maxPushes h.tm) * h.time
  { tm := machine h
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + 4 + Polynomial.C 2 * h.time + Polynomial.C 2 * P
    outputsFun := fun p => by
      rcases p with ⟨s, x, y⟩
      let S := bitEncode s
      let X := encodeNat x
      let Y := encodeNat y
      let n := (bitEncode (s, x, y)).length
      let u := f (s, x)
      let v := f (s, y)
      let hx := h.outputsFun (s, x)
      let hy := h.outputsFun (s, y)
      have ep : bitEncode (s, x, y) = delimit S ++ delimit X ++ Y := by
        first
        | (change delimit S ++ (delimit X ++ Y) = delimit S ++ delimit X ++ Y
           simp only [List.append_assoc] <;> rfl)
        | (rw [enc_pair, enc_pair]
           <;> change delimit S ++ (delimit X ++ Y) = delimit S ++ delimit X ++ Y
           <;> simp only [List.append_assoc] <;> rfl)
      have ex : bitEncode (s, x) = delimit S ++ X := rfl
      have ey : bitEncode (s, y) = delimit S ++ Y := rfl
      have nx : (bitEncode (s, x)).length ≤ n := by
        rw [ex]; dsimp only [n]; rw [ep]
        simp [length_delimit] <;> omega
      have ny : (bitEncode (s, y)).length ≤ n := by
        rw [ey]; dsimp only [n]; rw [ep]
        simp [length_delimit] <;> omega
      have hpre := pre_run h S X Y
      have hxrun : Runs h hx.steps
          (emb1 h (oneS h h.tm.k₀ (inp h S Y)) (initList h.tm (inp h S X)))
          (emb1 h (oneS h h.tm.k₀ (inp h S Y)) (haltList h.tm (out h u))) := by
        apply sim1_run
        exact hx.evals_in_steps
      have hyrun : Runs h hy.steps
          (emb2 h (oneS h h.tm.k₁ (out h u)) (initList h.tm (inp h S Y)))
          (emb2 h (oneS h h.tm.k₁ (out h u)) (haltList h.tm (out h v))) := by
        apply sim2_run
        exact hy.evals_in_steps
      rw [middle1 h (out h u) (inp h S Y)] at hxrun
      rw [middle2 h] at hyrun
      have hpost := post_run h false u v
      have hr := runs_add h (runs_add h (runs_add h hpre hxrun) hyrun) hpost
      have hb : par false u v = target f (s, x, y) := by
        rw [par_correct] <;> simp [target, u, v]
      rw [hb] at hr
      have hpx : hx.steps ≤ h.time.eval n := hx.steps_le_m.trans (poly_eval_mono h.time nx)
      have hpy : hy.steps ≤ h.time.eval n := hy.steps_le_m.trans (poly_eval_mono h.time ny)
      have hp : preN S X Y ≤ 3 * n + 1 := by
        dsimp only [n]; rw [ep]; exact preN_bound S X Y
      have hP : P.eval n = n + maxPushes h.tm * h.time.eval n := by simp [P]
      have hu : 3 * u.length ≤ P.eval n := by
        have e := output_bound h (s, x)
        rw [enc_len] at e
        rw [hP]
        have e' := Nat.mul_le_mul_left (maxPushes h.tm) (poly_eval_mono h.time nx)
        exact e.trans (Nat.add_le_add nx e')
      have hv : 3 * v.length ≤ P.eval n := by
        have e := output_bound h (s, y)
        rw [enc_len] at e
        rw [hP]
        have e' := Nat.mul_le_mul_left (maxPushes h.tm) (poly_eval_mono h.time ny)
        exact e.trans (Nat.add_le_add ny e')
      have hpostb := postN_bound u v
      refine ⟨⟨postN u v + (hy.steps + (hx.steps + preN S X Y)), ?_⟩, ?_⟩
      · change (flip bind (machine h).step)^[postN u v + (hy.steps + (hx.steps + preN S X Y))]
          (some (initList (machine h) ((bitEncode (s, x, y)).map (Equiv.refl Bool).invFun))) =
          some (haltList (machine h) ((bitEncode (target f (s, x, y))).map (Equiv.refl Bool).invFun))
        have em (l : List Bool) : l.map (Equiv.refl Bool).invFun = l := by
          induction l with
          | nil => rfl
          | cons a l ih =>
            change a :: l.map (Equiv.refl Bool).invFun = a :: l
            rw [ih]
        rw [ep]
        unfold Runs at hr
        convert hr using 4 <;> first | exact em _ | exact congrArg _ (em _)
      · change postN u v + (hy.steps + (hx.steps + preN S X Y)) ≤
          (Polynomial.C 3 * Polynomial.X + 4 + Polynomial.C 2 * h.time + Polynomial.C 2 * P).eval n
        have ht : (Polynomial.C 3 * Polynomial.X + 4 + Polynomial.C 2 * h.time + Polynomial.C 2 * P).eval n =
            3 * n + 4 + 2 * h.time.eval n + 2 * P.eval n := by
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        rw [ht]
        omega }

end Machine
end OMA.Proof_Erdos78_erdos_78_R3_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R3.H2 := by
  intro f ⟨hf⟩
  exact ⟨OMA.Proof_Erdos78_erdos_78_R3_H2.computeTarget hf⟩
