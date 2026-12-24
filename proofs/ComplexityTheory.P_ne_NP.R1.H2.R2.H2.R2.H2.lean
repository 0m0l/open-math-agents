import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2

/-!
Proof of `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2`:
Constructs a polynomial-time pinning function `pin (x, w) = x ++ encodeUnits w 0`
that appends unit 3-SAT clauses `((w[i], i), (w[i], i), (w[i], i))` for each bit `w[i]`
of `w`. A 5-stack, 8-state `FinTM2` computes `pin` in quadratic time `O((|x| + |w|)^2)`.
-/

namespace Proof_R1_H2_R2_H2_R2_H2

open Turing ComplexityTheory BitstringEncoding Function

private def unaryP : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def litP : List Bool → Option ((Bool × ℕ) × List Bool) := fun
  | [] => none
  | p :: rest => (unaryP rest).map (fun a => ((p, a.1), a.2))

private def clauseP : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
  fun bits => do
    let (a, rest) ← litP bits
    let (b, rest) ← litP rest
    let (c, rest) ← litP rest
    some ((a, b, c), rest)

private def formulaP : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ previous bits => if bits.isEmpty then some [] else do
      let (c, rest) ← clauseP bits
      let cs ← previous rest
      some (c :: cs))

private def unitLit (b : Bool) (i : ℕ) : List Bool :=
  b :: List.replicate i true ++ [false]

private def unitClause (b : Bool) (i : ℕ) : List Bool :=
  unitLit b i ++ unitLit b i ++ unitLit b i

private def encodeUnits : List Bool → ℕ → List Bool
  | [], _ => []
  | b :: rest, i => unitClause b i ++ encodeUnits rest (i + 1)

private def unitClausesList : List Bool → ℕ → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))
  | [], _ => []
  | b :: rest, i => ((b, i), (b, i), (b, i)) :: unitClausesList rest (i + 1)

private def pinFn (p : List Bool × List Bool) : List Bool :=
  p.1 ++ encodeUnits p.2 0

private lemma unaryP_append (i : ℕ) (rest : List Bool) :
    unaryP (List.replicate i true ++ false :: rest) = some (i, rest) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append]
    change (unaryP (List.replicate i true ++ false :: rest)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]
    rfl

private lemma litP_unitLit (b : Bool) (i : ℕ) (rest : List Bool) :
    litP (unitLit b i ++ rest) = some ((b, i), rest) := by
  unfold unitLit litP
  simp only [List.cons_append, List.append_assoc, List.singleton_append]
  rw [unaryP_append]
  rfl

private lemma clauseP_unitClause (b : Bool) (i : ℕ) (rest : List Bool) :
    clauseP (unitClause b i ++ rest) = some (((b, i), (b, i), (b, i)), rest) := by
  unfold unitClause clauseP
  simp only [List.append_assoc, litP_unitLit, bind, Option.bind]

private lemma unaryP_len_lt {s rest : List Bool} {n : ℕ} (h : unaryP s = some (n, rest)) :
    rest.length < s.length := by
  induction s generalizing n rest with
  | nil => simp [unaryP] at h
  | cons b t ih =>
    cases b
    · simp only [unaryP, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp
    · change (unaryP t).map (fun p => (p.1 + 1, p.2)) = some (n, rest) at h
      cases ht : unaryP t with
      | none => rw [ht] at h; simp at h
      | some p =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have := ih ht
        simp; omega

private lemma litP_len_lt {s rest : List Bool} {l : Bool × ℕ} (h : litP s = some (l, rest)) :
    rest.length < s.length := by
  cases s with
  | nil => simp [litP] at h
  | cons p t =>
    simp only [litP] at h
    cases hu : unaryP t with
    | none => rw [hu] at h; simp at h
    | some a =>
      rw [hu] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have := unaryP_len_lt hu
      simp; omega

private lemma clauseP_len_lt {s rest : List Bool} {c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)}
    (h : clauseP s = some (c, rest)) : rest.length < s.length := by
  unfold clauseP at h
  cases h1 : litP s with
  | none => rw [h1] at h; simp at h
  | some p1 =>
    rw [h1] at h; simp only [bind, Option.bind] at h
    cases h2 : litP p1.2 with
    | none => rw [h2] at h; simp at h
    | some p2 =>
      rw [h2] at h; simp only [bind, Option.bind] at h
      cases h3 : litP p2.2 with
      | none => rw [h3] at h; simp at h
      | some p3 =>
        rw [h3] at h
        simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have := litP_len_lt h1
        have := litP_len_lt h2
        have := litP_len_lt h3
        omega

private lemma unaryP_append_extra {s rest extra : List Bool} {n : ℕ}
    (h : unaryP s = some (n, rest)) :
    unaryP (s ++ extra) = some (n, rest ++ extra) := by
  induction s generalizing n rest with
  | nil => simp [unaryP] at h
  | cons b t ih =>
    cases b
    · simp only [unaryP, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · change (unaryP t).map (fun p => (p.1 + 1, p.2)) = some (n, rest) at h
      cases ht : unaryP t with
      | none => rw [ht] at h; simp at h
      | some p =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change (unaryP (t ++ extra)).map (fun p => (p.1 + 1, p.2)) = _
        rw [ih ht]
        rfl

private lemma litP_append_extra {s rest extra : List Bool} {l : Bool × ℕ}
    (h : litP s = some (l, rest)) :
    litP (s ++ extra) = some (l, rest ++ extra) := by
  cases s with
  | nil => simp [litP] at h
  | cons p t =>
    simp only [litP] at h
    cases hu : unaryP t with
    | none => rw [hu] at h; simp at h
    | some a =>
      rw [hu] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.cons_append, litP, unaryP_append_extra hu]
      rfl

private lemma clauseP_append_extra {s rest extra : List Bool}
    {c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)}
    (h : clauseP s = some (c, rest)) :
    clauseP (s ++ extra) = some (c, rest ++ extra) := by
  unfold clauseP at h ⊢
  cases h1 : litP s with
  | none => rw [h1] at h; simp at h
  | some p1 =>
    rw [h1] at h; simp only [bind, Option.bind] at h
    cases h2 : litP p1.2 with
    | none => rw [h2] at h; simp at h
    | some p2 =>
      rw [h2] at h; simp only [bind, Option.bind] at h
      cases h3 : litP p2.2 with
      | none => rw [h3] at h; simp at h
      | some p3 =>
        rw [h3] at h
        simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [litP_append_extra h1, litP_append_extra h2, litP_append_extra h3,
          bind, Option.bind]

private lemma formulaP_succ (k : ℕ) (s : List Bool) :
    formulaP (k + 1) s =
      if s.isEmpty then some []
      else (do
        let (c, r) ← clauseP s
        let cs ← formulaP k r
        some (c :: cs)) := rfl

private lemma formulaP_mono :
    ∀ (k1 k2 : ℕ) (s : List Bool) (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))),
      k1 ≤ k2 → formulaP k1 s = some cs → formulaP k2 s = some cs := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 s cs _ h
    cases s with
    | nil =>
      cases k2 <;> simp [formulaP] at h ⊢ <;> exact h
    | cons _ _ => simp [formulaP] at h
  | succ k1 ih =>
    intro k2 s cs hk h
    cases k2 with
    | zero => omega
    | succ k2 =>
      cases s with
      | nil => simp [formulaP] at h ⊢; exact h
      | cons b t =>
        rw [formulaP_succ] at h ⊢
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc : clauseP (b :: t) with
        | none => rw [hc] at h; simp at h
        | some p =>
          rw [hc] at h
          simp only [bind, Option.bind] at h ⊢
          cases hf : formulaP k1 p.2 with
          | none => rw [hf] at h; simp at h
          | some cs' =>
            rw [hf] at h
            simp only [bind, Option.bind, Option.some.injEq] at h
            rw [ih k2 p.2 cs' (by omega) hf]
            simpa [bind, Option.bind] using h

private lemma formulaP_encodeUnits :
    ∀ (w : List Bool) (i k : ℕ), w.length ≤ k →
      formulaP k (encodeUnits w i) = some (unitClausesList w i) := by
  intro w
  induction w with
  | nil =>
    intro i k _
    cases k <;> rfl
  | cons b rest ih =>
    intro i k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [encodeUnits, unitClausesList]
      have hne : (unitClause b i ++ encodeUnits rest (i + 1)).isEmpty = false := by
        simp [unitClause, unitLit]
      change (if (unitClause b i ++ encodeUnits rest (i + 1)).isEmpty then some [] else do
        let (c, r) ← clauseP (unitClause b i ++ encodeUnits rest (i + 1))
        let cs ← formulaP k r
        some (c :: cs)) = _
      rw [hne, if_neg Bool.false_ne_true, clauseP_unitClause]
      simp only [bind, Option.bind]
      rw [ih (i + 1) k (by simp at hk; omega)]

private lemma formulaP_append :
    ∀ (k1 : ℕ) (s extra : List Bool) (cs1 cs2 : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (k2 : ℕ),
      formulaP k1 s = some cs1 →
      formulaP k2 extra = some cs2 →
      formulaP (k1 + k2) (s ++ extra) = some (cs1 ++ cs2) := by
  intro k1
  induction k1 with
  | zero =>
    intro s extra cs1 cs2 k2 h1 h2
    cases s with
    | nil =>
      simp [formulaP] at h1
      subst h1
      simpa using h2
    | cons _ _ => simp [formulaP] at h1
  | succ k1 ih =>
    intro s extra cs1 cs2 k2 h1 h2
    cases s with
    | nil =>
      simp [formulaP] at h1
      subst h1
      simpa using formulaP_mono k2 (k1 + 1 + k2) extra cs2 (by omega) h2
    | cons b t =>
      rw [formulaP_succ] at h1
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h1
      cases hc : clauseP (b :: t) with
      | none => rw [hc] at h1; simp at h1
      | some p =>
        rw [hc] at h1
        simp only [bind, Option.bind] at h1
        cases hf : formulaP k1 p.2 with
        | none => rw [hf] at h1; simp at h1
        | some cs' =>
          rw [hf] at h1
          simp only [bind, Option.bind, Option.some.injEq] at h1
          subst h1
          have hadd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
          rw [hadd, formulaP_succ]
          simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [show b :: (t ++ extra) = (b :: t) ++ extra from rfl, clauseP_append_extra hc]
          simp only [bind, Option.bind]
          rw [ih p.2 extra cs' cs2 k2 hf h2]

private lemma encodeUnits_len_ge (w : List Bool) (i : ℕ) :
    w.length ≤ (encodeUnits w i).length := by
  induction w generalizing i with
  | nil => simp [encodeUnits]
  | cons b rest ih =>
    simp only [encodeUnits, List.length_cons, List.length_append, unitClause, unitLit,
      List.length_replicate]
    have := ih (i + 1)
    omega

private lemma encodeUnits_len_le (w : List Bool) (i : ℕ) :
    (encodeUnits w i).length ≤ 3 * w.length * (i + w.length + 2) := by
  induction w generalizing i with
  | nil => simp [encodeUnits]
  | cons b rest ih =>
    simp only [encodeUnits, List.length_cons, List.length_append, List.length_nil, unitClause,
      unitLit, List.length_replicate]
    have hrest := ih (i + 1)
    have h1 : 3 * rest.length * (i + 1 + rest.length + 2) ≤ 3 * rest.length * (i + (rest.length + 1) + 2) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith

private lemma formulaP_pin (x w : List Bool) (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))
    (hx : formulaP x.length x = some cs) :
    formulaP (pinFn (x, w)).length (pinFn (x, w)) = some (cs ++ unitClausesList w 0) := by
  unfold pinFn
  have h1 := formulaP_encodeUnits w 0 (encodeUnits w 0).length (encodeUnits_len_ge w 0)
  have h2 := formulaP_append x.length x (encodeUnits w 0) cs (unitClausesList w 0)
    (encodeUnits w 0).length hx h1
  simpa [List.length_append] using h2

-- ==================== TM2 IMPLEMENTATION FOR pinFn ====================

private inductive Stk : Type
  | inp | out | rev | idx | cur
  deriving DecidableEq

private instance : Fintype Stk :=
  Fintype.ofList [.inp, .out, .rev, .idx, .cur] (by intro x; cases x <;> simp)

private inductive Ph : Type
  | pX | pW | e0 | e1 | e2 | inc | clearIdx | encOut
  deriving DecidableEq

private instance : Fintype Ph :=
  Fintype.ofList [.pX, .pW, .e0, .e1, .e2, .inc, .clearIdx, .encOut] (by intro x; cases x <;> simp)

private def prg : Ph → TM2.Stmt (fun _ : Stk => Bool) Ph (Bool × Bool)
  | .pX =>
    .pop .inp (fun v b => (v.1, b.getD false))
      (.branch (fun v => v.2)
        (.pop .inp (fun v _ => v)
          (.pop .inp (fun v _ => v)
            (.pop .inp (fun v b => (v.1, b.getD false))
              (.push .rev (fun v => v.2)
                (.pop .inp (fun v _ => v)
                  (.pop .inp (fun v _ => v)
                    (.goto fun _ => .pX)))))))
        (.goto fun _ => .pW))
  | .pW =>
    .pop .inp (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.pop .inp (fun _ b => (b.getD false, false))
          (.pop .inp (fun v _ => v)
            (.push .rev (fun v => v.1)
              (.goto fun _ => .e0))))
        (.goto fun _ => .clearIdx))
  | .e0 =>
    .pop .idx (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.push .cur (fun _ => true)
          (.push .rev (fun _ => true)
            (.goto fun _ => .e0)))
        (.push .rev (fun _ => false)
          (.push .rev (fun v => v.1)
            (.goto fun _ => .e1))))
  | .e1 =>
    .pop .cur (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.push .idx (fun _ => true)
          (.push .rev (fun _ => true)
            (.goto fun _ => .e1)))
        (.push .rev (fun _ => false)
          (.push .rev (fun v => v.1)
            (.goto fun _ => .e2))))
  | .e2 =>
    .pop .idx (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.push .cur (fun _ => true)
          (.push .rev (fun _ => true)
            (.goto fun _ => .e2)))
        (.push .rev (fun _ => false)
          (.goto fun _ => .inc)))
  | .inc =>
    .pop .cur (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.push .idx (fun _ => true)
          (.goto fun _ => .inc))
        (.push .idx (fun _ => true)
          (.goto fun _ => .pW)))
  | .clearIdx =>
    .pop .idx (fun v b => (v.1, b.isSome))
      (.branch (fun v => v.2)
        (.goto fun _ => .clearIdx)
        (.goto fun _ => .encOut))
  | .encOut =>
    .pop .rev (fun _ b => (b.getD false, b.isSome))
      (.branch (fun v => v.2)
        (.push .out (fun _ => false)
          (.push .out (fun v => v.1)
            (.push .out (fun _ => true)
              (.goto fun _ => .encOut))))
        .halt)

private def tmPin : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Ph
  main := .pX
  σ := Bool × Bool
  initialState := (false, false)
  m := prg

private def mk (i o r idx c : List Bool) : ∀ s : Stk, List Bool
  | .inp => i
  | .out => o
  | .rev => r
  | .idx => idx
  | .cur => c

private lemma run_pX (w : List Bool) :
    ∀ (x rev : List Bool) (v : Bool × Bool),
      (flip bind tmPin.step)^[x.length + 1]
        (some { l := some .pX, var := v, stk := mk (delimit (bitEncode x) ++ bitEncode w) [] rev [] [] }) =
      some { l := some .pW, var := (v.1, false), stk := mk (bitEncode w) [] (x.reverse ++ rev) [] [] } := by
  intro x
  induction x with
  | nil =>
    intro rev v
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hdel : delimit (bitEncode ([] : List Bool)) ++ bitEncode w = false :: bitEncode w := by
      unfold bitEncode delimit; rfl
    rw [hdel]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [List.head?_cons, List.tail_cons, Option.getD_some, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update]
  | cons b t ih =>
    intro rev v
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .pX, var := v, stk := mk (delimit (bitEncode (b :: t)) ++ bitEncode w) [] rev [] [] }) =
        some { l := some .pX, var := (v.1, b), stk := mk (delimit (bitEncode t) ++ bitEncode w) [] (b :: rev) [] [] } := by
      have hdel : delimit (bitEncode (b :: t)) ++ bitEncode w =
          true :: true :: true :: b :: true :: false :: (delimit (bitEncode t) ++ bitEncode w) := rfl
      rw [hdel]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update]
    rw [h1, ih (b :: rev) (v.1, b)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_e0 (inp : List Bool) (b : Bool) :
    ∀ (k c : ℕ) (rev : List Bool) (v2 : Bool),
      (flip bind tmPin.step)^[k + 1]
        (some { l := some .e0, var := (b, v2),
                stk := mk inp [] rev (List.replicate k true) (List.replicate c true) }) =
      some { l := some .e1, var := (b, false),
             stk := mk inp [] (b :: false :: List.replicate k true ++ rev) [] (List.replicate (k + c) true) } := by
  intro k
  induction k with
  | zero =>
    intro c rev v2
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update]
  | succ k ih =>
    intro c rev v2
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .e0, var := (b, v2),
                stk := mk inp [] rev (List.replicate (k + 1) true) (List.replicate c true) }) =
        some { l := some .e0, var := (b, true),
               stk := mk inp [] (true :: rev) (List.replicate k true) (List.replicate (c + 1) true) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (c + 1) (true :: rev) true]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s
    all_goals try rfl
    · simp only [mk, List.cons_append]
      congr 2
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [mk]; congr 1; omega

private lemma run_e1 (inp : List Bool) (b : Bool) :
    ∀ (k c : ℕ) (rev : List Bool) (v2 : Bool),
      (flip bind tmPin.step)^[k + 1]
        (some { l := some .e1, var := (b, v2),
                stk := mk inp [] rev (List.replicate c true) (List.replicate k true) }) =
      some { l := some .e2, var := (b, false),
             stk := mk inp [] (b :: false :: List.replicate k true ++ rev) (List.replicate (k + c) true) [] } := by
  intro k
  induction k with
  | zero =>
    intro c rev v2
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update]
  | succ k ih =>
    intro c rev v2
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .e1, var := (b, v2),
                stk := mk inp [] rev (List.replicate c true) (List.replicate (k + 1) true) }) =
        some { l := some .e1, var := (b, true),
               stk := mk inp [] (true :: rev) (List.replicate (c + 1) true) (List.replicate k true) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (c + 1) (true :: rev) true]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s
    all_goals try rfl
    · simp only [mk, List.cons_append]
      congr 2
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [mk]; congr 1; omega

private lemma run_e2 (inp : List Bool) (b : Bool) :
    ∀ (k c : ℕ) (rev : List Bool) (v2 : Bool),
      (flip bind tmPin.step)^[k + 1]
        (some { l := some .e2, var := (b, v2),
                stk := mk inp [] rev (List.replicate k true) (List.replicate c true) }) =
      some { l := some .inc, var := (b, false),
             stk := mk inp [] (false :: List.replicate k true ++ rev) [] (List.replicate (k + c) true) } := by
  intro k
  induction k with
  | zero =>
    intro c rev v2
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update]
  | succ k ih =>
    intro c rev v2
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .e2, var := (b, v2),
                stk := mk inp [] rev (List.replicate (k + 1) true) (List.replicate c true) }) =
        some { l := some .e2, var := (b, true),
               stk := mk inp [] (true :: rev) (List.replicate k true) (List.replicate (c + 1) true) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (c + 1) (true :: rev) true]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s
    all_goals try rfl
    · simp only [mk, List.cons_append]
      congr 1
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [mk]; congr 1; omega

private lemma run_inc (inp rev : List Bool) (b : Bool) :
    ∀ (k c : ℕ) (v2 : Bool),
      (flip bind tmPin.step)^[k + 1]
        (some { l := some .inc, var := (b, v2),
                stk := mk inp [] rev (List.replicate c true) (List.replicate k true) }) =
      some { l := some .pW, var := (b, false),
             stk := mk inp [] rev (List.replicate (k + c + 1) true) [] } := by
  intro k
  induction k with
  | zero =>
    intro c v2
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update, List.replicate_succ]
  | succ k ih =>
    intro c v2
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .inc, var := (b, v2),
                stk := mk inp [] rev (List.replicate c true) (List.replicate (k + 1) true) }) =
        some { l := some .inc, var := (b, true),
               stk := mk inp [] rev (List.replicate (c + 1) true) (List.replicate k true) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (c + 1) true]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma unitClause_reverse (b : Bool) (i : ℕ) (rev : List Bool) :
    false :: List.replicate i true ++
      (b :: false :: List.replicate i true ++
        (b :: false :: List.replicate i true ++ (b :: rev))) =
    (unitClause b i).reverse ++ rev := by
  unfold unitClause unitLit
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.nil_append, List.append_assoc, List.cons_append, List.singleton_append]

private lemma run_pW :
    ∀ (w : List Bool) (i : ℕ) (rev : List Bool) (v : Bool × Bool),
      ∃ sW v', sW ≤ w.length * (4 * (i + w.length) + 5) + 1 ∧
        (flip bind tmPin.step)^[sW]
          (some { l := some .pW, var := v, stk := mk (bitEncode w) [] rev (List.replicate i true) [] }) =
        some { l := some .clearIdx, var := v',
               stk := mk [] [] ((encodeUnits w i).reverse ++ rev) (List.replicate (i + w.length) true) [] } := by
  intro w
  induction w with
  | nil =>
    intro i rev v
    refine ⟨1, (v.1, false), by simp, ?_⟩
    rw [Function.iterate_one]
    have henc : bitEncode ([] : List Bool) = [] := by unfold bitEncode; rfl
    rw [henc]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update, encodeUnits]
  | cons b rest ih =>
    intro i rev v
    have h1 : flip bind tmPin.step
        (some { l := some .pW, var := v, stk := mk (bitEncode (b :: rest)) [] rev (List.replicate i true) [] }) =
        some { l := some .e0, var := (b, false),
               stk := mk (bitEncode rest) [] (b :: rev) (List.replicate i true) [] } := by
      have henc : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
      rw [henc]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update]
    have he0 := run_e0 (bitEncode rest) b i 0 (b :: rev) false
    simp only [List.replicate_zero, Nat.add_zero] at he0
    have he1 := run_e1 (bitEncode rest) b i 0 (b :: false :: List.replicate i true ++ (b :: rev)) false
    simp only [List.replicate_zero, Nat.add_zero] at he1
    have he2 := run_e2 (bitEncode rest) b i 0
      (b :: false :: List.replicate i true ++ (b :: false :: List.replicate i true ++ (b :: rev))) false
    simp only [List.replicate_zero, Nat.add_zero] at he2
    rw [unitClause_reverse] at he2
    have hinc := run_inc (bitEncode rest) ((unitClause b i).reverse ++ rev) b i 0 false
    simp only [List.replicate_zero, Nat.add_zero] at hinc
    obtain ⟨sR, v', hsR, hrunR⟩ := ih (i + 1) ((unitClause b i).reverse ++ rev) (b, false)
    refine ⟨sR + (i + 1) + (i + 1) + (i + 1) + (i + 1) + 1, v', ?_, ?_⟩
    · simp only [List.length_cons]
      have h1' : rest.length * (4 * (i + 1 + rest.length) + 5) =
          rest.length * (4 * (i + (rest.length + 1)) + 5) := by congr 2; omega
      have h2' : (rest.length + 1) * (4 * (i + (rest.length + 1)) + 5) =
          rest.length * (4 * (i + (rest.length + 1)) + 5) + (4 * (i + (rest.length + 1)) + 5) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
          Function.iterate_add_apply, he0,
          Function.iterate_add_apply, he1,
          Function.iterate_add_apply, he2,
          Function.iterate_add_apply, hinc, hrunR]
      congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s
      all_goals try rfl
      · simp only [mk, encodeUnits, List.reverse_append, List.append_assoc]
      · simp only [mk, List.length_cons]; congr 1; omega

private lemma run_clearIdx (rev : List Bool) :
    ∀ (k : ℕ) (v : Bool × Bool),
      (flip bind tmPin.step)^[k + 1]
        (some { l := some .clearIdx, var := v, stk := mk [] [] rev (List.replicate k true) [] }) =
      some { l := some .encOut, var := (v.1, false), stk := mk [] [] rev [] [] } := by
  intro k
  induction k with
  | zero =>
    intro v
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update]
  | succ k ih =>
    intro v
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .clearIdx, var := v, stk := mk [] [] rev (List.replicate (k + 1) true) [] }) =
        some { l := some .clearIdx, var := (v.1, true), stk := mk [] [] rev (List.replicate k true) [] } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update]
    rw [h1, ih (v.1, true)]

private lemma run_encOut :
    ∀ (out acc : List Bool) (v : Bool × Bool),
      (flip bind tmPin.step)^[out.length + 1]
        (some { l := some .encOut, var := v, stk := mk [] acc out.reverse [] [] }) =
      some { l := none, var := (false, false), stk := mk [] (bitEncode out ++ acc) [] [] [] } := by
  intro out
  induction out using List.reverseRecOn with
  | nil =>
    intro acc v
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      List.reverse_nil, List.head?_nil, List.tail_nil, Option.isSome_none, Option.getD_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s <;> simp [mk, update, bitEncode] <;> rfl
  | append_singleton t b ih =>
    intro acc v
    rw [List.length_append, List.length_singleton, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind tmPin.step
        (some { l := some .encOut, var := v, stk := mk [] acc (t ++ [b]).reverse [] [] }) =
        some { l := some .encOut, var := (b, true),
               stk := mk [] (true :: b :: false :: acc) t.reverse [] [] } := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, tmPin, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> simp [mk, update]
    rw [h1, ih (true :: b :: false :: acc) (b, true)]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    cases s
    all_goals try rfl
    simp only [mk]
    have hbe : bitEncode (t ++ [b]) = bitEncode t ++ [true, b, false] := by
      clear h1 ih
      induction t with
      | nil => rfl
      | cons c cs iht =>
        change true :: c :: false :: bitEncode (cs ++ [b]) =
          true :: c :: false :: (bitEncode cs ++ [true, b, false])
        rw [iht]
    rw [hbe, List.append_assoc]
    rfl

private lemma len_bitEncode_pair (p : List Bool × List Bool) :
    (bitEncode p).length = 6 * p.1.length + 1 + 3 * p.2.length := by
  have hlist : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih =>
      change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
      simp [ih]; omega
  have hdel : ∀ l : List Bool, (delimit l).length = 2 * l.length + 1 := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih => simp [delimit, ih]; omega
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, hdel, hlist, hlist]
  omega

private lemma pinFn_isPolyTime : IsPolyTime pinFn := by
  let poly : Polynomial ℕ := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 20
  refine ⟨{
    tm := tmPin
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := poly
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨x, w⟩
  have hL : (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := len_bitEncode_pair (x, w)
  have h_ex : ∃ s ≤ poly.eval (bitEncode (x, w)).length,
      (flip bind tmPin.step)^[s] (some (initList tmPin (bitEncode (x, w)))) =
        some (haltList tmPin (bitEncode (pinFn (x, w)))) := by
    have hinit : initList tmPin (bitEncode (x, w)) =
        { l := some .pX, var := (false, false),
          stk := mk (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] } := by
      apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> rfl
    have hpx := run_pX w x [] (false, false)
    simp only [List.append_nil] at hpx
    obtain ⟨sW, v', hsW, hrunW⟩ := run_pW w 0 x.reverse (false, false)
    simp only [List.replicate_zero, Nat.zero_add] at hsW hrunW
    have hrev : (encodeUnits w 0).reverse ++ x.reverse = (pinFn (x, w)).reverse := by
      simp [pinFn, List.reverse_append]
    rw [hrev] at hrunW
    have hcl := run_clearIdx (pinFn (x, w)).reverse w.length v'
    have heo := run_encOut (pinFn (x, w)) [] (v'.1, false)
    simp only [List.append_nil] at heo
    have hhalt : { l := none, var := (false, false), stk := mk [] (bitEncode (pinFn (x, w))) [] [] [] } =
        haltList tmPin (bitEncode (pinFn (x, w))) := by
      apply congrArg (TM2.Cfg.mk _ _); funext s
      cases s <;> rfl
    refine ⟨(pinFn (x, w)).length + 1 + (w.length + 1) + sW + (x.length + 1), ?_, ?_⟩
    · set L := (bitEncode (x, w)).length
      have hpoly : poly.eval L = 12 * L ^ 2 + 20 * L + 20 := by
        simp [poly]
      rw [hpoly]
      have hpin_len : (pinFn (x, w)).length ≤ x.length + 3 * w.length * (w.length + 2) := by
        unfold pinFn
        dsimp only
        rw [List.length_append]
        have := encodeUnits_len_le w 0
        simp only [Nat.zero_add] at this
        omega
      have hxL : x.length ≤ L := by omega
      have hwL : w.length ≤ L := by omega
      have hw2 : w.length * w.length ≤ L ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hwL hwL
      nlinarith
    · rw [hinit, Function.iterate_add_apply, hpx, Function.iterate_add_apply, hrunW,
          Function.iterate_add_apply, hcl, heo, hhalt]
  refine ⟨⟨Classical.choose h_ex, ?_⟩, (Classical.choose_spec h_ex).1⟩
  have hspec := (Classical.choose_spec h_ex).2
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode (x, w)) = bitEncode (x, w) := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode (pinFn (x, w))) = bitEncode (pinFn (x, w)) := List.map_id _
  exact (congrArg (fun l : List Bool =>
    (flip bind tmPin.step)^[Classical.choose h_ex] (some (initList tmPin l))) hin).trans
    (hspec.trans (congrArg (fun l => some (haltList tmPin l)) hout.symm))

-- ==================== SEMANTIC CORRECTNESS ====================

private lemma unitClausesList_bounds :
    ∀ (w : List Bool) (i B : ℕ), i + w.length ≤ B →
      (unitClausesList w i).all (fun c =>
        decide (c.1.2 < B) && decide (c.2.1.2 < B) && decide (c.2.2.2 < B)) = true := by
  intro w
  induction w with
  | nil => intro _ _ _; rfl
  | cons b rest ih =>
    intro i B hB
    simp only [unitClausesList, List.all_cons, List.length_cons] at hB ⊢
    rw [ih (i + 1) B (by omega)]
    have hi : i < B := by omega
    simp [hi]

private lemma unitClausesList_sat_iff :
    ∀ (w : List Bool) (i : ℕ) (u : List Bool),
      ((unitClausesList w i).all (fun c =>
        (u[c.1.2]?.getD false == c.1.1) ||
        (u[c.2.1.2]?.getD false == c.2.1.1) ||
        (u[c.2.2.2]?.getD false == c.2.2.1)) = true) ↔
      ∀ j, j < w.length → u[i + j]?.getD false = w[j]?.getD false := by
  intro w
  induction w with
  | nil =>
    intro i u
    simp [unitClausesList]
  | cons b rest ih =>
    intro i u
    simp only [unitClausesList, List.all_cons, Bool.and_eq_true, Bool.or_self, beq_iff_eq,
      ih (i + 1) u]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        simp only [List.length_cons] at hj
        have := hrest j (by omega)
        have hidx : i + (j + 1) = i + 1 + j := by omega
        simpa [hidx] using this
    · intro hall
      refine ⟨by simpa using hall 0 (by simp), fun j hj => ?_⟩
      have := hall (j + 1) (by simp; omega)
      have hidx : i + 1 + j = i + (j + 1) := by omega
      simpa [hidx] using this

private def checkForm (x u : List Bool) : Bool :=
  match formulaP x.length x with
  | none => false
  | some cs =>
    let value := fun (l : Bool × ℕ) => u[l.2]?.getD false == l.1
    cs.all (fun c => decide (c.1.2 < x.length + 1) &&
      decide (c.2.1.2 < x.length + 1) && decide (c.2.2.2 < x.length + 1)) &&
      cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)

end Proof_R1_H2_R2_H2_R2_H2

open Proof_R1_H2_R2_H2_R2_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2
  extract_lets Lit Clause unary lit clause formula R L
  have hunary_eq : ∀ s, unary s = unaryP s := fun _ => rfl
  have hlit_eq : ∀ s, lit s = litP s := by
    intro s; cases s <;> rfl
  have hclause_eq : ∀ s, clause s = clauseP s := by
    intro s
    change (do let (a, r) ← lit s; let (b, r) ← lit r; let (c, r) ← lit r; some ((a, b, c), r)) =
           (do let (a, r) ← litP s; let (b, r) ← litP r; let (c, r) ← litP r; some ((a, b, c), r))
    simp only [hlit_eq]
    cases litP s with
    | none => rfl
    | some a =>
      cases litP a.2 with
      | none => rfl
      | some b =>
        cases litP b.2 <;> rfl
  have hform_eq : ∀ k s, formula k s = formulaP k s := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      change (if s.isEmpty then some [] else Option.bind (clause s) (fun p => Option.bind (formula k p.2) (fun cs => some (p.1 :: cs)))) =
             (if s.isEmpty then some [] else Option.bind (clauseP s) (fun p => Option.bind (formulaP k p.2) (fun cs => some (p.1 :: cs))))
      split_ifs
      · rfl
      · rw [hclause_eq]
        cases clauseP s with
        | none => rfl
        | some p => simp only [Option.bind_some, ih p.2]; rfl
  refine ⟨pinFn, pinFn_isPolyTime, fun x w hLx hw_len => ?_⟩
  simp only [L, R, decide_eq_true_eq, Bool.and_eq_true] at hLx ⊢
  obtain ⟨u0, hu0_len, _, hu0_form⟩ := hLx
  rw [hform_eq] at hu0_form
  cases hfx : formulaP x.length x with
  | none =>
    rw [hfx] at hu0_form
    simp at hu0_form
  | some cs =>
    rw [hfx] at hu0_form
    simp only [Bool.and_eq_true] at hu0_form
    have hcs_bounds := hu0_form.1
    have hfpin : formulaP (pinFn (x, w)).length (pinFn (x, w)) = some (cs ++ unitClausesList w 0) :=
      formulaP_pin x w cs hfx
    have hpin_ge : x.length ≤ (pinFn (x, w)).length := by
      simp [pinFn]
    constructor
    · rintro ⟨u, hu_len, _, hu_form⟩
      rw [hform_eq, hfpin] at hu_form
      simp only [Bool.and_eq_true, List.all_append] at hu_form
      obtain ⟨_, hsat_cs, hsat_u⟩ := hu_form
      have hprefix : ∀ j, j < w.length → u[j]?.getD false = w[j]?.getD false := by
        have := (unitClausesList_sat_iff w 0 u).mp hsat_u
        simpa using this
      let u1 := u.take (x.length + 1)
      have hu1_len : u1.length = x.length + 1 := by
        simp only [u1, List.length_take]; omega
      have hu1_take_w : u1.take w.length = w := by
        apply List.ext_getElem
        · simp [hu1_len]; omega
        · intro j hj1 hj2
          have hj : j < w.length := hj2
          have h1 : u1[j]? = u[j]? := by
            simp only [u1]
            rw [List.getElem?_take_of_lt (by omega)]
          have h2 : u[j]?.getD false = w[j]?.getD false := hprefix j hj
          have h3 : u1[j]?.getD false = u1[j]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega)]; rfl
          have h4 : w[j]?.getD false = w[j]'hj := by
            rw [List.getElem?_eq_getElem hj]; rfl
          simp only [List.getElem_take]
          rw [← h3, h1, h2, h4]
      have heq : w ++ u1.drop w.length = u1 := by
        have h := List.take_append_drop w.length u1
        rwa [hu1_take_w] at h
      refine ⟨u1.drop w.length, ?_, ?_⟩
      · rw [heq, hu1_len]
      · rw [heq]
        refine ⟨by simp [hu1_len], ?_⟩
        rw [hform_eq, hfx]
        simp only [Bool.and_eq_true]
        refine ⟨hcs_bounds, ?_⟩
        rw [List.all_eq_true] at hcs_bounds hsat_cs ⊢
        intro c hc
        have hb := hcs_bounds c hc
        have hs := hsat_cs c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have hg : ∀ idx, idx < x.length + 1 → u1[idx]?.getD false = u[idx]?.getD false := by
          intro idx hidx
          simp only [u1, List.getElem?_take_of_lt hidx]
        rw [hg c.1.2 hb.1.1, hg c.2.1.2 hb.1.2, hg c.2.2.2 hb.2]
        exact hs
    · rintro ⟨t, hwt_len, _, hwt_form⟩
      rw [hform_eq, hfx] at hwt_form
      simp only [Bool.and_eq_true] at hwt_form
      let pad := List.replicate ((pinFn (x, w)).length - x.length) false
      let u := (w ++ t) ++ pad
      have hu_len : u.length = (pinFn (x, w)).length + 1 := by
        simp only [u, pad, List.length_append, List.length_replicate, hwt_len]
        omega
      refine ⟨u, hu_len, by simp [hu_len], ?_⟩
      rw [hform_eq, hfpin]
      simp only [Bool.and_eq_true, List.all_append]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [List.all_eq_true] at hcs_bounds ⊢
        intro c hc
        have hb := hcs_bounds c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact unitClausesList_bounds w 0 ((pinFn (x, w)).length + 1) (by omega)
      · rw [List.all_eq_true] at hcs_bounds ⊢
        have hsat := List.all_eq_true.mp hwt_form.2
        intro c hc
        have hb := hcs_bounds c hc
        have hs := hsat c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have hg : ∀ idx, idx < x.length + 1 → u[idx]?.getD false = (w ++ t)[idx]?.getD false := by
          intro idx hidx
          dsimp only [u]
          rw [List.getElem?_append_left (by rw [hwt_len]; exact hidx)]
        rw [hg c.1.2 hb.1.1, hg c.2.1.2 hb.1.2, hg c.2.2.2 hb.2]
        exact hs
      · rw [unitClausesList_sat_iff]
        intro j hj
        simp only [Nat.zero_add, u, List.append_assoc, List.getElem?_append_left hj]

