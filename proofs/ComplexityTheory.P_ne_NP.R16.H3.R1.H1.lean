import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H1`

We prove both clauses of `OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H1`:
1. Sequential composition (`seqComp`) of polynomial-time `FinTM2` machines with intermediate
   alphabet `Bool`, giving `IsPolyTime D → IsPolyTime f → IsPolyTime (fun z => D (f z))`.
2. Guarded delimited lifting: given `f : List Bool → List Bool` (`IsPolyTime f`),
   `p : Polynomial ℕ`, and `u₀ : List Bool`, we factor
   ```
   u ↦ match undelimit u with
       | none => u₀
       | some (z, w) => if w.length ≤ p.eval (f z).length then delimit (f z) ++ w else u₀
   ```
   as `checkAndEmit p u₀ ∘ mapFst f ∘ parseU` and compose the three polynomial-time `FinTM2`
   machines using `seqComp`.
-/

namespace OMA.PneNPR16H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1 (tm_step_stk_growth evalsToInTime_stk_growth eval_mono_nat)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]
    omega

private lemma bitEncode_append (a b : List Bool) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, bitEncode_list_cons, bitEncode_list_cons, ih]
    rfl

private lemma bitEncode_pair (a b : List Bool) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma bitEncode_pair_len (a b : List Bool) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

/- =========================================================================
   Section 1: Sequential composition `seqComp` of `TM2ComputableInPolyTime`
   ========================================================================= -/

section SeqComp

variable {α β γ : Type}
variable {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
variable {A : α → β} {B : β → γ}
variable (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B)

local instance : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
local instance : Fintype M₁.tm.K := M₁.tm.kFin
local instance : Fintype M₁.tm.Λ := M₁.tm.ΛFin
local instance : Fintype M₁.tm.σ := M₁.tm.σFin
local instance : Fintype (M₁.tm.Γ M₁.tm.k₀) := M₁.tm.Γk₀Fin

local instance : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
local instance : Fintype M₂.tm.K := M₂.tm.kFin
local instance : Fintype M₂.tm.Λ := M₂.tm.ΛFin
local instance : Fintype M₂.tm.σ := M₂.tm.σFin
local instance : Fintype (M₂.tm.Γ M₂.tm.k₀) := M₂.tm.Γk₀Fin

private abbrev SK (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.K ⊕ M₂.tm.K ⊕ Unit

private abbrev SΓ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    SK M₁ M₂ → Type
  | .inl k => M₁.tm.Γ k
  | .inr (.inl k) => M₂.tm.Γ k
  | .inr (.inr _) => Bool

private abbrev SΛ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ Fin 3

private abbrev Sσ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.σ ⊕ M₂.tm.σ ⊕ Option Bool

private def liftS1 : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ → TM2.Stmt (SΓ M₁ M₂) (SΛ M₁ M₂) (Sσ M₁ M₂)
  | .push k f q =>
      .push (.inl k) (fun v => match v with | .inl s => f s | _ => f M₁.tm.initialState)
        (liftS1 q)
  | .peek k f q =>
      .peek (.inl k) (fun v o => match v with | .inl s => .inl (f s o) | _ => v)
        (liftS1 q)
  | .pop k f q =>
      .pop (.inl k) (fun v o => match v with | .inl s => .inl (f s o) | _ => v)
        (liftS1 q)
  | .load f q =>
      .load (fun v => match v with | .inl s => .inl (f s) | _ => v) (liftS1 q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inl s => f s | _ => false)
        (liftS1 q₁) (liftS1 q₂)
  | .goto f =>
      .goto (fun v => match v with | .inl s => .inl (f s) | _ => .inl M₁.tm.main)
  | .halt =>
      .load (fun _ => .inr (.inr none)) (.goto fun _ => .inr (.inr 1))

private def liftS2 : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ → TM2.Stmt (SΓ M₁ M₂) (SΛ M₁ M₂) (Sσ M₁ M₂)
  | .push k f q =>
      .push (.inr (.inl k)) (fun v => match v with | .inr (.inl s) => f s | _ => f M₂.tm.initialState)
        (liftS2 q)
  | .peek k f q =>
      .peek (.inr (.inl k)) (fun v o => match v with | .inr (.inl s) => .inr (.inl (f s o)) | _ => v)
        (liftS2 q)
  | .pop k f q =>
      .pop (.inr (.inl k)) (fun v o => match v with | .inr (.inl s) => .inr (.inl (f s o)) | _ => v)
        (liftS2 q)
  | .load f q =>
      .load (fun v => match v with | .inr (.inl s) => .inr (.inl (f s)) | _ => v) (liftS2 q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr (.inl s) => f s | _ => false)
        (liftS2 q₁) (liftS2 q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr (.inl s) => .inr (.inl (f s)) | _ => .inr (.inl M₂.tm.main))
  | .halt => .halt

private def seqGet (v : Sσ M₁ M₂) : Option Bool :=
  match v with
  | .inr (.inr o) => o
  | _ => none

open Turing.TM2.Stmt in
private def seqProg : SΛ M₁ M₂ → TM2.Stmt (SΓ M₁ M₂) (SΛ M₁ M₂) (Sσ M₁ M₂)
  | .inl l => liftS1 M₁ M₂ (M₁.tm.m l)
  | .inr (.inl l) => liftS2 M₁ M₂ (M₂.tm.m l)
  | .inr (.inr ⟨0, _⟩) =>
      load (fun _ => .inl M₁.tm.initialState) (goto fun _ => .inl M₁.tm.main)
  | .inr (.inr ⟨1, _⟩) =>
      pop (.inl M₁.tm.k₁) (fun _ o => .inr (.inr (o.map M₁.outputAlphabet.toFun))) <|
      branch (fun v => (seqGet M₁ M₂ v).isSome)
        (push (.inr (.inr ())) (fun v => (seqGet M₁ M₂ v).getD false) <|
         load (fun _ => .inr (.inr none)) (goto fun _ => .inr (.inr 1)))
        (load (fun _ => .inr (.inr none)) (goto fun _ => .inr (.inr 2)))
  | .inr (.inr ⟨2, _⟩) =>
      pop (.inr (.inr ())) (fun _ o => .inr (.inr o)) <|
      branch (fun v => (seqGet M₁ M₂ v).isSome)
        (push (.inr (.inl M₂.tm.k₀)) (fun v => M₂.inputAlphabet.invFun ((seqGet M₁ M₂ v).getD false)) <|
         load (fun _ => .inr (.inr none)) (goto fun _ => .inr (.inr 2)))
        (load (fun _ => .inr (.inl M₂.tm.initialState)) (goto fun _ => .inr (.inl M₂.tm.main)))

private def seqTM : FinTM2 where
  K := SK M₁ M₂
  k₀ := .inl M₁.tm.k₀
  k₁ := .inr (.inl M₂.tm.k₁)
  Γ := SΓ M₁ M₂
  Λ := SΛ M₁ M₂
  main := .inr (.inr 0)
  σ := Sσ M₁ M₂
  initialState := .inr (.inl M₂.tm.initialState)
  m := seqProg M₁ M₂

private abbrev SCfg := TM2.Cfg (SΓ M₁ M₂) (SΛ M₁ M₂) (Sσ M₁ M₂)

private def mkSStk (s1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k))
    (s2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k)) (sc : List Bool) :
    ∀ k : SK M₁ M₂, List (SΓ M₁ M₂ k)
  | .inl k => s1 k
  | .inr (.inl k) => s2 k
  | .inr (.inr _) => sc

private abbrev emp1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k) := fun _ => []
private abbrev emp2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k) := fun _ => []

private lemma update_mkSStk_1 {inst : DecidableEq (SK M₁ M₂)}
    (s1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k)) (s2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k)) (sc : List Bool)
    (k : M₁.tm.K) (v : List (M₁.tm.Γ k)) :
    @Function.update (SK M₁ M₂) (fun k => List (SΓ M₁ M₂ k)) inst (mkSStk M₁ M₂ s1 s2 sc) (.inl k) v =
    mkSStk M₁ M₂ (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq s1 k v) s2 sc := by
  funext j; rcases j with j | j | ⟨⟩
  · dsimp only [Function.update, mkSStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]
    · have hne : (Sum.inl j : SK M₁ M₂) ≠ Sum.inl k := by intro h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]
  · simp [Function.update, mkSStk]
  · simp [Function.update, mkSStk]

private lemma update_mkSStk_2 {inst : DecidableEq (SK M₁ M₂)}
    (s1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k)) (s2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k)) (sc : List Bool)
    (k : M₂.tm.K) (v : List (M₂.tm.Γ k)) :
    @Function.update (SK M₁ M₂) (fun k => List (SΓ M₁ M₂ k)) inst (mkSStk M₁ M₂ s1 s2 sc) (.inr (.inl k)) v =
    mkSStk M₁ M₂ s1 (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq s2 k v) sc := by
  funext j; rcases j with j | j | ⟨⟩
  · simp [Function.update, mkSStk]
  · dsimp only [Function.update, mkSStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]
    · have hne : (Sum.inr (.inl j) : SK M₁ M₂) ≠ Sum.inr (.inl k) := by
        intro h; injection h with h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]
  · simp [Function.update, mkSStk]

private lemma update_mkSStk_sc {inst : DecidableEq (SK M₁ M₂)}
    (s1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k)) (s2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k)) (sc sc' : List Bool) :
    @Function.update (SK M₁ M₂) (fun k => List (SΓ M₁ M₂ k)) inst (mkSStk M₁ M₂ s1 s2 sc) (.inr (.inr ())) sc' =
    mkSStk M₁ M₂ s1 s2 sc' := by
  funext j; rcases j with j | j | ⟨⟩
  · simp [Function.update, mkSStk]
  · simp [Function.update, mkSStk]
  · simp [Function.update, mkSStk]

private def liftCfg1 (c : M₁.tm.Cfg) : SCfg M₁ M₂ :=
  match c.l with
  | some l => ⟨some (.inl l), .inl c.var, mkSStk M₁ M₂ c.stk (emp2 M₂) []⟩
  | none => ⟨some (.inr (.inr 1)), .inr (.inr none), mkSStk M₁ M₂ c.stk (emp2 M₂) []⟩

private def liftCfg2 (c : M₂.tm.Cfg) : SCfg M₁ M₂ :=
  ⟨c.l.map (fun l => .inr (.inl l)), .inr (.inl c.var), mkSStk M₁ M₂ (emp1 M₁) c.stk []⟩

private lemma stepAux_liftS1 (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ)
    (v : M₁.tm.σ) (S : ∀ k : M₁.tm.K, List (M₁.tm.Γ k)) :
    TM2.stepAux (liftS1 M₁ M₂ q) (.inl v) (mkSStk M₁ M₂ S (emp2 M₂) []) =
    liftCfg1 M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftS1, TM2.stepAux, mkSStk, update_mkSStk_1]
    have hfun : @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq S k (f v :: S k) =
        @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) (Classical.decEq M₁.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftS1, TM2.stepAux, mkSStk]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftS1, TM2.stepAux, mkSStk, update_mkSStk_1]
    have hfun : @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq S k (S k).tail =
        @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) (Classical.decEq M₁.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftS1, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftS1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftS1, TM2.stepAux, liftCfg1]
  | halt => simp [liftS1, TM2.stepAux, liftCfg1]

private lemma stepAux_liftS2 (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ)
    (v : M₂.tm.σ) (S : ∀ k : M₂.tm.K, List (M₂.tm.Γ k)) :
    TM2.stepAux (liftS2 M₁ M₂ q) (.inr (.inl v)) (mkSStk M₁ M₂ (emp1 M₁) S []) =
    liftCfg2 M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftS2, TM2.stepAux, mkSStk, update_mkSStk_2]
    have hfun : @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq S k (f v :: S k) =
        @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) (Classical.decEq M₂.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftS2, TM2.stepAux, mkSStk]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftS2, TM2.stepAux, mkSStk, update_mkSStk_2]
    have hfun : @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq S k (S k).tail =
        @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) (Classical.decEq M₂.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftS2, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftS2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftS2, TM2.stepAux, liftCfg2]
  | halt => simp [liftS2, TM2.stepAux, liftCfg2]

private lemma phase1_iter (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (fun o => Option.bind o M₁.tm.step)^[t] (some c) = some c') :
    (fun o => Option.bind o (TM2.step (seqProg M₁ M₂)))^[t] (some (liftCfg1 M₁ M₂ c)) =
    some (liftCfg1 M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    simp only [Option.bind_some] at h ⊢
    cases hst : M₁.tm.step c with
    | none =>
      rw [hst] at h
      have hnone : ∀ r : ℕ, (fun o => Option.bind o M₁.tm.step)^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone] at h; cases h
    | some c1 =>
      rw [hst] at h
      rcases c with ⟨l, v, S⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at hst
      | some l =>
        simp only [FinTM2.step, TM2.step] at hst
        injection hst with hst
        have hstep : TM2.step (seqProg M₁ M₂) (liftCfg1 M₁ M₂ ⟨some l, v, S⟩) =
            some (liftCfg1 M₁ M₂ c1) := by
          simp only [liftCfg1, TM2.step, seqProg]
          rw [stepAux_liftS1, hst]
          rfl
        rw [hstep]
        exact ih c1 h

private lemma phase3_iter (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (fun o => Option.bind o M₂.tm.step)^[t] (some c) = some c') :
    (fun o => Option.bind o (TM2.step (seqProg M₁ M₂)))^[t] (some (liftCfg2 M₁ M₂ c)) =
    some (liftCfg2 M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    simp only [Option.bind_some] at h ⊢
    cases hst : M₂.tm.step c with
    | none =>
      rw [hst] at h
      have hnone : ∀ r : ℕ, (fun o => Option.bind o M₂.tm.step)^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone] at h; cases h
    | some c1 =>
      rw [hst] at h
      rcases c with ⟨l, v, S⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at hst
      | some l =>
        simp only [FinTM2.step, TM2.step] at hst
        injection hst with hst
        have hstep : TM2.step (seqProg M₁ M₂) (liftCfg2 M₁ M₂ ⟨some l, v, S⟩) =
            some (liftCfg2 M₁ M₂ c1) := by
          simp only [liftCfg2, Option.map_some, TM2.step, seqProg]
          rw [stepAux_liftS2, hst]
          rfl
        rw [hstep]
        exact ih c1 h

private def sStepIter (t : ℕ) (c : SCfg M₁ M₂) : Option (SCfg M₁ M₂) :=
  (fun o => Option.bind o (TM2.step (seqProg M₁ M₂)))^[t] (some c)

private lemma sStepIter_succ (t : ℕ) (c c' : SCfg M₁ M₂)
    (h : TM2.step (seqProg M₁ M₂) c = some c') :
    sStepIter M₁ M₂ (t + 1) c = sStepIter M₁ M₂ t c' := by
  simp only [sStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma sStepIter_add (t1 t2 : ℕ) (c c1 : SCfg M₁ M₂)
    (h : sStepIter M₁ M₂ t1 c = some c1) :
    sStepIter M₁ M₂ (t1 + t2) c = sStepIter M₁ M₂ t2 c1 := by
  unfold sStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma run_trans1 (l acc : List Bool) :
    sStepIter M₁ M₂ (l.length + 1)
      ⟨some (.inr (.inr 1)), .inr (.inr none),
        mkSStk M₁ M₂
          (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
            (emp1 M₁) M₁.tm.k₁ (List.map M₁.outputAlphabet.invFun l))
          (emp2 M₂) acc⟩ =
    some ⟨some (.inr (.inr 2)), .inr (.inr none),
      mkSStk M₁ M₂ (emp1 M₁) (emp2 M₂) (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, List.map_nil]
    refine sStepIter_succ M₁ M₂ 0 _ _ ?_
    simp only [TM2.step, seqProg, TM2.stepAux, seqGet, mkSStk, Function.update_self,
      List.head?_nil, Option.map_none, Option.isSome_none, cond_false, update_mkSStk_1,
      List.tail_nil]
    congr 2
    funext k; rcases k with k | k | ⟨⟩
    · dsimp only [mkSStk, Function.update, emp1]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
    · rfl
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [sStepIter_succ M₁ M₂ (t.length + 1) _
      ⟨some (.inr (.inr 1)), .inr (.inr none),
        mkSStk M₁ M₂
          (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
            (emp1 M₁) M₁.tm.k₁ (List.map M₁.outputAlphabet.invFun t))
          (emp2 M₂) (b :: acc)⟩]
    · rw [ih (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, seqProg, TM2.stepAux, seqGet, mkSStk, List.map_cons,
        Function.update_self, List.head?_cons, Option.map_some,
        Option.isSome_some, cond_true, Option.getD_some, update_mkSStk_1, List.tail_cons,
        update_mkSStk_sc]
      congr 2
      funext k; rcases k with k | k | ⟨⟩
      · dsimp only [mkSStk, Function.update, emp1]; split_ifs with h
        · subst h; simp
        · rfl
      · rfl
      · dsimp only [mkSStk]; rw [M₁.outputAlphabet.right_inv b]

private lemma run_trans2 (l acc : List Bool) :
    sStepIter M₁ M₂ (l.length + 1)
      ⟨some (.inr (.inr 2)), .inr (.inr none),
        mkSStk M₁ M₂ (emp1 M₁)
          (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
            (emp2 M₂) M₂.tm.k₀ (List.map M₂.inputAlphabet.invFun acc))
          l⟩ =
    some (liftCfg2 M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.invFun (l.reverse ++ acc)))) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine sStepIter_succ M₁ M₂ 0 _ _ ?_
    simp only [TM2.step, seqProg, TM2.stepAux, seqGet, mkSStk, List.head?_nil,
      Option.isSome_none, cond_false, update_mkSStk_sc, List.tail_nil]
    congr 1
    dsimp only [liftCfg2, initList]
    congr 1
    funext k; rcases k with k | k | ⟨⟩
    · rfl
    · dsimp only [mkSStk, Function.update, emp2]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [sStepIter_succ M₁ M₂ (t.length + 1) _
      ⟨some (.inr (.inr 2)), .inr (.inr none),
        mkSStk M₁ M₂ (emp1 M₁)
          (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
            (emp2 M₂) M₂.tm.k₀ (List.map M₂.inputAlphabet.invFun (b :: acc)))
          t⟩]
    · rw [ih (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, seqProg, TM2.stepAux, seqGet, mkSStk, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mkSStk_sc, List.tail_cons,
        update_mkSStk_2, Function.update_self, List.map_cons]
      congr 2
      funext k; rcases k with k | k | ⟨⟩
      · rfl
      · dsimp only [mkSStk, Function.update, emp2]; split_ifs with h
        · subst h; simp
        · rfl
      · rfl

private lemma seq_exists_steps (B₁ : ℕ)
    (hB₁ : ∀ (c c' : M₁.tm.Cfg), M₁.tm.step c = some c' →
      ∀ k : M₁.tm.K, (c'.stk k).length ≤ (c.stk k).length + B₁)
    (a : α) :
    let q₁ : Polynomial ℕ := Polynomial.X + Polynomial.C B₁ * M₁.time
    let Tpoly : Polynomial ℕ := M₁.time + Polynomial.C 2 * q₁ + M₂.time.comp q₁ + Polynomial.C 3
    ∃ t : ℕ,
      (fun o => Option.bind o (seqTM M₁ M₂).step)^[t]
        (some (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.invFun (ea a)))) =
      (Option.map (haltList (seqTM M₁ M₂)))
        (some (List.map M₂.outputAlphabet.invFun (ec (B (A a))))) ∧
      t ≤ Tpoly.eval (ea a).length := by
  intro q₁ Tpoly
  have hm1 := M₁.outputsFun a
  have hm2 := M₂.outputsFun (A a)
  have hlen_mid : (eb (A a)).length ≤ q₁.eval (ea a).length := by
    have hgrow := evalsToInTime_stk_growth M₁.tm B₁ hB₁ hm1 M₁.tm.k₁
    have hinit : ∀ k : M₁.tm.K,
        ((initList M₁.tm (List.map M₁.inputAlphabet.invFun (ea a))).stk k).length ≤ (ea a).length := by
      intro k; dsimp only [initList]; split_ifs with h
      · subst h; simp
      · simp
    have hhalt : ((haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb (A a)))).stk M₁.tm.k₁).length =
        (eb (A a)).length := by simp [haltList]
    rw [hhalt] at hgrow
    have h1 := hgrow.trans (Nat.add_le_add_right (hinit M₁.tm.k₁) _)
    simp only [q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact h1
  -- Step 0: start -> liftCfg1 (initList M₁)
  have hstep0 : TM2.step (seqProg M₁ M₂)
      (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.invFun (ea a))) =
    some (liftCfg1 M₁ M₂ (initList M₁.tm (List.map M₁.inputAlphabet.invFun (ea a)))) := by
    simp only [TM2.step, seqProg, TM2.stepAux, initList, seqTM, liftCfg1]
    congr 2
    funext k; rcases k with k | k | ⟨⟩
    · dsimp only [mkSStk]; by_cases h : k = M₁.tm.k₀
      · subst h; simp; rfl
      · have hne : (Sum.inl k : SK M₁ M₂) ≠ Sum.inl M₁.tm.k₀ := by intro e; injection e with e; exact h e
        simp [h, hne]
    · simp [mkSStk, emp2]
    · simp [mkSStk]
  -- Phase 1: M₁ runs
  have hp1 : sStepIter M₁ M₂ hm1.steps
      (liftCfg1 M₁ M₂ (initList M₁.tm (List.map M₁.inputAlphabet.invFun (ea a)))) =
    some (liftCfg1 M₁ M₂ (haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb (A a))))) :=
    phase1_iter M₁ M₂ hm1.steps _ _ hm1.evals_in_steps
  -- Phase 2a: trans1
  have ht1 := run_trans1 M₁ M₂ (eb (A a)) []
  simp only [List.append_nil] at ht1
  have hlt1 : liftCfg1 M₁ M₂ (haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb (A a)))) =
      ⟨some (.inr (.inr 1)), .inr (.inr none),
        mkSStk M₁ M₂
          (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
            (emp1 M₁) M₁.tm.k₁ (List.map M₁.outputAlphabet.invFun (eb (A a))))
          (emp2 M₂) []⟩ := by
    dsimp only [liftCfg1, haltList]
    congr 1
    funext k; rcases k with k | k | ⟨⟩
    · dsimp only [mkSStk, Function.update, emp1]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
    · rfl
  rw [← hlt1] at ht1
  -- Phase 2b: trans2
  have ht2 := run_trans2 M₁ M₂ (eb (A a)).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil] at ht2
  have hemp2 : @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
      (emp2 M₂) M₂.tm.k₀ [] = emp2 M₂ := by
    funext k; dsimp only [Function.update, emp2]; split_ifs with h
    · subst h; rfl
    · rfl
  rw [hemp2] at ht2
  -- Phase 3: M₂ runs
  have hp3 : sStepIter M₁ M₂ hm2.steps
      (liftCfg2 M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.invFun (eb (A a))))) =
    some (liftCfg2 M₁ M₂ (haltList M₂.tm (List.map M₂.outputAlphabet.invFun (ec (B (A a)))))) :=
    phase3_iter M₁ M₂ hm2.steps _ _ hm2.evals_in_steps
  have hhalt : liftCfg2 M₁ M₂ (haltList M₂.tm (List.map M₂.outputAlphabet.invFun (ec (B (A a))))) =
      (haltList (seqTM M₁ M₂) (List.map M₂.outputAlphabet.invFun (ec (B (A a)))) : SCfg M₁ M₂) := by
    dsimp only [liftCfg2, haltList, seqTM]
    congr 1
    funext k; rcases k with k | k | ⟨⟩
    · simp [mkSStk, emp1]
    · dsimp only [mkSStk]; by_cases h : k = M₂.tm.k₁
      · subst h; simp
      · have hne : (Sum.inr (.inl k) : SK M₁ M₂) ≠ Sum.inr (.inl M₂.tm.k₁) := by
          intro e; injection e with e; injection e with e; exact h e
        simp [h, hne]
    · simp [mkSStk]
  rw [hhalt] at hp3
  -- Combine all phases
  have h01 : sStepIter M₁ M₂ (hm1.steps + 1)
      (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.invFun (ea a))) =
    some (liftCfg1 M₁ M₂ (haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb (A a))))) := by
    rw [sStepIter_succ M₁ M₂ hm1.steps _ _ hstep0]
    exact hp1
  have h02 := sStepIter_add M₁ M₂ (hm1.steps + 1) ((eb (A a)).length + 1) _ _ h01
  rw [ht1] at h02
  have h03 := sStepIter_add M₁ M₂ _ ((eb (A a)).length + 1) _ _ h02
  rw [ht2] at h03
  have h04 := sStepIter_add M₁ M₂ _ hm2.steps _ _ h03
  rw [hp3] at h04
  refine ⟨hm1.steps + 1 + ((eb (A a)).length + 1) + ((eb (A a)).length + 1) + hm2.steps, ?_, ?_⟩
  · simp only [Option.map_some]
    exact h04
  · have h1 := hm1.steps_le_m
    have h2 : hm2.steps ≤ (M₂.time.comp q₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]
      exact hm2.steps_le_m.trans (eval_mono_nat M₂.time hlen_mid)
    have hT : Tpoly.eval (ea a).length =
        M₁.time.eval (ea a).length + 2 * q₁.eval (ea a).length +
          (M₂.time.comp q₁).eval (ea a).length + 3 := by
      simp [Tpoly]
    rw [hT]
    omega

private noncomputable def seqComp : TM2ComputableInPolyTime ea ec (B ∘ A) :=
  let hB := tm_step_stk_growth M₁.tm
  let q₁ : Polynomial ℕ := Polynomial.X + Polynomial.C hB.choose * M₁.time
  { tm := seqTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := M₁.time + Polynomial.C 2 * q₁ + M₂.time.comp q₁ + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (seq_exists_steps M₁ M₂ hB.choose hB.choose_spec a).choose
        evals_in_steps := (seq_exists_steps M₁ M₂ hB.choose hB.choose_spec a).choose_spec.1
        steps_le_m := (seq_exists_steps M₁ M₂ hB.choose hB.choose_spec a).choose_spec.2 } }

end SeqComp

/- =========================================================================
   Section 2: `parseU : List Bool → List Bool × List Bool`
   ========================================================================= -/

section ParseU

private def parseU (u : List Bool) : List Bool × List Bool :=
  match undelimit u with
  | none => ([], [])
  | some (z, w) => (z, true :: w)

private inductive PLab
  | pZ | pZBit | pW | emitW | emitZ | failDrainZ
  deriving DecidableEq

private instance : Fintype PLab where
  elems := {.pZ, .pZBit, .pW, .emitW, .emitZ, .failDrainZ}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> simp

private def mkPStk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3

@[simp] private lemma mkPStk_0 (s0 s1 s2 s3 : List Bool) : mkPStk s0 s1 s2 s3 0 = s0 := rfl
@[simp] private lemma mkPStk_1 (s0 s1 s2 s3 : List Bool) : mkPStk s0 s1 s2 s3 1 = s1 := rfl
@[simp] private lemma mkPStk_2 (s0 s1 s2 s3 : List Bool) : mkPStk s0 s1 s2 s3 2 = s2 := rfl
@[simp] private lemma mkPStk_3 (s0 s1 s2 s3 : List Bool) : mkPStk s0 s1 s2 s3 3 = s3 := rfl

@[simp] private lemma update_mkPStk_0 {inst : DecidableEq (Fin 4)} (s0 s1 s2 s3 s0' : List Bool) :
    @Function.update (Fin 4) (fun _ => List Bool) inst (mkPStk s0 s1 s2 s3) 0 s0' =
    mkPStk s0' s1 s2 s3 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkPStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkPStk_1 {inst : DecidableEq (Fin 4)} (s0 s1 s2 s3 s1' : List Bool) :
    @Function.update (Fin 4) (fun _ => List Bool) inst (mkPStk s0 s1 s2 s3) 1 s1' =
    mkPStk s0 s1' s2 s3 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkPStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkPStk_2 {inst : DecidableEq (Fin 4)} (s0 s1 s2 s3 s2' : List Bool) :
    @Function.update (Fin 4) (fun _ => List Bool) inst (mkPStk s0 s1 s2 s3) 2 s2' =
    mkPStk s0 s1 s2' s3 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkPStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkPStk_3 {inst : DecidableEq (Fin 4)} (s0 s1 s2 s3 s3' : List Bool) :
    @Function.update (Fin 4) (fun _ => List Bool) inst (mkPStk s0 s1 s2 s3) 3 s3' =
    mkPStk s0 s1 s2 s3' := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkPStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

open Turing.TM2.Stmt in
private def parseUProg : PLab → TM2.Stmt (fun _ : Fin 4 => Bool) PLab (Option Bool)
  | .pZ =>
    peek 0 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ o => o) <|
       pop 0 (fun v _ => v) <|
       branch (fun v => v.getD false)
         (load (fun _ => none) (goto fun _ => .pZBit))
         (load (fun _ => none) (goto fun _ => .pW)))
      (load (fun _ => none) (goto fun _ => .failDrainZ))
  | .pZBit =>
    peek 0 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ o => o) <|
       pop 0 (fun v _ => v) <|
       push 1 (fun v => v.getD false) <|
       load (fun _ => none) (goto fun _ => .pZ))
      (load (fun _ => none) (goto fun _ => .failDrainZ))
  | .pW =>
    peek 0 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ o => o) <|
       pop 0 (fun v _ => v) <|
       push 2 (fun v => v.getD false) <|
       load (fun _ => none) (goto fun _ => .pW))
      (load (fun _ => none) (goto fun _ => .emitW))
  | .emitW =>
    pop 2 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 3 (fun _ => false) <|
       push 3 (fun v => v.getD false) <|
       push 3 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .emitW))
      (push 3 (fun _ => false) <|
       push 3 (fun _ => true) <|
       push 3 (fun _ => true) <|
       push 3 (fun _ => false) <|
       load (fun _ => none) (goto fun _ => .emitZ))
  | .emitZ =>
    pop 1 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 3 (fun _ => false) <|
       push 3 (fun _ => true) <|
       push 3 (fun v => v.getD false) <|
       push 3 (fun _ => true) <|
       push 3 (fun _ => true) <|
       push 3 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .emitZ))
      (load (fun _ => none) halt)
  | .failDrainZ =>
    pop 1 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (load (fun _ => none) (goto fun _ => .failDrainZ))
      (push 3 (fun _ => false) <|
       load (fun _ => none) halt)

private def parseUTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := Bool
  Λ := PLab
  main := .pZ
  σ := Option Bool
  initialState := none
  m := parseUProg

private abbrev PCfg := TM2.Cfg (fun _ : Fin 4 => Bool) PLab (Option Bool)

private abbrev mkPCfg (l : Option PLab) (v : Option Bool) (s0 s1 s2 s3 : List Bool) : PCfg :=
  ⟨l, v, mkPStk s0 s1 s2 s3⟩

private def pStepIter (t : ℕ) (c : PCfg) : Option PCfg :=
  (fun o => Option.bind o (TM2.step parseUProg))^[t] (some c)

private lemma pStepIter_succ (t : ℕ) (c c' : PCfg) (h : TM2.step parseUProg c = some c') :
    pStepIter (t + 1) c = pStepIter t c' := by
  simp only [pStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma pStepIter_add (t1 t2 : ℕ) (c c1 : PCfg) (h : pStepIter t1 c = some c1) :
    pStepIter (t1 + t2) c = pStepIter t2 c1 := by
  unfold pStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma run_failDrainZ (s1 : List Bool) :
    pStepIter (s1.length + 1) (mkPCfg (some .failDrainZ) none [] s1 [] []) =
    some (mkPCfg none none [] [] [] [false]) := by
  induction s1 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine pStepIter_succ 0 _ _ ?_
    simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [pStepIter_succ (t.length + 1) _ (mkPCfg (some .failDrainZ) none [] t [] [])]
    · exact ih
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]

private def delimPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: b :: delimPrefix t

private lemma delimPrefix_append (a b : List Bool) :
    delimPrefix (a ++ b) = delimPrefix a ++ delimPrefix b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [delimPrefix, ih]

private lemma delimit_eq_delimPrefix_append (l : List Bool) :
    delimit l = delimPrefix l ++ [false] := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp [delimit, delimPrefix, ih]

private lemma run_emitZ (zrev acc : List Bool) :
    pStepIter (zrev.length + 1)
      (mkPCfg (some .emitZ) none [] zrev [] acc) =
    some (mkPCfg none none [] [] [] (delimPrefix (bitEncode zrev.reverse) ++ acc)) := by
  induction zrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, bitEncode_list_nil,
      delimPrefix, List.nil_append]
    refine pStepIter_succ 0 _ _ ?_
    simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [pStepIter_succ (t.length + 1) _ (mkPCfg (some .emitZ) none [] t []
        (true :: true :: true :: b :: true :: false :: acc))]
    · rw [ih (true :: true :: true :: b :: true :: false :: acc)]
      congr 2
      rw [List.reverse_cons, bitEncode_append, delimPrefix_append, List.append_assoc]
      rfl
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]

private lemma run_emitW (zrev wrev acc : List Bool) :
    pStepIter (wrev.length + 1)
      (mkPCfg (some .emitW) none [] zrev wrev acc) =
    some (mkPCfg (some .emitZ) none [] zrev []
      (false :: bitEncode (true :: wrev.reverse) ++ acc)) := by
  induction wrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil]
    refine pStepIter_succ 0 _ _ ?_
    simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [pStepIter_succ (t.length + 1) _ (mkPCfg (some .emitW) none [] zrev t
        (true :: b :: false :: acc))]
    · rw [ih (true :: b :: false :: acc)]
      congr 2
      simp only [List.reverse_cons, bitEncode_list_cons, List.cons_append, bitEncode_append,
        bitEncode_list_nil, List.append_assoc]
      rfl
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]

private lemma run_pW (w zrev accW : List Bool) :
    pStepIter (w.length + 1)
      (mkPCfg (some .pW) none (bitEncode w) zrev accW []) =
    some (mkPCfg (some .emitW) none [] zrev (w.reverse ++ accW) []) := by
  induction w generalizing accW with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine pStepIter_succ 0 _ _ ?_
    simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [pStepIter_succ (t.length + 1) _ (mkPCfg (some .pW) none (bitEncode t) zrev (b :: accW) [])]
    · rw [ih (b :: accW)]
      simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons]

private lemma run_pZ (u accZ : List Bool) :
    match undelimit u with
    | none =>
      ∃ (t : ℕ) (s1 : List Bool), t ≤ u.length + 1 ∧ s1.length ≤ u.length + accZ.length ∧
        pStepIter t (mkPCfg (some .pZ) none (bitEncode u) accZ [] []) =
        some (mkPCfg (some .failDrainZ) none [] s1 [] [])
    | some (z, w) =>
      pStepIter (u.length + 1) (mkPCfg (some .pZ) none (bitEncode u) accZ [] []) =
      some (mkPCfg (some .emitW) none [] (z.reverse ++ accZ) w.reverse []) := by
  match u with
  | [] =>
    dsimp only [undelimit]
    refine ⟨1, accZ, by omega, by omega, ?_⟩
    refine pStepIter_succ 0 _ _ ?_
    simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_nil]
  | false :: rest =>
    dsimp only [undelimit]
    rw [List.length_cons, List.reverse_nil, List.nil_append]
    rw [pStepIter_succ (rest.length + 1) _ (mkPCfg (some .pW) none (bitEncode rest) accZ [] [])]
    · have hw := run_pW rest accZ []
      simpa only [List.append_nil] using hw
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons]
  | [true] =>
    dsimp only [undelimit]
    refine ⟨2, accZ, by simp, by simp, ?_⟩
    rw [pStepIter_succ 1 _ (mkPCfg (some .pZBit) none [] accZ [] [])]
    · refine pStepIter_succ 0 _ _ ?_
      simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg]
    · simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons, bitEncode_list_nil]
  | true :: b :: rest =>
    have hstep1 : TM2.step parseUProg (mkPCfg (some .pZ) none
        (bitEncode (true :: b :: rest)) accZ [] []) =
      some (mkPCfg (some .pZBit) none (bitEncode (b :: rest)) accZ [] []) := by
      simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons]
    have hstep2 : TM2.step parseUProg (mkPCfg (some .pZBit) none
        (bitEncode (b :: rest)) accZ [] []) =
      some (mkPCfg (some .pZ) none (bitEncode rest) (b :: accZ) [] []) := by
      simp [TM2.step, parseUProg, TM2.stepAux, mkPCfg, bitEncode_list_cons]
    have ih := run_pZ rest (b :: accZ)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at ih
      dsimp only [Option.map]
      obtain ⟨t, s1, ht, hs1, hrun⟩ := ih
      refine ⟨t + 2, s1, by simp; omega, by simp at hs1 ⊢; omega, ?_⟩
      rw [show t + 2 = (t + 1) + 1 from rfl]
      rw [pStepIter_succ (t + 1) _ _ hstep1]
      rw [pStepIter_succ t _ _ hstep2]
      exact hrun
    | some p =>
      rw [hu] at ih
      dsimp only [Option.map]
      rw [List.length_cons, List.length_cons,
        show rest.length + 1 + 1 + 1 = (rest.length + 1 + 1) + 1 from rfl]
      rw [pStepIter_succ (rest.length + 1 + 1) _ _ hstep1]
      rw [pStepIter_succ (rest.length + 1) _ _ hstep2]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

private lemma undelimit_len_le {u z w : List Bool} (h : undelimit u = some (z, w)) :
    z.length + w.length ≤ u.length := by
  match u with
  | [] => simp [undelimit] at h
  | false :: rest =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | [true] => simp [undelimit] at h
  | true :: b :: rest =>
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨z', w'⟩, hu, hp⟩ := h
    injection hp with hz hw; subst hz; subst hw
    have ih := undelimit_len_le hu
    simp; omega

private lemma parseU_initList (u : List Bool) :
    initList parseUTM (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
    mkPCfg (some .pZ) none (bitEncode u) [] [] [] := by
  dsimp only [initList, parseUTM, mkPCfg]
  congr 1; funext k; fin_cases k <;> simp [mkPStk]

private lemma parseU_haltList (out : List Bool) :
    haltList parseUTM (List.map (Equiv.refl Bool).invFun out) =
    mkPCfg none none [] [] [] out := by
  dsimp only [haltList, parseUTM, mkPCfg]
  congr 1; funext k; fin_cases k <;> simp [mkPStk]

private lemma parseU_exists_steps (u : List Bool) :
    ∃ t : ℕ,
      (fun o => Option.bind o parseUTM.step)^[t]
        (some (initList parseUTM (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u)))) =
      (Option.map (haltList parseUTM))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode (parseU u)))) ∧
      t ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u).length := by
  have hp := run_pZ u []
  have hlen : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u).length =
      3 * u.length := bitEncode_list_len u
  cases hu : undelimit u with
  | none =>
    rw [hu] at hp
    obtain ⟨t, s1, ht, hs1, hrun⟩ := hp
    have htot := pStepIter_add t (s1.length + 1) _ _ hrun
    rw [run_failDrainZ] at htot
    refine ⟨t + (s1.length + 1), ?_, ?_⟩
    · simp only [Option.map_some]
      change pStepIter _
          (initList parseUTM (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
        some (haltList parseUTM (List.map (Equiv.refl Bool).invFun (bitEncode (parseU u))))
      rw [parseU_initList, parseU_haltList]
      simp only [parseU, hu, bitEncode_pair, bitEncode_list_nil, List.append_nil]
      exact htot
    · rw [hlen]
      simp only [List.length_nil, add_zero] at hs1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  | some p =>
    rcases p with ⟨z, w⟩
    rw [hu] at hp
    simp only [List.append_nil] at hp
    have hew := run_emitW z.reverse w.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hew
    have hez := run_emitZ z.reverse (false :: bitEncode (true :: w))
    simp only [List.length_reverse, List.reverse_reverse] at hez
    have h01 := pStepIter_add (u.length + 1) (w.length + 1) _ _ hp
    rw [hew] at h01
    have h02 := pStepIter_add _ (z.length + 1) _ _ h01
    rw [hez] at h02
    have hlen_zw := undelimit_len_le hu
    refine ⟨u.length + 1 + (w.length + 1) + (z.length + 1), ?_, ?_⟩
    · simp only [Option.map_some]
      change pStepIter _
          (initList parseUTM (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
        some (haltList parseUTM (List.map (Equiv.refl Bool).invFun (bitEncode (parseU u))))
      rw [parseU_initList, parseU_haltList]
      simp only [parseU, hu, bitEncode_pair]
      rw [delimit_eq_delimPrefix_append, List.append_assoc, List.singleton_append]
      exact h02
    · rw [hlen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

private noncomputable def parseUComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      parseU where
  tm := parseUTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun u :=
    { steps := (parseU_exists_steps u).choose
      evals_in_steps := (parseU_exists_steps u).choose_spec.1
      steps_le_m := (parseU_exists_steps u).choose_spec.2 }

end ParseU

/- =========================================================================
   Section 3: `mapFst f : List Bool × List Bool → List Bool × List Bool`
   ========================================================================= -/

section MapFst

variable {f : List Bool → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private inductive FLab
  | undelZ | copyToM | revW | emitW | revY | emitY
  deriving DecidableEq

private instance : Fintype FLab where
  elems := {.undelZ, .copyToM, .revW, .emitW, .revY, .emitY}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> simp

private abbrev FK (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f) := Fin 3 ⊕ M.tm.K

private abbrev FΓ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f) : FK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k

private abbrev FΛ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f) := FLab ⊕ M.tm.Λ

private abbrev Fσ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f) := Option Bool ⊕ M.tm.σ

private def liftFStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (FΓ M) (FΛ M) (Fσ M)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f M.tm.initialState)
        (liftFStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | .inl _ => v)
        (liftFStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | .inl _ => v)
        (liftFStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | .inl _ => v) (liftFStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | .inl _ => false)
        (liftFStmt q₁) (liftFStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | .inl _ => .inr M.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .revW)

private def fGet (v : Fσ M) : Option Bool :=
  match v with
  | .inl o => o
  | .inr _ => none

open Turing.TM2.Stmt in
private def mapFstProg : FΛ M → TM2.Stmt (FΓ M) (FΛ M) (Fσ M)
  | .inl .undelZ =>
    pop (.inl 0) (fun _ o => .inl o) <|
    branch (fun v => (fGet M v).getD false)
      (pop (.inl 0) (fun _ o => .inl o) <|
       push (.inl 1) (fun v => (fGet M v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .undelZ))
      (load (fun _ => .inl none) (goto fun _ => .inl .copyToM))
  | .inl .copyToM =>
    pop (.inl 1) (fun _ o => .inl o) <|
    branch (fun v => (fGet M v).isSome)
      (push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((fGet M v).getD false)) <|
       load (fun _ => .inl none) (goto fun _ => .inl .copyToM))
      (load (fun _ => .inr M.tm.initialState) (goto fun _ => .inr M.tm.main))
  | .inl .revW =>
    pop (.inl 0) (fun _ o => .inl o) <|
    branch (fun v => (fGet M v).isSome)
      (push (.inl 1) (fun v => (fGet M v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revW))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitW))
  | .inl .emitW =>
    pop (.inl 1) (fun _ o => .inl o) <|
    branch (fun v => (fGet M v).isSome)
      (push (.inl 2) (fun v => (fGet M v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitW))
      (push (.inl 2) (fun _ => false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revY))
  | .inl .revY =>
    pop (.inr M.tm.k₁) (fun _ o => .inl (o.map M.outputAlphabet.toFun)) <|
    branch (fun v => (fGet M v).isSome)
      (push (.inl 1) (fun v => (fGet M v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revY))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitY))
  | .inl .emitY =>
    pop (.inl 1) (fun _ o => .inl o) <|
    branch (fun v => (fGet M v).isSome)
      (push (.inl 2) (fun v => (fGet M v).getD false) <|
       push (.inl 2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitY))
      (load (fun _ => .inl none) halt)
  | .inr l => liftFStmt M (M.tm.m l)

private def mapFstTM : FinTM2 where
  K := FK M
  k₀ := .inl 0
  k₁ := .inl 2
  Γ := FΓ M
  Λ := FΛ M
  main := .inl .undelZ
  σ := Fσ M
  initialState := .inl none
  m := mapFstProg M

private abbrev FCfg := TM2.Cfg (FΓ M) (FΛ M) (Fσ M)

private def mkFStk (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : FK M, List (FΓ M k)
  | .inl ⟨0, _⟩ => s0
  | .inl ⟨1, _⟩ => s1
  | .inl ⟨2, _⟩ => s2
  | .inr k => sm k

private abbrev empF : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private abbrev mkFCfg (l : Option (FΛ M)) (v : Fσ M) (s0 s1 s2 : List Bool)
    (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) : FCfg M :=
  ⟨l, v, mkFStk M s0 s1 s2 sm⟩

@[simp] private lemma mkFStk_0 (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    mkFStk M s0 s1 s2 sm (.inl 0) = s0 := rfl
@[simp] private lemma mkFStk_1 (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    mkFStk M s0 s1 s2 sm (.inl 1) = s1 := rfl
@[simp] private lemma mkFStk_2 (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    mkFStk M s0 s1 s2 sm (.inl 2) = s2 := rfl
@[simp] private lemma mkFStk_inr (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k))
    (k : M.tm.K) : mkFStk M s0 s1 s2 sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkFStk_0 {inst : DecidableEq (FK M)}
    (s0 s1 s2 s0' : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    @Function.update (FK M) (fun k => List (FΓ M k)) inst (mkFStk M s0 s1 s2 sm) (.inl 0) s0' =
    mkFStk M s0' s1 s2 sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkFStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · simp [Function.update, mkFStk]

@[simp] private lemma update_mkFStk_1 {inst : DecidableEq (FK M)}
    (s0 s1 s2 s1' : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    @Function.update (FK M) (fun k => List (FΓ M k)) inst (mkFStk M s0 s1 s2 sm) (.inl 1) s1' =
    mkFStk M s0 s1' s2 sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkFStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · simp [Function.update, mkFStk]

@[simp] private lemma update_mkFStk_2 {inst : DecidableEq (FK M)}
    (s0 s1 s2 s2' : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    @Function.update (FK M) (fun k => List (FΓ M k)) inst (mkFStk M s0 s1 s2 sm) (.inl 2) s2' =
    mkFStk M s0 s1 s2' sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkFStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · simp [Function.update, mkFStk]

@[simp] private lemma update_mkFStk_inr {inst : DecidableEq (FK M)}
    (s0 s1 s2 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    @Function.update (FK M) (fun k => List (FΓ M k)) inst (mkFStk M s0 s1 s2 sm) (.inr k) v =
    mkFStk M s0 s1 s2 (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq sm k v) := by
  funext j; rcases j with j | j
  · fin_cases j <;> simp [Function.update, mkFStk]
  · dsimp only [Function.update, mkFStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]
    · have hne : (Sum.inr j : FK M) ≠ Sum.inr k := by intro h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]

private def fStepIter (t : ℕ) (c : FCfg M) : Option (FCfg M) :=
  (fun o => Option.bind o (TM2.step (mapFstProg M)))^[t] (some c)

private lemma fStepIter_succ (t : ℕ) (c c' : FCfg M)
    (h : TM2.step (mapFstProg M) c = some c') :
    fStepIter M (t + 1) c = fStepIter M t c' := by
  simp only [fStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma fStepIter_add (t1 t2 : ℕ) (c c1 : FCfg M)
    (h : fStepIter M t1 c = some c1) :
    fStepIter M (t1 + t2) c = fStepIter M t2 c1 := by
  unfold fStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private def liftFCfg (wbits : List Bool) (c : M.tm.Cfg) : FCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkFStk M wbits [] [] c.stk⟩
  | none => ⟨some (.inl .revW), .inl none, mkFStk M wbits [] [] c.stk⟩

private lemma stepAux_liftFStmt (wbits : List Bool) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    TM2.stepAux (liftFStmt M q) (.inr v) (mkFStk M wbits [] [] S) =
    liftFCfg M wbits (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftFStmt, TM2.stepAux, mkFStk_inr, update_mkFStk_inr]
    have hfun : @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq S k (f v :: S k) =
        @Function.update M.tm.K (fun k => List (M.tm.Γ k)) (Classical.decEq M.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftFStmt, TM2.stepAux, mkFStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftFStmt, TM2.stepAux, mkFStk_inr, update_mkFStk_inr]
    have hfun : @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq S k (S k).tail =
        @Function.update M.tm.K (fun k => List (M.tm.Γ k)) (Classical.decEq M.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftFStmt, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftFStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftFStmt, TM2.stepAux, liftFCfg]
  | halt => simp [liftFStmt, TM2.stepAux, liftFCfg]

private lemma mapFst_iter (wbits : List Bool) (t : ℕ) (c c' : M.tm.Cfg)
    (h : (fun o => Option.bind o M.tm.step)^[t] (some c) = some c') :
    fStepIter M t (liftFCfg M wbits c) = some (liftFCfg M wbits c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    cases hst : M.tm.step c with
    | none =>
      rw [hst] at h
      have hnone : ∀ r : ℕ, (fun o => Option.bind o M.tm.step)^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone] at h; cases h
    | some c1 =>
      rw [hst] at h
      rcases c with ⟨l, v, S⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at hst
      | some l =>
        simp only [FinTM2.step, TM2.step] at hst
        injection hst with hst
        have hstep : TM2.step (mapFstProg M) (liftFCfg M wbits ⟨some l, v, S⟩) =
            some (liftFCfg M wbits c1) := by
          simp only [liftFCfg, TM2.step, mapFstProg]
          rw [stepAux_liftFStmt, hst]
          rfl
        rw [fStepIter_succ M t _ _ hstep]
        exact ih c1 h

private lemma run_undelZ (zbits wbits acc : List Bool) :
    fStepIter M (zbits.length + 1)
      (mkFCfg M (some (.inl .undelZ)) (.inl none) (delimit zbits ++ wbits) acc [] (empF M)) =
    some (mkFCfg M (some (.inl .copyToM)) (.inl none) wbits (zbits.reverse ++ acc) [] (empF M)) := by
  induction zbits generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, delimit, List.singleton_append,
      List.reverse_nil, List.nil_append]
    refine fStepIter_succ M 0 _ _ ?_
    simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .undelZ)) (.inl none)
        (delimit cs ++ wbits) (c :: acc) [] (empF M))]
    · rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet, delimit]

private lemma run_copyToM (wbits zrev acc : List Bool) :
    fStepIter M (zrev.length + 1)
      (mkFCfg M (some (.inl .copyToM)) (.inl none) wbits zrev []
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (empF M) M.tm.k₀ (List.map M.inputAlphabet.invFun acc))) =
    some (liftFCfg M wbits (initList M.tm (List.map M.inputAlphabet.invFun (zrev.reverse ++ acc)))) := by
  induction zrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine fStepIter_succ M 0 _ _ ?_
    simp only [TM2.step, mapFstProg, TM2.stepAux, fGet, mkFStk_1, List.head?_nil,
      Option.isSome_none, cond_false, update_mkFStk_1, List.tail_nil]
    congr 1
    dsimp only [liftFCfg, initList]
    congr 1
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · dsimp only [mkFStk, Function.update, empF]; split_ifs with h
      · subst h; rfl
      · rfl
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .copyToM)) (.inl none) wbits cs []
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (empF M) M.tm.k₀ (List.map M.inputAlphabet.invFun (c :: acc))))]
    · rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, mapFstProg, TM2.stepAux, fGet, mkFStk_1, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mkFStk_1, List.tail_cons,
        mkFStk_inr, update_mkFStk_inr, Function.update_self, List.map_cons]
      congr 2
      funext k; rcases k with k | k
      · fin_cases k <;> rfl
      · dsimp only [mkFStk, Function.update, empF]; split_ifs with h
        · subst h; simp
        · rfl

private lemma run_revW (wbits acc : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    fStepIter M (wbits.length + 1)
      (mkFCfg M (some (.inl .revW)) (.inl none) wbits acc [] sm) =
    some (mkFCfg M (some (.inl .emitW)) (.inl none) [] (wbits.reverse ++ acc) [] sm) := by
  induction wbits generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine fStepIter_succ M 0 _ _ ?_
    simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .revW)) (.inl none) cs (c :: acc) [] sm)]
    · rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]

private lemma run_fEmitW (wrev acc : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    fStepIter M (wrev.length + 1)
      (mkFCfg M (some (.inl .emitW)) (.inl none) [] wrev acc sm) =
    some (mkFCfg M (some (.inl .revY)) (.inl none) [] [] (false :: (wrev.reverse ++ acc)) sm) := by
  induction wrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine fStepIter_succ M 0 _ _ ?_
    simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .emitW)) (.inl none) [] cs (c :: acc) sm)]
    · rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]

private lemma run_revY (ybits acc s2 : List Bool) :
    fStepIter M (ybits.length + 1)
      (mkFCfg M (some (.inl .revY)) (.inl none) [] acc s2
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (empF M) M.tm.k₁ (List.map M.outputAlphabet.invFun ybits))) =
    some (mkFCfg M (some (.inl .emitY)) (.inl none) [] (ybits.reverse ++ acc) s2 (empF M)) := by
  induction ybits generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, List.map_nil]
    refine fStepIter_succ M 0 _ _ ?_
    simp only [TM2.step, mapFstProg, TM2.stepAux, fGet, mkFStk_inr, Function.update_self,
      List.head?_nil, Option.map_none, Option.isSome_none, cond_false, update_mkFStk_inr,
      List.tail_nil]
    congr 2
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · dsimp only [mkFStk, Function.update, empF]; split_ifs with h
      · subst h; rfl
      · rfl
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .revY)) (.inl none) [] (c :: acc) s2
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (empF M) M.tm.k₁ (List.map M.outputAlphabet.invFun cs)))]
    · rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, mapFstProg, TM2.stepAux, fGet, mkFStk_inr, List.map_cons,
        Function.update_self, List.head?_cons, Option.map_some,
        Option.isSome_some, cond_true, Option.getD_some, update_mkFStk_inr, List.tail_cons,
        update_mkFStk_1, mkFStk_1]
      congr 2
      funext k; rcases k with k | k
      · fin_cases k
        · rfl
        · dsimp only [mkFStk]; rw [M.outputAlphabet.right_inv c]
        · rfl
      · dsimp only [mkFStk, Function.update, empF]; split_ifs with h
        · subst h; simp
        · rfl

private lemma run_emitY (yrev acc : List Bool) :
    fStepIter M (yrev.length + 1)
      (mkFCfg M (some (.inl .emitY)) (.inl none) [] yrev acc (empF M)) =
    some (mkFCfg M none (.inl none) [] [] (delimPrefix yrev.reverse ++ acc) (empF M)) := by
  induction yrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, delimPrefix, List.nil_append]
    refine fStepIter_succ M 0 _ _ ?_
    simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]
  | cons c cs ih =>
    rw [List.length_cons, show cs.length + 1 + 1 = (cs.length + 1) + 1 from rfl]
    rw [fStepIter_succ M (cs.length + 1) _ (mkFCfg M (some (.inl .emitY)) (.inl none) [] cs
        (true :: c :: acc) (empF M))]
    · rw [ih (true :: c :: acc)]
      congr 2
      rw [List.reverse_cons, delimPrefix_append, List.append_assoc]
      rfl
    · simp [TM2.step, mapFstProg, TM2.stepAux, mkFCfg, fGet]

private lemma mapFst_exists_steps (B : ℕ)
    (hB : ∀ (c c' : M.tm.Cfg), M.tm.step c = some c' →
      ∀ k : M.tm.K, (c'.stk k).length ≤ (c.stk k).length + B)
    (zw : List Bool × List Bool) :
    let q : Polynomial ℕ := Polynomial.X + Polynomial.C B * M.time
    let Tpoly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + M.time + Polynomial.C 2 * q + Polynomial.C 6
    ∃ t : ℕ,
      (fun o => Option.bind o (mapFstTM M).step)^[t]
        (some (initList (mapFstTM M) (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode zw)))) =
      (Option.map (haltList (mapFstTM M)))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode (f zw.1, zw.2)))) ∧
      t ≤ Tpoly.eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode zw).length := by
  intro q Tpoly
  rcases zw with ⟨z, w⟩
  set zbits := bitEncode z
  set wbits := bitEncode w
  set ybits := bitEncode (f z)
  have hinp_len : ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode (z, w)).length =
      2 * zbits.length + 1 + wbits.length := by
    change (delimit zbits ++ wbits).length = _
    rw [List.length_append, length_delimit]
  have hm := M.outputsFun z
  have hylen : ybits.length ≤ q.eval (2 * zbits.length + 1 + wbits.length) := by
    have hgrow := evalsToInTime_stk_growth M.tm B hB hm M.tm.k₁
    change ((haltList M.tm (List.map M.outputAlphabet.invFun ybits)).stk M.tm.k₁).length ≤
      ((initList M.tm (List.map M.inputAlphabet.invFun zbits)).stk M.tm.k₁).length +
        B * M.time.eval zbits.length at hgrow
    have hinit : ∀ k : M.tm.K,
        ((initList M.tm (List.map M.inputAlphabet.invFun zbits)).stk k).length ≤ zbits.length := by
      intro k; dsimp only [initList]; split_ifs with h
      · subst h; simp
      · simp
    have hhalt : ((haltList M.tm (List.map M.outputAlphabet.invFun ybits)).stk M.tm.k₁).length =
        ybits.length := by simp [haltList]
    rw [hhalt] at hgrow
    have h1 : ybits.length ≤ zbits.length + B * M.time.eval zbits.length :=
      hgrow.trans (Nat.add_le_add_right (hinit M.tm.k₁) _)
    have h2 : zbits.length + B * M.time.eval zbits.length ≤ q.eval zbits.length := by
      simp [q]
    exact (h1.trans h2).trans (eval_mono_nat q (by omega))
  -- Phase 1: undelZ
  have h1 := run_undelZ M zbits wbits []
  simp only [List.append_nil] at h1
  -- Phase 2: copyToM
  have h2 := run_copyToM M wbits zbits.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil] at h2
  have hemp : @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq (empF M) M.tm.k₀ [] = empF M := by
    funext k; dsimp only [Function.update, empF]; split_ifs with h
    · subst h; rfl
    · rfl
  rw [hemp] at h2
  -- Phase 3: M runs
  have h3 : fStepIter M hm.steps
      (liftFCfg M wbits (initList M.tm (List.map M.inputAlphabet.invFun zbits))) =
    some (liftFCfg M wbits (haltList M.tm (List.map M.outputAlphabet.invFun ybits))) :=
    mapFst_iter M wbits hm.steps _ _ hm.evals_in_steps
  -- Phase 4..7: revW, emitW, revY, emitY
  have hlhalt : liftFCfg M wbits (haltList M.tm (List.map M.outputAlphabet.invFun ybits)) =
      mkFCfg M (some (.inl .revW)) (.inl none) wbits [] []
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (empF M) M.tm.k₁ (List.map M.outputAlphabet.invFun ybits)) := by
    dsimp only [liftFCfg, haltList, mkFCfg]
    congr 1; funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · dsimp only [mkFStk, Function.update, empF]; split_ifs with h
      · subst h; rfl
      · rfl
  rw [hlhalt] at h3
  have h4 := run_revW M wbits []
    (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
      (empF M) M.tm.k₁ (List.map M.outputAlphabet.invFun ybits))
  simp only [List.append_nil] at h4
  have h5 := run_fEmitW M wbits.reverse []
    (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
      (empF M) M.tm.k₁ (List.map M.outputAlphabet.invFun ybits))
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h5
  have h6 := run_revY M ybits [] (false :: wbits)
  simp only [List.append_nil] at h6
  have h7 := run_emitY M ybits.reverse (false :: wbits)
  simp only [List.length_reverse, List.reverse_reverse] at h7
  -- Stitch
  have h12 := fStepIter_add M (zbits.length + 1) (zbits.length + 1) _ _ h1
  rw [h2] at h12
  have h13 := fStepIter_add M _ hm.steps _ _ h12
  rw [h3] at h13
  have h14 := fStepIter_add M _ (wbits.length + 1) _ _ h13
  rw [h4] at h14
  have h15 := fStepIter_add M _ (wbits.length + 1) _ _ h14
  rw [h5] at h15
  have h16 := fStepIter_add M _ (ybits.length + 1) _ _ h15
  rw [h6] at h16
  have h17 := fStepIter_add M _ (ybits.length + 1) _ _ h16
  rw [h7] at h17
  have hinitEq : initList (mapFstTM M) (List.map (Equiv.refl Bool).invFun (delimit zbits ++ wbits)) =
      mkFCfg M (some (.inl .undelZ)) (.inl none) (delimit zbits ++ wbits) [] [] (empF M) := by
    dsimp only [initList, mapFstTM, mkFCfg]
    congr 1; funext k; rcases k with k | k
    · fin_cases k <;> simp [mkFStk]
    · simp [mkFStk, empF]
  have hhaltEq : haltList (mapFstTM M) (List.map (Equiv.refl Bool).invFun (delimit ybits ++ wbits)) =
      mkFCfg M none (.inl none) [] [] (delimit ybits ++ wbits) (empF M) := by
    dsimp only [haltList, mapFstTM, mkFCfg]
    congr 1; funext k; rcases k with k | k
    · fin_cases k <;> simp [mkFStk]
    · simp [mkFStk, empF]
  refine ⟨zbits.length + 1 + (zbits.length + 1) + hm.steps + (wbits.length + 1) +
      (wbits.length + 1) + (ybits.length + 1) + (ybits.length + 1), ?_, ?_⟩
  · simp only [Option.map_some]
    change fStepIter M _ (initList (mapFstTM M) (List.map (Equiv.refl Bool).invFun (delimit zbits ++ wbits))) =
      some (haltList (mapFstTM M) (List.map (Equiv.refl Bool).invFun (delimit ybits ++ wbits)))
    rw [hinitEq, hhaltEq, delimit_eq_delimPrefix_append ybits, List.append_assoc, List.singleton_append]
    exact h17
  · rw [hinp_len]
    have hm0 : hm.steps ≤ M.time.eval zbits.length := hm.steps_le_m
    have hmle : hm.steps ≤ M.time.eval (2 * zbits.length + 1 + wbits.length) :=
      hm0.trans (eval_mono_nat M.time (by omega))
    have hT : Tpoly.eval (2 * zbits.length + 1 + wbits.length) =
        4 * (2 * zbits.length + 1 + wbits.length) +
        M.time.eval (2 * zbits.length + 1 + wbits.length) +
        2 * q.eval (2 * zbits.length + 1 + wbits.length) + 6 := by
      simp [Tpoly]
    rw [hT]
    omega

private noncomputable def mapFstComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (fun zw : List Bool × List Bool => (f zw.1, zw.2)) :=
  let hB := tm_step_stk_growth M.tm
  let q : Polynomial ℕ := Polynomial.X + Polynomial.C hB.choose * M.time
  { tm := mapFstTM M
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + M.time + Polynomial.C 2 * q + Polynomial.C 6
    outputsFun := fun zw =>
      { steps := (mapFst_exists_steps M hB.choose hB.choose_spec zw).choose
        evals_in_steps := (mapFst_exists_steps M hB.choose hB.choose_spec zw).choose_spec.1
        steps_le_m := (mapFst_exists_steps M hB.choose hB.choose_spec zw).choose_spec.2 } }

end MapFst

/- =========================================================================
   Section 4: `checkAndEmit p u₀ : List Bool × List Bool → List Bool`
   ========================================================================= -/

section CheckAndEmit

private def checkAndEmit (p : Polynomial ℕ) (u₀ : List Bool) (yw : List Bool × List Bool) : List Bool :=
  match yw.2 with
  | [] => u₀
  | _ :: w => if w.length ≤ p.eval yw.1.length then delimit yw.1 ++ w else u₀

private def hornerAcc (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => hornerAcc p n j * n + p.coeff (p.natDegree - j)

private lemma hornerAcc_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      hornerAcc p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i := by
  intro k
  induction k with
  | zero => intro _; simp [hornerAcc]
  | succ k ih =>
    intro hk
    simp only [hornerAcc, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : p.natDegree + 1 - k + i = p.natDegree + 1 - (k + 1) + (i + 1) := by omega
      rw [hi, mul_assoc, pow_succ]
    · have hc : p.natDegree - k = p.natDegree + 1 - (k + 1) + 0 := by omega
      rw [hc, pow_zero, mul_one]

private lemma hornerAcc_full (p : Polynomial ℕ) (n : ℕ) :
    hornerAcc p n (p.natDegree + 1) = p.eval n := by
  rw [hornerAcc_eq_sum p n (p.natDegree + 1) (le_refl _), Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : p.natDegree + 1 - (p.natDegree + 1) + i = i := by omega
  rw [this]

private lemma hornerAcc_mono_n (p : Polynomial ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (k : ℕ) :
    hornerAcc p n₁ k ≤ hornerAcc p n₂ k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [hornerAcc]
    exact Nat.add_le_add_right (Nat.mul_le_mul ih h) _

private lemma hornerAcc_mono_k (p : Polynomial ℕ) (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    hornerAcc p (n + 1) k₁ ≤ hornerAcc p (n + 1) k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_refl 0
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; exact le_refl _
    · have h1 := ih (by omega)
      have h2 : hornerAcc p (n + 1) k₂ ≤ hornerAcc p (n + 1) (k₂ + 1) := by
        simp only [hornerAcc]
        have : hornerAcc p (n + 1) k₂ ≤ hornerAcc p (n + 1) k₂ * (n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
        omega
      exact h1.trans h2

private lemma hornerAcc_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerAcc p n k ≤ p.eval (n + 1) := by
  calc hornerAcc p n k ≤ hornerAcc p (n + 1) k := hornerAcc_mono_n p (Nat.le_succ n) k
    _ ≤ hornerAcc p (n + 1) (p.natDegree + 1) := hornerAcc_mono_k p n hk
    _ = p.eval (n + 1) := hornerAcc_full p (n + 1)

private inductive ELab (d : ℕ)
  | parseY | parseWTag | parseW
  | hAdd (j : Fin (d + 1))
  | hMulMove (j : Fin d)
  | hMulOuter (j : Fin d)
  | hMulCopy (j : Fin d)
  | hMulRest (j : Fin d)
  | cmpLoop
  | okDrainN | okDrainA | okEmitW | okEmitY
  | fDrain (i : Fin 7)
  deriving DecidableEq

private def eLabEquiv (d : ℕ) :
    ELab d ≃ Fin 8 ⊕ Fin (d + 1) ⊕ (Fin 4 × Fin d) ⊕ Fin 7 where
  toFun
    | .parseY => .inl 0 | .parseWTag => .inl 1 | .parseW => .inl 2 | .cmpLoop => .inl 3
    | .okDrainN => .inl 4 | .okDrainA => .inl 5 | .okEmitW => .inl 6 | .okEmitY => .inl 7
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (.inl (0, j)))
    | .hMulOuter j => .inr (.inr (.inl (1, j)))
    | .hMulCopy j => .inr (.inr (.inl (2, j)))
    | .hMulRest j => .inr (.inr (.inl (3, j)))
    | .fDrain i => .inr (.inr (.inr i))
  invFun
    | .inl ⟨0, _⟩ => .parseY | .inl ⟨1, _⟩ => .parseWTag | .inl ⟨2, _⟩ => .parseW
    | .inl ⟨3, _⟩ => .cmpLoop | .inl ⟨4, _⟩ => .okDrainN | .inl ⟨5, _⟩ => .okDrainA
    | .inl ⟨6, _⟩ => .okEmitW | .inl ⟨7, _⟩ => .okEmitY
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (.inl (⟨0, _⟩, j))) => .hMulMove j
    | .inr (.inr (.inl (⟨1, _⟩, j))) => .hMulOuter j
    | .inr (.inr (.inl (⟨2, _⟩, j))) => .hMulCopy j
    | .inr (.inr (.inl (⟨3, _⟩, j))) => .hMulRest j
    | .inr (.inr (.inr i)) => .fDrain i
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (a | j | ⟨a, j⟩ | i)
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeELab (d : ℕ) : Fintype (ELab d) :=
  Fintype.ofEquiv _ (eLabEquiv d).symm

private def mkEStk (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : Fin 9 → List Bool
  | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3 | ⟨4, _⟩ => s4 | ⟨5, _⟩ => s5
  | ⟨6, _⟩ => s6 | ⟨7, _⟩ => s7 | ⟨8, _⟩ => s8

@[simp] private lemma mkEStk_0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 0 = s0 := rfl
@[simp] private lemma mkEStk_1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 1 = s1 := rfl
@[simp] private lemma mkEStk_2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 2 = s2 := rfl
@[simp] private lemma mkEStk_3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 3 = s3 := rfl
@[simp] private lemma mkEStk_4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 4 = s4 := rfl
@[simp] private lemma mkEStk_5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 5 = s5 := rfl
@[simp] private lemma mkEStk_6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 6 = s6 := rfl
@[simp] private lemma mkEStk_7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 7 = s7 := rfl
@[simp] private lemma mkEStk_8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8 8 = s8 := rfl

@[simp] private lemma update_mkEStk_0 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 0 v =
    mkEStk v s1 s2 s3 s4 s5 s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_1 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 1 v =
    mkEStk s0 v s2 s3 s4 s5 s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_2 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 2 v =
    mkEStk s0 s1 v s3 s4 s5 s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_3 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 3 v =
    mkEStk s0 s1 s2 v s4 s5 s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_4 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 4 v =
    mkEStk s0 s1 s2 s3 v s5 s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_5 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 5 v =
    mkEStk s0 s1 s2 s3 s4 v s6 s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_6 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 6 v =
    mkEStk s0 s1 s2 s3 s4 s5 v s7 s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_7 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 7 v =
    mkEStk s0 s1 s2 s3 s4 s5 s6 v s8 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkEStk_8 {inst : DecidableEq (Fin 9)} (s0 s1 s2 s3 s4 s5 s6 s7 s8 v : List Bool) :
    @Function.update (Fin 9) (fun _ => List Bool) inst (mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8) 8 v =
    mkEStk s0 s1 s2 s3 s4 s5 s6 s7 v := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkEStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

private def pushTrues {d : ℕ} (k : Fin 9) : ℕ →
    TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool) →
    TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool)
  | 0, q => q
  | n + 1, q => .push k (fun _ => true) (pushTrues k n q)

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTrues {d : ℕ} (k : Fin 9) (n : ℕ)
    (q : TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool))
    (v : Option Bool) (S : Fin 9 → List Bool) :
    TM2.stepAux (pushTrues k n q) v S =
    TM2.stepAux q v (Function.update S k (List.replicate n true ++ S k)) := by
  induction n generalizing S with
  | zero =>
    simp [pushTrues, Function.update_eq_self]
  | succ n ih =>
    simp only [pushTrues, TM2.stepAux]
    rw [ih]
    congr 1
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, replicate_true_append_cons]
    · simp only [Function.update_of_ne hjk]

/-- Push `l` onto stack `k` (in reverse order so `l ++ S k` ends up on `k`). -/
private def pushBits {d : ℕ} (k : Fin 9) : List Bool →
    TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool) →
    TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool)
  | [], q => q
  | b :: bs, q => pushBits k bs (.push k (fun _ => b) q)

private lemma stepAux_pushBits {d : ℕ} (k : Fin 9) (l : List Bool)
    (q : TM2.Stmt (fun _ : Fin 9 => Bool) (ELab d) (Option Bool))
    (v : Option Bool) (S : Fin 9 → List Bool) :
    TM2.stepAux (pushBits k l q) v S =
    TM2.stepAux q v (Function.update S k (l ++ S k)) := by
  induction l generalizing q with
  | nil =>
    simp [pushBits, Function.update_eq_self]
  | cons b bs ih =>
    simp only [pushBits]
    rw [ih]
    simp only [TM2.stepAux]
    congr 1
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, List.cons_append]
    · simp only [Function.update_of_ne hjk]

open Turing.TM2.Stmt in
private def emitProg (p : Polynomial ℕ) (u₀ : List Bool) :
    ELab p.natDegree → TM2.Stmt (fun _ : Fin 9 => Bool) (ELab p.natDegree) (Option Bool)
  | .parseY =>
    pop 0 (fun _ o => o) <|
    branch (fun v => v.getD false)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ _ => none) <|
       pop 0 (fun _ o => o) <|
       pop 0 (fun v _ => v) <|
       pop 0 (fun v _ => v) <|
       push 1 (fun v => v.getD false) <|
       push 4 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .parseY))
      (load (fun _ => none) (goto fun _ => .parseWTag))
  | .parseWTag =>
    peek 0 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ _ => none) <|
       pop 0 (fun _ _ => none) <|
       goto fun _ => .parseW)
      (load (fun _ => none) (goto fun _ => .fDrain 0))
  | .parseW =>
    peek 0 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (pop 0 (fun _ _ => none) <|
       pop 0 (fun _ o => o) <|
       pop 0 (fun v _ => v) <|
       push 2 (fun v => v.getD false) <|
       push 3 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .parseW))
      (load (fun _ => none) (goto fun _ => .hAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .hAdd j =>
    pushTrues 6 (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        goto fun _ => .hMulMove ⟨j.val, h⟩
      else
        goto fun _ => .cmpLoop
  | .hMulMove j =>
    pop 6 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 7 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .hMulMove j))
      (load (fun _ => none) (goto fun _ => .hMulOuter j))
  | .hMulOuter j =>
    pop 7 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (load (fun _ => none) (goto fun _ => .hMulCopy j))
      (load (fun _ => none) (goto fun _ => .hAdd ⟨j.val + 1, by omega⟩))
  | .hMulCopy j =>
    pop 4 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 5 (fun _ => true) <|
       push 6 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .hMulCopy j))
      (load (fun _ => none) (goto fun _ => .hMulRest j))
  | .hMulRest j =>
    pop 5 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 4 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .hMulRest j))
      (load (fun _ => none) (goto fun _ => .hMulOuter j))
  | .cmpLoop =>
    peek 3 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (peek 6 (fun _ o => o) <|
       branch (fun v => v.isSome)
         (pop 3 (fun _ _ => none) <|
          pop 6 (fun _ _ => none) <|
          goto fun _ => .cmpLoop)
         (load (fun _ => none) (goto fun _ => .fDrain 0)))
      (load (fun _ => none) (goto fun _ => .okDrainN))
  | .okDrainN =>
    pop 4 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (load (fun _ => none) (goto fun _ => .okDrainN))
      (load (fun _ => none) (goto fun _ => .okDrainA))
  | .okDrainA =>
    pop 6 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (load (fun _ => none) (goto fun _ => .okDrainA))
      (load (fun _ => none) (goto fun _ => .okEmitW))
  | .okEmitW =>
    pop 2 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 8 (fun _ => false) <|
       push 8 (fun v => v.getD false) <|
       push 8 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .okEmitW))
      (push 8 (fun _ => false) <|
       push 8 (fun _ => false) <|
       push 8 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .okEmitY))
  | .okEmitY =>
    pop 1 (fun _ o => o) <|
    branch (fun v => v.isSome)
      (push 8 (fun _ => false) <|
       push 8 (fun v => v.getD false) <|
       push 8 (fun _ => true) <|
       push 8 (fun _ => false) <|
       push 8 (fun _ => true) <|
       push 8 (fun _ => true) <|
       load (fun _ => none) (goto fun _ => .okEmitY))
      (load (fun _ => none) halt)
  | .fDrain i =>
    pop ⟨i.val + 1, by omega⟩ (fun _ o => o) <|
    branch (fun v => v.isSome)
      (load (fun _ => none) (goto fun _ => .fDrain i))
      (if h : i.val < 6 then
         load (fun _ => none) (goto fun _ => .fDrain ⟨i.val + 1, by omega⟩)
       else
         pushBits 8 (bitEncode u₀) (load (fun _ => none) halt))

private def emitTM (p : Polynomial ℕ) (u₀ : List Bool) : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 8
  Γ _ := Bool
  Λ := ELab p.natDegree
  main := .parseY
  σ := Option Bool
  initialState := none
  m := emitProg p u₀

private abbrev ECfg (p : Polynomial ℕ) :=
  TM2.Cfg (fun _ : Fin 9 => Bool) (ELab p.natDegree) (Option Bool)

private abbrev mkECfg (p : Polynomial ℕ) (l : Option (ELab p.natDegree)) (v : Option Bool)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Bool) : ECfg p :=
  ⟨l, v, mkEStk s0 s1 s2 s3 s4 s5 s6 s7 s8⟩

private def eStepIter (p : Polynomial ℕ) (u₀ : List Bool) (t : ℕ) (c : ECfg p) : Option (ECfg p) :=
  (fun o => Option.bind o (TM2.step (emitProg p u₀)))^[t] (some c)

private lemma eStepIter_succ (p : Polynomial ℕ) (u₀ : List Bool) (t : ℕ) (c c' : ECfg p)
    (h : TM2.step (emitProg p u₀) c = some c') :
    eStepIter p u₀ (t + 1) c = eStepIter p u₀ t c' := by
  simp only [eStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma eStepIter_add (p : Polynomial ℕ) (u₀ : List Bool) (t1 t2 : ℕ) (c c1 : ECfg p)
    (h : eStepIter p u₀ t1 c = some c1) :
    eStepIter p u₀ (t1 + t2) c = eStepIter p u₀ t2 c1 := by
  unfold eStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

/- Failure drain lemmas -/

private lemma run_fDrain_stk (p : Polynomial ℕ) (u₀ : List Bool)
    (i : Fin 7) (S : Fin 9 → List Bool) :
    eStepIter p u₀ ((S ⟨i.val + 1, by omega⟩).length + 1)
      ⟨some (.fDrain i), none, S⟩ =
    some (if h : i.val < 6 then
        ⟨some (.fDrain ⟨i.val + 1, by omega⟩), none,
          Function.update S ⟨i.val + 1, by omega⟩ []⟩
      else
        ⟨none, none,
          Function.update (Function.update S ⟨i.val + 1, by omega⟩ []) 8
            (bitEncode u₀ ++ (Function.update S ⟨i.val + 1, by omega⟩ []) 8)⟩) := by
  generalize hlen : (S ⟨i.val + 1, by omega⟩).length = k
  induction k generalizing S with
  | zero =>
    have hnil : S ⟨i.val + 1, by omega⟩ = [] := List.eq_nil_of_length_eq_zero hlen
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp only [TM2.step, emitProg, TM2.stepAux, hnil, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    split_ifs with hi
    · simp only [TM2.stepAux]
    · rw [stepAux_pushBits]
      simp only [TM2.stepAux]
  | succ k ih =>
    cases hs : S ⟨i.val + 1, by omega⟩ with
    | nil => simp [hs] at hlen
    | cons b t =>
      simp only [hs, List.length_cons, Nat.succ.injEq] at hlen
      rw [eStepIter_succ p u₀ (k + 1) _ ⟨some (.fDrain i), none, Function.update S ⟨i.val + 1, by omega⟩ t⟩]
      · have hih := ih (Function.update S ⟨i.val + 1, by omega⟩ t) (by simp [hlen])
        rw [hih]
        have hupd2 : Function.update (Function.update S ⟨i.val + 1, by omega⟩ t) ⟨i.val + 1, by omega⟩ [] =
            Function.update S ⟨i.val + 1, by omega⟩ [] := by
          funext j; by_cases hj : j = ⟨i.val + 1, by omega⟩
          · subst hj; simp [Function.update_self]
          · simp [Function.update_of_ne hj]
        simp only [hupd2]
      · simp only [TM2.step, emitProg, TM2.stepAux, hs, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons]

private lemma run_fDrain_all (p : Polynomial ℕ) (u₀ : List Bool)
    (s1 s2 s3 s4 s5 s6 s7 : List Bool) :
    eStepIter p u₀ (s1.length + s2.length + s3.length + s4.length + s5.length + s6.length + s7.length + 7)
      (mkECfg p (some (.fDrain 0)) none [] s1 s2 s3 s4 s5 s6 s7 []) =
    some (mkECfg p none none [] [] [] [] [] [] [] [] (bitEncode u₀)) := by
  have h0 := run_fDrain_stk p u₀ 0 (mkEStk [] s1 s2 s3 s4 s5 s6 s7 [])
  have h1 := run_fDrain_stk p u₀ 1 (mkEStk [] [] s2 s3 s4 s5 s6 s7 [])
  have h2 := run_fDrain_stk p u₀ 2 (mkEStk [] [] [] s3 s4 s5 s6 s7 [])
  have h3 := run_fDrain_stk p u₀ 3 (mkEStk [] [] [] [] s4 s5 s6 s7 [])
  have h4 := run_fDrain_stk p u₀ 4 (mkEStk [] [] [] [] [] s5 s6 s7 [])
  have h5 := run_fDrain_stk p u₀ 5 (mkEStk [] [] [] [] [] [] s6 s7 [])
  have h6 := run_fDrain_stk p u₀ 6 (mkEStk [] [] [] [] [] [] [] s7 [])
  rw [dif_pos (by decide : (0 : Fin 7).val < 6),
    show (⟨(0 : Fin 7).val + 1, by omega⟩ : Fin 9) = 1 from rfl,
    show (⟨(0 : Fin 7).val + 1, by omega⟩ : Fin 7) = 1 from rfl,
    mkEStk_1, update_mkEStk_1] at h0
  rw [dif_pos (by decide : (1 : Fin 7).val < 6),
    show (⟨(1 : Fin 7).val + 1, by omega⟩ : Fin 9) = 2 from rfl,
    show (⟨(1 : Fin 7).val + 1, by omega⟩ : Fin 7) = 2 from rfl,
    mkEStk_2, update_mkEStk_2] at h1
  rw [dif_pos (by decide : (2 : Fin 7).val < 6),
    show (⟨(2 : Fin 7).val + 1, by omega⟩ : Fin 9) = 3 from rfl,
    show (⟨(2 : Fin 7).val + 1, by omega⟩ : Fin 7) = 3 from rfl,
    mkEStk_3, update_mkEStk_3] at h2
  rw [dif_pos (by decide : (3 : Fin 7).val < 6),
    show (⟨(3 : Fin 7).val + 1, by omega⟩ : Fin 9) = 4 from rfl,
    show (⟨(3 : Fin 7).val + 1, by omega⟩ : Fin 7) = 4 from rfl,
    mkEStk_4, update_mkEStk_4] at h3
  rw [dif_pos (by decide : (4 : Fin 7).val < 6),
    show (⟨(4 : Fin 7).val + 1, by omega⟩ : Fin 9) = 5 from rfl,
    show (⟨(4 : Fin 7).val + 1, by omega⟩ : Fin 7) = 5 from rfl,
    mkEStk_5, update_mkEStk_5] at h4
  rw [dif_pos (by decide : (5 : Fin 7).val < 6),
    show (⟨(5 : Fin 7).val + 1, by omega⟩ : Fin 9) = 6 from rfl,
    show (⟨(5 : Fin 7).val + 1, by omega⟩ : Fin 7) = 6 from rfl,
    mkEStk_6, update_mkEStk_6] at h5
  rw [dif_neg (by decide : ¬ (6 : Fin 7).val < 6),
    show (⟨(6 : Fin 7).val + 1, by omega⟩ : Fin 9) = 7 from rfl,
    mkEStk_7, update_mkEStk_7, mkEStk_8, List.append_nil, update_mkEStk_8] at h6
  have a1 := eStepIter_add p u₀ _ (s2.length + 1) _ _ h0; rw [h1] at a1
  have a2 := eStepIter_add p u₀ _ (s3.length + 1) _ _ a1; rw [h2] at a2
  have a3 := eStepIter_add p u₀ _ (s4.length + 1) _ _ a2; rw [h3] at a3
  have a4 := eStepIter_add p u₀ _ (s5.length + 1) _ _ a3; rw [h4] at a4
  have a5 := eStepIter_add p u₀ _ (s6.length + 1) _ _ a4; rw [h5] at a5
  have a6 := eStepIter_add p u₀ _ (s7.length + 1) _ _ a5; rw [h6] at a6
  rw [show s1.length + s2.length + s3.length + s4.length + s5.length + s6.length + s7.length + 7 =
      s1.length + 1 + (s2.length + 1) + (s3.length + 1) + (s4.length + 1) +
      (s5.length + 1) + (s6.length + 1) + (s7.length + 1) by omega]
  exact a6

/- Success path lemmas -/

private lemma run_okEmitY (p : Polynomial ℕ) (u₀ yrev acc : List Bool) :
    eStepIter p u₀ (yrev.length + 1)
      (mkECfg p (some .okEmitY) none [] yrev [] [] [] [] [] [] acc) =
    some (mkECfg p none none [] [] [] [] [] [] [] []
      (bitEncode (delimPrefix yrev.reverse) ++ acc)) := by
  induction yrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, delimPrefix, bitEncode_list_nil,
      List.nil_append]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .okEmitY) none [] t [] [] [] [] [] []
        (true :: true :: false :: true :: b :: false :: acc))]
    · rw [ih (true :: true :: false :: true :: b :: false :: acc)]
      congr 2
      rw [List.reverse_cons, delimPrefix_append, bitEncode_append, List.append_assoc]
      rfl
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg]

private lemma run_okEmitW (p : Polynomial ℕ) (u₀ yrev wrev acc : List Bool) :
    eStepIter p u₀ (wrev.length + 1)
      (mkECfg p (some .okEmitW) none [] yrev wrev [] [] [] [] [] acc) =
    some (mkECfg p (some .okEmitY) none [] yrev [] [] [] [] [] []
      (bitEncode (false :: wrev.reverse) ++ acc)) := by
  induction wrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg, bitEncode_list_cons, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .okEmitW) none [] yrev t [] [] [] [] []
        (true :: b :: false :: acc))]
    · rw [ih (true :: b :: false :: acc)]
      congr 2
      simp only [List.reverse_cons, bitEncode_list_cons, List.cons_append, bitEncode_append,
        bitEncode_list_nil, List.append_assoc]
      rfl
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg]

private lemma run_okDrainA (p : Polynomial ℕ) (u₀ yrev wrev s6 : List Bool) :
    eStepIter p u₀ (s6.length + 1)
      (mkECfg p (some .okDrainA) none [] yrev wrev [] [] [] s6 [] []) =
    some (mkECfg p (some .okEmitW) none [] yrev wrev [] [] [] [] [] []) := by
  induction s6 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .okDrainA) none [] yrev wrev [] [] [] t [] [])]
    · exact ih
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg]

private lemma run_okDrainN (p : Polynomial ℕ) (u₀ yrev wrev s4 s6 : List Bool) :
    eStepIter p u₀ (s4.length + 1)
      (mkECfg p (some .okDrainN) none [] yrev wrev [] s4 [] s6 [] []) =
    some (mkECfg p (some .okDrainA) none [] yrev wrev [] [] [] s6 [] []) := by
  induction s4 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .okDrainN) none [] yrev wrev [] t [] s6 [] [])]
    · exact ih
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg]

/- Comparison loop -/

private lemma run_cmpLoop_le (p : Polynomial ℕ) (u₀ yrev wrev s4 : List Bool) (wl a : ℕ) (h : wl ≤ a) :
    eStepIter p u₀ (wl + 1)
      (mkECfg p (some .cmpLoop) none [] yrev wrev
        (List.replicate wl true) s4 [] (List.replicate a true) [] []) =
    some (mkECfg p (some .okDrainN) none [] yrev wrev [] s4 []
      (List.replicate (a - wl) true) [] []) := by
  induction wl generalizing a with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.sub_zero]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | succ wl ih =>
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [eStepIter_succ p u₀ (wl + 1) _ (mkECfg p (some .cmpLoop) none [] yrev wrev
        (List.replicate wl true) s4 [] (List.replicate a' true) [] [])]
    · have := ih a' (by omega)
      simpa only [Nat.succ_sub_succ_eq_sub] using this
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]

private lemma run_cmpLoop_gt (p : Polynomial ℕ) (u₀ yrev wrev s4 : List Bool) (wl a : ℕ) (h : a < wl) :
    eStepIter p u₀ (a + 1)
      (mkECfg p (some .cmpLoop) none [] yrev wrev
        (List.replicate wl true) s4 [] (List.replicate a true) [] []) =
    some (mkECfg p (some (.fDrain 0)) none [] yrev wrev
      (List.replicate (wl - a) true) s4 [] [] [] []) := by
  induction a generalizing wl with
  | zero =>
    obtain ⟨wl', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wl ≠ 0)
    rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.sub_zero]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]
  | succ a ih =>
    obtain ⟨wl', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wl ≠ 0)
    rw [eStepIter_succ p u₀ (a + 1) _ (mkECfg p (some .cmpLoop) none [] yrev wrev
        (List.replicate wl' true) s4 [] (List.replicate a true) [] [])]
    · have := ih wl' (by omega)
      simpa only [Nat.succ_sub_succ_eq_sub] using this
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]

/- Horner multiplication & evaluation -/

private lemma run_hMulCopy (p : Polynomial ℕ) (u₀ yrev wrev s3 : List Bool)
    (j : Fin p.natDegree) (n r a m : ℕ) :
    eStepIter p u₀ (n + 1)
      (mkECfg p (some (.hMulCopy j)) none [] yrev wrev s3
        (List.replicate n true) (List.replicate r true) (List.replicate a true)
        (List.replicate m true) []) =
    some (mkECfg p (some (.hMulRest j)) none [] yrev wrev s3
      [] (List.replicate (n + r) true) (List.replicate (n + a) true)
      (List.replicate m true) []) := by
  induction n generalizing r a with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | succ n ih =>
    rw [eStepIter_succ p u₀ (n + 1) _ (mkECfg p (some (.hMulCopy j)) none [] yrev wrev s3
        (List.replicate n true) (List.replicate (r + 1) true) (List.replicate (a + 1) true)
        (List.replicate m true) [])]
    · rw [ih (r + 1) (a + 1)]
      congr 2
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]

private lemma run_hMulRest (p : Polynomial ℕ) (u₀ yrev wrev s3 : List Bool)
    (j : Fin p.natDegree) (r n a m : ℕ) :
    eStepIter p u₀ (r + 1)
      (mkECfg p (some (.hMulRest j)) none [] yrev wrev s3
        (List.replicate n true) (List.replicate r true) (List.replicate a true)
        (List.replicate m true) []) =
    some (mkECfg p (some (.hMulOuter j)) none [] yrev wrev s3
      (List.replicate (r + n) true) [] (List.replicate a true)
      (List.replicate m true) []) := by
  induction r generalizing n with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | succ r ih =>
    rw [eStepIter_succ p u₀ (r + 1) _ (mkECfg p (some (.hMulRest j)) none [] yrev wrev s3
        (List.replicate (n + 1) true) (List.replicate r true) (List.replicate a true)
        (List.replicate m true) [])]
    · rw [ih (n + 1)]
      congr 3; omega
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]

private lemma run_hMulOuter (p : Polynomial ℕ) (u₀ yrev wrev s3 : List Bool)
    (j : Fin p.natDegree) (m n a : ℕ) :
    eStepIter p u₀ (m * (2 * n + 3) + 1)
      (mkECfg p (some (.hMulOuter j)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate a true)
        (List.replicate m true) []) =
    some (mkECfg p (some (.hAdd ⟨j.val + 1, by omega⟩)) none [] yrev wrev s3
      (List.replicate n true) [] (List.replicate (m * n + a) true) [] []) := by
  induction m generalizing a with
  | zero =>
    simp only [Nat.zero_mul, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | succ m ih =>
    have hstep0 : TM2.step (emitProg p u₀)
        (mkECfg p (some (.hMulOuter j)) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate a true)
          (List.replicate (m + 1) true) []) =
      some (mkECfg p (some (.hMulCopy j)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate a true)
        (List.replicate m true) []) := by
      simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]
    have hcopy := run_hMulCopy p u₀ yrev wrev s3 j n 0 a m
    simp only [List.replicate_zero, add_zero] at hcopy
    have hrest := run_hMulRest p u₀ yrev wrev s3 j n 0 (n + a) m
    simp only [List.replicate_zero, add_zero] at hrest
    have h1 : eStepIter p u₀ (n + 2)
        (mkECfg p (some (.hMulOuter j)) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate a true)
          (List.replicate (m + 1) true) []) =
      some (mkECfg p (some (.hMulRest j)) none [] yrev wrev s3
        [] (List.replicate n true) (List.replicate (n + a) true)
        (List.replicate m true) []) := by
      rw [show n + 2 = (n + 1) + 1 from rfl]
      rw [eStepIter_succ p u₀ (n + 1) _ _ hstep0]
      exact hcopy
    have h2 := eStepIter_add p u₀ (n + 2) (n + 1) _ _ h1
    rw [hrest] at h2
    have h3 := eStepIter_add p u₀ _ (m * (2 * n + 3) + 1) _ _ h2
    rw [ih (n + a)] at h3
    rw [show (m + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (m * (2 * n + 3) + 1) by ring]
    convert h3 using 4
    ring

private lemma run_hMulMove (p : Polynomial ℕ) (u₀ yrev wrev s3 : List Bool)
    (j : Fin p.natDegree) (a n m : ℕ) :
    eStepIter p u₀ (a + 1)
      (mkECfg p (some (.hMulMove j)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate a true)
        (List.replicate m true) []) =
    some (mkECfg p (some (.hMulOuter j)) none [] yrev wrev s3
      (List.replicate n true) [] [] (List.replicate (a + m) true) []) := by
  induction a generalizing m with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | succ a ih =>
    rw [eStepIter_succ p u₀ (a + 1) _ (mkECfg p (some (.hMulMove j)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate a true) (List.replicate (m + 1) true) [])]
    · rw [ih (m + 1)]
      congr 3; omega
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, List.replicate_succ]

private lemma run_horner_from (p : Polynomial ℕ) (u₀ yrev wrev s3 : List Bool) (n : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ p.natDegree),
      let j := p.natDegree - rem
      ∃ t ≤ rem * (p.eval (n + 1) * (2 * n + 4) + 3) + 1,
        eStepIter p u₀ t
          (mkECfg p (some (.hAdd ⟨j, by omega⟩)) none [] yrev wrev s3
            (List.replicate n true) [] (List.replicate (hornerAcc p n j * n) true) [] []) =
        some (mkECfg p (some .cmpLoop) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate (p.eval n) true) [] []) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.zero_mul, zero_add]
    refine ⟨1, le_refl 1, ?_⟩
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp only [TM2.step, emitProg]
    rw [stepAux_pushTrues]
    simp only [Nat.lt_irrefl, ↓reduceDIte, TM2.stepAux, mkEStk_6, update_mkEStk_6,
      ← List.replicate_add]
    congr 2
    have hfull : p.coeff (p.natDegree - p.natDegree) + hornerAcc p n p.natDegree * n = p.eval n := by
      have := hornerAcc_full p n
      simp only [hornerAcc] at this
      omega
    rw [hfull]
  | succ rem ih =>
    intro hrem
    set j := p.natDegree - (rem + 1)
    have hlt : j < p.natDegree := by omega
    have hj1 : j + 1 = p.natDegree - rem := by omega
    have hstepAdd : TM2.step (emitProg p u₀)
        (mkECfg p (some (.hAdd ⟨j, by omega⟩)) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate (hornerAcc p n j * n) true) [] []) =
      some (mkECfg p (some (.hMulMove ⟨j, hlt⟩)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate (hornerAcc p n (j + 1)) true) [] []) := by
      simp only [TM2.step, emitProg]
      rw [stepAux_pushTrues]
      simp only [hlt, ↓reduceDIte, TM2.stepAux, mkEStk_6, update_mkEStk_6, ← List.replicate_add]
      congr 2
      simp only [hornerAcc, add_comm]
    set a := hornerAcc p n (j + 1)
    have ha_le : a ≤ p.eval (n + 1) := hornerAcc_le_eval_succ p n (j + 1) (by omega)
    have hmove := run_hMulMove p u₀ yrev wrev s3 ⟨j, hlt⟩ a n 0
    simp only [List.replicate_zero, add_zero] at hmove
    have houter := run_hMulOuter p u₀ yrev wrev s3 ⟨j, hlt⟩ a n 0
    simp only [List.replicate_zero, add_zero] at houter
    obtain ⟨trest, htrest, hrestRun⟩ := ih (by omega)
    have h01 : eStepIter p u₀ (a + 2)
        (mkECfg p (some (.hAdd ⟨j, by omega⟩)) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate (hornerAcc p n j * n) true) [] []) =
      some (mkECfg p (some (.hMulOuter ⟨j, hlt⟩)) none [] yrev wrev s3
        (List.replicate n true) [] [] (List.replicate a true) []) := by
      rw [show a + 2 = (a + 1) + 1 from rfl]
      rw [eStepIter_succ p u₀ (a + 1) _ _ hstepAdd]
      exact hmove
    have h02 := eStepIter_add p u₀ (a + 2) (a * (2 * n + 3) + 1) _ _ h01
    rw [houter] at h02
    have hfin : (⟨j + 1, by omega⟩ : Fin (p.natDegree + 1)) = ⟨p.natDegree - rem, by omega⟩ :=
      Fin.ext hj1
    have h02' : eStepIter p u₀ (a + 2 + (a * (2 * n + 3) + 1))
        (mkECfg p (some (.hAdd ⟨j, by omega⟩)) none [] yrev wrev s3
          (List.replicate n true) [] (List.replicate (hornerAcc p n j * n) true) [] []) =
      some (mkECfg p (some (.hAdd ⟨p.natDegree - rem, by omega⟩)) none [] yrev wrev s3
        (List.replicate n true) [] (List.replicate (hornerAcc p n (p.natDegree - rem) * n) true) [] []) := by
      simpa only [hfin, ← hj1, a] using h02
    have h03 := eStepIter_add p u₀ _ trest _ _ h02'
    rw [hrestRun] at h03
    refine ⟨a + 2 + (a * (2 * n + 3) + 1) + trest, ?_, h03⟩
    have hmul : a * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
      Nat.mul_le_mul_right _ ha_le
    have hring1 : a + 2 + (a * (2 * n + 3) + 1) = a * (2 * n + 4) + 3 := by ring
    have hring2 : (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) + 1 =
        rem * (p.eval (n + 1) * (2 * n + 4) + 3) + 1 + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
    omega

/- Input parsing for `checkAndEmit` -/

private lemma run_parseY (p : Polynomial ℕ) (u₀ y wbits yrev : List Bool) (k : ℕ) :
    eStepIter p u₀ (y.length + 1)
      (mkECfg p (some .parseY) none (delimit (bitEncode y) ++ wbits) yrev [] []
        (List.replicate k true) [] [] [] []) =
    some (mkECfg p (some .parseWTag) none wbits (y.reverse ++ yrev) [] []
      (List.replicate (y.length + k) true) [] [] [] []) := by
  induction y generalizing yrev k with
  | nil =>
    simp only [List.length_nil, zero_add, delimit_bitEncode_nil, List.singleton_append,
      List.reverse_nil, List.nil_append]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .parseY) none
        (delimit (bitEncode t) ++ wbits) (b :: yrev) [] [] (List.replicate (k + 1) true) [] [] [] [])]
    · rw [ih (b :: yrev) (k + 1)]
      congr 2
      · simp [List.reverse_cons, List.append_assoc]
      · congr 1; omega
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, delimit_bitEncode_cons, List.replicate_succ]

private lemma run_parseW (p : Polynomial ℕ) (u₀ w yrev wrev : List Bool) (k : ℕ) (s4 : List Bool) :
    eStepIter p u₀ (w.length + 1)
      (mkECfg p (some .parseW) none (bitEncode w) yrev wrev
        (List.replicate k true) s4 [] [] [] []) =
    some (mkECfg p (some (.hAdd ⟨0, Nat.zero_lt_succ _⟩)) none [] yrev (w.reverse ++ wrev)
      (List.replicate (w.length + k) true) s4 [] [] [] []) := by
  induction w generalizing wrev k with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p u₀ 0 _ _ ?_
    simp [TM2.step, emitProg, TM2.stepAux, mkECfg, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [eStepIter_succ p u₀ (t.length + 1) _ (mkECfg p (some .parseW) none
        (bitEncode t) yrev (b :: wrev) (List.replicate (k + 1) true) s4 [] [] [] [])]
    · rw [ih (b :: wrev) (k + 1)]
      congr 2
      · simp [List.reverse_cons, List.append_assoc]
      · congr 1; omega
    · simp [TM2.step, emitProg, TM2.stepAux, mkECfg, bitEncode_list_cons, List.replicate_succ]

private lemma emit_initList (p : Polynomial ℕ) (u₀ : List Bool) (inp : List Bool) :
    initList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun inp) =
    mkECfg p (some .parseY) none inp [] [] [] [] [] [] [] [] := by
  dsimp only [initList, emitTM, mkECfg]
  congr 1; funext k; fin_cases k <;> simp [mkEStk]

private lemma emit_haltList (p : Polynomial ℕ) (u₀ : List Bool) (out : List Bool) :
    haltList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun out) =
    mkECfg p none none [] [] [] [] [] [] [] [] out := by
  dsimp only [haltList, emitTM, mkECfg]
  congr 1; funext k; fin_cases k <;> simp [mkEStk]

private lemma emit_exists_steps (p : Polynomial ℕ) (u₀ : List Bool) (yw : List Bool × List Bool) :
    let d := p.natDegree
    let Tpoly : Polynomial ℕ :=
      Polynomial.C 10 * Polynomial.X +
      Polynomial.C (d + 1) * (p.comp (Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 4) +
      Polynomial.C 20
    ∃ t : ℕ,
      (fun o => Option.bind o (emitTM p u₀).step)^[t]
        (some (initList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode yw)))) =
      (Option.map (haltList (emitTM p u₀)))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (checkAndEmit p u₀ yw)))) ∧
      t ≤ Tpoly.eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode yw).length := by
  intro d Tpoly
  rcases yw with ⟨y, w'⟩
  set L := ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode (y, w')).length
  have hL : L = 6 * y.length + 1 + 3 * w'.length := bitEncode_pair_len y w'
  have hyL : y.length ≤ L := by omega
  have hwL : w'.length ≤ L := by omega
  have hpeval : p.eval (y.length + 1) ≤ p.eval (L + 1) := eval_mono_nat p (by omega)
  have hpeval0 : p.eval y.length ≤ p.eval (L + 1) := eval_mono_nat p (by omega)
  have hT : Tpoly.eval L =
      10 * L + (d + 1) * (p.eval (L + 1) * (2 * L + 4) + 4) + 20 := by
    simp [Tpoly, Polynomial.eval_comp]
  have hpy := run_parseY p u₀ y (bitEncode w') [] 0
  simp only [List.replicate_zero, List.append_nil, add_zero] at hpy
  cases w' with
  | nil =>
    have htag : TM2.step (emitProg p u₀)
        (mkECfg p (some .parseWTag) none (bitEncode ([] : List Bool)) y.reverse [] []
          (List.replicate y.length true) [] [] [] []) =
      some (mkECfg p (some (.fDrain 0)) none [] y.reverse [] []
        (List.replicate y.length true) [] [] [] []) := by
      simp [TM2.step, emitProg, TM2.stepAux, mkECfg, bitEncode_list_nil]
    have hdrain := run_fDrain_all p u₀ y.reverse [] [] (List.replicate y.length true) [] [] []
    simp only [List.length_reverse, List.length_nil, List.length_replicate] at hdrain
    have h01 := eStepIter_add p u₀ (y.length + 1) 1 _ _ hpy
    rw [eStepIter_succ p u₀ 0 _ _ htag] at h01
    have h02 := eStepIter_add p u₀ _ (y.length + 0 + 0 + y.length + 0 + 0 + 0 + 7) _ _ h01
    rw [hdrain] at h02
    refine ⟨y.length + 1 + 1 + (y.length + 0 + 0 + y.length + 0 + 0 + 0 + 7), ?_, ?_⟩
    · simp only [Option.map_some]
      change eStepIter p u₀ _ (initList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (y, ([] : List Bool))))) =
        some (haltList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (checkAndEmit p u₀ (y, [])))))
      rw [emit_initList, emit_haltList]
      exact h02
    · rw [hT]
      have : 0 ≤ (d + 1) * (p.eval (L + 1) * (2 * L + 4) + 4) := Nat.zero_le _
      omega
  | cons tag w =>
    have htag : TM2.step (emitProg p u₀)
        (mkECfg p (some .parseWTag) none (bitEncode (tag :: w)) y.reverse [] []
          (List.replicate y.length true) [] [] [] []) =
      some (mkECfg p (some .parseW) none (bitEncode w) y.reverse [] []
        (List.replicate y.length true) [] [] [] []) := by
      simp [TM2.step, emitProg, TM2.stepAux, mkECfg, bitEncode_list_cons]
    have hpw := run_parseW p u₀ w y.reverse [] 0 (List.replicate y.length true)
    simp only [List.replicate_zero, List.append_nil, add_zero] at hpw
    obtain ⟨th, hth, hhorner⟩ := run_horner_from p u₀ y.reverse w.reverse
      (List.replicate w.length true) y.length d (le_refl d)
    simp only [d, Nat.sub_self, hornerAcc, Nat.zero_mul, List.replicate_zero] at hhorner
    have h01 := eStepIter_add p u₀ (y.length + 1) 1 _ _ hpy
    rw [eStepIter_succ p u₀ 0 _ _ htag] at h01
    have h02 := eStepIter_add p u₀ _ (w.length + 1) _ _ h01
    rw [hpw] at h02
    have h03 := eStepIter_add p u₀ _ th _ _ h02
    rw [hhorner] at h03
    have hth_L : th ≤ d * (p.eval (L + 1) * (2 * L + 4) + 3) + 1 := by
      have hm1 : p.eval (y.length + 1) * (2 * y.length + 4) ≤ p.eval (L + 1) * (2 * L + 4) :=
        Nat.mul_le_mul hpeval (by omega)
      have hm2 : d * (p.eval (y.length + 1) * (2 * y.length + 4) + 3) ≤
          d * (p.eval (L + 1) * (2 * L + 4) + 3) := Nat.mul_le_mul_left d (by omega)
      omega
    by_cases hcmp : w.length ≤ p.eval y.length
    · -- Success: emit `delimit y ++ w`
      have hcl := run_cmpLoop_le p u₀ y.reverse w.reverse (List.replicate y.length true)
        w.length (p.eval y.length) hcmp
      have hdn := run_okDrainN p u₀ y.reverse w.reverse (List.replicate y.length true)
        (List.replicate (p.eval y.length - w.length) true)
      have hda := run_okDrainA p u₀ y.reverse w.reverse
        (List.replicate (p.eval y.length - w.length) true)
      have hew := run_okEmitW p u₀ y.reverse w.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hew
      have hey := run_okEmitY p u₀ y.reverse (bitEncode (false :: w))
      simp only [List.length_reverse, List.reverse_reverse] at hey
      simp only [List.length_replicate] at hdn hda
      have h04 := eStepIter_add p u₀ _ (w.length + 1) _ _ h03; rw [hcl] at h04
      have h05 := eStepIter_add p u₀ _ (y.length + 1) _ _ h04; rw [hdn] at h05
      have h06 := eStepIter_add p u₀ _ (p.eval y.length - w.length + 1) _ _ h05; rw [hda] at h06
      have h07 := eStepIter_add p u₀ _ (w.length + 1) _ _ h06; rw [hew] at h07
      have h08 := eStepIter_add p u₀ _ (y.length + 1) _ _ h07; rw [hey] at h08
      refine ⟨y.length + 1 + 1 + (w.length + 1) + th + (w.length + 1) + (y.length + 1) +
        (p.eval y.length - w.length + 1) + (w.length + 1) + (y.length + 1), ?_, ?_⟩
      · simp only [Option.map_some]
        change eStepIter p u₀ _ (initList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (y, tag :: w)))) =
          some (haltList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (checkAndEmit p u₀ (y, tag :: w)))))
        rw [emit_initList, emit_haltList]
        simp only [checkAndEmit, hcmp, ↓reduceIte]
        rw [delimit_eq_delimPrefix_append, List.append_assoc, List.singleton_append, bitEncode_append]
        exact h08
      · rw [hT]
        have hring : (d + 1) * (p.eval (L + 1) * (2 * L + 4) + 4) =
            d * (p.eval (L + 1) * (2 * L + 4) + 4) + (p.eval (L + 1) * (2 * L + 4) + 4) := by ring
        have hd3 : d * (p.eval (L + 1) * (2 * L + 4) + 3) ≤ d * (p.eval (L + 1) * (2 * L + 4) + 4) :=
          Nat.mul_le_mul_left d (by omega)
        have hpe1 : p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [List.length_cons] at hwL
        omega
    · -- Failure: `p.eval y.length < w.length`, drain and emit `u₀`
      have hcl := run_cmpLoop_gt p u₀ y.reverse w.reverse (List.replicate y.length true)
        w.length (p.eval y.length) (by omega)
      have hdrain := run_fDrain_all p u₀ y.reverse w.reverse
        (List.replicate (w.length - p.eval y.length) true) (List.replicate y.length true) [] [] []
      simp only [List.length_reverse, List.length_nil, List.length_replicate] at hdrain
      have h04 := eStepIter_add p u₀ _ (p.eval y.length + 1) _ _ h03; rw [hcl] at h04
      have h05 := eStepIter_add p u₀ _
        (y.length + w.length + (w.length - p.eval y.length) + y.length + 0 + 0 + 0 + 7) _ _ h04
      rw [hdrain] at h05
      refine ⟨y.length + 1 + 1 + (w.length + 1) + th + (p.eval y.length + 1) +
        (y.length + w.length + (w.length - p.eval y.length) + y.length + 0 + 0 + 0 + 7), ?_, ?_⟩
      · simp only [Option.map_some]
        change eStepIter p u₀ _ (initList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (y, tag :: w)))) =
          some (haltList (emitTM p u₀) (List.map (Equiv.refl Bool).invFun (bitEncode (checkAndEmit p u₀ (y, tag :: w)))))
        rw [emit_initList, emit_haltList]
        simp only [checkAndEmit, hcmp, ↓reduceIte]
        exact h05
      · rw [hT]
        have hring : (d + 1) * (p.eval (L + 1) * (2 * L + 4) + 4) =
            d * (p.eval (L + 1) * (2 * L + 4) + 4) + (p.eval (L + 1) * (2 * L + 4) + 4) := by ring
        have hd3 : d * (p.eval (L + 1) * (2 * L + 4) + 3) ≤ d * (p.eval (L + 1) * (2 * L + 4) + 4) :=
          Nat.mul_le_mul_left d (by omega)
        have hpe1 : p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [List.length_cons] at hwL
        omega

private noncomputable def checkAndEmitComputable (p : Polynomial ℕ) (u₀ : List Bool) :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (checkAndEmit p u₀) where
  tm := emitTM p u₀
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time :=
    Polynomial.C 10 * Polynomial.X +
    Polynomial.C (p.natDegree + 1) *
      (p.comp (Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 4) +
    Polynomial.C 20
  outputsFun yw :=
    { steps := (emit_exists_steps p u₀ yw).choose
      evals_in_steps := (emit_exists_steps p u₀ yw).choose_spec.1
      steps_le_m := (emit_exists_steps p u₀ yw).choose_spec.2 }

end CheckAndEmit

private lemma clause1 (D : DecisionProblem) (f : List Bool → List Bool)
    (hD : IsPolyTime D) (hf : IsPolyTime f) : IsPolyTime (fun z => D (f z)) := by
  obtain ⟨Mf⟩ := hf
  obtain ⟨MD⟩ := hD
  exact ⟨seqComp Mf MD⟩

private lemma clause2 (f : List Bool → List Bool) (p : Polynomial ℕ) (u₀ : List Bool)
    (hf : IsPolyTime f) :
    IsPolyTime (fun u : List Bool =>
      match undelimit u with
      | none => u₀
      | some (z, w) => if w.length ≤ p.eval (f z).length then delimit (f z) ++ w else u₀) := by
  obtain ⟨Mf⟩ := hf
  have hcomp : IsPolyTime ((checkAndEmit p u₀) ∘ ((fun zw : List Bool × List Bool => (f zw.1, zw.2)) ∘ parseU)) :=
    ⟨seqComp (seqComp parseUComputable (mapFstComputable Mf)) (checkAndEmitComputable p u₀)⟩
  have heq : ((checkAndEmit p u₀) ∘ ((fun zw : List Bool × List Bool => (f zw.1, zw.2)) ∘ parseU)) =
      (fun u : List Bool =>
        match undelimit u with
        | none => u₀
        | some (z, w) => if w.length ≤ p.eval (f z).length then delimit (f z) ++ w else u₀) := by
    funext u
    simp only [Function.comp_apply, parseU]
    cases undelimit u with
    | none => rfl
    | some zw => rfl
  rwa [heq] at hcomp

end OMA.PneNPR16H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H1 :=
  ⟨OMA.PneNPR16H3R1H1.clause1, OMA.PneNPR16H3R1H1.clause2⟩

