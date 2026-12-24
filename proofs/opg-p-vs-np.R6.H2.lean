import OMAReductions.R_opg_p_vs_np_R6
import Mathlib

namespace OMA.R_opg_p_vs_np_R6.H2Proof

open Computability Turing StateTransition OMA.S_opg_p_vs_np

/-! ### Section 1: FlatSpec, Encodings, Parsers, and Trace Checker -/

inductive Op : Type
  | nop
  | push
  | pop
  | isEmpty
  deriving DecidableEq

structure Rule where
  st : ℕ
  k : ℕ
  op : Op
  sym : ℕ
  nextSt : ℕ
  deriving DecidableEq

structure FlatSpec where
  numStacks : ℕ
  k1 : ℕ
  outTrueSym : ℕ
  pad : ℕ
  rules : List Rule
  deriving DecidableEq

def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def encodeOp : Op → List Bool
  | .nop => [false, false]
  | .push => [false, true]
  | .pop => [true, false]
  | .isEmpty => [true, true]

def encodeRule (r : Rule) : List Bool :=
  encodeNat r.st ++ encodeNat r.k ++ encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt

def encodeRules : List Rule → List Bool
  | [] => [false]
  | r :: rs => true :: encodeRule r ++ encodeRules rs

def encodeSpec (spec : FlatSpec) : List Bool :=
  encodeNat spec.numStacks ++ encodeNat spec.k1 ++ encodeNat spec.outTrueSym ++
    encodeNat spec.pad ++ encodeRules spec.rules

def encodeCert (w : List Bool) (trace : List Rule) : List Bool :=
  encodeBitsWithEnd w ++ encodeRules trace

def parseNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseNat rest).map fun p => (p.1 + 1, p.2)

def parseOp : List Bool → Option (Op × List Bool)
  | false :: false :: rest => some (.nop, rest)
  | false :: true :: rest => some (.push, rest)
  | true :: false :: rest => some (.pop, rest)
  | true :: true :: rest => some (.isEmpty, rest)
  | _ => none

def parseRule (s : List Bool) : Option (Rule × List Bool) :=
  match parseNat s with
  | none => none
  | some (st, s1) =>
    match parseNat s1 with
    | none => none
    | some (k, s2) =>
      match parseOp s2 with
      | none => none
      | some (op, s3) =>
        match parseNat s3 with
        | none => none
        | some (sym, s4) =>
          match parseNat s4 with
          | none => none
          | some (nextSt, s5) => some (⟨st, k, op, sym, nextSt⟩, s5)

lemma parseNat_length_lt {s rest : List Bool} {n : ℕ} (h : parseNat s = some (n, rest)) :
    rest.length < s.length := by
  induction s generalizing n with
  | nil => simp [parseNat] at h
  | cons b s ih =>
    cases b with
    | false =>
      simp only [parseNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
    | true =>
      simp only [parseNat] at h
      cases hp : parseNat s with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have := ih hp
        simp; omega

lemma parseOp_length_lt {s rest : List Bool} {op : Op} (h : parseOp s = some (op, rest)) :
    rest.length < s.length := by
  rcases s with _ | ⟨b1, _ | ⟨b2, s⟩⟩ <;> try (simp [parseOp] at h)
  cases b1 <;> cases b2 <;>
    (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp)

lemma parseRule_length_lt {s rest : List Bool} {r : Rule} (h : parseRule s = some (r, rest)) :
    rest.length < s.length := by
  unfold parseRule at h
  cases h1 : parseNat s with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : parseNat p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      cases h3 : parseOp p2.2 with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3] at h
        cases h4 : parseNat p3.2 with
        | none => simp [h4] at h
        | some p4 =>
          simp only [h4] at h
          cases h5 : parseNat p4.2 with
          | none => simp [h5] at h
          | some p5 =>
            simp only [h5, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            have := parseNat_length_lt h1
            have := parseNat_length_lt h2
            have := parseOp_length_lt h3
            have := parseNat_length_lt h4
            have := parseNat_length_lt h5
            omega

def parseRules : List Bool → Option (List Rule × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: rest =>
    match h : parseRule rest with
    | none => none
    | some (r, rest') =>
      have : rest'.length < rest.length := parseRule_length_lt h
      match parseRules rest' with
      | none => none
      | some (rs, rest'') => some (r :: rs, rest'')
termination_by s => s.length
decreasing_by simp; omega

def parseBitsWithEnd : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | [true] => none
  | true :: b :: rest => (parseBitsWithEnd rest).map fun p => (b :: p.1, p.2)

def parseSpec (u : List Bool) : Option (FlatSpec × List Bool) :=
  match parseNat u with
  | none => none
  | some (numStacks, s1) =>
    if numStacks = 0 then none
    else
      match parseNat s1 with
      | none => none
      | some (k1, s2) =>
        match parseNat s2 with
        | none => none
        | some (outTrueSym, s3) =>
          match parseNat s3 with
          | none => none
          | some (pad, s4) =>
            match parseRules s4 with
            | none => none
            | some (rules, x) => some (⟨numStacks, k1, outTrueSym, pad, rules⟩, x)

def parseCert (cert : List Bool) : Option (List Bool × List Rule) :=
  match parseBitsWithEnd cert with
  | none => none
  | some (w, rest) =>
    match parseRules rest with
    | none => none
    | some (trace, rem) =>
      if rem.isEmpty then some (w, trace) else none

def parseInput (u cert : List Bool) : Option (FlatSpec × List Bool × List Bool × List Rule) :=
  match parseSpec u with
  | none => none
  | some (spec, x) =>
    match parseCert cert with
    | none => none
    | some (w, trace) => some (spec, x, w, trace)

lemma parseNat_encodeNat (n : ℕ) (rest : List Bool) :
    parseNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hcons : encodeNat (n + 1) ++ rest = true :: (encodeNat n ++ rest) := by
      simp [encodeNat, List.replicate_succ]
    rw [hcons, parseNat, ih]
    rfl

lemma parseOp_encodeOp (op : Op) (rest : List Bool) :
    parseOp (encodeOp op ++ rest) = some (op, rest) := by
  cases op <;> rfl

lemma parseRule_encodeRule (r : Rule) (rest : List Bool) :
    parseRule (encodeRule r ++ rest) = some (r, rest) := by
  cases r with
  | mk st k op sym nextSt =>
    simp only [encodeRule, List.append_assoc, parseRule, parseNat_encodeNat, parseOp_encodeOp]

lemma parseRules_encodeRules (rs : List Rule) (rest : List Bool) :
    parseRules (encodeRules rs ++ rest) = some (rs, rest) := by
  induction rs with
  | nil =>
    change parseRules (false :: rest) = some ([], rest)
    unfold parseRules
    rfl
  | cons r rs ih =>
    have hcons : encodeRules (r :: rs) ++ rest =
        true :: (encodeRule r ++ (encodeRules rs ++ rest)) := by
      simp [encodeRules, List.append_assoc]
    rw [hcons]
    conv_lhs => unfold parseRules
    split
    · rename_i h; rw [parseRule_encodeRule] at h; cases h
    · rename_i r' rest' h
      rw [parseRule_encodeRule] at h
      cases h
      rw [ih]

lemma parseBitsWithEnd_encodeBitsWithEnd (w rest : List Bool) :
    parseBitsWithEnd (encodeBitsWithEnd w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [encodeBitsWithEnd, List.cons_append, parseBitsWithEnd, ih, Option.map_some]

lemma parseSpec_encodeSpec (spec : FlatSpec) (hpos : 0 < spec.numStacks) (x : List Bool) :
    parseSpec (encodeSpec spec ++ x) = some (spec, x) := by
  cases spec with
  | mk numStacks k1 outTrueSym pad rules =>
    have hne : numStacks ≠ 0 := Nat.ne_of_gt hpos
    simp only [encodeSpec, List.append_assoc, parseSpec, parseNat_encodeNat, hne, ↓reduceIte,
      parseRules_encodeRules]

lemma parseCert_encodeCert (w : List Bool) (trace : List Rule) :
    parseCert (encodeCert w trace) = some (w, trace) := by
  simp only [encodeCert, parseCert, parseBitsWithEnd_encodeBitsWithEnd]
  have h : parseRules (encodeRules trace ++ []) = some (trace, []) :=
    parseRules_encodeRules trace []
  rw [List.append_nil] at h
  simp [h]

lemma length_encodeBitsWithEnd (w : List Bool) :
    (encodeBitsWithEnd w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [encodeBitsWithEnd, ih]; omega

lemma length_encodeNat (n : ℕ) : (encodeNat n).length = n + 1 := by
  simp [encodeNat]

lemma length_encodeRule_le_encodeRules {r : Rule} {rs : List Rule} (hr : r ∈ rs) :
    (encodeRule r).length + 1 ≤ (encodeRules rs).length := by
  induction rs with
  | nil => simp at hr
  | cons r' rs ih =>
    simp only [encodeRules, List.length_cons, List.length_append]
    rcases List.mem_cons.mp hr with rfl | hr'
    · omega
    · have := ih hr'; omega

lemma length_encodeRules_le (trace : List Rule) (B : ℕ)
    (hB : ∀ r ∈ trace, (encodeRule r).length + 1 ≤ B) :
    (encodeRules trace).length ≤ trace.length * B + 1 := by
  induction trace with
  | nil => simp [encodeRules]
  | cons r rs ih =>
    have hr := hB r (List.mem_cons_self ..)
    have hrs := ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
    simp only [encodeRules, List.length_cons, List.length_append]
    have : (rs.length + 1) * B + 1 = B + (rs.length * B + 1) := by ring
    omega

def checkChainAux : ℕ → List Rule → Bool
  | cur, [] => decide (cur = 0)
  | cur, r :: rs => decide (r.st = cur) && checkChainAux r.nextSt rs

def checkChain (trace : List Rule) : Bool :=
  checkChainAux 1 trace

def checkMem (rules trace : List Rule) : Bool :=
  trace.all (fun r => decide (r ∈ rules))

def initStack0 (x w : List Bool) : List ℕ :=
  (encodeBitPair (x, w)).map (fun b => if b then 1 else 0)

def initStack (x w : List Bool) (k : ℕ) : List ℕ :=
  if k = 0 then initStack0 x w else []

def stepStack (k : ℕ) (stk : List ℕ) (r : Rule) : Option (List ℕ) :=
  if k = r.k then
    match r.op with
    | .nop => some stk
    | .push => some (r.sym :: stk)
    | .pop =>
      match stk with
      | s :: rest => if s = r.sym then some rest else none
      | [] => none
    | .isEmpty => if stk.isEmpty then some [] else none
  else
    some stk

def replayStack (k : ℕ) : List ℕ → List Rule → Option (List ℕ)
  | stk, [] => some stk
  | stk, r :: rs => (stepStack k stk r).bind (fun stk' => replayStack k stk' rs)

def checkOneStack (spec : FlatSpec) (x w : List Bool) (trace : List Rule) (k : ℕ) : Bool :=
  match replayStack k (initStack x w k) trace with
  | none => false
  | some stk => if k = spec.k1 then decide (stk = [spec.outTrueSym]) else stk.isEmpty

def checkAllStacks (spec : FlatSpec) (x w : List Bool) (trace : List Rule) : Bool :=
  (List.range spec.numStacks).all (checkOneStack spec x w trace)

def checkTrace (spec : FlatSpec) (x w : List Bool) (trace : List Rule) : Bool :=
  decide (w.length ≤ x.length) && checkChain trace && checkMem spec.rules trace &&
    checkAllStacks spec x w trace

def V_U (p : List Bool × List Bool) : Bool :=
  match parseInput p.1 p.2 with
  | none => false
  | some (spec, x, w, trace) => checkTrace spec x w trace

noncomputable def certBoundPoly : Polynomial ℕ :=
  (Polynomial.X + 2) ^ 3

noncomputable def U (u : List Bool) : Bool := by
  classical
  exact decide (∃ cert : List Bool, cert.length ≤ certBoundPoly.eval u.length ∧ V_U (u, cert) = true)

/-! ### Section 2: Compiling any Linear-Time `FinTM2` Verifier into `FlatSpec` -/

section Compiler

open scoped Classical

variable {R : List Bool × List Bool → Bool}
variable (c : TM2ComputableInTime encodeBitPair encodeBool R)

private local instance : DecidableEq c.tm.K := c.tm.kDecidableEq
private local instance : Fintype c.tm.K := c.tm.kFin
private local instance : Fintype c.tm.Λ := c.tm.ΛFin
private local instance : Fintype c.tm.σ := c.tm.σFin

noncomputable def stmtPushSyms (k : c.tm.K) :
    TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → Finset (c.tm.Γ k)
  | .push k' f q =>
      (if h : k' = k then Finset.univ.image (fun v => h ▸ f v) else ∅) ∪ stmtPushSyms k q
  | .peek _ _ q => stmtPushSyms k q
  | .pop _ _ q => stmtPushSyms k q
  | .load _ q => stmtPushSyms k q
  | .branch _ q₁ q₂ => stmtPushSyms k q₁ ∪ stmtPushSyms k q₂
  | .goto _ => ∅
  | .halt => ∅

lemma stmtPushSyms_mono {k : c.tm.K} {q₁ q₂ : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ}
    (h : q₁ ∈ TM2.stmts₁ q₂) : stmtPushSyms c k q₁ ⊆ stmtPushSyms c k q₂ := by
  induction q₂ with
  | push k' f q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih h) Finset.subset_union_right
  | peek _ _ q ih | pop _ _ q ih | load _ q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact ih h
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih₁ h) Finset.subset_union_left
    · exact Finset.Subset.trans (ih₂ h) Finset.subset_union_right
  | goto _ =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | halt =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _

noncomputable def allStmts : Finset (TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (c.tm.m l)

lemma m_mem_allStmts (l : c.tm.Λ) : c.tm.m l ∈ allStmts c :=
  Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩

lemma sub_mem_allStmts {q₁ q₂ : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ}
    (h₁ : q₁ ∈ TM2.stmts₁ q₂) (h₂ : q₂ ∈ allStmts c) : q₁ ∈ allStmts c := by
  rcases Finset.mem_biUnion.mp h₂ with ⟨l, hl, hq₂⟩
  exact Finset.mem_biUnion.mpr ⟨l, hl, TM2.stmts₁_trans hq₂ h₁⟩

noncomputable def reachSyms (k : c.tm.K) : Finset (c.tm.Γ k) :=
  (if h : k = c.tm.k₀ then
    {h ▸ c.inputAlphabet.invFun false, h ▸ c.inputAlphabet.invFun true} else ∅) ∪
  (if h : k = c.tm.k₁ then
    {h ▸ c.outputAlphabet.invFun false, h ▸ c.outputAlphabet.invFun true} else ∅) ∪
  Finset.univ.biUnion fun l => stmtPushSyms c k (c.tm.m l)

lemma mem_reachSyms_of_k₀ (g : c.tm.Γ c.tm.k₀) : g ∈ reachSyms c c.tm.k₀ := by
  have hb : g = c.inputAlphabet.invFun (c.inputAlphabet g) := (c.inputAlphabet.left_inv g).symm
  rw [hb]
  cases c.inputAlphabet g <;> simp [reachSyms]

lemma mem_reachSyms_of_k₁ (b : Bool) : c.outputAlphabet.invFun b ∈ reachSyms c c.tm.k₁ := by
  cases b <;> simp [reachSyms]

lemma push_mem_reachSyms {k : c.tm.K} {f : c.tm.σ → c.tm.Γ k} {q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ}
    (hq : TM2.Stmt.push k f q ∈ allStmts c) (v : c.tm.σ) : f v ∈ reachSyms c k := by
  rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hmem⟩
  have hsub := stmtPushSyms_mono c (k := k) hmem
  have hfv : f v ∈ stmtPushSyms c k (TM2.Stmt.push k f q) := by
    simp only [stmtPushSyms, dite_true, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨v, Finset.mem_univ v, rfl⟩
  have hml := hsub hfv
  simp only [reachSyms, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨l, hl, hml⟩

lemma card_K_pos : 0 < Fintype.card c.tm.K :=
  Fintype.card_pos_iff.mpr ⟨c.tm.k₀⟩

noncomputable def equivK : c.tm.K ≃ Fin (Fintype.card c.tm.K) :=
  let e := Fintype.equivFin c.tm.K
  e.trans (Equiv.swap (e c.tm.k₀) ⟨0, card_K_pos c⟩)

noncomputable def encK (k : c.tm.K) : ℕ :=
  (equivK c k).val

lemma encK_k₀ : encK c c.tm.k₀ = 0 := by
  simp [encK, equivK]

lemma encK_lt (k : c.tm.K) : encK c k < Fintype.card c.tm.K :=
  (equivK c k).isLt

lemma encK_injective : Function.Injective (encK c) := by
  intro k₁ k₂ h
  apply (equivK c).injective
  exact Fin.ext h

noncomputable def encSym (k : c.tm.K) (g : c.tm.Γ k) : ℕ :=
  if h : k = c.tm.k₀ then
    if c.inputAlphabet (h ▸ g) then 1 else 0
  else
    if hg : g ∈ reachSyms c k then
      (Fintype.equivFin {x // x ∈ reachSyms c k} ⟨g, hg⟩).val
    else 0

lemma encSym_k₀ (b : Bool) :
    encSym c c.tm.k₀ (c.inputAlphabet.invFun b) = if b then 1 else 0 := by
  simp only [encSym, dite_true]
  change (if c.inputAlphabet (c.inputAlphabet.symm b) then 1 else 0) = if b then 1 else 0
  rw [Equiv.apply_symm_apply]

lemma encSym_injOn {k : c.tm.K} {g₁ g₂ : c.tm.Γ k}
    (h₁ : g₁ ∈ reachSyms c k) (h₂ : g₂ ∈ reachSyms c k)
    (heq : encSym c k g₁ = encSym c k g₂) : g₁ = g₂ := by
  unfold encSym at heq
  by_cases hk : k = c.tm.k₀
  · subst hk
    simp only [dite_true] at heq
    have hb : c.inputAlphabet g₁ = c.inputAlphabet g₂ := by
      cases hb1 : c.inputAlphabet g₁ <;> cases hb2 : c.inputAlphabet g₂ <;> simp [hb1, hb2] at heq ⊢
    exact c.inputAlphabet.injective hb
  · simp only [hk, dite_false, h₁, h₂, dite_true] at heq
    have hsub := (Fintype.equivFin {x // x ∈ reachSyms c k}).injective (Fin.ext heq)
    exact congrArg Subtype.val hsub

abbrev NonHaltState :=
  ({q // q ∈ allStmts c} × c.tm.σ) ⊕
  ((k : c.tm.K) × {g // g ∈ reachSyms c k} × {q // q ∈ allStmts c} × c.tm.σ)

noncomputable def initNH : NonHaltState c :=
  Sum.inl (⟨c.tm.m c.tm.main, m_mem_allStmts c c.tm.main⟩, c.tm.initialState)

lemma card_NH_pos : 0 < Fintype.card (NonHaltState c) :=
  Fintype.card_pos_iff.mpr ⟨initNH c⟩

noncomputable def equivNH : NonHaltState c ≃ Fin (Fintype.card (NonHaltState c)) :=
  let e := Fintype.equivFin (NonHaltState c)
  e.trans (Equiv.swap (e (initNH c)) ⟨0, card_NH_pos c⟩)

noncomputable def encState (s : NonHaltState c) : ℕ :=
  (equivNH c s).val + 1

lemma encState_initNH : encState c (initNH c) = 1 := by
  simp [encState, equivNH]

lemma encState_pos (s : NonHaltState c) : 0 < encState c s :=
  Nat.succ_pos _

lemma encState_ne_zero (s : NonHaltState c) : encState c s ≠ 0 :=
  Nat.succ_ne_zero _

lemma encState_injective : Function.Injective (encState c) := by
  intro s₁ s₂ h
  apply (equivNH c).injective
  exact Fin.ext (Nat.succ.inj h)

noncomputable def rulesForNH (s : NonHaltState c) : List Rule :=
  match s with
  | Sum.inl (⟨.push k f q, hq⟩, v) =>
    let q' : {q // q ∈ allStmts c} := ⟨q, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    [⟨encState c s, encK c k, .push, encSym c k (f v), encState c (Sum.inl (q', v))⟩]
  | Sum.inl (⟨.pop k f q, hq⟩, v) =>
    let q' : {q // q ∈ allStmts c} := ⟨q, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    ⟨encState c s, encK c k, .isEmpty, 0, encState c (Sum.inl (q', f v none))⟩ ::
      (Finset.univ : Finset {g // g ∈ reachSyms c k}).toList.map fun g =>
        ⟨encState c s, encK c k, .pop, encSym c k g.1, encState c (Sum.inl (q', f v (some g.1)))⟩
  | Sum.inl (⟨.peek k f q, hq⟩, v) =>
    let q' : {q // q ∈ allStmts c} := ⟨q, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    ⟨encState c s, encK c k, .isEmpty, 0, encState c (Sum.inl (q', f v none))⟩ ::
      (Finset.univ : Finset {g // g ∈ reachSyms c k}).toList.map fun g =>
        ⟨encState c s, encK c k, .pop, encSym c k g.1,
          encState c (Sum.inr ⟨k, g, q', f v (some g.1)⟩)⟩
  | Sum.inl (⟨.load a q, hq⟩, v) =>
    let q' : {q // q ∈ allStmts c} := ⟨q, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    [⟨encState c s, 0, .nop, 0, encState c (Sum.inl (q', a v))⟩]
  | Sum.inl (⟨.branch f q₁ q₂, hq⟩, v) =>
    let q₁' : {q // q ∈ allStmts c} := ⟨q₁, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    let q₂' : {q // q ∈ allStmts c} := ⟨q₂, sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
    [⟨encState c s, 0, .nop, 0, encState c (Sum.inl (if f v then q₁' else q₂', v))⟩]
  | Sum.inl (⟨.goto f, _⟩, v) =>
    let q' : {q // q ∈ allStmts c} := ⟨c.tm.m (f v), m_mem_allStmts c (f v)⟩
    [⟨encState c s, 0, .nop, 0, encState c (Sum.inl (q', v))⟩]
  | Sum.inl (⟨.halt, _⟩, v) =>
    if v = c.tm.initialState then
      [⟨encState c s, 0, .nop, 0, 0⟩]
    else []
  | Sum.inr ⟨k, g, q', v⟩ =>
    [⟨encState c s, encK c k, .push, encSym c k g.1, encState c (Sum.inl (q', v))⟩]

lemma rulesForNH_st {s : NonHaltState c} {r : Rule} (hr : r ∈ rulesForNH c s) :
    r.st = encState c s := by
  rcases s with ⟨⟨q, hq⟩, v⟩ | ⟨k, g, q', v⟩
  · cases q with
    | push k f q => simp only [rulesForNH, List.mem_singleton] at hr; rw [hr]
    | pop k f q =>
      simp only [rulesForNH, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩ <;> rfl
    | peek k f q =>
      simp only [rulesForNH, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩ <;> rfl
    | load a q => simp only [rulesForNH, List.mem_singleton] at hr; rw [hr]
    | branch f q₁ q₂ => simp only [rulesForNH, List.mem_singleton] at hr; rw [hr]
    | goto f => simp only [rulesForNH, List.mem_singleton] at hr; rw [hr]
    | halt =>
      simp only [rulesForNH] at hr
      split_ifs at hr with hv
      · simp only [List.mem_singleton] at hr; rw [hr]
      · simp at hr
  · simp only [rulesForNH, List.mem_singleton] at hr; rw [hr]

def stmtCost : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → ℕ
  | .push _ _ q => 1 + stmtCost q
  | .pop _ _ q => 1 + stmtCost q
  | .peek _ _ q => 2 + stmtCost q
  | .load _ q => 1 + stmtCost q
  | .branch _ q₁ q₂ => 1 + max (stmtCost q₁) (stmtCost q₂)
  | .goto _ => 1
  | .halt => 1

noncomputable def maxStmtCost : ℕ :=
  Finset.univ.sup (fun l => stmtCost c (c.tm.m l)) + 1

lemma stmtCost_le_max (l : c.tm.Λ) : stmtCost c (c.tm.m l) ≤ maxStmtCost c := by
  have h : stmtCost c (c.tm.m l) ≤ Finset.univ.sup (fun l => stmtCost c (c.tm.m l)) :=
    Finset.le_sup (f := fun l => stmtCost c (c.tm.m l)) (Finset.mem_univ l)
  unfold maxStmtCost; omega

noncomputable def allRules : List Rule :=
  (Finset.univ : Finset (NonHaltState c)).toList.flatMap (rulesForNH c)

lemma mem_allRules_iff (r : Rule) :
    r ∈ allRules c ↔ ∃ s : NonHaltState c, r ∈ rulesForNH c s := by
  simp [allRules, Finset.mem_toList]

noncomputable def compileSpec (a : ℕ) : FlatSpec where
  numStacks := Fintype.card c.tm.K
  k1 := encK c c.tm.k₁
  outTrueSym := encSym c c.tm.k₁ (c.outputAlphabet.invFun true)
  pad := 3 * a * maxStmtCost c
  rules := allRules c

/-! ### Small-Step Operational Semantics `MicroCfg` -/

inductive MicroCfg (tm : FinTM2)
  | run (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
  | peekPush (k : tm.K) (g : tm.Γ k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
      (S : ∀ k, List (tm.Γ k))
  | halted (v : tm.σ) (S : ∀ k, List (tm.Γ k))

def microStep (tm : FinTM2) : MicroCfg tm → Option (MicroCfg tm)
  | .run (.push k f q) v S =>
    some (.run q v (Function.update S k (f v :: S k)))
  | .run (.pop k f q) v S =>
    some (.run q (f v (S k).head?) (Function.update S k (S k).tail))
  | .run (.peek k f q) v S =>
    match S k with
    | [] => some (.run q (f v none) S)
    | g :: rest => some (.peekPush k g q (f v (some g)) (Function.update S k rest))
  | .peekPush k g q v S =>
    some (.run q v (Function.update S k (g :: S k)))
  | .run (.load a q) v S =>
    some (.run q (a v) S)
  | .run (.branch f q₁ q₂) v S =>
    some (.run (if f v then q₁ else q₂) v S)
  | .run (.goto f) v S =>
    some (.run (tm.m (f v)) v S)
  | .run .halt v S =>
    some (.halted v S)
  | .halted _ _ => none

lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_trans {α : Type*} {f : α → Option α} {a b d : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[m + n] (some a) = some d := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

lemma iterate_succ_of_step {α : Type*} {f : α → Option α} {a b d : α} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[n + 1] (some a) = some d := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some d
  rw [h1]
  exact h2

lemma iterate_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b :=
  iterate_succ_of_step h rfl

lemma halt_unique {α : Type*} {f : α → Option α} {a b₁ b₂ : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b₁) (hb1 : f b₁ = none)
    (h2 : (flip bind f)^[n] (some a) = some b₂) (hb2 : f b₂ = none) :
    b₁ = b₂ := by
  rcases le_total m n with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, h1] at h2
    cases d with
    | zero => simpa using h2
    | succ d =>
      rw [Function.iterate_succ_apply] at h2
      change (flip bind f)^[d] (f b₁) = some b₂ at h2
      rw [hb1, iterate_flip_bind_none] at h2
      cases h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, h2] at h1
    cases d with
    | zero => simpa using h1.symm
    | succ d =>
      rw [Function.iterate_succ_apply] at h1
      change (flip bind f)^[d] (f b₂) = some b₁ at h1
      rw [hb2, iterate_flip_bind_none] at h1
      cases h1

def cfgToMicro (tm : FinTM2) : tm.Cfg → MicroCfg tm
  | ⟨some l, v, S⟩ => .run (tm.m l) v S
  | ⟨none, v, S⟩ => .halted v S

def microStacks {tm : FinTM2} : MicroCfg tm → ∀ k, List (tm.Γ k)
  | .run _ _ S => S
  | .peekPush _ _ _ _ S => S
  | .halted _ S => S

lemma stepAux_to_micro (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ)
    (S : ∀ k, List (c.tm.Γ k)) :
    ∃ t : ℕ, t ≤ stmtCost c q ∧
      (flip bind (microStep c.tm))^[t] (some (.run q v S)) =
        some (cfgToMicro c.tm (TM2.stepAux q v S)) := by
  induction q generalizing v S with
  | push k f q ih =>
    obtain ⟨t, ht, hrun⟩ := ih v (Function.update S k (f v :: S k))
    refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
    exact iterate_succ_of_step rfl hrun
  | pop k f q ih =>
    obtain ⟨t, ht, hrun⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail)
    refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
    exact iterate_succ_of_step rfl hrun
  | peek k f q ih =>
    cases hsk : S k with
    | nil =>
      obtain ⟨t, ht, hrun⟩ := ih (f v none) S
      refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
      have h1 : microStep c.tm (.run (.peek k f q) v S) = some (.run q (f v none) S) := by
        simp [microStep, hsk]
      simpa [TM2.stepAux, hsk] using iterate_succ_of_step h1 hrun
    | cons g rest =>
      obtain ⟨t, ht, hrun⟩ := ih (f v (some g)) S
      refine ⟨t + 2, by simp [stmtCost]; omega, ?_⟩
      have h1 : microStep c.tm (.run (.peek k f q) v S) =
          some (.peekPush k g q (f v (some g)) (Function.update S k rest)) := by
        simp [microStep, hsk]
      have h2 : microStep c.tm (.peekPush k g q (f v (some g)) (Function.update S k rest)) =
          some (.run q (f v (some g)) S) := by
        simp only [microStep, Function.update_self, Function.update_idem]
        congr 2
        funext k'
        by_cases hk : k' = k
        · subst hk; simp [hsk]
        · simp [Function.update_of_ne hk]
      simpa [TM2.stepAux, hsk] using iterate_succ_of_step h1 (iterate_succ_of_step h2 hrun)
  | load a q ih =>
    obtain ⟨t, ht, hrun⟩ := ih (a v) S
    refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
    exact iterate_succ_of_step rfl hrun
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f v with
    | false =>
      obtain ⟨t, ht, hrun⟩ := ih₂ v S
      refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
      have h1 : microStep c.tm (.run (.branch f q₁ q₂) v S) = some (.run q₂ v S) := by
        simp [microStep, hf]
      simpa [TM2.stepAux, hf] using iterate_succ_of_step h1 hrun
    | true =>
      obtain ⟨t, ht, hrun⟩ := ih₁ v S
      refine ⟨t + 1, by simp [stmtCost]; omega, ?_⟩
      have h1 : microStep c.tm (.run (.branch f q₁ q₂) v S) = some (.run q₁ v S) := by
        simp [microStep, hf]
      simpa [TM2.stepAux, hf] using iterate_succ_of_step h1 hrun
  | goto f =>
    exact ⟨1, by simp [stmtCost], iterate_succ_of_step rfl rfl⟩
  | halt =>
    exact ⟨1, by simp [stmtCost], iterate_succ_of_step rfl rfl⟩

lemma tm_to_micro (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    ∃ t : ℕ, t ≤ n * maxStmtCost c ∧
      (flip bind (microStep c.tm))^[t] (some (cfgToMicro c.tm cfg)) =
        some (cfgToMicro c.tm cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind c.tm.step)^[n] (c.tm.step cfg) = some cfg' at h
    cases cfg with
    | mk l v S =>
      cases l with
      | none =>
        have hstep : c.tm.step ⟨none, v, S⟩ = none := rfl
        rw [hstep, iterate_flip_bind_none] at h
        cases h
      | some l =>
        simp only [FinTM2.step, TM2.step] at h
        obtain ⟨t1, ht1, hrun1⟩ := stepAux_to_micro c (c.tm.m l) v S
        obtain ⟨t2, ht2, hrun2⟩ := ih h
        have hm := stmtCost_le_max c l
        refine ⟨t1 + t2, ?_, iterate_trans hrun1 hrun2⟩
        have : (n + 1) * maxStmtCost c = maxStmtCost c + n * maxStmtCost c := by ring
        omega

/-! ### Correspondence between `MicroCfg` and `FlatSpec` Traces -/

def ValidStacks (S : ∀ k, List (c.tm.Γ k)) : Prop :=
  ∀ k g, g ∈ S k → g ∈ reachSyms c k

def ValidMicro : MicroCfg c.tm → Prop
  | .run q _ S => q ∈ allStmts c ∧ ValidStacks c S
  | .peekPush k g q _ S => g ∈ reachSyms c k ∧ q ∈ allStmts c ∧ ValidStacks c S
  | .halted v S => v = c.tm.initialState ∧ ValidStacks c S

noncomputable def microSt : (mc : MicroCfg c.tm) → ValidMicro c mc → ℕ
  | .run q v _, h => encState c (Sum.inl (⟨q, h.1⟩, v))
  | .peekPush k g q v _, h => encState c (Sum.inr ⟨k, ⟨g, h.1⟩, ⟨q, h.2.1⟩, v⟩)
  | .halted _ _, _ => 0

noncomputable def encStacks (S : ∀ k, List (c.tm.Γ k)) (idx : ℕ) : List ℕ :=
  if h : idx < Fintype.card c.tm.K then
    let k := (equivK c).symm ⟨idx, h⟩
    (S k).map (encSym c k)
  else []

lemma encStacks_encK (S : ∀ k, List (c.tm.Γ k)) (k : c.tm.K) :
    encStacks c S (encK c k) = (S k).map (encSym c k) := by
  unfold encStacks
  have hlt : encK c k < Fintype.card c.tm.K := encK_lt c k
  simp only [hlt, dite_true]
  have hk : (equivK c).symm ⟨encK c k, hlt⟩ = k := by
    change (equivK c).symm (equivK c k) = k
    exact (equivK c).symm_apply_apply k
  rw [hk]

lemma encStacks_update (S : ∀ k, List (c.tm.Γ k)) (k : c.tm.K) (xs : List (c.tm.Γ k)) (idx : ℕ) :
    encStacks c (Function.update S k xs) idx =
      if idx = encK c k then xs.map (encSym c k) else encStacks c S idx := by
  by_cases h : idx = encK c k
  · subst h
    simp only [↓reduceIte, encStacks_encK, Function.update_self]
  · simp only [h, ↓reduceIte, encStacks]
    split_ifs with hlt
    · have hne : (equivK c).symm ⟨idx, hlt⟩ ≠ k := by
        intro heq
        apply h
        have := congrArg (equivK c) heq
        simp only [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      rw [Function.update_of_ne hne]
    · rfl

lemma validStacks_update {S : ∀ k, List (c.tm.Γ k)} (hS : ValidStacks c S) {k : c.tm.K}
    {xs : List (c.tm.Γ k)} (hxs : ∀ g ∈ xs, g ∈ reachSyms c k) :
    ValidStacks c (Function.update S k xs) := by
  intro k' g hg
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self] at hg
    exact hxs g hg
  · rw [Function.update_of_ne hk] at hg
    exact hS k' g hg

lemma validStacks_tail {S : ∀ k, List (c.tm.Γ k)} (hS : ValidStacks c S) (k : c.tm.K) :
    ValidStacks c (Function.update S k (S k).tail) := by
  apply validStacks_update c hS
  intro g hg
  exact hS k g (List.mem_of_mem_tail hg)

lemma microStep_emit_rule {mc mc' : MicroCfg c.tm} (hvalid : ValidMicro c mc)
    (hstep : microStep c.tm mc = some mc')
    (hhalt : ∀ v S, mc' = .halted v S → v = c.tm.initialState) :
    ∃ (hvalid' : ValidMicro c mc') (r : Rule),
      r ∈ allRules c ∧
      r.st = microSt c mc hvalid ∧
      r.nextSt = microSt c mc' hvalid' ∧
      ∀ idx < Fintype.card c.tm.K,
        stepStack idx (encStacks c (microStacks mc) idx) r =
          some (encStacks c (microStacks mc') idx) := by
  cases mc with
  | run q v S =>
    rcases hvalid with ⟨hq, hS⟩
    cases q with
    | push k f q =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hfv : f v ∈ reachSyms c k := push_mem_reachSyms c hq v
      have hS' : ValidStacks c (Function.update S k (f v :: S k)) :=
        validStacks_update c hS (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hfv
          · exact hS k g hg)
      refine ⟨⟨hq', hS'⟩, ⟨encState c (Sum.inl (⟨.push k f q, hq⟩, v)), encK c k, .push,
        encSym c k (f v), encState c (Sum.inl (⟨q, hq'⟩, v))⟩, ?_, rfl, rfl, ?_⟩
      · rw [mem_allRules_iff]
        exact ⟨Sum.inl (⟨.push k f q, hq⟩, v), by simp [rulesForNH]⟩
      · intro idx _
        simp only [microStacks, stepStack, encStacks_update]
        by_cases hk : idx = encK c k
        · subst hk; simp [encStacks_encK]
        · simp [hk]
    | pop k f q =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hS' : ValidStacks c (Function.update S k (S k).tail) := validStacks_tail c hS k
      cases hsk : S k with
      | nil =>
        have hS'' : ValidStacks c (Function.update S k [].tail) := by simpa [hsk] using hS'
        refine ⟨⟨hq', hS''⟩, ⟨encState c (Sum.inl (⟨.pop k f q, hq⟩, v)), encK c k, .isEmpty,
          0, encState c (Sum.inl (⟨q, hq'⟩, f v none))⟩, ?_, rfl, ?_, ?_⟩
        · rw [mem_allRules_iff]
          exact ⟨Sum.inl (⟨.pop k f q, hq⟩, v), by simp [rulesForNH]⟩
        · simp [microSt]
        · intro idx _
          simp only [microStacks, stepStack, encStacks_update]
          by_cases hk : idx = encK c k
          · subst hk; simp [encStacks_encK, hsk]
          · simp [hk]
      | cons g rest =>
        have hg : g ∈ reachSyms c k := hS k g (by simp [hsk])
        have hS'' : ValidStacks c (Function.update S k (g :: rest).tail) := by simpa [hsk] using hS'
        refine ⟨⟨hq', hS''⟩, ⟨encState c (Sum.inl (⟨.pop k f q, hq⟩, v)), encK c k, .pop,
          encSym c k g, encState c (Sum.inl (⟨q, hq'⟩, f v (some g)))⟩, ?_, rfl, ?_, ?_⟩
        · rw [mem_allRules_iff]
          refine ⟨Sum.inl (⟨.pop k f q, hq⟩, v), ?_⟩
          simp only [rulesForNH, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
            true_and]
          exact Or.inr ⟨⟨g, hg⟩, rfl⟩
        · simp [microSt]
        · intro idx _
          simp only [microStacks, stepStack, encStacks_update]
          by_cases hk : idx = encK c k
          · subst hk; simp [encStacks_encK, hsk]
          · simp [hk]
    | peek k f q =>
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      cases hsk : S k with
      | nil =>
        simp only [microStep, hsk, Option.some.injEq] at hstep; subst hstep
        refine ⟨⟨hq', hS⟩, ⟨encState c (Sum.inl (⟨.peek k f q, hq⟩, v)), encK c k, .isEmpty,
          0, encState c (Sum.inl (⟨q, hq'⟩, f v none))⟩, ?_, rfl, rfl, ?_⟩
        · rw [mem_allRules_iff]
          exact ⟨Sum.inl (⟨.peek k f q, hq⟩, v), by simp [rulesForNH]⟩
        · intro idx _
          simp only [microStacks, stepStack]
          by_cases hk : idx = encK c k
          · subst hk; simp [encStacks_encK, hsk]
          · simp [hk]
      | cons g rest =>
        simp only [microStep, hsk, Option.some.injEq] at hstep; subst hstep
        have hg : g ∈ reachSyms c k := hS k g (by simp [hsk])
        have hS' : ValidStacks c (Function.update S k rest) := by
          have := validStacks_tail c hS k
          simpa [hsk] using this
        refine ⟨⟨hg, hq', hS'⟩, ⟨encState c (Sum.inl (⟨.peek k f q, hq⟩, v)), encK c k, .pop,
          encSym c k g, encState c (Sum.inr ⟨k, ⟨g, hg⟩, ⟨q, hq'⟩, f v (some g)⟩)⟩,
          ?_, rfl, rfl, ?_⟩
        · rw [mem_allRules_iff]
          refine ⟨Sum.inl (⟨.peek k f q, hq⟩, v), ?_⟩
          simp only [rulesForNH, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
            true_and]
          exact Or.inr ⟨⟨g, hg⟩, rfl⟩
        · intro idx _
          simp only [microStacks, stepStack, encStacks_update]
          by_cases hk : idx = encK c k
          · subst hk; simp [encStacks_encK, hsk]
          · simp [hk]
    | load a q =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      refine ⟨⟨hq', hS⟩, ⟨encState c (Sum.inl (⟨.load a q, hq⟩, v)), 0, .nop, 0,
        encState c (Sum.inl (⟨q, hq'⟩, a v))⟩, ?_, rfl, rfl, ?_⟩
      · rw [mem_allRules_iff]
        exact ⟨Sum.inl (⟨.load a q, hq⟩, v), by simp [rulesForNH]⟩
      · intro idx _; simp [microStacks, stepStack]
    | branch f q₁ q₂ =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hq₁ : q₁ ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hq₂ : q₂ ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hqb : (if f v then q₁ else q₂) ∈ allStmts c := by split_ifs <;> assumption
      refine ⟨⟨hqb, hS⟩, ⟨encState c (Sum.inl (⟨.branch f q₁ q₂, hq⟩, v)), 0, .nop, 0,
        encState c (Sum.inl (if f v then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩, v))⟩, ?_, rfl, ?_, ?_⟩
      · rw [mem_allRules_iff]
        exact ⟨Sum.inl (⟨.branch f q₁ q₂, hq⟩, v), by simp [rulesForNH]⟩
      · simp only [microSt]; split_ifs <;> rfl
      · intro idx _; simp [microStacks, stepStack]
    | goto f =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hq' : c.tm.m (f v) ∈ allStmts c := m_mem_allStmts c (f v)
      refine ⟨⟨hq', hS⟩, ⟨encState c (Sum.inl (⟨.goto f, hq⟩, v)), 0, .nop, 0,
        encState c (Sum.inl (⟨c.tm.m (f v), hq'⟩, v))⟩, ?_, rfl, rfl, ?_⟩
      · rw [mem_allRules_iff]
        exact ⟨Sum.inl (⟨.goto f, hq⟩, v), by simp [rulesForNH]⟩
      · intro idx _; simp [microStacks, stepStack]
    | halt =>
      simp only [microStep, Option.some.injEq] at hstep; subst hstep
      have hv : v = c.tm.initialState := hhalt v S rfl
      refine ⟨⟨hv, hS⟩, ⟨encState c (Sum.inl (⟨.halt, hq⟩, v)), 0, .nop, 0, 0⟩,
        ?_, rfl, rfl, ?_⟩
      · rw [mem_allRules_iff]
        exact ⟨Sum.inl (⟨.halt, hq⟩, v), by simp [rulesForNH, hv]⟩
      · intro idx _; simp [microStacks, stepStack]
  | peekPush k g q v S =>
    rcases hvalid with ⟨hg, hq, hS⟩
    simp only [microStep, Option.some.injEq] at hstep; subst hstep
    have hS' : ValidStacks c (Function.update S k (g :: S k)) :=
      validStacks_update c hS (fun g' hg' => by
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hg
        · exact hS k g' hg')
    refine ⟨⟨hq, hS'⟩, ⟨encState c (Sum.inr ⟨k, ⟨g, hg⟩, ⟨q, hq⟩, v⟩), encK c k, .push,
      encSym c k g, encState c (Sum.inl (⟨q, hq⟩, v))⟩, ?_, rfl, rfl, ?_⟩
    · rw [mem_allRules_iff]
      exact ⟨Sum.inr ⟨k, ⟨g, hg⟩, ⟨q, hq⟩, v⟩, by simp [rulesForNH]⟩
    · intro idx _
      simp only [microStacks, stepStack, encStacks_update]
      by_cases hk : idx = encK c k
      · subst hk; simp [encStacks_encK]
      · simp [hk]
  | halted _ _ =>
    simp [microStep] at hstep

lemma micro_run_to_trace (t : ℕ) {mc : MicroCfg c.tm} {S_end : ∀ k, List (c.tm.Γ k)}
    (hvalid : ValidMicro c mc)
    (hrun : (flip bind (microStep c.tm))^[t] (some mc) = some (.halted c.tm.initialState S_end)) :
    ∃ trace : List Rule,
      trace.length = t ∧
      checkChainAux (microSt c mc hvalid) trace = true ∧
      checkMem (allRules c) trace = true ∧
      ∀ idx < Fintype.card c.tm.K,
        replayStack idx (encStacks c (microStacks mc) idx) trace =
          some (encStacks c S_end idx) := by
  induction t generalizing mc with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hrun
    subst hrun
    refine ⟨[], rfl, ?_, by simp [checkMem], ?_⟩
    · simp [checkChainAux, microSt]
    · intro idx _; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hrun
    change (flip bind (microStep c.tm))^[t] (microStep c.tm mc) = _ at hrun
    cases hstep : microStep c.tm mc with
    | none =>
      rw [hstep, iterate_flip_bind_none] at hrun
      cases hrun
    | some mc₁ =>
      rw [hstep] at hrun
      have hhalt : ∀ v S, mc₁ = .halted v S → v = c.tm.initialState := by
        intro v S heq
        subst heq
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hrun
          cases hrun; rfl
        | succ t' =>
          rw [Function.iterate_succ_apply] at hrun
          change (flip bind (microStep c.tm))^[t'] none = _ at hrun
          rw [iterate_flip_bind_none] at hrun
          cases hrun
      obtain ⟨hvalid₁, r, hr_mem, hr_st, hr_next, hr_stk⟩ :=
        microStep_emit_rule c hvalid hstep hhalt
      obtain ⟨trace, hlen, hchain, hmem, hrep⟩ := ih hvalid₁ hrun
      refine ⟨r :: trace, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [checkChainAux, hr_st, decide_true, Bool.true_and, hr_next, hchain]
      · simp only [checkMem, List.all_cons, decide_eq_true hr_mem, Bool.true_and]
        exact hmem
      · intro idx hidx
        simp only [replayStack, hr_stk idx hidx, Option.bind_some]
        exact hrep idx hidx

lemma rule_sound_step {mc : MicroCfg c.tm} (hvalid : ValidMicro c mc) {r : Rule}
    (hrmem : r ∈ allRules c) (hrst : r.st = microSt c mc hvalid)
    (hstepOk : ∀ idx < Fintype.card c.tm.K,
      (stepStack idx (encStacks c (microStacks mc) idx) r).isSome) :
    ∃ (mc' : MicroCfg c.tm) (hvalid' : ValidMicro c mc'),
      microStep c.tm mc = some mc' ∧
      r.nextSt = microSt c mc' hvalid' ∧
      ∀ idx < Fintype.card c.tm.K,
        stepStack idx (encStacks c (microStacks mc) idx) r =
          some (encStacks c (microStacks mc') idx) := by
  rw [mem_allRules_iff] at hrmem
  obtain ⟨s, hs⟩ := hrmem
  have hrst_s : r.st = encState c s := rulesForNH_st c hs
  cases mc with
  | halted v S =>
    simp only [microSt] at hrst
    exact absurd (hrst_s.symm.trans hrst) (encState_ne_zero c s)
  | run q v S =>
    rcases hvalid with ⟨hq, hS⟩
    simp only [microSt] at hrst
    have hs_eq : s = Sum.inl (⟨q, hq⟩, v) := encState_injective c (hrst_s.symm.trans hrst)
    subst hs_eq
    cases q with
    | push k f q =>
      simp only [rulesForNH, List.mem_singleton] at hs; subst hs
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hfv : f v ∈ reachSyms c k := push_mem_reachSyms c hq v
      have hS' : ValidStacks c (Function.update S k (f v :: S k)) :=
        validStacks_update c hS (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hfv
          · exact hS k g hg)
      refine ⟨.run q v (Function.update S k (f v :: S k)), ⟨hq', hS'⟩, rfl, rfl, ?_⟩
      intro idx _
      simp only [microStacks, stepStack, encStacks_update]
      by_cases hk : idx = encK c k
      · subst hk; simp [encStacks_encK]
      · simp [hk]
    | pop k f q =>
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hS' : ValidStacks c (Function.update S k (S k).tail) := validStacks_tail c hS k
      simp only [rulesForNH, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hs
      rcases hs with rfl | ⟨⟨g', hg'⟩, rfl⟩
      · have hok := hstepOk (encK c k) (encK_lt c k)
        simp only [microStacks, stepStack, ↓reduceIte, encStacks_encK] at hok
        cases hsk : S k with
        | cons g rest => simp [hsk] at hok
        | nil =>
          refine ⟨.run q (f v none) (Function.update S k [].tail), ⟨hq', ?_⟩, ?_, rfl, ?_⟩
          · simpa [hsk] using hS'
          · simp [microStep, hsk]
          · intro idx _
            simp only [microStacks, stepStack, encStacks_update]
            by_cases hk : idx = encK c k
            · subst hk; simp [encStacks_encK, hsk]
            · simp [hk]
      · have hok := hstepOk (encK c k) (encK_lt c k)
        simp only [microStacks, stepStack, ↓reduceIte, encStacks_encK] at hok
        cases hsk : S k with
        | nil => simp [hsk] at hok
        | cons g rest =>
          simp only [hsk, List.map_cons] at hok
          split_ifs at hok with heq
          · have hg : g ∈ reachSyms c k := hS k g (by simp [hsk])
            have hgg' : g = g' := encSym_injOn c hg hg' heq
            subst hgg'
            refine ⟨.run q (f v (some g)) (Function.update S k rest), ⟨hq', ?_⟩, ?_, rfl, ?_⟩
            · simpa [hsk] using hS'
            · simp [microStep, hsk]
            · intro idx _
              simp only [microStacks, stepStack, encStacks_update]
              by_cases hk : idx = encK c k
              · subst hk; simp [encStacks_encK, hsk]
              · simp [hk]
          · simp at hok
    | peek k f q =>
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      simp only [rulesForNH, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hs
      rcases hs with rfl | ⟨⟨g', hg'⟩, rfl⟩
      · have hok := hstepOk (encK c k) (encK_lt c k)
        simp only [microStacks, stepStack, ↓reduceIte, encStacks_encK] at hok
        cases hsk : S k with
        | cons g rest => simp [hsk] at hok
        | nil =>
          refine ⟨.run q (f v none) S, ⟨hq', hS⟩, by simp [microStep, hsk], rfl, ?_⟩
          intro idx _
          simp only [microStacks, stepStack]
          by_cases hk : idx = encK c k
          · subst hk; simp [encStacks_encK, hsk]
          · simp [hk]
      · have hok := hstepOk (encK c k) (encK_lt c k)
        simp only [microStacks, stepStack, ↓reduceIte, encStacks_encK] at hok
        cases hsk : S k with
        | nil => simp [hsk] at hok
        | cons g rest =>
          simp only [hsk, List.map_cons] at hok
          split_ifs at hok with heq
          · have hg : g ∈ reachSyms c k := hS k g (by simp [hsk])
            have hgg' : g = g' := encSym_injOn c hg hg' heq
            subst hgg'
            have hS' : ValidStacks c (Function.update S k rest) := by
              have := validStacks_tail c hS k
              simpa [hsk] using this
            refine ⟨.peekPush k g q (f v (some g)) (Function.update S k rest),
              ⟨hg, hq', hS'⟩, by simp [microStep, hsk], rfl, ?_⟩
            intro idx _
            simp only [microStacks, stepStack, encStacks_update]
            by_cases hk : idx = encK c k
            · subst hk; simp [encStacks_encK, hsk]
            · simp [hk]
          · simp at hok
    | load a q =>
      simp only [rulesForNH, List.mem_singleton] at hs; subst hs
      have hq' : q ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      refine ⟨.run q (a v) S, ⟨hq', hS⟩, rfl, rfl, ?_⟩
      intro idx _; simp [microStacks, stepStack]
    | branch f q₁ q₂ =>
      simp only [rulesForNH, List.mem_singleton] at hs; subst hs
      have hq₁ : q₁ ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hq₂ : q₂ ∈ allStmts c := sub_mem_allStmts c (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
      have hqb : (if f v then q₁ else q₂) ∈ allStmts c := by split_ifs <;> assumption
      refine ⟨.run (if f v then q₁ else q₂) v S, ⟨hqb, hS⟩, rfl, ?_, ?_⟩
      · simp only [microSt]; split_ifs <;> rfl
      · intro idx _; simp [microStacks, stepStack]
    | goto f =>
      simp only [rulesForNH, List.mem_singleton] at hs; subst hs
      have hq' : c.tm.m (f v) ∈ allStmts c := m_mem_allStmts c (f v)
      refine ⟨.run (c.tm.m (f v)) v S, ⟨hq', hS⟩, rfl, rfl, ?_⟩
      intro idx _; simp [microStacks, stepStack]
    | halt =>
      simp only [rulesForNH] at hs
      split_ifs at hs with hv
      · simp only [List.mem_singleton] at hs; subst hs
        refine ⟨.halted v S, ⟨hv, hS⟩, rfl, rfl, ?_⟩
        intro idx _; simp [microStacks, stepStack]
      · simp at hs
  | peekPush k g q v S =>
    rcases hvalid with ⟨hg, hq, hS⟩
    simp only [microSt] at hrst
    have hs_eq : s = Sum.inr ⟨k, ⟨g, hg⟩, ⟨q, hq⟩, v⟩ :=
      encState_injective c (hrst_s.symm.trans hrst)
    subst hs_eq
    simp only [rulesForNH, List.mem_singleton] at hs; subst hs
    have hS' : ValidStacks c (Function.update S k (g :: S k)) :=
      validStacks_update c hS (fun g' hg' => by
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hg
        · exact hS k g' hg')
    refine ⟨.run q v (Function.update S k (g :: S k)), ⟨hq, hS'⟩, rfl, rfl, ?_⟩
    intro idx _
    simp only [microStacks, stepStack, encStacks_update]
    by_cases hk : idx = encK c k
    · subst hk; simp [encStacks_encK]
    · simp [hk]

lemma trace_sound (trace : List Rule) {mc : MicroCfg c.tm} (hvalid : ValidMicro c mc)
    (hchain : checkChainAux (microSt c mc hvalid) trace = true)
    (hmem : checkMem (allRules c) trace = true)
    (hrep : ∀ idx < Fintype.card c.tm.K,
      (replayStack idx (encStacks c (microStacks mc) idx) trace).isSome) :
    ∃ (S_end : ∀ k, List (c.tm.Γ k)),
      (flip bind (microStep c.tm))^[trace.length] (some mc) =
        some (.halted c.tm.initialState S_end) ∧
      ∀ idx < Fintype.card c.tm.K,
        replayStack idx (encStacks c (microStacks mc) idx) trace =
          some (encStacks c S_end idx) := by
  induction trace generalizing mc with
  | nil =>
    simp only [checkChainAux, decide_eq_true_eq] at hchain
    cases mc with
    | run q v S => exact absurd hchain (encState_ne_zero c _)
    | peekPush k g q v S => exact absurd hchain (encState_ne_zero c _)
    | halted v S =>
      rcases hvalid with ⟨rfl, _⟩
      exact ⟨S, rfl, fun _ _ => rfl⟩
  | cons r rs ih =>
    simp only [checkChainAux, Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases hchain with ⟨hrst, hchain'⟩
    simp only [checkMem, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hmem
    rcases hmem with ⟨hrmem, hmem'⟩
    have hmem'' : checkMem (allRules c) rs = true := hmem'
    have hstepOk : ∀ idx < Fintype.card c.tm.K,
        (stepStack idx (encStacks c (microStacks mc) idx) r).isSome := by
      intro idx hidx
      have h := hrep idx hidx
      simp only [replayStack] at h
      cases hs : stepStack idx (encStacks c (microStacks mc) idx) r with
      | none => simp [hs] at h
      | some _ => simp
    obtain ⟨mc₁, hvalid₁, hstep, hrnext, hstks⟩ :=
      rule_sound_step c hvalid hrmem hrst hstepOk
    have hrep' : ∀ idx < Fintype.card c.tm.K,
        (replayStack idx (encStacks c (microStacks mc₁) idx) rs).isSome := by
      intro idx hidx
      have h := hrep idx hidx
      simp only [replayStack, hstks idx hidx, Option.bind_some] at h
      exact h
    rw [hrnext] at hchain'
    obtain ⟨S_end, hrun, hrep_end⟩ := ih hvalid₁ hchain' hmem'' hrep'
    refine ⟨S_end, ?_, ?_⟩
    · simp only [List.length_cons]
      exact iterate_succ_of_step hstep hrun
    · intro idx hidx
      simp only [replayStack, hstks idx hidx, Option.bind_some]
      exact hrep_end idx hidx

lemma initList_validMicro (x w : List Bool) :
    ValidMicro c (cfgToMicro c.tm
      (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, w))))) := by
  refine ⟨m_mem_allStmts c c.tm.main, ?_⟩
  intro k g hg
  dsimp only [initList] at hg
  by_cases hk : k = c.tm.k₀
  · subst hk; exact mem_reachSyms_of_k₀ c g
  · rw [dif_neg hk] at hg; simp at hg

lemma encStacks_initList (x w : List Bool) (idx : ℕ) (hidx : idx < Fintype.card c.tm.K) :
    encStacks c
      (microStacks (cfgToMicro c.tm
        (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, w)))))) idx =
      initStack x w idx := by
  unfold encStacks
  simp only [hidx, dite_true, cfgToMicro, microStacks, initList]
  by_cases h0 : idx = 0
  · subst h0
    have hk : (equivK c).symm ⟨0, hidx⟩ = c.tm.k₀ := by
      apply (equivK c).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (encK_k₀ c).symm
    rw [hk, dif_pos rfl]
    simp only [eq_mpr_eq_cast, cast_eq, initStack, ↓reduceIte, initStack0, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    exact encSym_k₀ c b
  · have hne : (equivK c).symm ⟨idx, hidx⟩ ≠ c.tm.k₀ := by
      intro heq
      apply h0
      have := congrArg (equivK c) heq
      rw [Equiv.apply_symm_apply] at this
      have hval := congrArg Fin.val this
      change idx = encK c c.tm.k₀ at hval
      rw [encK_k₀ c] at hval
      exact hval
    rw [dif_neg hne]
    simp [initStack, h0]

lemma encStacks_haltList (b : Bool) (idx : ℕ) (hidx : idx < Fintype.card c.tm.K) :
    encStacks c (haltList c.tm [c.outputAlphabet.invFun b]).stk idx =
      if idx = encK c c.tm.k₁ then [encSym c c.tm.k₁ (c.outputAlphabet.invFun b)] else [] := by
  unfold encStacks
  simp only [hidx, dite_true, haltList]
  by_cases hk1 : idx = encK c c.tm.k₁
  · subst hk1
    have hk : (equivK c).symm ⟨encK c c.tm.k₁, hidx⟩ = c.tm.k₁ := by
      change (equivK c).symm (equivK c c.tm.k₁) = c.tm.k₁
      exact (equivK c).symm_apply_apply c.tm.k₁
    rw [hk, dif_pos rfl]
    simp
  · have hne : (equivK c).symm ⟨idx, hidx⟩ ≠ c.tm.k₁ := by
      intro heq
      apply hk1
      have := congrArg (equivK c) heq
      rw [Equiv.apply_symm_apply] at this
      exact congrArg Fin.val this
    simp [hk1, hne]

lemma compileSpec_equiv {a : ℕ} {L : List Bool → Bool}
    (htime : ∀ n : ℕ, c.time n ≤ a * (n + 1))
    (hL : ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true)
    (x : List Bool) :
    L x = U (encodeSpec (compileSpec c a) ++ x) := by
  let spec := compileSpec c a
  let u := encodeSpec spec ++ x
  have hpos : 0 < spec.numStacks := card_K_pos c
  apply Bool.eq_iff_iff.mpr
  rw [hL x]
  simp only [U, decide_eq_true_eq]
  constructor
  · -- Completeness
    rintro ⟨w, hwx, hR⟩
    have hrun := c.outputsFun (x, w)
    have heval : (flip bind c.tm.step)^[hrun.steps]
        (some (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, w))))) =
        some (haltList c.tm [c.outputAlphabet.invFun true]) := by
      simpa [hR, encodeBool] using hrun.evals_in_steps
    obtain ⟨t, ht_le, hmicro⟩ := tm_to_micro c hrun.steps heval
    have hinitValid := initList_validMicro c x w
    obtain ⟨trace, htr_len, hchain, hmem, hrep⟩ := micro_run_to_trace c t hinitValid hmicro
    let cert := encodeCert w trace
    refine ⟨cert, ?_, ?_⟩
    · have hsteps_le : hrun.steps ≤ a * ((encodeBitPair (x, w)).length + 1) :=
        le_trans hrun.steps_le_m (htime _)
      have hpair_len : (encodeBitPair (x, w)).length ≤ 3 * x.length + 1 := by
        simp only [encodeBitPair, List.length_append, length_encodeBitsWithEnd]
        omega
      have ht_bound : trace.length ≤ spec.pad * (x.length + 1) := by
        rw [htr_len]
        calc t ≤ hrun.steps * maxStmtCost c := ht_le
          _ ≤ (a * ((encodeBitPair (x, w)).length + 1)) * maxStmtCost c :=
            Nat.mul_le_mul_right _ hsteps_le
          _ ≤ (a * (3 * x.length + 2)) * maxStmtCost c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (a * (3 * (x.length + 1))) * maxStmtCost c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = (3 * a * maxStmtCost c) * (x.length + 1) := by ring
      have hu_len : u.length = (encodeSpec spec).length + x.length := List.length_append
      have hspec_pad : spec.pad + 1 ≤ (encodeSpec spec).length := by
        simp only [encodeSpec, List.length_append, length_encodeNat]
        omega
      have hrules_len : (encodeRules spec.rules).length ≤ u.length := by
        simp only [u, encodeSpec, List.length_append]
        omega
      have htr_enc : (encodeRules trace).length ≤ trace.length * u.length + 1 := by
        apply length_encodeRules_le
        intro r hr
        have hrm : r ∈ spec.rules := by
          simp only [checkMem, List.all_eq_true, decide_eq_true_eq] at hmem
          exact hmem r hr
        exact le_trans (length_encodeRule_le_encodeRules hrm) hrules_len
      have hx_lt : x.length + 1 ≤ u.length := by omega
      have hpad_le : spec.pad ≤ u.length := by omega
      have hmul1 : trace.length ≤ u.length * u.length :=
        le_trans ht_bound (Nat.mul_le_mul hpad_le hx_lt)
      have hmul2 : trace.length * u.length ≤ u.length ^ 3 := by
        calc trace.length * u.length ≤ (u.length * u.length) * u.length :=
              Nat.mul_le_mul_right _ hmul1
          _ = u.length ^ 3 := by ring
      have hw_len : (encodeBitsWithEnd w).length ≤ 2 * u.length + 1 := by
        rw [length_encodeBitsWithEnd]; omega
      have hcert_len : cert.length ≤ u.length ^ 3 + 2 * u.length + 2 := by
        simp only [cert, encodeCert, List.length_append]
        omega
      have hpoly : certBoundPoly.eval u.length = (u.length + 2) ^ 3 := by
        simp [certBoundPoly]
      rw [hpoly]
      have hexp : (u.length + 2) ^ 3 = u.length ^ 3 + 6 * u.length ^ 2 + 12 * u.length + 8 := by ring
      omega
    · dsimp only [V_U, parseInput, cert]
      rw [parseSpec_encodeSpec spec hpos x, parseCert_encodeCert w trace]
      simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hwx, ?_⟩, hmem⟩, ?_⟩
      · have hst1 : microSt c _ hinitValid = 1 := encState_initNH c
        change checkChainAux 1 trace = true
        rw [← hst1]
        exact hchain
      · simp only [checkAllStacks, List.all_eq_true, List.mem_range]
        intro idx hidx
        simp only [checkOneStack]
        have hrep' := hrep idx hidx
        rw [encStacks_initList c x w idx hidx] at hrep'
        change replayStack idx (initStack x w idx) trace =
          some (encStacks c (haltList c.tm [c.outputAlphabet.invFun true]).stk idx) at hrep'
        rw [encStacks_haltList c true idx hidx] at hrep'
        rw [hrep']
        by_cases hk1 : idx = encK c c.tm.k₁ <;> simp [hk1, spec, compileSpec]
  · -- Soundness
    rintro ⟨cert, _, hVU⟩
    simp only [V_U, parseInput] at hVU
    rw [parseSpec_encodeSpec spec hpos x] at hVU
    cases hpc : parseCert cert with
    | none => simp [hpc] at hVU
    | some p =>
      rcases p with ⟨w, trace⟩
      simp only [hpc, checkTrace, Bool.and_eq_true, decide_eq_true_eq] at hVU
      rcases hVU with ⟨⟨⟨hwx, hchain⟩, hmem⟩, hall⟩
      simp only [checkAllStacks, List.all_eq_true, List.mem_range] at hall
      have hinitValid := initList_validMicro c x w
      have hst1 : microSt c _ hinitValid = 1 := encState_initNH c
      have hchain' : checkChainAux (microSt c _ hinitValid) trace = true := by
        rw [hst1]; exact hchain
      have hrepOk : ∀ idx < Fintype.card c.tm.K,
          (replayStack idx
            (encStacks c (microStacks (cfgToMicro c.tm
              (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, w)))))) idx)
            trace).isSome := by
        intro idx hidx
        have h1 := hall idx hidx
        rw [encStacks_initList c x w idx hidx]
        simp only [checkOneStack] at h1
        cases hr : replayStack idx (initStack x w idx) trace with
        | none => simp [hr] at h1
        | some _ => simp
      obtain ⟨S_end, hmicro_tr, hrep_tr⟩ := trace_sound c trace hinitValid hchain' hmem hrepOk
      have hrun := c.outputsFun (x, w)
      have heval : (flip bind c.tm.step)^[hrun.steps]
          (some (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, w))))) =
          some (haltList c.tm [c.outputAlphabet.invFun (R (x, w))]) := by
        simpa [encodeBool] using hrun.evals_in_steps
      obtain ⟨t_true, _, hmicro_true⟩ := tm_to_micro c hrun.steps heval
      have hEq : MicroCfg.halted c.tm.initialState S_end =
          MicroCfg.halted c.tm.initialState
            (haltList c.tm [c.outputAlphabet.invFun (R (x, w))]).stk :=
        halt_unique hmicro_tr rfl hmicro_true rfl
      injection hEq with _ hS_eq
      have hk1_lt : encK c c.tm.k₁ < Fintype.card c.tm.K := encK_lt c c.tm.k₁
      have hk1_check := hall (encK c c.tm.k₁) hk1_lt
      have hk1_rep := hrep_tr (encK c c.tm.k₁) hk1_lt
      rw [encStacks_initList c x w (encK c c.tm.k₁) hk1_lt, hS_eq,
        encStacks_haltList c (R (x, w)) (encK c c.tm.k₁) hk1_lt] at hk1_rep
      simp only [↓reduceIte] at hk1_rep
      simp only [checkOneStack, hk1_rep, spec, compileSpec, ↓reduceIte, decide_eq_true_eq,
        List.cons.injEq, and_true] at hk1_check
      have hsym_eq : c.outputAlphabet.invFun (R (x, w)) = c.outputAlphabet.invFun true :=
        encSym_injOn c (mem_reachSyms_of_k₁ c (R (x, w))) (mem_reachSyms_of_k₁ c true) hk1_check
      have hR_true : R (x, w) = true := c.outputAlphabet.symm.injective hsym_eq
      exact ⟨w, hwx, hR_true⟩

end Compiler

/-! ### Section 3: Constant-Time Prefix Machine `f_L (x) = H ++ x` -/

section PrefixMachine

def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | b :: bs, q => TM2.Stmt.push k (fun _ => b) (pushList k bs q)

lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList, Function.update_eq_self]
  | cons b bs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev prefixTM (H : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := pushList () H.reverse TM2.Stmt.halt

def prefixComputable (H : List Bool) :
    TM2ComputableInTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun x => H ++ x) where
  tm := prefixTM H
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time _ := 1
  outputsFun x := {
    steps := 1
    evals_in_steps := by
      change some (TM2.stepAux (pushList () H.reverse TM2.Stmt.halt) ()
        (initList (prefixTM H) (List.map (Equiv.refl Bool).invFun x)).stk) =
        some (haltList (prefixTM H) (List.map (Equiv.refl Bool).invFun (H ++ x)))
      congr 1
      rw [stepAux_pushList]
      simp only [TM2.stepAux, List.reverse_reverse, haltList, initList]
      congr 1
      funext u
      cases u
      simp
    steps_le_m := le_rfl
  }

end PrefixMachine

/-! ### Section 4: Universal Polynomial-Time Verifier `FinTM2` for `V_U` -/

section VerifierTM

open Turing.TM2.Stmt

inductive BoolK
  | inp
  | uStk
  | xRev
  | wRev
  | tmp1
  | tmp2
  | numStk
  | k1Stk
  | outSymStk
  | kIdxStk
  | curSt
  | simStk
  deriving DecidableEq

def boolKEquivFin : BoolK ≃ Fin 12 where
  toFun
    | .inp => 0 | .uStk => 1 | .xRev => 2 | .wRev => 3
    | .tmp1 => 4 | .tmp2 => 5 | .numStk => 6 | .k1Stk => 7
    | .outSymStk => 8 | .kIdxStk => 9 | .curSt => 10 | .simStk => 11
  invFun
    | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .uStk | ⟨2, _⟩ => .xRev | ⟨3, _⟩ => .wRev
    | ⟨4, _⟩ => .tmp1 | ⟨5, _⟩ => .tmp2 | ⟨6, _⟩ => .numStk | ⟨7, _⟩ => .k1Stk
    | ⟨8, _⟩ => .outSymStk | ⟨9, _⟩ => .kIdxStk | ⟨10, _⟩ => .curSt | ⟨11, _⟩ => .simStk
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype BoolK := Fintype.ofEquiv (Fin 12) boolKEquivFin.symm

inductive OptK
  | rules
  | rulesTmp
  | trace
  | traceTmp
  deriving DecidableEq

def optKEquivFin : OptK ≃ Fin 4 where
  toFun
    | .rules => 0 | .rulesTmp => 1 | .trace => 2 | .traceTmp => 3
  invFun
    | ⟨0, _⟩ => .rules | ⟨1, _⟩ => .rulesTmp | ⟨2, _⟩ => .trace | ⟨3, _⟩ => .traceTmp
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype OptK := Fintype.ofEquiv (Fin 4) optKEquivFin.symm

abbrev VK := BoolK ⊕ OptK

def vkEquivFin : VK ≃ Fin 16 :=
  (Equiv.sumCongr boolKEquivFin optKEquivFin).trans finSumFinEquiv

abbrev VΓ : VK → Type
  | .inl _ => Bool
  | .inr _ => Option Bool

structure Vσ where
  flag : Bool := false
  b1 : Option Bool := none
  b2 : Option Bool := none
  o1 : Option (Option Bool) := none
  deriving DecidableEq

def vσEquiv : Vσ ≃ Bool × Option Bool × Option Bool × Option (Option Bool) where
  toFun v := (v.flag, v.b1, v.b2, v.o1)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

instance : Fintype Vσ := Fintype.ofEquiv _ vσEquiv.symm

inductive MoveBoolCall
  | uRevToU
  | uToXRev
  | tmp1ToXRev
  | tmp2ToWRev
  | tmp1ToCurSt
  | tmp1ToKIdxSim
  | tmp1ToKIdxFinal
  | tmp2ToK1Final
  | tmp1ToOutSym
  deriving DecidableEq

def moveBoolCallEquiv : MoveBoolCall ≃ Fin 9 where
  toFun
    | .uRevToU => 0 | .uToXRev => 1 | .tmp1ToXRev => 2 | .tmp2ToWRev => 3
    | .tmp1ToCurSt => 4 | .tmp1ToKIdxSim => 5 | .tmp1ToKIdxFinal => 6
    | .tmp2ToK1Final => 7 | .tmp1ToOutSym => 8
  invFun
    | ⟨0, _⟩ => .uRevToU | ⟨1, _⟩ => .uToXRev | ⟨2, _⟩ => .tmp1ToXRev | ⟨3, _⟩ => .tmp2ToWRev
    | ⟨4, _⟩ => .tmp1ToCurSt | ⟨5, _⟩ => .tmp1ToKIdxSim | ⟨6, _⟩ => .tmp1ToKIdxFinal
    | ⟨7, _⟩ => .tmp2ToK1Final | ⟨8, _⟩ => .tmp1ToOutSym
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype MoveBoolCall := Fintype.ofEquiv (Fin 9) moveBoolCallEquiv.symm

inductive MoveOptCall
  | rulesTmpToRulesInit
  | traceTmpToTraceInit
  | traceTmpToTraceChain
  | rulesTmpToRulesMatch
  | traceTmpToTraceMem
  | traceTmpToTraceSim
  deriving DecidableEq

def moveOptCallEquiv : MoveOptCall ≃ Fin 6 where
  toFun
    | .rulesTmpToRulesInit => 0 | .traceTmpToTraceInit => 1 | .traceTmpToTraceChain => 2
    | .rulesTmpToRulesMatch => 3 | .traceTmpToTraceMem => 4 | .traceTmpToTraceSim => 5
  invFun
    | ⟨0, _⟩ => .rulesTmpToRulesInit | ⟨1, _⟩ => .traceTmpToTraceInit
    | ⟨2, _⟩ => .traceTmpToTraceChain | ⟨3, _⟩ => .rulesTmpToRulesMatch
    | ⟨4, _⟩ => .traceTmpToTraceMem | ⟨5, _⟩ => .traceTmpToTraceSim
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype MoveOptCall := Fintype.ofEquiv (Fin 6) moveOptCallEquiv.symm

inductive ReadUnaryCall
  | num
  | k1
  | outSym
  | pad
  deriving DecidableEq

def readUnaryCallEquiv : ReadUnaryCall ≃ Fin 4 where
  toFun
    | .num => 0 | .k1 => 1 | .outSym => 2 | .pad => 3
  invFun
    | ⟨0, _⟩ => .num | ⟨1, _⟩ => .k1 | ⟨2, _⟩ => .outSym | ⟨3, _⟩ => .pad
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ReadUnaryCall := Fintype.ofEquiv (Fin 4) readUnaryCallEquiv.symm

inductive ParseRulesCall
  | specRules
  | certTrace
  deriving DecidableEq

def parseRulesCallEquiv : ParseRulesCall ≃ Fin 2 where
  toFun | .specRules => 0 | .certTrace => 1
  invFun | ⟨0, _⟩ => .specRules | ⟨1, _⟩ => .certTrace
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ParseRulesCall := Fintype.ofEquiv (Fin 2) parseRulesCallEquiv.symm

inductive VLabel
  | splitU
  | readUnary (c : ReadUnaryCall)
  | checkNumPos
  | parseRulesTag (c : ParseRulesCall)
  | parseRulesNat (c : ParseRulesCall) (field : Fin 4)
  | parseRulesOp (c : ParseRulesCall)
  | parseW
  | checkCertEnd
  | checkWLeX
  | initSimW
  | initSimX
  | chainTag
  | chainCmpSt
  | chainSkipK
  | chainSkipOp
  | chainSkipSym
  | chainReadNextSt
  | memStart
  | memCopyRule
  | memCmpRule
  | memSkipRule
  | memDrainCur
  | drainTmp1Match
  | simStart
  | simSkipSt
  | simCmpK
  | simDrainK
  | simReadOp
  | simPush
  | simPop
  | simSkipRest
  | checkFinalK1
  | checkFinalSim
  | nextStack
  | moveBool (c : MoveBoolCall)
  | moveOpt (c : MoveOptCall)
  | finish (res : Bool) (i : Fin 17)
  deriving DecidableEq

def vLabelEquiv :
    VLabel ≃
      Fin 30 ⊕ ReadUnaryCall ⊕ ParseRulesCall ⊕ (ParseRulesCall × Fin 4) ⊕ ParseRulesCall ⊕
        MoveBoolCall ⊕ MoveOptCall ⊕ (Bool × Fin 17) where
  toFun
    | .splitU => Sum.inl 0
    | .checkNumPos => Sum.inl 1
    | .parseW => Sum.inl 2
    | .checkCertEnd => Sum.inl 3
    | .checkWLeX => Sum.inl 4
    | .initSimW => Sum.inl 5
    | .initSimX => Sum.inl 6
    | .chainTag => Sum.inl 7
    | .chainCmpSt => Sum.inl 8
    | .chainSkipK => Sum.inl 9
    | .chainSkipOp => Sum.inl 10
    | .chainSkipSym => Sum.inl 11
    | .chainReadNextSt => Sum.inl 12
    | .memStart => Sum.inl 13
    | .memCopyRule => Sum.inl 14
    | .memCmpRule => Sum.inl 15
    | .memSkipRule => Sum.inl 16
    | .memDrainCur => Sum.inl 17
    | .drainTmp1Match => Sum.inl 18
    | .simStart => Sum.inl 19
    | .simSkipSt => Sum.inl 20
    | .simCmpK => Sum.inl 21
    | .simDrainK => Sum.inl 22
    | .simReadOp => Sum.inl 23
    | .simPush => Sum.inl 24
    | .simPop => Sum.inl 25
    | .simSkipRest => Sum.inl 26
    | .checkFinalK1 => Sum.inl 27
    | .checkFinalSim => Sum.inl 28
    | .nextStack => Sum.inl 29
    | .readUnary c => Sum.inr (Sum.inl c)
    | .parseRulesTag c => Sum.inr (Sum.inr (Sum.inl c))
    | .parseRulesNat c f => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f))))
    | .parseRulesOp c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))
    | .moveBool c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
    | .moveOpt c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))
    | .finish r i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, i)))))))
  invFun
    | Sum.inl ⟨0, _⟩ => .splitU
    | Sum.inl ⟨1, _⟩ => .checkNumPos
    | Sum.inl ⟨2, _⟩ => .parseW
    | Sum.inl ⟨3, _⟩ => .checkCertEnd
    | Sum.inl ⟨4, _⟩ => .checkWLeX
    | Sum.inl ⟨5, _⟩ => .initSimW
    | Sum.inl ⟨6, _⟩ => .initSimX
    | Sum.inl ⟨7, _⟩ => .chainTag
    | Sum.inl ⟨8, _⟩ => .chainCmpSt
    | Sum.inl ⟨9, _⟩ => .chainSkipK
    | Sum.inl ⟨10, _⟩ => .chainSkipOp
    | Sum.inl ⟨11, _⟩ => .chainSkipSym
    | Sum.inl ⟨12, _⟩ => .chainReadNextSt
    | Sum.inl ⟨13, _⟩ => .memStart
    | Sum.inl ⟨14, _⟩ => .memCopyRule
    | Sum.inl ⟨15, _⟩ => .memCmpRule
    | Sum.inl ⟨16, _⟩ => .memSkipRule
    | Sum.inl ⟨17, _⟩ => .memDrainCur
    | Sum.inl ⟨18, _⟩ => .drainTmp1Match
    | Sum.inl ⟨19, _⟩ => .simStart
    | Sum.inl ⟨20, _⟩ => .simSkipSt
    | Sum.inl ⟨21, _⟩ => .simCmpK
    | Sum.inl ⟨22, _⟩ => .simDrainK
    | Sum.inl ⟨23, _⟩ => .simReadOp
    | Sum.inl ⟨24, _⟩ => .simPush
    | Sum.inl ⟨25, _⟩ => .simPop
    | Sum.inl ⟨26, _⟩ => .simSkipRest
    | Sum.inl ⟨27, _⟩ => .checkFinalK1
    | Sum.inl ⟨28, _⟩ => .checkFinalSim
    | Sum.inl ⟨29, _⟩ => .nextStack
    | Sum.inl ⟨_ + 30, h⟩ => absurd h (by omega)
    | Sum.inr (Sum.inl c) => .readUnary c
    | Sum.inr (Sum.inr (Sum.inl c)) => .parseRulesTag c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f)))) => .parseRulesNat c f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))) => .parseRulesOp c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))) => .moveBool c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))) => .moveOpt c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, i))))))) => .finish r i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | c | c | ⟨c, f⟩ | c | c | c | ⟨r, i⟩
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance : Fintype VLabel := Fintype.ofEquiv _ vLabelEquiv.symm

def MoveBoolCall.src : MoveBoolCall → BoolK
  | .uRevToU => .xRev
  | .uToXRev => .uStk
  | .tmp1ToXRev => .tmp1
  | .tmp2ToWRev => .tmp2
  | .tmp1ToCurSt => .tmp1
  | .tmp1ToKIdxSim => .tmp1
  | .tmp1ToKIdxFinal => .tmp1
  | .tmp2ToK1Final => .tmp2
  | .tmp1ToOutSym => .tmp1

def MoveBoolCall.dst : MoveBoolCall → BoolK
  | .uRevToU => .uStk
  | .uToXRev => .xRev
  | .tmp1ToXRev => .xRev
  | .tmp2ToWRev => .wRev
  | .tmp1ToCurSt => .curSt
  | .tmp1ToKIdxSim => .kIdxStk
  | .tmp1ToKIdxFinal => .kIdxStk
  | .tmp2ToK1Final => .k1Stk
  | .tmp1ToOutSym => .outSymStk

def MoveBoolCall.next : MoveBoolCall → VLabel
  | .uRevToU => .readUnary .num
  | .uToXRev => .parseW
  | .tmp1ToXRev => .moveBool .tmp2ToWRev
  | .tmp2ToWRev => .initSimW
  | .tmp1ToCurSt => .memCmpRule
  | .tmp1ToKIdxSim => .simReadOp
  | .tmp1ToKIdxFinal => .moveBool .tmp2ToK1Final
  | .tmp2ToK1Final => .checkFinalSim
  | .tmp1ToOutSym => .nextStack

lemma MoveBoolCall.src_ne_dst (c : MoveBoolCall) : c.src ≠ c.dst := by
  cases c <;> decide

def MoveOptCall.src : MoveOptCall → OptK
  | .rulesTmpToRulesInit => .rulesTmp
  | .traceTmpToTraceInit => .traceTmp
  | .traceTmpToTraceChain => .traceTmp
  | .rulesTmpToRulesMatch => .rulesTmp
  | .traceTmpToTraceMem => .traceTmp
  | .traceTmpToTraceSim => .traceTmp

def MoveOptCall.dst : MoveOptCall → OptK
  | .rulesTmpToRulesInit => .rules
  | .traceTmpToTraceInit => .trace
  | .traceTmpToTraceChain => .trace
  | .rulesTmpToRulesMatch => .rules
  | .traceTmpToTraceMem => .trace
  | .traceTmpToTraceSim => .trace

def MoveOptCall.next : MoveOptCall → VLabel
  | .rulesTmpToRulesInit => .moveBool .uToXRev
  | .traceTmpToTraceInit => .checkWLeX
  | .traceTmpToTraceChain => .memStart
  | .rulesTmpToRulesMatch => .memStart
  | .traceTmpToTraceMem => .simStart
  | .traceTmpToTraceSim => .checkFinalK1

lemma MoveOptCall.src_ne_dst (c : MoveOptCall) : c.src ≠ c.dst := by
  cases c <;> decide

def ReadUnaryCall.dst : ReadUnaryCall → Option BoolK
  | .num => some .numStk
  | .k1 => some .k1Stk
  | .outSym => some .outSymStk
  | .pad => none

def ReadUnaryCall.next : ReadUnaryCall → VLabel
  | .num => .checkNumPos
  | .k1 => .readUnary .outSym
  | .outSym => .readUnary .pad
  | .pad => .parseRulesTag .specRules

def ParseRulesCall.src : ParseRulesCall → BoolK
  | .specRules => .uStk
  | .certTrace => .inp

def ParseRulesCall.dst : ParseRulesCall → OptK
  | .specRules => .rulesTmp
  | .certTrace => .traceTmp

def ParseRulesCall.next : ParseRulesCall → VLabel
  | .specRules => .moveOpt .rulesTmpToRulesInit
  | .certTrace => .checkCertEnd

def vStmt : VLabel → TM2.Stmt VΓ VLabel Vσ
  | .splitU =>
    pop (.inl .inp) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some false)
      (goto (fun _ => .moveBool .uRevToU))
      (branch (fun v => v.b1 == some true)
        (pop (.inl .inp) (fun v o => { v with b2 := o }) <|
          branch (fun v => v.b2.isSome)
            (push (.inl .xRev) (fun v => v.b2.getD false) <|
              goto (fun _ => .splitU))
            (goto (fun _ => .finish false 0)))
        (goto (fun _ => .finish false 0)))
  | .readUnary c =>
    pop (.inl .uStk) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some true)
      (match c.dst with
       | some d => push (.inl d) (fun _ => true) <| goto (fun _ => .readUnary c)
       | none => goto (fun _ => .readUnary c))
      (branch (fun v => v.b1 == some false)
        (goto (fun _ => c.next))
        (goto (fun _ => .finish false 0)))
  | .checkNumPos =>
    peek (.inl .numStk) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isSome)
      (goto (fun _ => .readUnary .k1))
      (goto (fun _ => .finish false 0))
  | .parseRulesTag c =>
    pop (.inl c.src) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some false)
      (goto (fun _ => c.next))
      (branch (fun v => v.b1 == some true)
        (goto (fun _ => .parseRulesNat c 0))
        (goto (fun _ => .finish false 0)))
  | .parseRulesNat c f =>
    pop (.inl c.src) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some true)
      (push (.inr c.dst) (fun _ => some true) <|
        goto (fun _ => .parseRulesNat c f))
      (branch (fun v => v.b1 == some false)
        (push (.inr c.dst) (fun _ => some false) <|
          match f with
          | ⟨0, _⟩ => goto (fun _ => .parseRulesNat c 1)
          | ⟨1, _⟩ => goto (fun _ => .parseRulesOp c)
          | ⟨2, _⟩ => goto (fun _ => .parseRulesNat c 3)
          | ⟨3, _⟩ => push (.inr c.dst) (fun _ => none) <| goto (fun _ => .parseRulesTag c))
        (goto (fun _ => .finish false 0)))
  | .parseRulesOp c =>
    pop (.inl c.src) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isSome)
      (pop (.inl c.src) (fun v o => { v with b2 := o }) <|
        branch (fun v => v.b2.isSome)
          (push (.inr c.dst) (fun v => some (v.b1.getD false)) <|
            push (.inr c.dst) (fun v => some (v.b2.getD false)) <|
            goto (fun _ => .parseRulesNat c 2))
          (goto (fun _ => .finish false 0)))
      (goto (fun _ => .finish false 0))
  | .parseW =>
    pop (.inl .inp) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some false)
      (goto (fun _ => .parseRulesTag .certTrace))
      (branch (fun v => v.b1 == some true)
        (pop (.inl .inp) (fun v o => { v with b2 := o }) <|
          branch (fun v => v.b2.isSome)
            (push (.inl .wRev) (fun v => v.b2.getD false) <|
              goto (fun _ => .parseW))
            (goto (fun _ => .finish false 0)))
        (goto (fun _ => .finish false 0)))
  | .checkCertEnd =>
    peek (.inl .inp) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isNone)
      (goto (fun _ => .moveOpt .traceTmpToTraceInit))
      (goto (fun _ => .finish false 0))
  | .checkWLeX =>
    pop (.inl .wRev) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isNone)
      (goto (fun _ => .moveBool .tmp1ToXRev))
      (push (.inl .tmp2) (fun v => v.b1.getD false) <|
        pop (.inl .xRev) (fun v o => { v with b2 := o }) <|
        branch (fun v => v.b2.isNone)
          (goto (fun _ => .finish false 0))
          (push (.inl .tmp1) (fun v => v.b2.getD false) <|
            goto (fun _ => .checkWLeX)))
  | .initSimW =>
    pop (.inl .wRev) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some false)
      (push (.inl .simStk) (fun _ => false) <|
        goto (fun _ => .initSimW))
      (branch (fun v => v.b1 == some true)
        (push (.inl .simStk) (fun _ => false) <|
          push (.inl .simStk) (fun _ => true) <|
          goto (fun _ => .initSimW))
        (push (.inl .simStk) (fun _ => false) <|
          goto (fun _ => .initSimX)))
  | .initSimX =>
    pop (.inl .xRev) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1 == some false)
      (push (.inl .simStk) (fun _ => false) <|
        push (.inl .simStk) (fun _ => false) <|
        push (.inl .simStk) (fun _ => true) <|
        goto (fun _ => .initSimX))
      (branch (fun v => v.b1 == some true)
        (push (.inl .simStk) (fun _ => false) <|
          push (.inl .simStk) (fun _ => true) <|
          push (.inl .simStk) (fun _ => false) <|
          push (.inl .simStk) (fun _ => true) <|
          goto (fun _ => .initSimX))
        (push (.inl .curSt) (fun _ => true) <|
          goto (fun _ => .chainTag)))
  | .chainTag =>
    peek (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isNone)
      (peek (.inl .curSt) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1.isNone)
          (goto (fun _ => .moveOpt .traceTmpToTraceChain))
          (goto (fun _ => .finish false 0)))
      (goto (fun _ => .chainCmpSt))
  | .chainCmpSt =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <|
        pop (.inl .curSt) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1.isSome)
          (goto (fun _ => .chainCmpSt))
          (goto (fun _ => .finish false 0)))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <|
          peek (.inl .curSt) (fun v o => { v with b1 := o }) <|
          branch (fun v => v.b1.isNone)
            (goto (fun _ => .chainSkipK))
            (goto (fun _ => .finish false 0)))
        (goto (fun _ => .finish false 0)))
  | .chainSkipK =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <| goto (fun _ => .chainSkipK))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <| goto (fun _ => .chainSkipOp))
        (goto (fun _ => .finish false 0)))
  | .chainSkipOp =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isSome)
      (push (.inr .traceTmp) (fun v => v.o1.getD none) <|
        pop (.inr .trace) (fun v o => { v with o1 := o }) <|
        branch (fun v => v.o1.isSome)
          (push (.inr .traceTmp) (fun v => v.o1.getD none) <|
            goto (fun _ => .chainSkipSym))
          (goto (fun _ => .finish false 0)))
      (goto (fun _ => .finish false 0))
  | .chainSkipSym =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <| goto (fun _ => .chainSkipSym))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <| goto (fun _ => .chainReadNextSt))
        (goto (fun _ => .finish false 0)))
  | .chainReadNextSt =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <|
        push (.inl .curSt) (fun _ => true) <|
        goto (fun _ => .chainReadNextSt))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <|
          pop (.inr .trace) (fun v o => { v with o1 := o }) <|
          branch (fun v => v.o1 == some none)
            (push (.inr .traceTmp) (fun _ => none) <| goto (fun _ => .chainTag))
            (goto (fun _ => .finish false 0)))
        (goto (fun _ => .finish false 0)))
  | .memStart =>
    peek (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isNone)
      (goto (fun _ => .moveOpt .traceTmpToTraceMem))
      (goto (fun _ => .memCopyRule))
  | .memCopyRule =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some none)
      (push (.inr .traceTmp) (fun _ => none) <|
        goto (fun _ => .moveBool .tmp1ToCurSt))
      (branch (fun v => v.o1.isSome)
        (push (.inr .traceTmp) (fun v => v.o1.getD none) <|
          push (.inl .tmp1) (fun v => (v.o1.getD none).getD false) <|
          goto (fun _ => .memCopyRule))
        (goto (fun _ => .finish false 0)))
  | .memCmpRule =>
    pop (.inr .rules) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isNone)
      (goto (fun _ => .finish false 0))
      (push (.inr .rulesTmp) (fun v => v.o1.getD none) <|
        pop (.inl .curSt) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1.isNone)
          (branch (fun v => v.o1 == some none)
            (goto (fun _ => .drainTmp1Match))
            (goto (fun _ => .memSkipRule)))
          (push (.inl .tmp1) (fun v => v.b1.getD false) <|
            branch (fun v => v.o1 == some none)
              (goto (fun _ => .memDrainCur))
              (branch (fun v => v.o1 == some v.b1)
                (goto (fun _ => .memCmpRule))
                (goto (fun _ => .memSkipRule)))))
  | .memSkipRule =>
    pop (.inr .rules) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some none)
      (push (.inr .rulesTmp) (fun _ => none) <| goto (fun _ => .memDrainCur))
      (branch (fun v => v.o1.isSome)
        (push (.inr .rulesTmp) (fun v => v.o1.getD none) <| goto (fun _ => .memSkipRule))
        (goto (fun _ => .finish false 0)))
  | .memDrainCur =>
    pop (.inl .curSt) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isSome)
      (push (.inl .tmp1) (fun v => v.b1.getD false) <| goto (fun _ => .memDrainCur))
      (goto (fun _ => .moveBool .tmp1ToCurSt))
  | .drainTmp1Match =>
    pop (.inl .tmp1) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isSome)
      (goto (fun _ => .drainTmp1Match))
      (goto (fun _ => .moveOpt .rulesTmpToRulesMatch))
  | .simStart =>
    peek (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isNone)
      (goto (fun _ => .moveOpt .traceTmpToTraceSim))
      (goto (fun _ => .simSkipSt))
  | .simSkipSt =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <| goto (fun _ => .simSkipSt))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <| goto (fun _ => .simCmpK))
        (goto (fun _ => .finish false 0)))
  | .simCmpK =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <|
        pop (.inl .kIdxStk) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1.isSome)
          (push (.inl .tmp1) (fun _ => true) <| goto (fun _ => .simCmpK))
          (load (fun v => { v with flag := false }) <| goto (fun _ => .simDrainK)))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <|
          peek (.inl .kIdxStk) (fun v o => { v with b1 := o }) <|
          load (fun v => { v with flag := v.b1.isNone }) <|
          goto (fun _ => .moveBool .tmp1ToKIdxSim))
        (goto (fun _ => .finish false 0)))
  | .simDrainK =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <| goto (fun _ => .simDrainK))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <| goto (fun _ => .moveBool .tmp1ToKIdxSim))
        (goto (fun _ => .finish false 0)))
  | .simReadOp =>
    pop (.inr .trace) (fun v o => { v with o1 := o, b1 := o.join }) <|
    branch (fun v => v.o1.isSome)
      (push (.inr .traceTmp) (fun v => v.o1.getD none) <|
        pop (.inr .trace) (fun v o => { v with o1 := o, b2 := o.join }) <|
        branch (fun v => v.o1.isSome)
          (push (.inr .traceTmp) (fun v => v.o1.getD none) <|
            branch (fun v => !v.flag)
              (goto (fun _ => .simSkipRest))
              (branch (fun v => v.b1 == some false && v.b2 == some false)
                (goto (fun _ => .simSkipRest))
                (branch (fun v => v.b1 == some false && v.b2 == some true)
                  (push (.inl .simStk) (fun _ => false) <| goto (fun _ => .simPush))
                  (branch (fun v => v.b1 == some true && v.b2 == some false)
                    (goto (fun _ => .simPop))
                    (branch (fun v => v.b1 == some true && v.b2 == some true)
                      (peek (.inl .simStk) (fun v o => { v with b1 := o }) <|
                        branch (fun v => v.b1.isNone)
                          (goto (fun _ => .simSkipRest))
                          (goto (fun _ => .finish false 0)))
                      (goto (fun _ => .finish false 0)))))))
          (goto (fun _ => .finish false 0)))
      (goto (fun _ => .finish false 0))
  | .simPush =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <|
        push (.inl .simStk) (fun _ => true) <|
        goto (fun _ => .simPush))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <| goto (fun _ => .simSkipRest))
        (goto (fun _ => .finish false 0)))
  | .simPop =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some (some true))
      (push (.inr .traceTmp) (fun _ => some true) <|
        pop (.inl .simStk) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1 == some true)
          (goto (fun _ => .simPop))
          (goto (fun _ => .finish false 0)))
      (branch (fun v => v.o1 == some (some false))
        (push (.inr .traceTmp) (fun _ => some false) <|
          pop (.inl .simStk) (fun v o => { v with b1 := o }) <|
          branch (fun v => v.b1 == some false)
            (goto (fun _ => .simSkipRest))
            (goto (fun _ => .finish false 0)))
        (goto (fun _ => .finish false 0)))
  | .simSkipRest =>
    pop (.inr .trace) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1 == some none)
      (push (.inr .traceTmp) (fun _ => none) <| goto (fun _ => .simStart))
      (branch (fun v => v.o1.isSome)
        (push (.inr .traceTmp) (fun v => v.o1.getD none) <| goto (fun _ => .simSkipRest))
        (goto (fun _ => .finish false 0)))
  | .checkFinalK1 =>
    pop (.inl .kIdxStk) (fun v o => { v with b1 := o }) <|
    pop (.inl .k1Stk) (fun v o => { v with b2 := o }) <|
    branch (fun v => v.b1.isSome && v.b2.isSome)
      (push (.inl .tmp1) (fun _ => true) <|
        push (.inl .tmp2) (fun _ => true) <|
        goto (fun _ => .checkFinalK1))
      (branch (fun v => v.b1.isNone && v.b2.isNone)
        (load (fun v => { v with flag := true }) <| goto (fun _ => .moveBool .tmp1ToKIdxFinal))
        (branch (fun v => v.b1.isSome)
          (push (.inl .tmp1) (fun _ => true) <|
            load (fun v => { v with flag := false }) <|
            goto (fun _ => .moveBool .tmp1ToKIdxFinal))
          (push (.inl .tmp2) (fun _ => true) <|
            load (fun v => { v with flag := false }) <|
            goto (fun _ => .moveBool .tmp1ToKIdxFinal))))
  | .checkFinalSim =>
    branch (fun v => !v.flag)
      (peek (.inl .simStk) (fun v o => { v with b1 := o }) <|
        branch (fun v => v.b1.isNone)
          (goto (fun _ => .nextStack))
          (goto (fun _ => .finish false 0)))
      (pop (.inl .outSymStk) (fun v o => { v with b1 := o }) <|
        pop (.inl .simStk) (fun v o => { v with b2 := o }) <|
        branch (fun v => v.b1.isSome && v.b2 == some true)
          (push (.inl .tmp1) (fun _ => true) <| goto (fun _ => .checkFinalSim))
          (branch (fun v => v.b1.isNone && v.b2 == some false)
            (peek (.inl .simStk) (fun v o => { v with b1 := o }) <|
              branch (fun v => v.b1.isNone)
                (goto (fun _ => .moveBool .tmp1ToOutSym))
                (goto (fun _ => .finish false 0)))
            (goto (fun _ => .finish false 0))))
  | .nextStack =>
    pop (.inl .numStk) (fun v o => { v with b1 := o }) <|
    peek (.inl .numStk) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isNone)
      (goto (fun _ => .finish true 0))
      (push (.inl .kIdxStk) (fun _ => true) <| goto (fun _ => .simStart))
  | .moveBool c =>
    pop (.inl c.src) (fun v o => { v with b1 := o }) <|
    branch (fun v => v.b1.isSome)
      (push (.inl c.dst) (fun v => v.b1.getD false) <| goto (fun _ => .moveBool c))
      (goto (fun _ => c.next))
  | .moveOpt c =>
    pop (.inr c.src) (fun v o => { v with o1 := o }) <|
    branch (fun v => v.o1.isSome)
      (push (.inr c.dst) (fun v => v.o1.getD none) <| goto (fun _ => .moveOpt c))
      (goto (fun _ => c.next))
  | .finish res i =>
    if h : i.val < 16 then
      let k := vkEquivFin.symm ⟨i.val, h⟩
      pop k (fun v o => { v with b1 := if o.isSome then some true else none }) <|
      branch (fun v => v.b1.isSome)
        (goto (fun _ => .finish res i))
        (goto (fun _ => .finish res ⟨i.val + 1, by omega⟩))
    else
      push (.inl .inp) (fun _ => res) <|
      load (fun _ => {}) <|
      halt

abbrev vTM : FinTM2 where
  K := VK
  k₀ := .inl .inp
  k₁ := .inl .inp
  Γ := VΓ
  Λ := VLabel
  main := .splitU
  σ := Vσ
  initialState := {}
  m := vStmt

@[simp] lemma update_inl_inr (S : ∀ k : VK, List (VΓ k)) (a : BoolK) (b : OptK) (l : List Bool) :
    Function.update S (.inl a) l (.inr b) = S (.inr b) :=
  Function.update_of_ne (by intro h; cases h) _ _

@[simp] lemma update_inr_inl (S : ∀ k : VK, List (VΓ k)) (a : OptK) (b : BoolK)
    (l : List (Option Bool)) :
    Function.update S (.inr a) l (.inl b) = S (.inl b) :=
  Function.update_of_ne (by intro h; cases h) _ _

@[simp] lemma update_inl_inl_of_ne (S : ∀ k : VK, List (VΓ k)) {a b : BoolK} (h : b ≠ a)
    (l : List Bool) :
    Function.update S (.inl a) l (.inl b) = S (.inl b) :=
  Function.update_of_ne (fun heq => h (Sum.inl.inj heq)) _ _

@[simp] lemma update_inr_inr_of_ne (S : ∀ k : VK, List (VΓ k)) {a b : OptK} (h : b ≠ a)
    (l : List (Option Bool)) :
    Function.update S (.inr a) l (.inr b) = S (.inr b) :=
  Function.update_of_ne (fun heq => h (Sum.inr.inj heq)) _ _

/-! ### Helper Infrastructure: `totalSize`, `HaltsWith`, and Subroutine Lemmas -/

def totalSize (S : ∀ k : VK, List (VΓ k)) : ℕ :=
  ∑ k : VK, (S k).length

lemma totalSize_update (S : ∀ k : VK, List (VΓ k)) (k : VK) (l : List (VΓ k)) :
    totalSize (Function.update S k l) + (S k).length = totalSize S + l.length := by
  unfold totalSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [← Finset.add_sum_erase _ (fun j => (S j).length) (Finset.mem_univ k)]
  have hsum : ∑ x ∈ Finset.univ.erase k, (Function.update S k l x).length =
      ∑ x ∈ Finset.univ.erase k, (S x).length := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [Function.update_self, hsum]
  omega

lemma totalSize_initList (s : List Bool) :
    totalSize (initList vTM s).stk = s.length := by
  unfold totalSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((.inl .inp : VK)))]
  have hrest : ∑ x ∈ Finset.univ.erase (.inl .inp : VK), ((initList vTM s).stk x).length = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ (.inl .inp : VK) := Finset.ne_of_mem_erase hx
    simp [initList, hne]
  rw [hrest, Nat.add_zero]
  simp [initList]

def HaltsWith (res : Bool) (bound : ℕ) (cfg : vTM.Cfg) : Prop :=
  ∃ t ≤ bound, (flip bind vTM.step)^[t] (some cfg) = some (haltList vTM [res])

lemma HaltsWith.mono {res : Bool} {b₁ b₂ : ℕ} {cfg : vTM.Cfg}
    (h : HaltsWith res b₁ cfg) (hle : b₁ ≤ b₂) : HaltsWith res b₂ cfg := by
  rcases h with ⟨t, ht, hev⟩
  exact ⟨t, le_trans ht hle, hev⟩

lemma HaltsWith.trans {res : Bool} {t₁ b₂ : ℕ} {cfg₁ cfg₂ : vTM.Cfg}
    (h1 : (flip bind vTM.step)^[t₁] (some cfg₁) = some cfg₂)
    (h2 : HaltsWith res b₂ cfg₂) : HaltsWith res (t₁ + b₂) cfg₁ := by
  rcases h2 with ⟨t₂, ht₂, hev⟩
  exact ⟨t₁ + t₂, Nat.add_le_add_left ht₂ t₁, iterate_trans h1 hev⟩

lemma HaltsWith.of_step {res : Bool} {b : ℕ} {cfg₁ cfg₂ : vTM.Cfg}
    (h1 : vTM.step cfg₁ = some cfg₂) (h2 : HaltsWith res b cfg₂) :
    HaltsWith res (b + 1) cfg₁ := by
  rcases h2 with ⟨t, ht, hev⟩
  exact ⟨t + 1, Nat.add_le_add_right ht 1, iterate_succ_of_step h1 hev⟩

lemma run_finish_drain (res : Bool) (i : Fin 17) (hi : i.val < 16)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k)) :
    let k := vkEquivFin.symm ⟨i.val, hi⟩
    ∃ v' : Vσ,
      (flip bind vTM.step)^[(S k).length + 1] (some ⟨some (.finish res i), v, S⟩) =
        some ⟨some (.finish res ⟨i.val + 1, by omega⟩), v', Function.update S k []⟩ := by
  intro k
  generalize hl : S k = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with b1 := none }, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.finish res i)) v S) = _
    simp only [vStmt, hi, dite_true, TM2.stepAux]
    have hsk : S (vkEquivFin.symm ⟨i.val, hi⟩) = [] := hl
    rw [hsk]
    simp [k]
    rfl
  | cons a rest ih =>
    have hstep : vTM.step ⟨some (.finish res i), v, S⟩ =
        some ⟨some (.finish res i), { v with b1 := some true }, Function.update S k rest⟩ := by
      change some (TM2.stepAux (vStmt (.finish res i)) v S) = _
      simp only [vStmt, hi, dite_true, TM2.stepAux]
      have hsk : S (vkEquivFin.symm ⟨i.val, hi⟩) = a :: rest := hl
      rw [hsk]
      simp [k]
      rfl
    obtain ⟨v', hrest⟩ := ih { v with b1 := some true } (Function.update S k rest)
      (by simp)
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans ?_
    congr 1; congr 1
    funext j; by_cases hj : j = k <;> simp [hj]

lemma run_finish_aux (res : Bool) :
    ∀ (rem : ℕ) (i : Fin 17), i.val + rem = 16 →
      ∀ (v : Vσ) (S : ∀ k : VK, List (VΓ k)),
        (∀ j : Fin 16, j.val < i.val → S (vkEquivFin.symm j) = []) →
        HaltsWith res ((∑ j : Fin 16, if i.val ≤ j.val then (S (vkEquivFin.symm j)).length else 0) +
            rem + 1)
          ⟨some (.finish res i), v, S⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro i hi v S hempty
    have hi16 : i.val = 16 := by omega
    refine ⟨1, by omega, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.finish res i)) v S) = some (haltList vTM [res])
    have hnot : ¬ i.val < 16 := by omega
    simp only [vStmt, hnot, dite_false, TM2.stepAux]
    congr 1
    simp only [haltList]
    congr 1
    funext k
    have hk_eq : vkEquivFin.symm (vkEquivFin k) = k := vkEquivFin.symm_apply_apply k
    have hke : S k = [] := by
      have h := hempty (vkEquivFin k) (by omega)
      rw [← hk_eq]
      exact h
    by_cases hk : k = .inl .inp
    · subst hk
      rw [Function.update_self, dif_pos rfl, hke]
      simp
    · rw [Function.update_of_ne hk, dif_neg hk, hke]
  | succ rem ih =>
    intro i hi v S hempty
    have hi16 : i.val < 16 := by omega
    let k := vkEquivFin.symm ⟨i.val, hi16⟩
    obtain ⟨v', hdrain⟩ := run_finish_drain res i hi16 v S
    let i' : Fin 17 := ⟨i.val + 1, by omega⟩
    let S' := Function.update S k []
    have hempty' : ∀ j : Fin 16, j.val < i'.val → S' (vkEquivFin.symm j) = [] := by
      intro j hj
      dsimp only [i'] at hj
      by_cases hji : j.val = i.val
      · have hjeq : j = ⟨i.val, hi16⟩ := Fin.ext hji
        subst hjeq
        simp [S', k]
      · have hlt : j.val < i.val := by omega
        have hne : vkEquivFin.symm j ≠ k := by
          intro heq
          have := vkEquivFin.symm.injective heq
          exact hji (congrArg Fin.val this)
        simp [S', Function.update_of_ne hne, hempty j hlt]
    have hnext := ih i' (by simp [i']; omega) v' S' hempty'
    have hcomb := HaltsWith.trans hdrain hnext
    refine HaltsWith.mono hcomb ?_
    have hsum_eq :
        (∑ j : Fin 16, if i'.val ≤ j.val then (S' (vkEquivFin.symm j)).length else 0) +
          (S k).length =
        ∑ j : Fin 16, if i.val ≤ j.val then (S (vkEquivFin.symm j)).length else 0 := by
      have hmem : (⟨i.val, hi16⟩ : Fin 16) ∈ (Finset.univ : Finset (Fin 16)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
      have h1 : (if i'.val ≤ i.val then (S' k).length else 0) = 0 := by simp [i']
      have h2 : (if i.val ≤ i.val then (S k).length else 0) = (S k).length := by simp
      dsimp only [k] at h1 h2 ⊢
      rw [h1, h2, Nat.zero_add]
      have hrest :
          ∑ j ∈ Finset.univ.erase ⟨i.val, hi16⟩,
            (if i'.val ≤ j.val then (S' (vkEquivFin.symm j)).length else 0) =
          ∑ j ∈ Finset.univ.erase ⟨i.val, hi16⟩,
            (if i.val ≤ j.val then (S (vkEquivFin.symm j)).length else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne_fin : j ≠ ⟨i.val, hi16⟩ := Finset.ne_of_mem_erase hj
        have hne_val : j.val ≠ i.val := fun h => hne_fin (Fin.ext h)
        have hne_k : vkEquivFin.symm j ≠ k := fun h => hne_fin (vkEquivFin.symm.injective h)
        have hiff : i'.val ≤ j.val ↔ i.val ≤ j.val := by simp [i']; omega
        simp [S', Function.update_of_ne hne_k, hiff]
      rw [hrest]
      omega
    dsimp only [k] at hsum_eq
    omega

lemma HaltsWith.of_finish (res : Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k)) :
    HaltsWith res (totalSize S + 17) ⟨some (.finish res 0), v, S⟩ := by
  have h := run_finish_aux res 16 0 (by simp) v S (fun j hj => by omega)
  refine HaltsWith.mono h ?_
  have hsum : (∑ j : Fin 16, if (0 : Fin 17).val ≤ j.val then (S (vkEquivFin.symm j)).length else 0) =
      totalSize S := by
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, totalSize]
    exact Fintype.sum_equiv vkEquivFin.symm (fun j => (S (vkEquivFin.symm j)).length)
      (fun k => (S k).length) (fun _ => rfl)
  rw [hsum]

lemma run_moveBool (c : MoveBoolCall) (v : Vσ) (S : ∀ k : VK, List (VΓ k)) :
    ∃ v' : Vσ, v'.flag = v.flag ∧
      (flip bind vTM.step)^[(S (.inl c.src)).length + 1]
        (some ⟨some (.moveBool c), v, S⟩) =
      some ⟨some c.next, v',
        Function.update (Function.update S (.inl c.src) [])
          (.inl c.dst) ((S (.inl c.src)).reverse ++ S (.inl c.dst))⟩ := by
  have hne : (.inl c.src : VK) ≠ .inl c.dst := fun h => c.src_ne_dst (Sum.inl.inj h)
  generalize hl : S (.inl c.src) = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with b1 := none }, rfl, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.moveBool c)) v S) = _
    simp only [vStmt, TM2.stepAux, hl, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append]
    congr 1
    congr 1
    funext k
    by_cases h1 : k = .inl c.dst
    · subst h1; simp [Function.update_of_ne hne.symm]
    · by_cases h2 : k = .inl c.src
      · subst h2; simp [Function.update_of_ne hne]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons a rest ih =>
    let S₁ := Function.update (Function.update S (.inl c.src) rest)
      (.inl c.dst) (a :: S (.inl c.dst))
    have hstep : vTM.step ⟨some (.moveBool c), v, S⟩ =
        some ⟨some (.moveBool c), { v with b1 := some a }, S₁⟩ := by
      change some (TM2.stepAux (vStmt (.moveBool c)) v S) = _
      simp only [vStmt, TM2.stepAux, hl, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, Function.update_of_ne hne.symm]
      rfl
    have hS₁_src : S₁ (.inl c.src) = rest := by
      simp [S₁, Function.update_of_ne hne]
    obtain ⟨v', hflag, hrest⟩ := ih { v with b1 := some a } S₁ hS₁_src
    refine ⟨v', hflag, ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans ?_; congr 1; congr 1
    funext k
    by_cases h1 : k = .inl c.dst
    · subst h1
      simp only [S₁, Function.update_self, 
        List.reverse_cons, List.append_assoc, List.singleton_append]
    · by_cases h2 : k = .inl c.src
      · subst h2; simp [S₁, Function.update_of_ne hne]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_moveOpt (c : MoveOptCall) (v : Vσ) (S : ∀ k : VK, List (VΓ k)) :
    ∃ v' : Vσ, v'.flag = v.flag ∧
      (flip bind vTM.step)^[(S (.inr c.src)).length + 1]
        (some ⟨some (.moveOpt c), v, S⟩) =
      some ⟨some c.next, v',
        Function.update (Function.update S (.inr c.src) [])
          (.inr c.dst) ((S (.inr c.src)).reverse ++ S (.inr c.dst))⟩ := by
  have hne : (.inr c.src : VK) ≠ .inr c.dst := fun h => c.src_ne_dst (Sum.inr.inj h)
  generalize hl : S (.inr c.src) = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with o1 := none }, rfl, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.moveOpt c)) v S) = _
    simp only [vStmt, TM2.stepAux, hl, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append]
    congr 1
    congr 1
    funext k
    by_cases h1 : k = .inr c.dst
    · subst h1; simp [Function.update_of_ne hne.symm]
    · by_cases h2 : k = .inr c.src
      · subst h2; simp [Function.update_of_ne hne]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons a rest ih =>
    let S₁ := Function.update (Function.update S (.inr c.src) rest)
      (.inr c.dst) (a :: S (.inr c.dst))
    have hstep : vTM.step ⟨some (.moveOpt c), v, S⟩ =
        some ⟨some (.moveOpt c), { v with o1 := some a }, S₁⟩ := by
      change some (TM2.stepAux (vStmt (.moveOpt c)) v S) = _
      simp only [vStmt, TM2.stepAux, hl, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, Function.update_of_ne hne.symm]
      rfl
    have hS₁_src : S₁ (.inr c.src) = rest := by
      simp [S₁, Function.update_of_ne hne]
    obtain ⟨v', hflag, hrest⟩ := ih { v with o1 := some a } S₁ hS₁_src
    refine ⟨v', hflag, ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans ?_; congr 1; congr 1
    funext k
    by_cases h1 : k = .inr c.dst
    · subst h1
      simp only [S₁, Function.update_self, 
        List.reverse_cons, List.append_assoc, List.singleton_append]
    · by_cases h2 : k = .inr c.src
      · subst h2; simp [S₁, Function.update_of_ne hne]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

/-! ### Phase 0, Phase 1, Phase 2 Lemmas -/

def encodeRulesOpt : List Rule → List (Option Bool)
  | [] => []
  | r :: rs => (encodeRule r).map some ++ [none] ++ encodeRulesOpt rs

lemma length_encodeRulesOpt (rs : List Rule) :
    (encodeRulesOpt rs).length ≤ (encodeRules rs).length := by
  induction rs with
  | nil => simp [encodeRulesOpt, encodeRules]
  | cons r rs ih =>
    have h1 : (encodeRules (r :: rs)).length = 1 + (encodeRule r).length + (encodeRules rs).length := by
      simp [encodeRules]; omega
    have h2 : (encodeRulesOpt (r :: rs)).length = (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
      simp [encodeRulesOpt]; omega
    omega

lemma run_splitU (u cert rev : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hinp : S (.inl .inp) = encodeBitsWithEnd u ++ cert) (hrev : S (.inl .xRev) = rev) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[u.length + 1] (some ⟨some .splitU, v, S⟩) =
        some ⟨some (.moveBool .uRevToU), v',
          Function.update (Function.update S (.inl .inp) cert)
            (.inl .xRev) (u.reverse ++ rev)⟩ := by
  induction u generalizing rev v S with
  | nil =>
    refine ⟨{ v with b1 := some false }, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt .splitU) v S) = _
    simp only [vStmt, TM2.stepAux, hinp, encodeBitsWithEnd, List.cons_append, List.nil_append,
      List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true, List.reverse_nil]
    congr 1; congr 1; funext k
    by_cases h1 : k = .inl .xRev
    · subst h1; simp [hrev, Function.update_of_ne]
    · by_cases h2 : k = .inl .inp
      · subst h2; simp
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons b u ih =>
    let S₁ := Function.update (Function.update S (.inl .inp) (encodeBitsWithEnd u ++ cert))
      (.inl .xRev) (b :: rev)
    have hstep : vTM.step ⟨some .splitU, v, S⟩ =
        some ⟨some .splitU, { v with b1 := some true, b2 := some b }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .splitU) v S) = _
      simp only [vStmt, TM2.stepAux, hinp, encodeBitsWithEnd, List.cons_append,
        List.head?_cons, List.tail_cons, Function.update_self, Function.update_idem,
        Function.update_of_ne (show (.inl .xRev : VK) ≠ .inl .inp by decide), hrev]
      rfl
    have hS₁_inp : S₁ (.inl .inp) = encodeBitsWithEnd u ++ cert := by
      simp [S₁]
    have hS₁_rev : S₁ (.inl .xRev) = b :: rev := by
      simp [S₁]
    obtain ⟨v', hrest⟩ := ih (b :: rev) { v with b1 := some true, b2 := some b } S₁ hS₁_inp hS₁_rev
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans ?_; congr 1; congr 1
    funext k
    by_cases h1 : k = .inl .xRev
    · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = .inl .inp
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_readUnary_some (c : ReadUnaryCall) (n : ℕ) (rest : List Bool)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hu : S (.inl .uStk) = encodeNat n ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some (.readUnary c), v, S⟩) =
        some ⟨some c.next, v',
          match c.dst with
          | some d =>
            Function.update (Function.update S (.inl .uStk) rest)
              (.inl d) (List.replicate n true ++ S (.inl d))
          | none => Function.update S (.inl .uStk) rest⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with b1 := some false }, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
    simp only [vStmt, TM2.stepAux, hu, encodeNat, List.replicate_zero, List.nil_append,
      List.cons_append, List.head?_cons, List.tail_cons]
    cases hd : c.dst with
    | none => rfl
    | some d =>
      have hne : (.inl d : VK) ≠ .inl .uStk := by
        cases c <;> simp [ReadUnaryCall.dst] at hd <;> subst hd <;> decide
      simp only []
      have hbf : (some false == some true) = false := rfl
      have hbt : (some false == some false) = true := rfl
      simp only [hbf, hbt, Bool.cond_false, Bool.cond_true]
      congr 1; congr 1; funext k
      by_cases h1 : k = .inl d
      · subst h1; simp [Function.update_of_ne hne]
      · by_cases h2 : k = .inl .uStk
        · subst h2; simp [Function.update_of_ne h1]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | succ n ih =>
    have hu' : S (.inl .uStk) = true :: (encodeNat n ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using hu
    cases hd : c.dst with
    | none =>
      let S₁ := Function.update S (.inl .uStk) (encodeNat n ++ rest)
      have hstep : vTM.step ⟨some (.readUnary c), v, S⟩ =
          some ⟨some (.readUnary c), { v with b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
        simp only [vStmt, hd, TM2.stepAux, hu', List.head?_cons, List.tail_cons]
        rfl
      obtain ⟨v', hrest⟩ := ih { v with b1 := some true } S₁ (by simp [S₁])
      simp only [hd] at hrest
      refine ⟨v', ?_⟩
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans ?_; congr 1; congr 1
      simp only []
      funext k; by_cases hk : k = .inl .uStk <;> simp [S₁, hk]
    | some d =>
      have hne : (.inl d : VK) ≠ .inl .uStk := by
        cases c <;> simp [ReadUnaryCall.dst] at hd <;> subst hd <;> decide
      let S₁ := Function.update (Function.update S (.inl .uStk) (encodeNat n ++ rest))
        (.inl d) (true :: S (.inl d))
      have hstep : vTM.step ⟨some (.readUnary c), v, S⟩ =
          some ⟨some (.readUnary c), { v with b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
        simp only [vStmt, hd, TM2.stepAux, hu', List.head?_cons, List.tail_cons,
          Function.update_of_ne hne]
        rfl
      have hS₁_u : S₁ (.inl .uStk) = encodeNat n ++ rest := by
        simp [S₁, Function.update_of_ne hne.symm]
      obtain ⟨v', hrest⟩ := ih { v with b1 := some true } S₁ hS₁_u
      simp only [hd] at hrest
      refine ⟨v', ?_⟩
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans ?_; congr 1; congr 1
      funext k
      by_cases h1 : k = .inl d
      · subst h1
        simp only [S₁, Function.update_self, List.replicate_succ,
          List.cons_append]
        have : List.replicate n true ++ true :: S (.inl d) =
            true :: (List.replicate n true ++ S (.inl d)) := by
          clear * -; induction n with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, ih]
        rw [this]
      · by_cases h2 : k = .inl .uStk
        · subst h2; simp [S₁, Function.update_of_ne hne.symm]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_readUnary_none (c : ReadUnaryCall) (s : List Bool)
    (hnone : parseNat s = none) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hu : S (.inl .uStk) = s) :
    HaltsWith false (s.length + totalSize S + 18) ⟨some (.readUnary c), v, S⟩ := by
  induction s generalizing v S with
  | nil =>
    have hstep : vTM.step ⟨some (.readUnary c), v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := none }, Function.update S (.inl .uStk) []⟩ := by
      change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
      simp only [vStmt, TM2.stepAux, hu, List.head?_nil, List.tail_nil]
      rfl
    have hfin := HaltsWith.of_finish false { v with b1 := none } (Function.update S (.inl .uStk) [])
    have hts : totalSize (Function.update S (.inl .uStk) []) = totalSize S := by
      have := totalSize_update S (.inl .uStk) []
      simp [hu] at this; omega
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by simp)
  | cons b rest ih =>
    cases b with
    | false => simp [parseNat] at hnone
    | true =>
      have hnone' : parseNat rest = none := by
        simp only [parseNat, Option.map_eq_none_iff] at hnone
        exact hnone
      cases hd : c.dst with
      | none =>
        let S₁ := Function.update S (.inl .uStk) rest
        have hstep : vTM.step ⟨some (.readUnary c), v, S⟩ =
            some ⟨some (.readUnary c), { v with b1 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
          simp only [vStmt, hd, TM2.stepAux, hu, List.head?_cons, List.tail_cons]
          rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          dsimp only [S₁]
          have := totalSize_update S (.inl .uStk) rest
          simp [hu] at this; omega
        have hnext := ih hnone' { v with b1 := some true } S₁ (by simp [S₁])
        exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by simp; omega)
      | some d =>
        have hne : (.inl d : VK) ≠ .inl .uStk := by
          cases c <;> simp [ReadUnaryCall.dst] at hd <;> subst hd <;> decide
        let S₀ := Function.update S (.inl .uStk) rest
        let S₁ := Function.update S₀ (.inl d) (true :: S (.inl d))
        have hstep : vTM.step ⟨some (.readUnary c), v, S⟩ =
            some ⟨some (.readUnary c), { v with b1 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt (.readUnary c)) v S) = _
          simp only [vStmt, hd, TM2.stepAux, hu, List.head?_cons, List.tail_cons,
            Function.update_of_ne hne]
          rfl
        have hts : totalSize S₁ = totalSize S := by
          have h1 := totalSize_update S (.inl .uStk) rest
          have h2 := totalSize_update S₀ (.inl d) (true :: S (.inl d))
          have hS₀d : S₀ (.inl d) = S (.inl d) := Function.update_of_ne hne _ _
          rw [hS₀d] at h2
          change totalSize S₀ + (S (.inl .uStk)).length = totalSize S + rest.length at h1
          change totalSize S₁ + (S (.inl d)).length = totalSize S₀ + (true :: S (.inl d)).length at h2
          simp only [hu, List.length_cons] at h1 h2
          omega
        have hnext := ih hnone' { v with b1 := some true } S₁ (by simp [S₁, S₀, Function.update_of_ne hne.symm])
        exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by simp; omega)

lemma parseNat_some_eq {s rest : List Bool} {n : ℕ} (h : parseNat s = some (n, rest)) :
    s = encodeNat n ++ rest := by
  induction s generalizing n with
  | nil => simp [parseNat] at h
  | cons b s ih =>
    cases b with
    | false =>
      simp only [parseNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | true =>
      simp only [parseNat] at h
      cases hp : parseNat s with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have := ih hp
        simp [encodeNat, List.replicate_succ, this]

lemma parseOp_some_eq {s rest : List Bool} {op : Op} (h : parseOp s = some (op, rest)) :
    s = encodeOp op ++ rest := by
  rcases s with _ | ⟨b1, _ | ⟨b2, s⟩⟩ <;> try (simp [parseOp] at h)
  cases b1 <;> cases b2 <;>
    (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)

lemma parseRule_some_eq {s rest : List Bool} {r : Rule} (h : parseRule s = some (r, rest)) :
    s = encodeRule r ++ rest := by
  unfold parseRule at h
  cases h1 : parseNat s with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : parseNat p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      cases h3 : parseOp p2.2 with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3] at h
        cases h4 : parseNat p3.2 with
        | none => simp [h4] at h
        | some p4 =>
          simp only [h4] at h
          cases h5 : parseNat p4.2 with
          | none => simp [h5] at h
          | some p5 =>
            simp only [h5, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [parseNat_some_eq h1, parseNat_some_eq h2, parseOp_some_eq h3,
              parseNat_some_eq h4, parseNat_some_eq h5]
            simp [encodeRule, List.append_assoc]

lemma parseBitsWithEnd_some_eq {s w rest : List Bool} (h : parseBitsWithEnd s = some (w, rest)) :
    s = encodeBitsWithEnd w ++ rest := by
  induction w generalizing s with
  | nil =>
    cases s with
    | nil => simp [parseBitsWithEnd] at h
    | cons b s =>
      cases b with
      | false =>
        simp only [parseBitsWithEnd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; rfl
      | true =>
        cases s with
        | nil => simp [parseBitsWithEnd] at h
        | cons b2 s =>
          simp only [parseBitsWithEnd] at h
          cases hp : parseBitsWithEnd s with
          | none => simp [hp] at h
          | some p => simp [hp] at h
  | cons a w ih =>
    cases s with
    | nil => simp [parseBitsWithEnd] at h
    | cons b s =>
      cases b with
      | false => simp [parseBitsWithEnd] at h
      | true =>
        cases s with
        | nil => simp [parseBitsWithEnd] at h
        | cons b2 s =>
          simp only [parseBitsWithEnd] at h
          cases hp : parseBitsWithEnd s with
          | none => simp [hp] at h
          | some p =>
            simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
            have := ih hp
            simp [encodeBitsWithEnd, this]

def ParseRulesCall.natNext (c : ParseRulesCall) : Fin 4 → VLabel
  | ⟨0, _⟩ => .parseRulesNat c 1
  | ⟨1, _⟩ => .parseRulesOp c
  | ⟨2, _⟩ => .parseRulesNat c 3
  | ⟨3, _⟩ => .parseRulesTag c

lemma run_parseRulesNat_some (c : ParseRulesCall) (f : Fin 4) (n : ℕ) (rest : List Bool)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = encodeNat n ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some (.parseRulesNat c f), v, S⟩) =
        some ⟨some (c.natNext f), v',
          Function.update (Function.update S (.inl c.src) rest) (.inr c.dst)
            ((if f.val = 3 then [none] else []) ++
              ((encodeNat n).map some).reverse ++ S (.inr c.dst))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with b1 := some false }, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt (.parseRulesNat c f)) v S) = _
    simp only [vStmt, TM2.stepAux, hs, encodeNat, List.replicate_zero, List.nil_append,
      List.cons_append, List.head?_cons, List.tail_cons]
    fin_cases f <;> (simp [ParseRulesCall.natNext, TM2.stepAux, Function.update_idem]; rfl)
  | succ n ih =>
    have hs' : S (.inl c.src) = true :: (encodeNat n ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using hs
    let S₁ := Function.update (Function.update S (.inl c.src) (encodeNat n ++ rest))
      (.inr c.dst) (some true :: S (.inr c.dst))
    have hstep : vTM.step ⟨some (.parseRulesNat c f), v, S⟩ =
        some ⟨some (.parseRulesNat c f), { v with b1 := some true }, S₁⟩ := by
      change some (TM2.stepAux (vStmt (.parseRulesNat c f)) v S) = _
      simp only [vStmt, TM2.stepAux, hs', List.head?_cons, List.tail_cons]
      rfl
    obtain ⟨v', hrest⟩ := ih { v with b1 := some true } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans ?_; congr 1; congr 1
    funext k
    by_cases h1 : k = .inr c.dst
    · subst h1
      simp only [S₁, Function.update_self]
      have hrev : ((encodeNat (n + 1)).map some).reverse =
          ((encodeNat n).map some).reverse ++ [some true] := by
        simp [encodeNat, List.replicate_succ]
      rw [hrev]
      simp [List.append_assoc]
    · by_cases h2 : k = .inl c.src
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_parseRulesNat_none (c : ParseRulesCall) (f : Fin 4) (s : List Bool)
    (hnone : parseNat s = none) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = s) :
    HaltsWith false (s.length + totalSize S + 18) ⟨some (.parseRulesNat c f), v, S⟩ := by
  induction s generalizing v S with
  | nil =>
    have hstep : vTM.step ⟨some (.parseRulesNat c f), v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := none },
          Function.update S (.inl c.src) []⟩ := by
      change some (TM2.stepAux (vStmt (.parseRulesNat c f)) v S) = _
      simp only [vStmt, TM2.stepAux, hs, List.head?_nil, List.tail_nil]
      rfl
    have hfin := HaltsWith.of_finish false { v with b1 := none } (Function.update S (.inl c.src) [])
    have hts : totalSize (Function.update S (.inl c.src) []) = totalSize S := by
      have := totalSize_update S (.inl c.src) []; simp [hs] at this; omega
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by simp)
  | cons b rest ih =>
    cases b with
    | false => simp [parseNat] at hnone
    | true =>
      have hnone' : parseNat rest = none := by
        simp only [parseNat, Option.map_eq_none_iff] at hnone; exact hnone
      let S₀ := Function.update S (.inl c.src) rest
      let S₁ := Function.update S₀ (.inr c.dst) (some true :: S (.inr c.dst))
      have hstep : vTM.step ⟨some (.parseRulesNat c f), v, S⟩ =
          some ⟨some (.parseRulesNat c f), { v with b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt (.parseRulesNat c f)) v S) = _
        simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons]
        rfl
      have hts : totalSize S₁ = totalSize S := by
        have h1 := totalSize_update S (.inl c.src) rest
        have h2 := totalSize_update S₀ (.inr c.dst) (some true :: S (.inr c.dst))
        have hS₀d : S₀ (.inr c.dst) = S (.inr c.dst) := update_inl_inr S c.src c.dst rest
        rw [hS₀d] at h2
        change totalSize S₀ + (S (.inl c.src)).length = totalSize S + rest.length at h1
        change totalSize S₁ + (S (.inr c.dst)).length =
          totalSize S₀ + (some true :: S (.inr c.dst)).length at h2
        simp only [hs, List.length_cons] at h1 h2
        omega
      have hnext := ih hnone' { v with b1 := some true } S₁ (by simp [S₁, S₀])
      exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by simp; omega)

lemma run_parseRulesOp_some (c : ParseRulesCall) (op : Op) (rest : List Bool)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = encodeOp op ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[1] (some ⟨some (.parseRulesOp c), v, S⟩) =
        some ⟨some (.parseRulesNat c 2), v',
          Function.update (Function.update S (.inl c.src) rest) (.inr c.dst)
            (((encodeOp op).map some).reverse ++ S (.inr c.dst))⟩ := by
  cases op with
  | nop =>
    refine ⟨{ v with b1 := some false, b2 := some false }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
    simp [vStmt, TM2.stepAux, hs, encodeOp]
    rfl
  | push =>
    refine ⟨{ v with b1 := some false, b2 := some true }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
    simp [vStmt, TM2.stepAux, hs, encodeOp]
    rfl
  | pop =>
    refine ⟨{ v with b1 := some true, b2 := some false }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
    simp [vStmt, TM2.stepAux, hs, encodeOp]
    rfl
  | isEmpty =>
    refine ⟨{ v with b1 := some true, b2 := some true }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
    simp [vStmt, TM2.stepAux, hs, encodeOp]
    rfl

lemma run_parseRulesOp_none (c : ParseRulesCall) (s : List Bool)
    (hnone : parseOp s = none) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = s) :
    HaltsWith false (totalSize S + 18) ⟨some (.parseRulesOp c), v, S⟩ := by
  rcases s with _ | ⟨b1, _ | ⟨b2, rest⟩⟩
  · have hstep : vTM.step ⟨some (.parseRulesOp c), v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := none }, Function.update S (.inl c.src) []⟩ := by
      change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
      simp only [vStmt, TM2.stepAux, hs, List.head?_nil, List.tail_nil]; rfl
    have hts : totalSize (Function.update S (.inl c.src) []) = totalSize S := by
      have := totalSize_update S (.inl c.src) []; simp [hs] at this; omega
    have hfin := HaltsWith.of_finish false { v with b1 := none } (Function.update S (.inl c.src) [])
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  · have hstep : vTM.step ⟨some (.parseRulesOp c), v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := some b1, b2 := none },
          Function.update S (.inl c.src) []⟩ := by
      change some (TM2.stepAux (vStmt (.parseRulesOp c)) v S) = _
      simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons, List.head?_nil,
        List.tail_nil, Function.update_self, Function.update_idem]; rfl
    have hts : totalSize (Function.update S (.inl c.src) []) ≤ totalSize S := by
      have := totalSize_update S (.inl c.src) []; simp [hs] at this; omega
    have hfin := HaltsWith.of_finish false { v with b1 := some b1, b2 := none }
      (Function.update S (.inl c.src) [])
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  · cases b1 <;> cases b2 <;> simp [parseOp] at hnone

lemma run_parseRule_some (c : ParseRulesCall) (r : Rule) (rest : List Bool)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = encodeRule r ++ rest) :
    ∃ (t : ℕ) (v' : Vσ), t ≤ (encodeRule r).length ∧
      (flip bind vTM.step)^[t] (some ⟨some (.parseRulesNat c 0), v, S⟩) =
        some ⟨some (.parseRulesTag c), v',
          Function.update (Function.update S (.inl c.src) rest) (.inr c.dst)
            (((encodeRule r).map some ++ [none]).reverse ++ S (.inr c.dst))⟩ := by
  have hs0 : S (.inl c.src) = encodeNat r.st ++
      (encodeNat r.k ++ encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt ++ rest) := by
    simpa [encodeRule, List.append_assoc] using hs
  obtain ⟨v1, h1⟩ := run_parseRulesNat_some c 0 r.st
    (encodeNat r.k ++ encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt ++ rest) v S hs0
  let S1 := Function.update
    (Function.update S (.inl c.src)
      (encodeNat r.k ++ encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt ++ rest))
    (.inr c.dst)
    ((if (0 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat r.st).map some).reverse ++
      S (.inr c.dst))
  obtain ⟨v2, h2⟩ := run_parseRulesNat_some c 1 r.k
    (encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt ++ rest) v1 S1
    (by simp [S1, List.append_assoc])
  let S2 := Function.update
    (Function.update S1 (.inl c.src) (encodeOp r.op ++ encodeNat r.sym ++ encodeNat r.nextSt ++ rest))
    (.inr c.dst)
    ((if (1 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat r.k).map some).reverse ++
      S1 (.inr c.dst))
  obtain ⟨v3, h3⟩ := run_parseRulesOp_some c r.op
    (encodeNat r.sym ++ encodeNat r.nextSt ++ rest) v2 S2
    (by simp [S2, List.append_assoc])
  let S3 := Function.update
    (Function.update S2 (.inl c.src) (encodeNat r.sym ++ encodeNat r.nextSt ++ rest))
    (.inr c.dst) (((encodeOp r.op).map some).reverse ++ S2 (.inr c.dst))
  obtain ⟨v4, h4⟩ := run_parseRulesNat_some c 2 r.sym
    (encodeNat r.nextSt ++ rest) v3 S3 (by simp [S3, List.append_assoc])
  let S4 := Function.update
    (Function.update S3 (.inl c.src) (encodeNat r.nextSt ++ rest))
    (.inr c.dst)
    ((if (2 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat r.sym).map some).reverse ++
      S3 (.inr c.dst))
  obtain ⟨v5, h5⟩ := run_parseRulesNat_some c 3 r.nextSt rest v4 S4 (by simp [S4])
  have hcomb := iterate_trans (iterate_trans (iterate_trans (iterate_trans h1 h2) h3) h4) h5
  refine ⟨((((r.st + 1) + (r.k + 1)) + 1) + (r.sym + 1)) + (r.nextSt + 1), v5, ?_, ?_⟩
  · have hop : (encodeOp r.op).length = 2 := by cases r.op <;> rfl
    simp only [encodeRule, List.length_append, length_encodeNat, hop]
    omega
  · refine hcomb.trans ?_; congr 1; congr 1
    funext k
    by_cases hd : k = .inr c.dst
    · subst hd
      simp only [S4, S3, S2, S1, Function.update_self, encodeRule, List.map_append,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc, List.singleton_append, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte]
      rfl
    · by_cases hs' : k = .inl c.src
      · subst hs'; simp [S4, S3, S2, S1]
      · simp [S4, S3, S2, S1, Function.update_of_ne hd, Function.update_of_ne hs']

lemma totalSize_step_parseNat (c : ParseRulesCall) (S : ∀ k : VK, List (VΓ k))
    (n : ℕ) (s_rem : List Bool) (hs : S (.inl c.src) = encodeNat n ++ s_rem)
    (extra : List (Option Bool)) :
    totalSize (Function.update (Function.update S (.inl c.src) s_rem) (.inr c.dst)
      (extra ++ ((encodeNat n).map some).reverse ++ S (.inr c.dst))) =
      totalSize S + extra.length := by
  set S₀ := Function.update S (.inl c.src) s_rem
  have h1 := totalSize_update S (.inl c.src) s_rem
  have h2 := totalSize_update S₀ (.inr c.dst)
    (extra ++ ((encodeNat n).map some).reverse ++ S (.inr c.dst))
  have hS0d : S₀ (.inr c.dst) = S (.inr c.dst) := update_inl_inr S c.src c.dst s_rem
  rw [hS0d] at h2
  change totalSize S₀ + (S (.inl c.src)).length = totalSize S + s_rem.length at h1
  simp only [hs, List.length_append, length_encodeNat, List.length_reverse, List.length_map] at h1 h2
  omega

lemma run_parseRule_none (c : ParseRulesCall) (s : List Bool)
    (hnone : parseRule s = none) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hs : S (.inl c.src) = s) :
    HaltsWith false (s.length + totalSize S + 20) ⟨some (.parseRulesNat c 0), v, S⟩ := by
  unfold parseRule at hnone
  cases h1 : parseNat s with
  | none => exact HaltsWith.mono (run_parseRulesNat_none c 0 s h1 v S hs) (by omega)
  | some p1 =>
    rcases p1 with ⟨n1, s1⟩
    simp only [h1] at hnone
    have hs1 := parseNat_some_eq h1
    obtain ⟨v1, hr1⟩ := run_parseRulesNat_some c 0 n1 s1 v S (hs.trans hs1)
    let S1 := Function.update (Function.update S (.inl c.src) s1) (.inr c.dst)
      ((if (0 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat n1).map some).reverse ++
        S (.inr c.dst))
    have hts1 : totalSize S1 = totalSize S := by
      have := totalSize_step_parseNat c S n1 s1 (hs.trans hs1) []
      simpa [S1] using this
    cases h2 : parseNat s1 with
    | none =>
      have hn := run_parseRulesNat_none c 1 s1 h2 v1 S1 (by simp [S1])
      rw [hts1] at hn
      have hlen : s.length = n1 + 1 + s1.length := by rw [hs1, List.length_append, length_encodeNat]
      exact HaltsWith.mono (HaltsWith.trans hr1 hn) (by omega)
    | some p2 =>
      rcases p2 with ⟨n2, s2⟩
      simp only [h2] at hnone
      have hs2 := parseNat_some_eq h2
      obtain ⟨v2, hr2⟩ := run_parseRulesNat_some c 1 n2 s2 v1 S1 (by simp [S1, hs2])
      let S2 := Function.update (Function.update S1 (.inl c.src) s2) (.inr c.dst)
        ((if (1 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat n2).map some).reverse ++
          S1 (.inr c.dst))
      have hts2 : totalSize S2 = totalSize S := by
        have := totalSize_step_parseNat c S1 n2 s2 (by simp [S1, hs2]) []
        simpa [S2, hts1] using this
      cases h3 : parseOp s2 with
      | none =>
        have hn := run_parseRulesOp_none c s2 h3 v2 S2 (by simp [S2])
        rw [hts2] at hn
        have hlen : s.length = n1 + 1 + (n2 + 1 + s2.length) := by
          rw [hs1, hs2, List.length_append, List.length_append, length_encodeNat, length_encodeNat]
        exact HaltsWith.mono (HaltsWith.trans (iterate_trans hr1 hr2) hn) (by omega)
      | some p3 =>
        rcases p3 with ⟨op, s3⟩
        simp only [h3] at hnone
        have hs3 := parseOp_some_eq h3
        obtain ⟨v3, hr3⟩ := run_parseRulesOp_some c op s3 v2 S2 (by simp [S2, hs3])
        have hop_len : (encodeOp op).length = 2 := by cases op <;> rfl
        let S3 := Function.update (Function.update S2 (.inl c.src) s3) (.inr c.dst)
          (((encodeOp op).map some).reverse ++ S2 (.inr c.dst))
        have hts3 : totalSize S3 = totalSize S := by
          set S2₀ := Function.update S2 (.inl c.src) s3
          have ha := totalSize_update S2 (.inl c.src) s3
          have hb := totalSize_update S2₀ (.inr c.dst)
            (((encodeOp op).map some).reverse ++ S2 (.inr c.dst))
          have hS2d : S2₀ (.inr c.dst) = S2 (.inr c.dst) := update_inl_inr S2 c.src c.dst s3
          have hS2s : S2 (.inl c.src) = encodeOp op ++ s3 := by simp [S2, hs3]
          rw [hS2d] at hb
          change totalSize S2₀ + (S2 (.inl c.src)).length = totalSize S2 + s3.length at ha
          change totalSize S3 + (S2 (.inr c.dst)).length =
            totalSize S2₀ + (((encodeOp op).map some).reverse ++ S2 (.inr c.dst)).length at hb
          simp only [hS2s, List.length_append, hop_len, List.length_reverse, List.length_map] at ha hb
          omega
        cases h4 : parseNat s3 with
        | none =>
          have hn := run_parseRulesNat_none c 2 s3 h4 v3 S3 (by simp [S3])
          rw [hts3] at hn
          have hlen : s.length = n1 + 1 + (n2 + 1 + (2 + s3.length)) := by
            rw [hs1, hs2, hs3, List.length_append, List.length_append, List.length_append,
              length_encodeNat, length_encodeNat, hop_len]
          exact HaltsWith.mono (HaltsWith.trans (iterate_trans (iterate_trans hr1 hr2) hr3) hn)
            (by omega)
        | some p4 =>
          rcases p4 with ⟨n3, s4⟩
          simp only [h4] at hnone
          have hs4 := parseNat_some_eq h4
          obtain ⟨v4, hr4⟩ := run_parseRulesNat_some c 2 n3 s4 v3 S3 (by simp [S3, hs4])
          let S4 := Function.update (Function.update S3 (.inl c.src) s4) (.inr c.dst)
            ((if (2 : Fin 4).val = 3 then [none] else []) ++ ((encodeNat n3).map some).reverse ++
              S3 (.inr c.dst))
          have hts4 : totalSize S4 = totalSize S := by
            have := totalSize_step_parseNat c S3 n3 s4 (by simp [S3, hs4]) []
            simpa [S4, hts3] using this
          cases h5 : parseNat s4 with
          | none =>
            have hn := run_parseRulesNat_none c 3 s4 h5 v4 S4 (by simp [S4])
            rw [hts4] at hn
            have hlen : s.length = n1 + 1 + (n2 + 1 + (2 + (n3 + 1 + s4.length))) := by
              rw [hs1, hs2, hs3, hs4, List.length_append, List.length_append, List.length_append,
                List.length_append, length_encodeNat, length_encodeNat, hop_len, length_encodeNat]
            exact HaltsWith.mono
              (HaltsWith.trans (iterate_trans (iterate_trans (iterate_trans hr1 hr2) hr3) hr4) hn)
              (by omega)
          | some p5 =>
            simp [h5] at hnone

lemma parseRules_true (rest : List Bool) :
    parseRules (true :: rest) =
      match parseRule rest with
      | none => none
      | some (r, rest') =>
        match parseRules rest' with
        | none => none
        | some (rs, rest'') => some (r :: rs, rest'') := by
  conv_lhs => unfold parseRules
  split
  · rename_i h; simp [h]
  · rename_i r rest' h; simp [h]

lemma run_parseRules (c : ParseRulesCall) :
    ∀ (N : ℕ) (s : List Bool), s.length ≤ N →
      ∀ (v : Vσ) (S : ∀ k : VK, List (VΓ k)), S (.inl c.src) = s →
        match parseRules s with
        | none => HaltsWith false (2 * s.length + totalSize S + 25)
            ⟨some (.parseRulesTag c), v, S⟩
        | some (rs, rest) =>
            ∃ (t : ℕ) (v' : Vσ), t ≤ s.length + 1 ∧
              (flip bind vTM.step)^[t] (some ⟨some (.parseRulesTag c), v, S⟩) =
                some ⟨some c.next, v',
                  Function.update (Function.update S (.inl c.src) rest) (.inr c.dst)
                    ((encodeRulesOpt rs).reverse ++ S (.inr c.dst))⟩ := by
  intro N
  induction N with
  | zero =>
    intro s hle v S hs
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold parseRules
    have hstep : vTM.step ⟨some (.parseRulesTag c), v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := none }, Function.update S (.inl c.src) []⟩ := by
      change some (TM2.stepAux (vStmt (.parseRulesTag c)) v S) = _
      simp only [vStmt, TM2.stepAux, hs, List.head?_nil, List.tail_nil]; rfl
    have hts : totalSize (Function.update S (.inl c.src) []) = totalSize S := by
      have := totalSize_update S (.inl c.src) []; simp [hs] at this; omega
    have hfin := HaltsWith.of_finish false { v with b1 := none } (Function.update S (.inl c.src) [])
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | succ N ih =>
    intro s hle v S hs
    cases s with
    | nil =>
      exact ih [] (by simp) v S hs
    | cons b rest =>
      cases b with
      | false =>
        unfold parseRules
        refine ⟨1, { v with b1 := some false }, by simp, ?_⟩
        refine iterate_succ_of_step ?_ rfl
        change some (TM2.stepAux (vStmt (.parseRulesTag c)) v S) = _
        simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons, encodeRulesOpt,
          List.reverse_nil, List.nil_append, beq_self_eq_true, Bool.cond_true]
        congr 1; congr 1; funext k
        by_cases hd : k = .inr c.dst
        · subst hd; simp
        · by_cases hs' : k = .inl c.src
          · subst hs'; simp []
          · simp [Function.update_of_ne hd, Function.update_of_ne hs']
      | true =>
        let S₀ := Function.update S (.inl c.src) rest
        have hstep : vTM.step ⟨some (.parseRulesTag c), v, S⟩ =
            some ⟨some (.parseRulesNat c 0), { v with b1 := some true }, S₀⟩ := by
          change some (TM2.stepAux (vStmt (.parseRulesTag c)) v S) = _
          simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons]; rfl
        have hts0 : totalSize S₀ + 1 = totalSize S := by
          have := totalSize_update S (.inl c.src) rest
          change totalSize S₀ + (S (.inl c.src)).length = totalSize S + rest.length at this
          simp [hs] at this; omega
        rw [parseRules_true]
        cases hpr : parseRule rest with
        | none =>
          simp only
          have hn := run_parseRule_none c rest hpr { v with b1 := some true } S₀ (by simp [S₀])
          exact HaltsWith.mono (HaltsWith.of_step hstep hn) (by simp; omega)
        | some p =>
          rcases p with ⟨r, rest'⟩
          simp only
          have hrest_eq := parseRule_some_eq hpr
          obtain ⟨t1, v1, ht1, hr1⟩ :=
            run_parseRule_some c r rest' { v with b1 := some true } S₀ (by simp [S₀, hrest_eq])
          have hlt' : rest'.length ≤ N := by
            have := parseRule_length_lt hpr; simp at hle; omega
          let S₁ := Function.update (Function.update S₀ (.inl c.src) rest') (.inr c.dst)
            (((encodeRule r).map some ++ [none]).reverse ++ S₀ (.inr c.dst))
          have hts1 : totalSize S₁ = totalSize S := by
            set S0' := Function.update S₀ (.inl c.src) rest'
            have ha := totalSize_update S₀ (.inl c.src) rest'
            have hb := totalSize_update S0' (.inr c.dst)
              (((encodeRule r).map some ++ [none]).reverse ++ S₀ (.inr c.dst))
            have hS0d : S0' (.inr c.dst) = S₀ (.inr c.dst) := update_inl_inr S₀ c.src c.dst rest'
            have hS0s : S₀ (.inl c.src) = rest := by simp [S₀]
            rw [hS0d] at hb
            change totalSize S0' + (S₀ (.inl c.src)).length = totalSize S₀ + rest'.length at ha
            change totalSize S₁ + (S₀ (.inr c.dst)).length =
              totalSize S0' + (((encodeRule r).map some ++ [none]).reverse ++ S₀ (.inr c.dst)).length at hb
            simp only [hS0s, hrest_eq, List.length_append, List.length_reverse,
              List.length_map, List.length_singleton] at ha hb
            omega
          have hrec := ih rest' hlt' v1 S₁ (by simp [S₁])
          cases hprs : parseRules rest' with
          | none =>
            rw [hprs] at hrec
            have hlen : (true :: rest).length = 1 + (encodeRule r).length + rest'.length := by
              simp [hrest_eq]; omega
            exact HaltsWith.mono (HaltsWith.of_step hstep (HaltsWith.trans hr1 hrec)) (by omega)
          | some p2 =>
            rcases p2 with ⟨rs, rest''⟩
            rw [hprs] at hrec
            obtain ⟨t2, v2, ht2, hr2⟩ := hrec
            refine ⟨t1 + t2 + 1, v2, ?_, ?_⟩
            · have hlen : (true :: rest).length = 1 + (encodeRule r).length + rest'.length := by
                simp [hrest_eq]; omega
              omega
            · have hcomb := iterate_succ_of_step hstep (iterate_trans hr1 hr2)
              refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some c.next) v2) ?_))
              funext k
              by_cases hd : k = .inr c.dst
              · subst hd
                simp only [S₁, S₀, Function.update_self, update_inl_inr, encodeRulesOpt,
                  List.reverse_append, List.append_assoc]
              · by_cases hs' : k = .inl c.src
                · subst hs'; simp [S₁, S₀]
                · simp [S₁, S₀, Function.update_of_ne hd, Function.update_of_ne hs']

lemma run_parseW :
    ∀ (N : ℕ) (s : List Bool), s.length ≤ N →
      ∀ (v : Vσ) (S : ∀ k : VK, List (VΓ k)), S (.inl .inp) = s →
        match parseBitsWithEnd s with
        | none => HaltsWith false (s.length + totalSize S + 20) ⟨some .parseW, v, S⟩
        | some (w, rest) =>
            ∃ (t : ℕ) (v' : Vσ), t ≤ s.length + 1 ∧
              (flip bind vTM.step)^[t] (some ⟨some .parseW, v, S⟩) =
                some ⟨some (.parseRulesTag .certTrace), v',
                  Function.update (Function.update S (.inl .inp) rest)
                    (.inl .wRev) (w.reverse ++ S (.inl .wRev))⟩ := by
  intro N
  induction N with
  | zero =>
    intro s hle v S hs
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [parseBitsWithEnd]
    have hstep : vTM.step ⟨some .parseW, v, S⟩ =
        some ⟨some (.finish false 0), { v with b1 := none }, Function.update S (.inl .inp) []⟩ := by
      change some (TM2.stepAux (vStmt .parseW) v S) = _
      simp only [vStmt, TM2.stepAux, hs, List.head?_nil, List.tail_nil]; rfl
    have hts : totalSize (Function.update S (.inl .inp) []) = totalSize S := by
      have := totalSize_update S (.inl .inp) []; simp [hs] at this; omega
    have hfin := HaltsWith.of_finish false { v with b1 := none } (Function.update S (.inl .inp) [])
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | succ N ih =>
    intro s hle v S hs
    rcases s with _ | ⟨b1, rest⟩
    · exact ih [] (by simp) v S hs
    · cases b1 with
      | false =>
        simp only [parseBitsWithEnd]
        refine ⟨1, { v with b1 := some false }, by simp, ?_⟩
        refine iterate_succ_of_step ?_ rfl
        change some (TM2.stepAux (vStmt .parseW) v S) = _
        simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons,
          List.reverse_nil, List.nil_append, beq_self_eq_true, Bool.cond_true]
        congr 1; congr 1; funext k
        by_cases h1 : k = .inl .wRev
        · subst h1; simp
        · by_cases h2 : k = .inl .inp
          · subst h2; simp []
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      | true =>
        rcases rest with _ | ⟨b2, rest'⟩
        · simp only [parseBitsWithEnd]
          have hstep : vTM.step ⟨some .parseW, v, S⟩ =
              some ⟨some (.finish false 0), { v with b1 := some true, b2 := none },
                Function.update S (.inl .inp) []⟩ := by
            change some (TM2.stepAux (vStmt .parseW) v S) = _
            simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons, List.head?_nil,
              List.tail_nil, Function.update_self, Function.update_idem]; rfl
          have hts : totalSize (Function.update S (.inl .inp) []) ≤ totalSize S := by
            have := totalSize_update S (.inl .inp) []; simp [hs] at this; omega
          have hfin := HaltsWith.of_finish false { v with b1 := some true, b2 := none }
            (Function.update S (.inl .inp) [])
          exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
        · let S₁ := Function.update (Function.update S (.inl .inp) rest')
            (.inl .wRev) (b2 :: S (.inl .wRev))
          have hstep : vTM.step ⟨some .parseW, v, S⟩ =
              some ⟨some .parseW, { v with b1 := some true, b2 := some b2 }, S₁⟩ := by
            change some (TM2.stepAux (vStmt .parseW) v S) = _
            simp only [vStmt, TM2.stepAux, hs, List.head?_cons, List.tail_cons,
              Function.update_self, Function.update_idem]; rfl
          have hts1 : totalSize S₁ + 1 = totalSize S := by
            set S0 := Function.update S (.inl .inp) rest'
            have ha := totalSize_update S (.inl .inp) rest'
            have hb := totalSize_update S0 (.inl .wRev) (b2 :: S (.inl .wRev))
            have hS0w : S0 (.inl .wRev) = S (.inl .wRev) := update_inl_inl_of_ne S (by decide) rest'
            rw [hS0w] at hb
            change totalSize S0 + (S (.inl .inp)).length = totalSize S + rest'.length at ha
            change totalSize S₁ + (S (.inl .wRev)).length =
              totalSize S0 + (b2 :: S (.inl .wRev)).length at hb
            simp only [hs, List.length_cons] at ha hb
            omega
          have hrec := ih rest' (by simp at hle; omega)
            { v with b1 := some true, b2 := some b2 } S₁ (by simp [S₁])
          simp only [parseBitsWithEnd]
          cases hp : parseBitsWithEnd rest' with
          | none =>
            rw [hp] at hrec
            simp only [Option.map_none]
            exact HaltsWith.mono (HaltsWith.of_step hstep hrec) (by simp; omega)
          | some p =>
            rcases p with ⟨w, rem⟩
            rw [hp] at hrec
            simp only [Option.map_some]
            obtain ⟨t, v', ht, hr⟩ := hrec
            refine ⟨t + 1, v', by simp; omega, ?_⟩
            have hcomb := iterate_succ_of_step hstep hr
            refine hcomb.trans ?_; congr 1; congr 1
            funext k
            by_cases h1 : k = .inl .wRev
            · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
            · by_cases h2 : k = .inl .inp
              · subst h2; simp [S₁]
              · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_checkWLeX_le (w x : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hw : S (.inl .wRev) = w) (hx : S (.inl .xRev) = x) (hle : w.length ≤ x.length) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[w.length + 1] (some ⟨some .checkWLeX, v, S⟩) =
        some ⟨some (.moveBool .tmp1ToXRev), v',
          Function.update
            (Function.update
              (Function.update (Function.update S (.inl .wRev) [])
                (.inl .xRev) (x.drop w.length))
              (.inl .tmp1) ((x.take w.length).reverse ++ S (.inl .tmp1)))
            (.inl .tmp2) (w.reverse ++ S (.inl .tmp2))⟩ := by
  induction w generalizing x v S with
  | nil =>
    refine ⟨{ v with b1 := none }, ?_⟩
    refine iterate_succ_of_step ?_ rfl
    change some (TM2.stepAux (vStmt .checkWLeX) v S) = _
    simp only [vStmt, TM2.stepAux, hw, List.head?_nil, List.tail_nil, List.length_nil,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append,
      Option.isNone_none, Bool.cond_true]
    congr 1; congr 1; funext k
    by_cases h1 : k = .inl .tmp2
    · subst h1; simp
    · by_cases h2 : k = .inl .tmp1
      · subst h2; simp []
      · by_cases h3 : k = .inl .xRev
        · subst h3; simp [hx]
        · by_cases h4 : k = .inl .wRev
          · subst h4; simp []
          · simp [Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h3, Function.update_of_ne h4]
  | cons a w ih =>
    cases x with
    | nil => simp at hle
    | cons b x =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inl .wRev) w) (.inl .tmp2) (a :: S (.inl .tmp2)))
          (.inl .xRev) x)
        (.inl .tmp1) (b :: S (.inl .tmp1))
      have hstep : vTM.step ⟨some .checkWLeX, v, S⟩ =
          some ⟨some .checkWLeX, { v with b1 := some a, b2 := some b }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkWLeX) v S) = _
        simp [vStmt, TM2.stepAux, hw, hx, S₁]; rfl
      obtain ⟨v', hrest⟩ := ih x { v with b1 := some a, b2 := some b } S₁
        (by simp [S₁]) (by simp [S₁]) (by simp at hle; omega)
      refine ⟨v', ?_⟩
      rw [List.length_cons]
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans ?_; congr 1; congr 1
      funext k
      by_cases h1 : k = .inl .tmp2
      · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = .inl .tmp1
        · subst h2; simp [S₁, List.reverse_cons, List.append_assoc]
        · by_cases h3 : k = .inl .xRev
          · subst h3; simp [S₁]
          · by_cases h4 : k = .inl .wRev
            · subst h4; simp [S₁]
            · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2,
                Function.update_of_ne h3, Function.update_of_ne h4]

lemma run_checkWLeX_gt (w x : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hw : S (.inl .wRev) = w) (hx : S (.inl .xRev) = x) (hgt : x.length < w.length) :
    HaltsWith false (x.length + totalSize S + 18) ⟨some .checkWLeX, v, S⟩ := by
  induction x generalizing w v S with
  | nil =>
    cases w with
    | nil => simp at hgt
    | cons a w =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inl .wRev) w) (.inl .tmp2) (a :: S (.inl .tmp2)))
        (.inl .xRev) []
      have hstep : vTM.step ⟨some .checkWLeX, v, S⟩ =
          some ⟨some (.finish false 0), { v with b1 := some a, b2 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkWLeX) v S) = _
        simp [vStmt, TM2.stepAux, hw, hx, S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inl .wRev) w
        set Sb := Function.update Sa (.inl .tmp2) (a :: S (.inl .tmp2))
        have h1 := totalSize_update S (.inl .wRev) w
        have h2 := totalSize_update Sa (.inl .tmp2) (a :: S (.inl .tmp2))
        have h3 := totalSize_update Sb (.inl .xRev) []
        have hSat : Sa (.inl .tmp2) = S (.inl .tmp2) := by simp [Sa]
        have hSbx : Sb (.inl .xRev) = [] := by simp [Sb, Sa, hx]
        rw [hSat] at h2; rw [hSbx] at h3
        change totalSize Sa + (S (.inl .wRev)).length = totalSize S + w.length at h1
        change totalSize Sb + (S (.inl .tmp2)).length =
          totalSize Sa + (a :: S (.inl .tmp2)).length at h2
        change totalSize S₁ + ([] : List Bool).length = totalSize Sb + ([] : List Bool).length at h3
        simp only [hw, List.length_cons, List.length_nil] at h1 h2 h3
        omega
      have hfin := HaltsWith.of_finish false { v with b1 := some a, b2 := none } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by simp)
  | cons b x ih =>
    cases w with
    | nil => simp at hgt
    | cons a w =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inl .wRev) w) (.inl .tmp2) (a :: S (.inl .tmp2)))
          (.inl .xRev) x)
        (.inl .tmp1) (b :: S (.inl .tmp1))
      have hstep : vTM.step ⟨some .checkWLeX, v, S⟩ =
          some ⟨some .checkWLeX, { v with b1 := some a, b2 := some b }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkWLeX) v S) = _
        simp [vStmt, TM2.stepAux, hw, hx, S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inl .wRev) w
        set Sb := Function.update Sa (.inl .tmp2) (a :: S (.inl .tmp2))
        set Sc := Function.update Sb (.inl .xRev) x
        have h1 := totalSize_update S (.inl .wRev) w
        have h2 := totalSize_update Sa (.inl .tmp2) (a :: S (.inl .tmp2))
        have h3 := totalSize_update Sb (.inl .xRev) x
        have h4 := totalSize_update Sc (.inl .tmp1) (b :: S (.inl .tmp1))
        have hSat : Sa (.inl .tmp2) = S (.inl .tmp2) := by simp [Sa]
        have hSbx : Sb (.inl .xRev) = b :: x := by simp [Sb, Sa, hx]
        have hSct : Sc (.inl .tmp1) = S (.inl .tmp1) := by simp [Sc, Sb, Sa]
        rw [hSat] at h2; rw [hSbx] at h3; rw [hSct] at h4
        change totalSize Sa + (S (.inl .wRev)).length = totalSize S + w.length at h1
        change totalSize Sb + (S (.inl .tmp2)).length =
          totalSize Sa + (a :: S (.inl .tmp2)).length at h2
        change totalSize Sc + (b :: x).length = totalSize Sb + x.length at h3
        change totalSize S₁ + (S (.inl .tmp1)).length =
          totalSize Sc + (b :: S (.inl .tmp1)).length at h4
        simp only [hw, List.length_cons] at h1 h2 h3 h4
        omega
      have hnext := ih w { v with b1 := some a, b2 := some b } S₁ (by simp [S₁]) (by simp [S₁])
        (by simp at hgt; omega)
      rw [hts] at hnext
      exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by simp)

def encodeStackBits (stk : List ℕ) : List Bool :=
  stk.flatMap encodeNat

lemma encodeStackBits_cons (n : ℕ) (stk : List ℕ) :
    encodeStackBits (n :: stk) = encodeNat n ++ encodeStackBits stk := rfl

lemma encodeStackBits_append (s1 s2 : List ℕ) :
    encodeStackBits (s1 ++ s2) = encodeStackBits s1 ++ encodeStackBits s2 :=
  List.flatMap_append

lemma run_initSimW (w : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hw : S (.inl .wRev) = w.reverse) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[w.length + 1] (some ⟨some .initSimW, v, S⟩) =
        some ⟨some .initSimX, v',
          Function.update (Function.update S (.inl .wRev) []) (.inl .simStk)
            (false :: encodeStackBits (w.map (fun b => if b then 1 else 0)) ++ S (.inl .simStk))⟩ := by
  have hgen : ∀ (r : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k)),
      S (.inl .wRev) = r →
      ∃ v' : Vσ,
        (flip bind vTM.step)^[r.length + 1] (some ⟨some .initSimW, v, S⟩) =
          some ⟨some .initSimX, v',
            Function.update (Function.update S (.inl .wRev) []) (.inl .simStk)
              (false :: encodeStackBits (r.reverse.map (fun b => if b then 1 else 0)) ++
                S (.inl .simStk))⟩ := by
    intro r
    induction r with
    | nil =>
      intro v S hr
      refine ⟨{ v with b1 := none }, iterate_succ_of_step ?_ rfl⟩
      change some (TM2.stepAux (vStmt .initSimW) v S) = _
      simp only [vStmt, TM2.stepAux, hr, List.head?_nil, List.tail_nil, List.reverse_nil,
        List.map_nil, encodeStackBits, List.flatMap_nil]
      rfl
    | cons b r ih =>
      intro v S hr
      let pfx : List Bool := if b then [true, false] else [false]
      let S₁ := Function.update (Function.update S (.inl .wRev) r) (.inl .simStk)
        (pfx ++ S (.inl .simStk))
      have hstep : vTM.step ⟨some .initSimW, v, S⟩ =
          some ⟨some .initSimW, { v with b1 := some b }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .initSimW) v S) = _
        cases b <;>
          (simp only [vStmt, TM2.stepAux, hr, List.head?_cons, List.tail_cons, pfx,
            Function.update_self, Function.update_idem, S₁]; rfl)
      obtain ⟨v', hrest⟩ := ih { v with b1 := some b } S₁ (by simp [S₁])
      refine ⟨v', ?_⟩
      rw [List.length_cons]
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans ?_; congr 1; congr 1
      funext k
      by_cases h1 : k = .inl .simStk
      · subst h1
        simp only [S₁, Function.update_self, List.reverse_cons,
          List.map_append, List.map_cons, List.map_nil, encodeStackBits_append,
          List.append_assoc, List.cons_append]
        cases b <;> rfl
      · by_cases h2 : k = .inl .wRev
        · subst h2; simp [S₁]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]
  simpa [List.reverse_reverse] using hgen w.reverse v S hw

lemma run_initSimX (x : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hx : S (.inl .xRev) = x.reverse) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[x.length + 1] (some ⟨some .initSimX, v, S⟩) =
        some ⟨some .chainTag, v',
          Function.update
            (Function.update (Function.update S (.inl .xRev) []) (.inl .simStk)
              (encodeStackBits (x.flatMap (fun b => [1, if b then 1 else 0])) ++ S (.inl .simStk)))
            (.inl .curSt) (true :: S (.inl .curSt))⟩ := by
  have hgen : ∀ (r : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k)),
      S (.inl .xRev) = r →
      ∃ v' : Vσ,
        (flip bind vTM.step)^[r.length + 1] (some ⟨some .initSimX, v, S⟩) =
          some ⟨some .chainTag, v',
            Function.update
              (Function.update (Function.update S (.inl .xRev) []) (.inl .simStk)
                (encodeStackBits (r.reverse.flatMap (fun b => [1, if b then 1 else 0])) ++
                  S (.inl .simStk)))
              (.inl .curSt) (true :: S (.inl .curSt))⟩ := by
    intro r
    induction r with
    | nil =>
      intro v S hr
      refine ⟨{ v with b1 := none }, iterate_succ_of_step ?_ rfl⟩
      change some (TM2.stepAux (vStmt .initSimX) v S) = _
      have hbf : (none == some false) = false := rfl
      have hbt : (none == some true) = false := rfl
      simp only [vStmt, TM2.stepAux, hr, List.head?_nil, List.tail_nil, List.reverse_nil,
        List.flatMap_nil, encodeStackBits, List.nil_append, hbf, hbt, Bool.cond_false]
      congr 1; congr 1; funext k
      by_cases h1 : k = .inl .curSt
      · subst h1; simp
      · by_cases h2 : k = .inl .simStk
        · subst h2; simp []
        · by_cases h3 : k = .inl .xRev
          · subst h3; simp []
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    | cons b r ih =>
      intro v S hr
      let pfx : List Bool := if b then [true, false, true, false] else [true, false, false]
      let S₁ := Function.update (Function.update S (.inl .xRev) r) (.inl .simStk)
        (pfx ++ S (.inl .simStk))
      have hstep : vTM.step ⟨some .initSimX, v, S⟩ =
          some ⟨some .initSimX, { v with b1 := some b }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .initSimX) v S) = _
        cases b <;>
          (simp only [vStmt, TM2.stepAux, hr, List.head?_cons, List.tail_cons, pfx,
            Function.update_self, Function.update_idem, S₁]; rfl)
      obtain ⟨v', hrest⟩ := ih { v with b1 := some b } S₁ (by simp [S₁])
      refine ⟨v', ?_⟩
      rw [List.length_cons]
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans ?_; congr 1; congr 1
      funext k
      by_cases h1 : k = .inl .curSt
      · subst h1; simp [S₁]
      · by_cases h2 : k = .inl .simStk
        · subst h2
          simp only [S₁, Function.update_self, Function.update_of_ne h1, 
            List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            encodeStackBits_append, List.append_assoc]
          cases b <;> rfl
        · by_cases h3 : k = .inl .xRev
          · subst h3; simp [S₁]
          · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  simpa [List.reverse_reverse] using hgen x.reverse v S hx

lemma initStack0_bits_eq (x w : List Bool) :
    encodeStackBits (x.flatMap (fun b => [1, if b then 1 else 0])) ++
      (false :: encodeStackBits (w.map (fun b => if b then 1 else 0))) =
      encodeStackBits (initStack0 x w) := by
  induction x with
  | nil =>
    simp [initStack0, encodeBitPair, encodeBitsWithEnd, encodeStackBits, encodeNat]
  | cons b x ih =>
    simp only [List.flatMap_cons, encodeStackBits_append, List.append_assoc, ih]
    simp only [initStack0, encodeBitPair, encodeBitsWithEnd, List.cons_append, List.map_cons,
      encodeStackBits_cons, List.append_assoc]
    cases b <;> rfl

/-! ### Phase 3a: State Chaining (`checkChain`) -/

lemma vCfg_ext {l : Option VLabel} {v : Vσ} {S₁ S₂ : ∀ k : VK, List (VΓ k)}
    (h : ∀ k, S₁ k = S₂ k) :
    (some (⟨l, v, S₁⟩ : vTM.Cfg)) = some (⟨l, v, S₂⟩ : vTM.Cfg) := by
  congr 1; congr 1; funext k; exact h k

lemma run_chainCmpSt_eq (n : ℕ) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest)
    (hcur : S (.inl .curSt) = List.replicate n true) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .chainCmpSt, v, S⟩) =
        some ⟨some .chainSkipK, v',
          Function.update
            (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              (((encodeNat n).map some).reverse ++ S (.inr .traceTmp)))
            (.inl .curSt) []⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false), b1 := none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .chainCmpSt) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp only [vStmt, TM2.stepAux, htr', hcur, List.replicate_zero, List.head?_cons, List.tail_cons,
      List.head?_nil, Option.isNone_none, Bool.cond_true, update_inr_inl]
    have hbf : (some (some false) == some (some true)) = false := rfl
    have hbt : (some (some false) == some (some false)) = true := rfl
    simp only [hbf, hbt, Bool.cond_false, Bool.cond_true, encodeNat, List.replicate_zero,
      List.nil_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.cons_append]
    apply vCfg_ext; intro k
    by_cases h1 : k = .inl .curSt
    · subst h1; simp [hcur]
    · by_cases h2 : k = .inr .traceTmp
      · subst h2; simp
      · by_cases h3 : k = .inr .trace
        · subst h3; simp []
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update
      (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
        (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
      (.inl .curSt) (List.replicate n true)
    have hstep : vTM.step ⟨some .chainCmpSt, v, S⟩ =
        some ⟨some .chainCmpSt, { v with o1 := some (some true), b1 := some true }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .chainCmpSt) v S) = _
      simp [vStmt, TM2.stepAux, htr', hcur, S₁]
      rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true), b1 := some true } S₁
      (by simp [S₁]) (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.chainSkipK) v') ?_))
    funext k
    by_cases h1 : k = .inl .curSt
    · subst h1; simp [S₁]
    · by_cases h2 : k = .inr .traceTmp
      · subst h2
        simp only [S₁, Function.update_self, Function.update_of_ne h1]
        have hrev : ((encodeNat (n + 1)).map some).reverse =
            ((encodeNat n).map some).reverse ++ [some true] := by
          simp [encodeNat, List.replicate_succ]
        rw [hrev]; simp [List.append_assoc]
      · by_cases h3 : k = .inr .trace
        · subst h3; simp [S₁]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

lemma run_chainCmpSt_ne (n cur : ℕ) (hne : n ≠ cur) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest)
    (hcur : S (.inl .curSt) = List.replicate cur true) :
    HaltsWith false (n + totalSize S + 18) ⟨some .chainCmpSt, v, S⟩ := by
  induction n generalizing cur v S with
  | zero =>
    cases cur with
    | zero => exact absurd rfl hne
    | succ cur =>
      have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
      let S₁ := Function.update (Function.update S (.inr .trace) rest)
        (.inr .traceTmp) (some false :: S (.inr .traceTmp))
      have hstep : vTM.step ⟨some .chainCmpSt, v, S⟩ =
          some ⟨some (.finish false 0), { v with o1 := some (some false), b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .chainCmpSt) v S) = _
        simp [vStmt, TM2.stepAux, htr', hcur, S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inr .trace) rest
        have h1 := totalSize_update S (.inr .trace) rest
        have h2 := totalSize_update Sa (.inr .traceTmp) (some false :: S (.inr .traceTmp))
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        rw [hSa] at h2
        change totalSize Sa + (S (.inr .trace)).length = totalSize S + rest.length at h1
        change totalSize S₁ + (S (.inr .traceTmp)).length =
          totalSize Sa + (some false :: S (.inr .traceTmp)).length at h2
        simp only [htr', List.length_cons] at h1 h2; omega
      have hfin := HaltsWith.of_finish false { v with o1 := some (some false), b1 := some true } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    cases cur with
    | zero =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
          (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
        (.inl .curSt) []
      have hstep : vTM.step ⟨some .chainCmpSt, v, S⟩ =
          some ⟨some (.finish false 0), { v with o1 := some (some true), b1 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .chainCmpSt) v S) = _
        simp [vStmt, TM2.stepAux, htr', hcur, S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inr .trace) ((encodeNat n).map some ++ rest)
        set Sb := Function.update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h1 := totalSize_update S (.inr .trace) ((encodeNat n).map some ++ rest)
        have h2 := totalSize_update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h3 := totalSize_update Sb (.inl .curSt) []
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .curSt) = [] := by simp [Sb, Sa, hcur]
        rw [hSa] at h2; rw [hSb] at h3
        change totalSize Sa + (S (.inr .trace)).length =
          totalSize S + ((encodeNat n).map some ++ rest).length at h1
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (some true :: S (.inr .traceTmp)).length at h2
        change totalSize S₁ + ([] : List Bool).length = totalSize Sb + ([] : List Bool).length at h3
        simp only [htr', List.length_cons, List.length_nil] at h1 h2 h3; omega
      have hfin := HaltsWith.of_finish false { v with o1 := some (some true), b1 := none } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
    | succ cur =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
          (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
        (.inl .curSt) (List.replicate cur true)
      have hstep : vTM.step ⟨some .chainCmpSt, v, S⟩ =
          some ⟨some .chainCmpSt, { v with o1 := some (some true), b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .chainCmpSt) v S) = _
        simp [vStmt, TM2.stepAux, htr', hcur, S₁]; rfl
      have hts : totalSize S₁ + 1 = totalSize S := by
        set Sa := Function.update S (.inr .trace) ((encodeNat n).map some ++ rest)
        set Sb := Function.update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h1 := totalSize_update S (.inr .trace) ((encodeNat n).map some ++ rest)
        have h2 := totalSize_update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h3 := totalSize_update Sb (.inl .curSt) (List.replicate cur true)
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .curSt) = List.replicate (cur + 1) true := by simp [Sb, Sa, hcur]
        rw [hSa] at h2; rw [hSb] at h3
        change totalSize Sa + (S (.inr .trace)).length =
          totalSize S + ((encodeNat n).map some ++ rest).length at h1
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (some true :: S (.inr .traceTmp)).length at h2
        change totalSize S₁ + (List.replicate (cur + 1) true).length =
          totalSize Sb + (List.replicate cur true).length at h3
        simp only [htr', List.length_cons, List.length_replicate] at h1 h2 h3; omega
      have hnext := ih cur (by omega) { v with o1 := some (some true), b1 := some true } S₁
        (by simp [S₁]) (by simp [S₁])
      exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by omega)

lemma run_chainSkipK (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .chainSkipK, v, S⟩) =
        some ⟨some .chainSkipOp, v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (((encodeNat n).map some).reverse ++ S (.inr .traceTmp))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false) }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .chainSkipK) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]; rfl
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
      (.inr .traceTmp) (some true :: S (.inr .traceTmp))
    have hstep : vTM.step ⟨some .chainSkipK, v, S⟩ =
        some ⟨some .chainSkipK, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .chainSkipK) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.chainSkipOp) v') ?_))
    funext k
    by_cases h1 : k = .inr .traceTmp
    · subst h1
      simp only [S₁, Function.update_self]
      have hrev : ((encodeNat (n + 1)).map some).reverse =
          ((encodeNat n).map some).reverse ++ [some true] := by
        simp [encodeNat, List.replicate_succ]
      rw [hrev]; simp [List.append_assoc]
    · by_cases h2 : k = .inr .trace
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_chainSkipOp (op : Op) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeOp op).map some ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[1] (some ⟨some .chainSkipOp, v, S⟩) =
        some ⟨some .chainSkipSym, v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (((encodeOp op).map some).reverse ++ S (.inr .traceTmp))⟩ := by
  have hgo : ∀ (b1 b2 : Bool), S (.inr .trace) = [some b1, some b2] ++ rest →
      ∃ v' : Vσ,
        (flip bind vTM.step)^[1] (some ⟨some .chainSkipOp, v, S⟩) =
          some ⟨some .chainSkipSym, v',
            Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              ([some b2, some b1] ++ S (.inr .traceTmp))⟩ := by
    intro b1 b2 h
    refine ⟨{ v with o1 := some (some b2) }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .chainSkipOp) v S) = _
    simp only [vStmt, TM2.stepAux, h, List.cons_append, List.nil_append, List.head?_cons,
      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
    apply vCfg_ext; intro k
    by_cases h1 : k = .inr .traceTmp
    · subst h1; simp
    · by_cases h2 : k = .inr .trace
      · subst h2; simp []
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  cases op with
  | nop => exact hgo false false (by simpa [encodeOp] using htr)
  | push => exact hgo false true (by simpa [encodeOp] using htr)
  | pop => exact hgo true false (by simpa [encodeOp] using htr)
  | isEmpty => exact hgo true true (by simpa [encodeOp] using htr)

lemma run_chainSkipSym (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .chainSkipSym, v, S⟩) =
        some ⟨some .chainReadNextSt, v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (((encodeNat n).map some).reverse ++ S (.inr .traceTmp))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false) }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .chainSkipSym) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]; rfl
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
      (.inr .traceTmp) (some true :: S (.inr .traceTmp))
    have hstep : vTM.step ⟨some .chainSkipSym, v, S⟩ =
        some ⟨some .chainSkipSym, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .chainSkipSym) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.chainReadNextSt) v') ?_))
    funext k
    by_cases h1 : k = .inr .traceTmp
    · subst h1
      simp only [S₁, Function.update_self]
      have hrev : ((encodeNat (n + 1)).map some).reverse =
          ((encodeNat n).map some).reverse ++ [some true] := by
        simp [encodeNat, List.replicate_succ]
      rw [hrev]; simp [List.append_assoc]
    · by_cases h2 : k = .inr .trace
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_chainReadNextSt (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ [none] ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .chainReadNextSt, v, S⟩) =
        some ⟨some .chainTag, v',
          Function.update
            (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              (((encodeNat n).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
            (.inl .curSt) (List.replicate n true ++ S (.inl .curSt))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .chainReadNextSt) v S) = _
    have htr' : S (.inr .trace) = some false :: none :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]
    apply vCfg_ext; intro k
    by_cases h1 : k = .inl .curSt
    · subst h1; simp
    · by_cases h2 : k = .inr .traceTmp
      · subst h2; simp
      · by_cases h3 : k = .inr .trace
        · subst h3; simp []
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ [none] ++ rest) := by
      simpa [encodeNat, List.replicate_succ, List.append_assoc] using htr
    let S₁ := Function.update
      (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ [none] ++ rest))
        (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
      (.inl .curSt) (true :: S (.inl .curSt))
    have hstep : vTM.step ⟨some .chainReadNextSt, v, S⟩ =
        some ⟨some .chainReadNextSt, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .chainReadNextSt) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.chainTag) v') ?_))
    funext k
    by_cases h1 : k = .inl .curSt
    · subst h1
      simp only [S₁, Function.update_self]
      clear * -; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    · by_cases h2 : k = .inr .traceTmp
      · subst h2
        simp only [S₁, Function.update_self, Function.update_of_ne h1]
        have hrev : ((encodeNat (n + 1)).map some ++ [none]).reverse =
            ((encodeNat n).map some ++ [none]).reverse ++ [some true] := by
          simp [encodeNat, List.replicate_succ, List.append_assoc]
        rw [hrev]; simp [List.append_assoc]
      · by_cases h3 : k = .inr .trace
        · subst h3; simp [S₁]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

lemma run_chainTag (rs : List Rule) (cur : ℕ) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = encodeRulesOpt rs)
    (hcur : S (.inl .curSt) = List.replicate cur true) :
    if checkChainAux cur rs then
      ∃ (t : ℕ) (v' : Vσ), t ≤ (encodeRulesOpt rs).length + 2 * rs.length + 1 ∧
        (flip bind vTM.step)^[t] (some ⟨some .chainTag, v, S⟩) =
          some ⟨some (.moveOpt .traceTmpToTraceChain), v',
            Function.update
              (Function.update (Function.update S (.inr .trace) []) (.inr .traceTmp)
                ((encodeRulesOpt rs).reverse ++ S (.inr .traceTmp)))
              (.inl .curSt) []⟩
    else
      HaltsWith false (2 * (encodeRulesOpt rs).length + 2 * rs.length + totalSize S + 25)
        ⟨some .chainTag, v, S⟩ := by
  induction rs generalizing cur v S with
  | nil =>
    cases cur with
    | zero =>
      simp only [checkChainAux, decide_true, ↓reduceIte]
      refine ⟨1, { v with o1 := none, b1 := none }, by simp, iterate_succ_of_step ?_ rfl⟩
      change some (TM2.stepAux (vStmt .chainTag) v S) = _
      simp only [vStmt, TM2.stepAux, htr, hcur, encodeRulesOpt, List.replicate_zero,
        List.head?_nil, Option.isNone_none, Bool.cond_true, List.reverse_nil, List.nil_append]
      apply vCfg_ext; intro k
      by_cases h1 : k = .inl .curSt
      · subst h1; simp [hcur]
      · by_cases h2 : k = .inr .traceTmp
        · subst h2; simp
        · by_cases h3 : k = .inr .trace
          · subst h3; simp [htr, encodeRulesOpt]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    | succ cur =>
      simp only [checkChainAux, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hstep : vTM.step ⟨some .chainTag, v, S⟩ =
          some ⟨some (.finish false 0), { v with o1 := none, b1 := some true }, S⟩ := by
        change some (TM2.stepAux (vStmt .chainTag) v S) = _
        simp [vStmt, TM2.stepAux, htr, hcur, encodeRulesOpt]; rfl
      exact HaltsWith.mono (HaltsWith.of_step hstep (HaltsWith.of_finish false _ S)) (by omega)
  | cons r rs ih =>
    have htr_ne : (encodeRulesOpt (r :: rs)).head?.isNone = false := by
      simp [encodeRulesOpt, encodeRule, encodeNat]
    have hstep0 : vTM.step ⟨some .chainTag, v, S⟩ =
        some ⟨some .chainCmpSt, { v with o1 := (encodeRulesOpt (r :: rs)).head? }, S⟩ := by
      change some (TM2.stepAux (vStmt .chainTag) v S) = _
      simp only [vStmt, TM2.stepAux, htr, htr_ne, Bool.cond_false]; rfl
    have htr_split : S (.inr .trace) = (encodeNat r.st).map some ++
        ((encodeNat r.k).map some ++ (encodeOp r.op).map some ++
          (encodeNat r.sym).map some ++ (encodeNat r.nextSt).map some ++ [none] ++
          encodeRulesOpt rs) := by
      simpa [encodeRulesOpt, encodeRule, List.map_append, List.append_assoc] using htr
    by_cases hst : r.st = cur
    · subst hst
      obtain ⟨v1, h1⟩ := run_chainCmpSt_eq r.st
        ((encodeNat r.k).map some ++ (encodeOp r.op).map some ++
          (encodeNat r.sym).map some ++ (encodeNat r.nextSt).map some ++ [none] ++
          encodeRulesOpt rs) _ S htr_split hcur
      let S1 := Function.update
        (Function.update (Function.update S (.inr .trace)
          ((encodeNat r.k).map some ++ (encodeOp r.op).map some ++
            (encodeNat r.sym).map some ++ (encodeNat r.nextSt).map some ++ [none] ++
            encodeRulesOpt rs))
          (.inr .traceTmp) (((encodeNat r.st).map some).reverse ++ S (.inr .traceTmp)))
        (.inl .curSt) []
      obtain ⟨v2, h2⟩ := run_chainSkipK r.k
        ((encodeOp r.op).map some ++ (encodeNat r.sym).map some ++
          (encodeNat r.nextSt).map some ++ [none] ++ encodeRulesOpt rs) v1 S1
        (by simp [S1, List.append_assoc])
      let S2 := Function.update
        (Function.update S1 (.inr .trace)
          ((encodeOp r.op).map some ++ (encodeNat r.sym).map some ++
            (encodeNat r.nextSt).map some ++ [none] ++ encodeRulesOpt rs))
        (.inr .traceTmp) (((encodeNat r.k).map some).reverse ++ S1 (.inr .traceTmp))
      obtain ⟨v3, h3⟩ := run_chainSkipOp r.op
        ((encodeNat r.sym).map some ++ (encodeNat r.nextSt).map some ++ [none] ++
          encodeRulesOpt rs) v2 S2 (by simp [S2, List.append_assoc])
      let S3 := Function.update
        (Function.update S2 (.inr .trace)
          ((encodeNat r.sym).map some ++ (encodeNat r.nextSt).map some ++ [none] ++
            encodeRulesOpt rs))
        (.inr .traceTmp) (((encodeOp r.op).map some).reverse ++ S2 (.inr .traceTmp))
      obtain ⟨v4, h4⟩ := run_chainSkipSym r.sym
        ((encodeNat r.nextSt).map some ++ [none] ++ encodeRulesOpt rs) v3 S3
        (by simp [S3, List.append_assoc])
      let S4 := Function.update
        (Function.update S3 (.inr .trace)
          ((encodeNat r.nextSt).map some ++ [none] ++ encodeRulesOpt rs))
        (.inr .traceTmp) (((encodeNat r.sym).map some).reverse ++ S3 (.inr .traceTmp))
      obtain ⟨v5, h5⟩ := run_chainReadNextSt r.nextSt (encodeRulesOpt rs) v4 S4 (by simp [S4])
      let S5 := Function.update
        (Function.update (Function.update S4 (.inr .trace) (encodeRulesOpt rs))
          (.inr .traceTmp) (((encodeNat r.nextSt).map some ++ [none]).reverse ++ S4 (.inr .traceTmp)))
        (.inl .curSt) (List.replicate r.nextSt true ++ S4 (.inl .curSt))
      have hS5_cur : S5 (.inl .curSt) = List.replicate r.nextSt true := by
        simp [S5, S4, S3, S2, S1]
      have hS5_eq : S5 = Function.update
          (Function.update (Function.update S (.inr .trace) (encodeRulesOpt rs))
            (.inr .traceTmp) (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
          (.inl .curSt) (List.replicate r.nextSt true) := by
        funext k
        by_cases h1k : k = .inl .curSt
        · subst h1k; simp [hS5_cur]
        · by_cases h2k : k = .inr .traceTmp
          · subst h2k
            simp only [S5, S4, S3, S2, S1, Function.update_self, Function.update_of_ne h1k,
              encodeRule, List.map_append,
              List.reverse_append, List.append_assoc]
          · by_cases h3k : k = .inr .trace
            · subst h3k; simp [S5, S4, S3, S2, S1]
            · simp [S5, S4, S3, S2, S1, Function.update_of_ne h1k, Function.update_of_ne h2k,
                Function.update_of_ne h3k]
      have hstep_all := iterate_succ_of_step hstep0
        (iterate_trans (iterate_trans (iterate_trans (iterate_trans h1 h2) h3) h4) h5)
      have hop_len : (encodeOp r.op).length = 2 := by cases r.op <;> rfl
      have hrule_len : (encodeRule r).length = r.st + r.k + r.sym + r.nextSt + 6 := by
        simp [encodeRule, length_encodeNat, hop_len]; omega
      have hrec := ih r.nextSt v5 S5 (by simp [S5]) hS5_cur
      simp only [checkChainAux, decide_true, Bool.true_and]
      cases hch : checkChainAux r.nextSt rs with
      | true =>
        simp only [hch, ↓reduceIte] at hrec ⊢
        obtain ⟨t2, v', ht2, hr2⟩ := hrec
        have hcomb := iterate_trans hstep_all hr2
        refine ⟨((((r.st + 1 + (r.k + 1)) + 1) + (r.sym + 1)) + (r.nextSt + 1) + 1) + t2, v', ?_, ?_⟩
        · have henc_len : (encodeRulesOpt (r :: rs)).length =
              (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
            simp [encodeRulesOpt]; omega
          simp only [List.length_cons]
          omega
        · refine hcomb.trans (vCfg_ext fun k => ?_)
          rw [hS5_eq]
          by_cases h1k : k = .inl .curSt
          · subst h1k; simp
          · by_cases h2k : k = .inr .traceTmp
            · subst h2k
              simp only [Function.update_self, Function.update_of_ne h1k, 
                encodeRulesOpt, List.reverse_append, List.append_assoc]
            · by_cases h3k : k = .inr .trace
              · subst h3k; simp []
              · simp [Function.update_of_ne h1k, Function.update_of_ne h2k,
                  Function.update_of_ne h3k]
      | false =>
        simp only [hch, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        have hts5 : totalSize S5 ≤ totalSize S + r.nextSt + 1 := by
          rw [hS5_eq]
          set Sa := Function.update S (.inr .trace) (encodeRulesOpt rs)
          set Sb := Function.update Sa (.inr .traceTmp)
            (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
          have ha := totalSize_update S (.inr .trace) (encodeRulesOpt rs)
          have hb := totalSize_update Sa (.inr .traceTmp)
            (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
          have hc := totalSize_update Sb (.inl .curSt) (List.replicate r.nextSt true)
          have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
          have hSb : Sb (.inl .curSt) = List.replicate r.st true := by simp [Sb, Sa, hcur]
          rw [hSa] at hb; rw [hSb] at hc
          change totalSize Sa + (S (.inr .trace)).length =
            totalSize S + (encodeRulesOpt rs).length at ha
          change totalSize Sb + (S (.inr .traceTmp)).length =
            totalSize Sa + (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)).length at hb
          change totalSize _ + (List.replicate r.st true).length =
            totalSize Sb + (List.replicate r.nextSt true).length at hc
          have henc_len : (encodeRulesOpt (r :: rs)).length =
              (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
            simp [encodeRulesOpt]; omega
          simp only [htr, henc_len, List.length_append, List.length_reverse, List.length_map,
            List.length_singleton, List.length_replicate] at ha hb hc
          omega
        have henc_len : (encodeRulesOpt (r :: rs)).length =
            (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
          simp [encodeRulesOpt]; omega
        exact HaltsWith.mono (HaltsWith.trans hstep_all hrec) (by simp only [List.length_cons]; omega)
    · simp only [checkChainAux, decide_eq_false hst, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hn := run_chainCmpSt_ne r.st cur hst _ { v with o1 := (encodeRulesOpt (r :: rs)).head? }
        S htr_split hcur
      have henc_len : r.st + 1 ≤ (encodeRulesOpt (r :: rs)).length := by
        simp [encodeRulesOpt, encodeRule, length_encodeNat]
      exact HaltsWith.mono (HaltsWith.of_step hstep0 hn) (by omega)

/-! ### Phase 3b: Rule Membership (`checkMem`) -/

lemma encodeRule_injective : Function.Injective encodeRule := by
  intro r₁ r₂ h
  have h1 := parseRule_encodeRule r₁ []
  have h2 := parseRule_encodeRule r₂ []
  rw [h, h2] at h1
  cases h1; rfl

lemma run_memCopyRule (r : Rule) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeRule r).map some ++ [none] ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[(encodeRule r).length + 1] (some ⟨some .memCopyRule, v, S⟩) =
        some ⟨some (.moveBool .tmp1ToCurSt), v',
          Function.update
            (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
            (.inl .tmp1) ((encodeRule r).reverse ++ S (.inl .tmp1))⟩ := by
  have hgen : ∀ (bs : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k)),
      S (.inr .trace) = bs.map some ++ [none] ++ rest →
      ∃ v' : Vσ,
        (flip bind vTM.step)^[bs.length + 1] (some ⟨some .memCopyRule, v, S⟩) =
          some ⟨some (.moveBool .tmp1ToCurSt), v',
            Function.update
              (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
                ((bs.map some ++ [none]).reverse ++ S (.inr .traceTmp)))
              (.inl .tmp1) (bs.reverse ++ S (.inl .tmp1))⟩ := by
    intro bs
    induction bs with
    | nil =>
      intro v S htr
      refine ⟨{ v with o1 := some none }, iterate_succ_of_step ?_ rfl⟩
      change some (TM2.stepAux (vStmt .memCopyRule) v S) = _
      simp only [vStmt, TM2.stepAux, htr, List.map_nil, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, List.reverse_nil, List.reverse_cons]
      have hbn : (some (none : Option Bool) == some none) = true := rfl
      simp only [hbn, Bool.cond_true]
      apply vCfg_ext; intro k
      by_cases h1 : k = .inl .tmp1
      · subst h1; simp
      · by_cases h2 : k = .inr .traceTmp
        · subst h2; simp
        · by_cases h3 : k = .inr .trace
          · subst h3; simp []
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    | cons b bs ih =>
      intro v S htr
      have htr' : S (.inr .trace) = some b :: (bs.map some ++ [none] ++ rest) := by
        simpa [List.append_assoc] using htr
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) (bs.map some ++ [none] ++ rest))
          (.inr .traceTmp) (some b :: S (.inr .traceTmp)))
        (.inl .tmp1) (b :: S (.inl .tmp1))
      have hstep : vTM.step ⟨some .memCopyRule, v, S⟩ =
          some ⟨some .memCopyRule, { v with o1 := some (some b) }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .memCopyRule) v S) = _
        simp [vStmt, TM2.stepAux, htr', S₁]; rfl
      obtain ⟨v', hrest⟩ := ih { v with o1 := some (some b) } S₁ (by simp [S₁])
      refine ⟨v', ?_⟩
      rw [List.length_cons]
      have hcomb := iterate_succ_of_step hstep hrest
      refine hcomb.trans (vCfg_ext fun k => ?_)
      by_cases h1 : k = .inl .tmp1
      · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = .inr .traceTmp
        · subst h2; simp [S₁, List.reverse_cons, List.append_assoc]
        · by_cases h3 : k = .inr .trace
          · subst h3; simp [S₁]
          · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  exact hgen (encodeRule r) v S htr

lemma run_memSkipRule (bs : List Bool) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (hrul : S (.inr .rules) = bs.map some ++ [none] ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[bs.length + 1] (some ⟨some .memSkipRule, v, S⟩) =
        some ⟨some .memDrainCur, v',
          Function.update (Function.update S (.inr .rules) rest) (.inr .rulesTmp)
            ((bs.map some ++ [none]).reverse ++ S (.inr .rulesTmp))⟩ := by
  induction bs generalizing v S with
  | nil =>
    refine ⟨{ v with o1 := some none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .memSkipRule) v S) = _
    simp only [vStmt, TM2.stepAux, hrul, List.map_nil, List.nil_append, List.cons_append,
      List.head?_cons, List.tail_cons, List.reverse_cons, List.reverse_nil]
    have hbn : (some (none : Option Bool) == some none) = true := rfl
    simp only [hbn, Bool.cond_true]
    rfl
  | cons b bs ih =>
    have hrul' : S (.inr .rules) = some b :: (bs.map some ++ [none] ++ rest) := by
      simpa [List.append_assoc] using hrul
    let S₁ := Function.update (Function.update S (.inr .rules) (bs.map some ++ [none] ++ rest))
      (.inr .rulesTmp) (some b :: S (.inr .rulesTmp))
    have hstep : vTM.step ⟨some .memSkipRule, v, S⟩ =
        some ⟨some .memSkipRule, { v with o1 := some (some b) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .memSkipRule) v S) = _
      simp [vStmt, TM2.stepAux, hrul', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some b) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memDrainCur) v') ?_))
    funext k
    by_cases h1 : k = .inr .rulesTmp
    · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = .inr .rules
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_memDrainCur (bs : List Bool) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hcur : S (.inl .curSt) = bs) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[bs.length + 1] (some ⟨some .memDrainCur, v, S⟩) =
        some ⟨some (.moveBool .tmp1ToCurSt), v',
          Function.update (Function.update S (.inl .curSt) []) (.inl .tmp1)
            (bs.reverse ++ S (.inl .tmp1))⟩ := by
  induction bs generalizing v S with
  | nil =>
    refine ⟨{ v with b1 := none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .memDrainCur) v S) = _
    simp only [vStmt, TM2.stepAux, hcur, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append]
    apply vCfg_ext; intro k
    by_cases h1 : k = .inl .tmp1
    · subst h1; simp
    · by_cases h2 : k = .inl .curSt
      · subst h2; simp []
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons b bs ih =>
    let S₁ := Function.update (Function.update S (.inl .curSt) bs) (.inl .tmp1)
      (b :: S (.inl .tmp1))
    have hstep : vTM.step ⟨some .memDrainCur, v, S⟩ =
        some ⟨some .memDrainCur, { v with b1 := some b }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .memDrainCur) v S) = _
      simp [vStmt, TM2.stepAux, hcur, S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with b1 := some b } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some (VLabel.moveBool .tmp1ToCurSt)) v') ?_))
    funext k
    by_cases h1 : k = .inl .tmp1
    · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = .inl .curSt
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_drainTmp1Match (v : Vσ) (S : ∀ k : VK, List (VΓ k)) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[(S (.inl .tmp1)).length + 1] (some ⟨some .drainTmp1Match, v, S⟩) =
        some ⟨some (.moveOpt .rulesTmpToRulesMatch), v', Function.update S (.inl .tmp1) []⟩ := by
  generalize hl : S (.inl .tmp1) = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with b1 := none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .drainTmp1Match) v S) = _
    simp [vStmt, TM2.stepAux, hl]; rfl
  | cons b bs ih =>
    let S₁ := Function.update S (.inl .tmp1) bs
    have hstep : vTM.step ⟨some .drainTmp1Match, v, S⟩ =
        some ⟨some .drainTmp1Match, { v with b1 := some b }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .drainTmp1Match) v S) = _
      simp [vStmt, TM2.stepAux, hl, S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with b1 := some b } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk _ v') ?_))
    funext k; by_cases hk : k = .inl .tmp1 <;> simp [S₁, hk]

lemma run_memCmpRule_one (l1 l2 : List Bool) (rest : List (Option Bool))
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hcur : S (.inl .curSt) = l1)
    (hrul : S (.inr .rules) = l2.map some ++ [none] ++ rest) :
    if l1 = l2 then
      ∃ v' : Vσ,
        (flip bind vTM.step)^[l1.length + 1] (some ⟨some .memCmpRule, v, S⟩) =
          some ⟨some .drainTmp1Match, v',
            Function.update
              (Function.update
                (Function.update (Function.update S (.inr .rules) rest)
                  (.inr .rulesTmp) ((l2.map some ++ [none]).reverse ++ S (.inr .rulesTmp)))
                (.inl .curSt) [])
              (.inl .tmp1) (l1.reverse ++ S (.inl .tmp1))⟩
    else
      ∃ (t : ℕ) (v' : Vσ), t ≤ 2 * l1.length + (S (.inl .tmp1)).length + l2.length + 5 ∧
        (flip bind vTM.step)^[t] (some ⟨some .memCmpRule, v, S⟩) =
          some ⟨some .memCmpRule, v',
            Function.update
              (Function.update
                (Function.update (Function.update S (.inr .rules) rest)
                  (.inr .rulesTmp) ((l2.map some ++ [none]).reverse ++ S (.inr .rulesTmp)))
                (.inl .curSt) ((S (.inl .tmp1)).reverse ++ l1))
              (.inl .tmp1) []⟩ := by
  induction l1 generalizing l2 v S with
  | nil =>
    cases l2 with
    | nil =>
      simp only [↓reduceIte, List.length_nil, Nat.zero_add, List.map_nil, List.nil_append,
        List.reverse_cons, List.reverse_nil]
      refine ⟨{ v with o1 := some none, b1 := none }, iterate_succ_of_step ?_ rfl⟩
      change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
      simp only [vStmt, TM2.stepAux, hrul, hcur, List.map_nil, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.isNone_none,
        Option.isNone_some, Option.getD_some, Bool.cond_false, Bool.cond_true, update_inr_inl]
      have hbn : (some (none : Option Bool) == some none) = true := rfl
      simp only [hbn, Bool.cond_true]
      apply vCfg_ext; intro k
      by_cases h1 : k = .inl .tmp1
      · subst h1; simp
      · by_cases h2 : k = .inl .curSt
        · subst h2; simp []
        · by_cases h3 : k = .inr .rulesTmp
          · subst h3; simp []
          · by_cases h4 : k = .inr .rules
            · subst h4; simp []
            · simp [Function.update_of_ne h1, Function.update_of_ne h2,
                Function.update_of_ne h3, Function.update_of_ne h4]
    | cons b2 l2 =>
      simp only [List.nil_eq, reduceCtorEq, ↓reduceIte]
      have hrul' : S (.inr .rules) = some b2 :: (l2.map some ++ [none] ++ rest) := by
        simpa [List.append_assoc] using hrul
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .rules) (l2.map some ++ [none] ++ rest))
          (.inr .rulesTmp) (some b2 :: S (.inr .rulesTmp)))
        (.inl .curSt) []
      have hstep : vTM.step ⟨some .memCmpRule, v, S⟩ =
          some ⟨some .memSkipRule, { v with o1 := some (some b2), b1 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
        simp [vStmt, TM2.stepAux, hrul', hcur, S₁]; rfl
      obtain ⟨v2, h2⟩ := run_memSkipRule l2 rest _ S₁ (by simp [S₁])
      let S2 := Function.update (Function.update S₁ (.inr .rules) rest) (.inr .rulesTmp)
        ((l2.map some ++ [none]).reverse ++ S₁ (.inr .rulesTmp))
      obtain ⟨v3, h3⟩ := run_memDrainCur [] v2 S2 (by simp [S2, S₁])
      let S3 := Function.update (Function.update S2 (.inl .curSt) []) (.inl .tmp1)
        (([] : List Bool).reverse ++ S2 (.inl .tmp1))
      obtain ⟨v4, _, h4⟩ := run_moveBool .tmp1ToCurSt v3 S3
      have hS3t : (S3 (.inl .tmp1)).length = (S (.inl .tmp1)).length := by
        simp [S3, S2, S₁]
      have hcomb := iterate_succ_of_step hstep (iterate_trans (iterate_trans h2 h3) h4)
      refine ⟨((l2.length + 1) + (0 + 1)) + ((S3 (.inl .tmp1)).length + 1) + 1, v4, ?_, ?_⟩
      · simp only [hS3t, List.length_nil, List.length_cons]; omega
      · refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memCmpRule) v4) ?_))
        funext k
        by_cases h1 : k = .inl .tmp1
        · subst h1; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
        · by_cases h2k : k = .inl .curSt
          · subst h2k; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h3k : k = .inr .rulesTmp
            · subst h3k; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_cons,
                List.append_assoc]
            · by_cases h4k : k = .inr .rules
              · subst h4k; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
              · simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1,
                  Function.update_of_ne h2k, Function.update_of_ne h3k, Function.update_of_ne h4k]
  | cons b1 l1 ih =>
    cases l2 with
    | nil =>
      simp only [reduceCtorEq, ↓reduceIte]
      have hrul' : S (.inr .rules) = none :: rest := by simpa using hrul
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inr .rules) rest)
            (.inr .rulesTmp) (none :: S (.inr .rulesTmp)))
          (.inl .curSt) l1)
        (.inl .tmp1) (b1 :: S (.inl .tmp1))
      have hstep : vTM.step ⟨some .memCmpRule, v, S⟩ =
          some ⟨some .memDrainCur, { v with o1 := some none, b1 := some b1 }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
        simp [vStmt, TM2.stepAux, hrul', hcur, S₁]; rfl
      obtain ⟨v2, h2⟩ := run_memDrainCur l1 _ S₁ (by simp [S₁])
      let S2 := Function.update (Function.update S₁ (.inl .curSt) []) (.inl .tmp1)
        (l1.reverse ++ S₁ (.inl .tmp1))
      obtain ⟨v3, _, h3⟩ := run_moveBool .tmp1ToCurSt v2 S2
      have hS2t : (S2 (.inl .tmp1)).length = l1.length + 1 + (S (.inl .tmp1)).length := by
        simp [S2, S₁]; omega
      have hcomb := iterate_succ_of_step hstep (iterate_trans h2 h3)
      refine ⟨((l1.length + 1) + ((S2 (.inl MoveBoolCall.tmp1ToCurSt.src)).length + 1)) + 1, v3, ?_, ?_⟩
      · simp only [MoveBoolCall.src, hS2t, List.length_cons, List.length_nil]; omega
      · refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memCmpRule) v3) ?_))
        funext k
        by_cases h1 : k = .inl .tmp1
        · subst h1; simp [S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
        · by_cases h2k : k = .inl .curSt
          · subst h2k
            simp [S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_append,
              List.append_assoc]
          · by_cases h3k : k = .inr .rulesTmp
            · subst h3k; simp [S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
            · by_cases h4k : k = .inr .rules
              · subst h4k; simp [S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
              · simp [S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1,
                  Function.update_of_ne h2k, Function.update_of_ne h3k, Function.update_of_ne h4k]
    | cons b2 l2 =>
      have hrul' : S (.inr .rules) = some b2 :: (l2.map some ++ [none] ++ rest) := by
        simpa [List.append_assoc] using hrul
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inr .rules) (l2.map some ++ [none] ++ rest))
            (.inr .rulesTmp) (some b2 :: S (.inr .rulesTmp)))
          (.inl .curSt) l1)
        (.inl .tmp1) (b1 :: S (.inl .tmp1))
      by_cases hb : b1 = b2
      · subst hb
        have hstep : vTM.step ⟨some .memCmpRule, v, S⟩ =
            some ⟨some .memCmpRule, { v with o1 := some (some b1), b1 := some b1 }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
          simp [vStmt, TM2.stepAux, hrul', hcur, S₁]; rfl
        have hrec := ih l2 { v with o1 := some (some b1), b1 := some b1 } S₁
          (by simp [S₁]) (by simp [S₁])
        simp only [List.cons.injEq, true_and]
        by_cases hl : l1 = l2
        · simp only [hl, ↓reduceIte] at hrec ⊢
          obtain ⟨v', hrest⟩ := hrec
          refine ⟨v', ?_⟩
          rw [List.length_cons]
          have hcomb := iterate_succ_of_step hstep hrest
          refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.drainTmp1Match) v') ?_))
          funext k
          by_cases h1 : k = .inl .tmp1
          · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
          · by_cases h2k : k = .inl .curSt
            · subst h2k; simp [S₁]
            · by_cases h3k : k = .inr .rulesTmp
              · subst h3k; simp [S₁, List.reverse_cons, List.append_assoc]
              · by_cases h4k : k = .inr .rules
                · subst h4k; simp [S₁]
                · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2k,
                    Function.update_of_ne h3k, Function.update_of_ne h4k]
        · simp only [hl, ↓reduceIte] at hrec ⊢
          obtain ⟨t, v', ht, hrest⟩ := hrec
          have hS1t : (S₁ (.inl .tmp1)).length = (S (.inl .tmp1)).length + 1 := by simp [S₁]
          refine ⟨t + 1, v', ?_, ?_⟩
          · simp only [hS1t, List.length_cons] at ht ⊢; omega
          · have hcomb := iterate_succ_of_step hstep hrest
            refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memCmpRule) v') ?_))
            funext k
            by_cases h1 : k = .inl .tmp1
            · subst h1; simp [S₁]
            · by_cases h2k : k = .inl .curSt
              · subst h2k; simp [S₁, List.reverse_cons, List.append_assoc]
              · by_cases h3k : k = .inr .rulesTmp
                · subst h3k; simp [S₁, List.reverse_cons, List.append_assoc]
                · by_cases h4k : k = .inr .rules
                  · subst h4k; simp [S₁]
                  · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2k,
                      Function.update_of_ne h3k, Function.update_of_ne h4k]
      · have hneq : (b1 :: l1) ≠ (b2 :: l2) := fun h => hb (List.cons.inj h).1
        simp only [hneq, ↓reduceIte]
        have hstep : vTM.step ⟨some .memCmpRule, v, S⟩ =
            some ⟨some .memSkipRule, { v with o1 := some (some b2), b1 := some b1 }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
          have hbeq : (some (some b2) == some (some b1)) = false := by
            cases b1 <;> cases b2 <;> simp at hb ⊢
          simp [vStmt, TM2.stepAux, hrul', hcur, S₁, hbeq]; rfl
        obtain ⟨v2, h2⟩ := run_memSkipRule l2 rest _ S₁ (by simp [S₁])
        let S2 := Function.update (Function.update S₁ (.inr .rules) rest) (.inr .rulesTmp)
          ((l2.map some ++ [none]).reverse ++ S₁ (.inr .rulesTmp))
        obtain ⟨v3, h3⟩ := run_memDrainCur l1 v2 S2 (by simp [S2, S₁])
        let S3 := Function.update (Function.update S2 (.inl .curSt) []) (.inl .tmp1)
          (l1.reverse ++ S2 (.inl .tmp1))
        obtain ⟨v4, _, h4⟩ := run_moveBool .tmp1ToCurSt v3 S3
        have hS3t : (S3 (.inl .tmp1)).length = l1.length + 1 + (S (.inl .tmp1)).length := by
          simp [S3, S2, S₁]; omega
        have hcomb := iterate_succ_of_step hstep (iterate_trans (iterate_trans h2 h3) h4)
        refine ⟨((l2.length + 1 + (l1.length + 1)) + ((S3 (.inl MoveBoolCall.tmp1ToCurSt.src)).length + 1)) + 1, v4, ?_, ?_⟩
        · simp only [MoveBoolCall.src, hS3t, List.length_cons]; omega
        · refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memCmpRule) v4) ?_))
          funext k
          by_cases h1 : k = .inl .tmp1
          · subst h1; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h2k : k = .inl .curSt
            · subst h2k
              simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_append,
                List.append_assoc]
            · by_cases h3k : k = .inr .rulesTmp
              · subst h3k
                simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_cons,
                  List.append_assoc]
              · by_cases h4k : k = .inr .rules
                · subst h4k; simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst]
                · simp [S3, S2, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1,
                    Function.update_of_ne h2k, Function.update_of_ne h3k, Function.update_of_ne h4k]

lemma run_memCmpRule_list (r : Rule) (rs : List Rule) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hcur : S (.inl .curSt) = encodeRule r)
    (htmp : S (.inl .tmp1) = [])
    (hrul : S (.inr .rules) = encodeRulesOpt rs) :
    if r ∈ rs then
      ∃ (t : ℕ) (v' : Vσ),
        t ≤ (rs.length + 1) * (3 * (encodeRule r).length + (encodeRulesOpt rs).length + 10) +
            (S (.inr .rulesTmp)).length + 5 ∧
        (flip bind vTM.step)^[t] (some ⟨some .memCmpRule, v, S⟩) =
          some ⟨some .memStart, v',
            Function.update
              (Function.update
                (Function.update (Function.update S (.inl .curSt) []) (.inl .tmp1) [])
                (.inr .rulesTmp) [])
              (.inr .rules) ((S (.inr .rulesTmp)).reverse ++ encodeRulesOpt rs)⟩
    else
      HaltsWith false
        ((rs.length + 1) * (3 * (encodeRule r).length + (encodeRulesOpt rs).length + 10) +
          totalSize S + 25)
        ⟨some .memCmpRule, v, S⟩ := by
  induction rs generalizing v S with
  | nil =>
    simp only [List.not_mem_nil, ↓reduceIte]
    have hstep : vTM.step ⟨some .memCmpRule, v, S⟩ =
        some ⟨some (.finish false 0), { v with o1 := none },
          Function.update S (.inr .rules) []⟩ := by
      change some (TM2.stepAux (vStmt .memCmpRule) v S) = _
      simp [vStmt, TM2.stepAux, hrul, encodeRulesOpt]; rfl
    have hts : totalSize (Function.update S (.inr .rules) []) = totalSize S := by
      have := totalSize_update S (.inr .rules) []; simp [hrul, encodeRulesOpt] at this; omega
    have hfin := HaltsWith.of_finish false { v with o1 := none } (Function.update S (.inr .rules) [])
    rw [hts] at hfin
    exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | cons r' rs ih =>
    have hrul' : S (.inr .rules) = (encodeRule r').map some ++ [none] ++ encodeRulesOpt rs := hrul
    have hone := run_memCmpRule_one (encodeRule r) (encodeRule r') (encodeRulesOpt rs) v S hcur hrul'
    by_cases hrr' : r = r'
    · subst hrr'
      simp only [List.mem_cons, true_or, ↓reduceIte] at hone ⊢
      obtain ⟨v1, h1⟩ := hone
      let S1 := Function.update
        (Function.update
          (Function.update (Function.update S (.inr .rules) (encodeRulesOpt rs))
            (.inr .rulesTmp) (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .rulesTmp)))
          (.inl .curSt) [])
        (.inl .tmp1) ((encodeRule r).reverse ++ S (.inl .tmp1))
      obtain ⟨v2, h2⟩ := run_drainTmp1Match v1 S1
      let S2 := Function.update S1 (.inl .tmp1) []
      obtain ⟨v3, _, h3⟩ := run_moveOpt .rulesTmpToRulesMatch v2 S2
      have hS1t : (S1 (.inl .tmp1)).length = (encodeRule r).length := by simp [S1, htmp]
      have hS2rt : (S2 (.inr .rulesTmp)).length =
          (encodeRule r).length + 1 + (S (.inr .rulesTmp)).length := by
        simp [S2, S1]; omega
      have hcomb := iterate_trans (iterate_trans h1 h2) h3
      refine ⟨((encodeRule r).length + 1 + ((S1 (.inl .tmp1)).length + 1)) +
          ((S2 (.inr .rulesTmp)).length + 1), v3, ?_, ?_⟩
      · have hlen_opt : (encodeRulesOpt (r :: rs)).length =
            (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
          simp [encodeRulesOpt]; omega
        simp only [hS1t, hS2rt, List.length_cons]
        nlinarith
      · refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memStart) v3) ?_))
        funext k
        by_cases h1k : k = .inr .rules
        · subst h1k
          simp [S2, S1, MoveOptCall.src, MoveOptCall.dst, encodeRulesOpt, List.reverse_append,
            List.append_assoc]
        · by_cases h2k : k = .inr .rulesTmp
          · subst h2k; simp [S2, S1, MoveOptCall.src, MoveOptCall.dst]
          · by_cases h3k : k = .inl .tmp1
            · subst h3k; simp [S2, S1, MoveOptCall.src, MoveOptCall.dst]
            · by_cases h4k : k = .inl .curSt
              · subst h4k; simp [S2, S1, MoveOptCall.src, MoveOptCall.dst]
              · simp [S2, S1, MoveOptCall.src, MoveOptCall.dst, Function.update_of_ne h1k,
                  Function.update_of_ne h2k, Function.update_of_ne h3k, Function.update_of_ne h4k]
    · have henc_ne : encodeRule r ≠ encodeRule r' := fun h => hrr' (encodeRule_injective h)
      simp only [henc_ne, ↓reduceIte] at hone
      obtain ⟨t1, v1, ht1, h1⟩ := hone
      let S1 := Function.update
        (Function.update
          (Function.update (Function.update S (.inr .rules) (encodeRulesOpt rs))
            (.inr .rulesTmp) (((encodeRule r').map some ++ [none]).reverse ++ S (.inr .rulesTmp)))
          (.inl .curSt) ((S (.inl .tmp1)).reverse ++ encodeRule r))
        (.inl .tmp1) []
      have hS1_cur : S1 (.inl .curSt) = encodeRule r := by simp [S1, htmp]
      have hS1_tmp : S1 (.inl .tmp1) = [] := by simp [S1]
      have hS1_rul : S1 (.inr .rules) = encodeRulesOpt rs := by simp [S1]
      have hrec := ih v1 S1 hS1_cur hS1_tmp hS1_rul
      have hlen_opt : (encodeRulesOpt (r' :: rs)).length =
          (encodeRule r').length + 1 + (encodeRulesOpt rs).length := by
        simp [encodeRulesOpt]; omega
      simp only [List.mem_cons, hrr', false_or]
      by_cases hmem : r ∈ rs
      · simp only [hmem, ↓reduceIte] at hrec ⊢
        obtain ⟨t2, v2, ht2, h2⟩ := hrec
        have hS1rt : (S1 (.inr .rulesTmp)).length =
            (encodeRule r').length + 1 + (S (.inr .rulesTmp)).length := by
          simp [S1]; omega
        have hcomb := iterate_trans h1 h2
        refine ⟨t1 + t2, v2, ?_, ?_⟩
        · simp only [htmp, List.length_nil] at ht1
          simp only [hS1rt] at ht2
          simp only [List.length_cons]
          nlinarith
        · refine hcomb.trans (congrArg some (congrArg (TM2.Cfg.mk (some VLabel.memStart) v2) ?_))
          funext k
          by_cases h1k : k = .inr .rules
          · subst h1k
            simp [S1, encodeRulesOpt, List.reverse_append, List.append_assoc]
          · by_cases h2k : k = .inr .rulesTmp
            · subst h2k; simp [S1]
            · by_cases h3k : k = .inl .tmp1
              · subst h3k; simp [S1]
              · by_cases h4k : k = .inl .curSt
                · subst h4k; simp [S1]
                · simp [S1, Function.update_of_ne h1k, Function.update_of_ne h2k,
                    Function.update_of_ne h3k, Function.update_of_ne h4k]
      · simp only [hmem, ↓reduceIte] at hrec ⊢
        have hts1 : totalSize S1 = totalSize S := by
          set Sa := Function.update S (.inr .rules) (encodeRulesOpt rs)
          set Sb := Function.update Sa (.inr .rulesTmp)
            (((encodeRule r').map some ++ [none]).reverse ++ S (.inr .rulesTmp))
          set Sc := Function.update Sb (.inl .curSt) ((S (.inl .tmp1)).reverse ++ encodeRule r)
          have ha := totalSize_update S (.inr .rules) (encodeRulesOpt rs)
          have hb := totalSize_update Sa (.inr .rulesTmp)
            (((encodeRule r').map some ++ [none]).reverse ++ S (.inr .rulesTmp))
          have hc := totalSize_update Sb (.inl .curSt) ((S (.inl .tmp1)).reverse ++ encodeRule r)
          have hd := totalSize_update Sc (.inl .tmp1) []
          have hSa : Sa (.inr .rulesTmp) = S (.inr .rulesTmp) := by simp [Sa]
          have hSb : Sb (.inl .curSt) = encodeRule r := by simp [Sb, Sa, hcur]
          have hSc : Sc (.inl .tmp1) = [] := by simp [Sc, Sb, Sa, htmp]
          rw [hSa] at hb; rw [hSb] at hc; rw [hSc] at hd
          change totalSize Sa + (S (.inr .rules)).length = totalSize S + (encodeRulesOpt rs).length at ha
          change totalSize Sb + (S (.inr .rulesTmp)).length =
            totalSize Sa + (((encodeRule r').map some ++ [none]).reverse ++ S (.inr .rulesTmp)).length at hb
          change totalSize Sc + (encodeRule r).length =
            totalSize Sb + ((S (.inl .tmp1)).reverse ++ encodeRule r).length at hc
          change totalSize S1 + ([] : List Bool).length = totalSize Sc + ([] : List Bool).length at hd
          simp only [hrul, hlen_opt, htmp, List.length_append, List.length_reverse,
            List.length_map, List.length_singleton, List.length_nil] at ha hb hc hd
          omega
        simp only [htmp, List.length_nil] at ht1
        rw [hts1] at hrec
        exact HaltsWith.mono (HaltsWith.trans h1 hrec) (by simp only [List.length_cons]; nlinarith)

lemma run_memStart (rules trace : List Rule) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = encodeRulesOpt trace)
    (hrul : S (.inr .rules) = encodeRulesOpt rules)
    (hrtmp : S (.inr .rulesTmp) = [])
    (hcur : S (.inl .curSt) = [])
    (htmp : S (.inl .tmp1) = []) :
    if checkMem rules trace then
      ∃ (t : ℕ) (v' : Vσ),
        t ≤ trace.length * ((rules.length + 1) * (3 * (encodeRulesOpt trace).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt trace).length + 20) + 1 ∧
        (flip bind vTM.step)^[t] (some ⟨some .memStart, v, S⟩) =
          some ⟨some (.moveOpt .traceTmpToTraceMem), v',
            Function.update (Function.update S (.inr .trace) []) (.inr .traceTmp)
              ((encodeRulesOpt trace).reverse ++ S (.inr .traceTmp))⟩
    else
      HaltsWith false
        (trace.length * ((rules.length + 1) * (3 * (encodeRulesOpt trace).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt trace).length + 20) +
          totalSize S + 30)
        ⟨some .memStart, v, S⟩ := by
  induction trace generalizing v S with
  | nil =>
    simp only [checkMem, List.all_nil, ↓reduceIte]
    refine ⟨1, { v with o1 := none }, by simp, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .memStart) v S) = _
    simp only [vStmt, TM2.stepAux, htr, encodeRulesOpt, List.head?_nil, Option.isNone_none,
      Bool.cond_true, List.reverse_nil, List.nil_append]
    apply vCfg_ext; intro k
    by_cases h1 : k = .inr .traceTmp
    · subst h1; simp
    · by_cases h2 : k = .inr .trace
      · subst h2; simp [htr, encodeRulesOpt]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons r rs ih =>
    have htr_ne : (encodeRulesOpt (r :: rs)).head?.isNone = false := by
      simp [encodeRulesOpt, encodeRule, encodeNat]
    have hstep0 : vTM.step ⟨some .memStart, v, S⟩ =
        some ⟨some .memCopyRule, { v with o1 := (encodeRulesOpt (r :: rs)).head? }, S⟩ := by
      change some (TM2.stepAux (vStmt .memStart) v S) = _
      simp only [vStmt, TM2.stepAux, htr, htr_ne, Bool.cond_false]; rfl
    obtain ⟨v1, h1⟩ := run_memCopyRule r (encodeRulesOpt rs) _ S htr
    let S1 := Function.update
      (Function.update (Function.update S (.inr .trace) (encodeRulesOpt rs))
        (.inr .traceTmp) (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
      (.inl .tmp1) ((encodeRule r).reverse ++ S (.inl .tmp1))
    obtain ⟨v2, _, h2⟩ := run_moveBool .tmp1ToCurSt v1 S1
    let S2 := Function.update (Function.update S1 (.inl .tmp1) []) (.inl .curSt)
      ((S1 (.inl .tmp1)).reverse ++ S1 (.inl .curSt))
    have hS1t : (S1 (.inl .tmp1)).length = (encodeRule r).length := by simp [S1, htmp]
    have hS2_cur : S2 (.inl .curSt) = encodeRule r := by simp [S2, S1, htmp, hcur]
    have hS2_tmp : S2 (.inl .tmp1) = [] := by simp [S2]
    have hS2_rul : S2 (.inr .rules) = encodeRulesOpt rules := by simp [S2, S1, hrul]
    have hS2_rtmp : S2 (.inr .rulesTmp) = [] := by simp [S2, S1, hrtmp]
    have hcmp := run_memCmpRule_list r rules v2 S2 hS2_cur hS2_tmp hS2_rul
    have hlen_tr : (encodeRulesOpt (r :: rs)).length =
        (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
      simp [encodeRulesOpt]; omega
    have hpre := iterate_succ_of_step hstep0 (iterate_trans h1 h2)
    simp only [checkMem, List.all_cons]
    by_cases hrm : r ∈ rules
    · simp only [hrm, ↓reduceIte] at hcmp
      simp only [decide_eq_true hrm, Bool.true_and]
      obtain ⟨t3, v3, ht3, h3⟩ := hcmp
      let S3 := Function.update
        (Function.update
          (Function.update (Function.update S2 (.inl .curSt) []) (.inl .tmp1) [])
          (.inr .rulesTmp) [])
        (.inr .rules) ((S2 (.inr .rulesTmp)).reverse ++ encodeRulesOpt rules)
      have hS3_eq : S3 = Function.update (Function.update S (.inr .trace) (encodeRulesOpt rs))
          (.inr .traceTmp) (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)) := by
        funext k
        by_cases h1k : k = .inr .rules
        · subst h1k; simp [S3, S2, S1, hrtmp, hrul]
        · by_cases h2k : k = .inr .rulesTmp
          · subst h2k; simp [S3, hrtmp]
          · by_cases h3k : k = .inl .tmp1
            · subst h3k; simp [S3, htmp]
            · by_cases h4k : k = .inl .curSt
              · subst h4k; simp [S3, hcur]
              · by_cases h5k : k = .inr .traceTmp
                · subst h5k; simp [S3, S2, S1]
                · by_cases h6k : k = .inr .trace
                  · subst h6k; simp [S3, S2, S1]
                  · simp [S3, S2, S1, Function.update_of_ne h1k, Function.update_of_ne h2k,
                      Function.update_of_ne h3k, Function.update_of_ne h4k,
                      Function.update_of_ne h5k, Function.update_of_ne h6k]
      have hts3 : totalSize S3 = totalSize S := by
        rw [hS3_eq]
        set Sa := Function.update S (.inr .trace) (encodeRulesOpt rs)
        have ha := totalSize_update S (.inr .trace) (encodeRulesOpt rs)
        have hb := totalSize_update Sa (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        rw [hSa] at hb
        change totalSize Sa + (S (.inr .trace)).length = totalSize S + (encodeRulesOpt rs).length at ha
        change totalSize _ + (S (.inr .traceTmp)).length =
          totalSize Sa + (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)).length at hb
        simp only [htr, hlen_tr, List.length_append, List.length_reverse, List.length_map,
          List.length_singleton] at ha hb
        omega
      have hrec := ih v3 S3 (by rw [hS3_eq]; simp) (by rw [hS3_eq]; simp [hrul])
        (by rw [hS3_eq]; simp [hrtmp]) (by rw [hS3_eq]; simp [hcur]) (by rw [hS3_eq]; simp [htmp])
      have hstep_all := iterate_trans hpre h3
      simp only [MoveBoolCall.src, hS1t] at hstep_all
      simp only [hS2_rtmp, List.length_nil] at ht3
      cases hmrs : rs.all (fun r => decide (r ∈ rules)) with
      | true =>
        change checkMem rules rs = true at hmrs
        simp only [hmrs, ↓reduceIte] at hrec ⊢
        obtain ⟨t4, v4, ht4, h4⟩ := hrec
        have hcomb := iterate_trans hstep_all h4
        refine ⟨((encodeRule r).length + 1 + ((encodeRule r).length + 1) + 1 + t3) + t4, v4, ?_, ?_⟩
        · have hle_inner :
              (rules.length + 1) * (3 * (encodeRulesOpt rs).length + (encodeRulesOpt rules).length + 10) +
                4 * (encodeRulesOpt rs).length + 20 ≤
              (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
                (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20 := by
            have h1 : (rules.length + 1) * (3 * (encodeRulesOpt rs).length + (encodeRulesOpt rules).length + 10) ≤
                (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length + (encodeRulesOpt rules).length + 10) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have hle_rs : rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt rs).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt rs).length + 20) ≤
            rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) :=
            Nat.mul_le_mul_left _ hle_inner
          have hle_r : (rules.length + 1) * (3 * (encodeRule r).length + (encodeRulesOpt rules).length + 10) ≤
              (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length + (encodeRulesOpt rules).length + 10) :=
            Nat.mul_le_mul_left _ (by omega)
          have hmul : (r :: rs).length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) =
            ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) +
            rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) := by
            simp [List.length_cons, Nat.add_mul]; omega
          omega
        · refine hcomb.trans (vCfg_ext fun k => ?_)
          rw [hS3_eq]
          by_cases h1k : k = .inr .traceTmp
          · subst h1k; simp [encodeRulesOpt, List.reverse_append, List.append_assoc]
          · by_cases h2k : k = .inr .trace
            · subst h2k; simp []
            · simp [Function.update_of_ne h1k, Function.update_of_ne h2k]
      | false =>
        change checkMem rules rs = false at hmrs
        simp only [hmrs, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        rw [hts3] at hrec
        refine HaltsWith.mono (HaltsWith.trans hstep_all hrec) ?_
        have hle_inner :
            (rules.length + 1) * (3 * (encodeRulesOpt rs).length + (encodeRulesOpt rules).length + 10) +
              4 * (encodeRulesOpt rs).length + 20 ≤
            (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
              (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20 := by
          have h1 : (rules.length + 1) * (3 * (encodeRulesOpt rs).length + (encodeRulesOpt rules).length + 10) ≤
              (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length + (encodeRulesOpt rules).length + 10) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hle_rs : rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt rs).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt rs).length + 20) ≤
          rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) :=
          Nat.mul_le_mul_left _ hle_inner
        have hle_r : (rules.length + 1) * (3 * (encodeRule r).length + (encodeRulesOpt rules).length + 10) ≤
            (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length + (encodeRulesOpt rules).length + 10) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul : (r :: rs).length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) =
          ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) +
          rs.length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) := by
          simp [List.length_cons, Nat.add_mul]; omega
        omega
    · simp only [hrm, ↓reduceIte] at hcmp
      simp only [decide_eq_false hrm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hts2 : totalSize S2 = totalSize S + (encodeRule r).length := by
        have hS2_eq : S2 = Function.update
            (Function.update (Function.update S (.inr .trace) (encodeRulesOpt rs))
              (.inr .traceTmp) (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
            (.inl .curSt) (encodeRule r) := by
          funext k
          by_cases h1k : k = .inl .curSt
          · subst h1k; simp [hS2_cur]
          · by_cases h2k : k = .inl .tmp1
            · subst h2k; simp [S2, htmp]
            · by_cases h3k : k = .inr .traceTmp
              · subst h3k; simp [S2, S1]
              · by_cases h4k : k = .inr .trace
                · subst h4k; simp [S2, S1]
                · simp [S2, S1, Function.update_of_ne h1k, Function.update_of_ne h2k,
                    Function.update_of_ne h3k, Function.update_of_ne h4k]
        rw [hS2_eq]
        set Sa := Function.update S (.inr .trace) (encodeRulesOpt rs)
        set Sb := Function.update Sa (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
        have ha := totalSize_update S (.inr .trace) (encodeRulesOpt rs)
        have hb := totalSize_update Sa (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
        have hc := totalSize_update Sb (.inl .curSt) (encodeRule r)
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .curSt) = [] := by simp [Sb, Sa, hcur]
        rw [hSa] at hb; rw [hSb] at hc
        change totalSize Sa + (S (.inr .trace)).length = totalSize S + (encodeRulesOpt rs).length at ha
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)).length at hb
        change totalSize _ + ([] : List Bool).length = totalSize Sb + (encodeRule r).length at hc
        simp only [htr, hlen_tr, List.length_append, List.length_reverse, List.length_map,
          List.length_singleton, List.length_nil] at ha hb hc
        omega
      rw [hts2] at hcmp
      simp only [MoveBoolCall.src, hS1t] at hpre
      refine HaltsWith.mono (HaltsWith.trans hpre hcmp) ?_
      have hle_r : (rules.length + 1) * (3 * (encodeRule r).length + (encodeRulesOpt rules).length + 10) ≤
          (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length + (encodeRulesOpt rules).length + 10) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : (rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20 ≤
          (r :: rs).length * ((rules.length + 1) * (3 * (encodeRulesOpt (r :: rs)).length +
            (encodeRulesOpt rules).length + 10) + 4 * (encodeRulesOpt (r :: rs)).length + 20) := by
        simp [List.length_cons, Nat.add_mul]
      omega

/-! ### Phase 4: Per-Stack Replay Loop (`checkAllStacks`) -/

lemma encodeStackBits_eq_nil_iff (stk : List ℕ) :
    encodeStackBits stk = [] ↔ stk = [] := by
  cases stk with
  | nil => simp [encodeStackBits]
  | cons n stk =>
    simp [encodeStackBits, encodeNat]

lemma encodeStackBits_eq_encodeNat_iff (stk : List ℕ) (s : ℕ) :
    encodeStackBits stk = encodeNat s ↔ stk = [s] := by
  constructor
  · intro h
    cases stk with
    | nil =>
      simp [encodeStackBits, encodeNat] at h
    | cons n rest =>
      have h1 : parseNat (encodeNat n ++ encodeStackBits rest) = parseNat (encodeNat s ++ []) := by
        simpa [encodeStackBits] using congrArg parseNat h
      rw [parseNat_encodeNat, parseNat_encodeNat] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, hrest⟩
      have hnil : rest = [] := (encodeStackBits_eq_nil_iff rest).mp hrest
      subst hnil; rfl
  · rintro rfl
    simp [encodeStackBits]

lemma run_simSkipSt (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .simSkipSt, v, S⟩) =
        some ⟨some .simCmpK, v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (((encodeNat n).map some).reverse ++ S (.inr .traceTmp))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false) }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .simSkipSt) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]; rfl
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
      (.inr .traceTmp) (some true :: S (.inr .traceTmp))
    have hstep : vTM.step ⟨some .simSkipSt, v, S⟩ =
        some ⟨some .simSkipSt, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simSkipSt) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (vCfg_ext fun k => ?_)
    by_cases h1 : k = .inr .traceTmp
    · subst h1
      simp only [S₁, Function.update_self]
      have hrev : ((encodeNat (n + 1)).map some).reverse =
          ((encodeNat n).map some).reverse ++ [some true] := by
        simp [encodeNat, List.replicate_succ]
      rw [hrev]; simp [List.append_assoc]
    · by_cases h2 : k = .inr .trace
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_simDrainK (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest) :
    ∃ v' : Vσ, v'.flag = v.flag ∧
      (flip bind vTM.step)^[n + 1] (some ⟨some .simDrainK, v, S⟩) =
        some ⟨some (.moveBool .tmp1ToKIdxSim), v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (((encodeNat n).map some).reverse ++ S (.inr .traceTmp))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false) }, rfl, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .simDrainK) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]; rfl
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
      (.inr .traceTmp) (some true :: S (.inr .traceTmp))
    have hstep : vTM.step ⟨some .simDrainK, v, S⟩ =
        some ⟨some .simDrainK, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simDrainK) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hfl, hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', hfl, ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (vCfg_ext fun k => ?_)
    by_cases h1 : k = .inr .traceTmp
    · subst h1
      simp only [S₁, Function.update_self]
      have hrev : ((encodeNat (n + 1)).map some).reverse =
          ((encodeNat n).map some).reverse ++ [some true] := by
        simp [encodeNat, List.replicate_succ]
      rw [hrev]; simp [List.append_assoc]
    · by_cases h2 : k = .inr .trace
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma replicate_add_true (a b : ℕ) :
    List.replicate a true ++ List.replicate b true = List.replicate (a + b) true := by
  rw [List.replicate_add]

lemma run_simCmpK_aux (rk k acc : ℕ) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat rk).map some ++ rest)
    (hk : S (.inl .kIdxStk) = List.replicate k true)
    (htmp : S (.inl .tmp1) = List.replicate acc true) :
    ∃ (t : ℕ) (v' : Vσ), t ≤ rk + k + acc + 3 ∧ v'.flag = decide (k = rk) ∧
      (flip bind vTM.step)^[t] (some ⟨some .simCmpK, v, S⟩) =
        some ⟨some .simReadOp, v',
          Function.update
            (Function.update
              (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
                (((encodeNat rk).map some).reverse ++ S (.inr .traceTmp)))
              (.inl .tmp1) [])
            (.inl .kIdxStk) (List.replicate (acc + k) true)⟩ := by
  induction rk generalizing k acc v S with
  | zero =>
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
      (some false :: S (.inr .traceTmp))
    let kh := (List.replicate k true).head?
    have hstep : vTM.step ⟨some .simCmpK, v, S⟩ =
        some ⟨some (.moveBool .tmp1ToKIdxSim),
          { v with o1 := some (some false), b1 := kh, flag := kh.isNone }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simCmpK) v S) = _
      simp [vStmt, TM2.stepAux, htr', hk, S₁, kh]; rfl
    obtain ⟨v2, hfl, h2⟩ := run_moveBool .tmp1ToKIdxSim _ S₁
    have hS1t : (S₁ (.inl .tmp1)).length = acc := by simp [S₁, htmp]
    have hcomb := iterate_succ_of_step hstep h2
    refine ⟨(S₁ (.inl .tmp1)).length + 1 + 1, v2, by omega, ?_, ?_⟩
    · rw [hfl]; cases k <;> simp [kh]
    · refine hcomb.trans (vCfg_ext fun j => ?_)
      by_cases h1j : j = .inl .kIdxStk
      · subst h1j
        simp [S₁, MoveBoolCall.src, MoveBoolCall.dst, htmp, hk, List.reverse_replicate]
      · by_cases h2j : j = .inl .tmp1
        · subst h2j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst]
        · by_cases h3j : j = .inr .traceTmp
          · subst h3j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst, encodeNat]
          · by_cases h4j : j = .inr .trace
            · subst h4j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst]
            · simp [S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
                Function.update_of_ne h2j, Function.update_of_ne h3j, Function.update_of_ne h4j]
  | succ rk ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat rk).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    cases k with
    | zero =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) ((encodeNat rk).map some ++ rest))
          (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
        (.inl .kIdxStk) []
      have hstep : vTM.step ⟨some .simCmpK, v, S⟩ =
          some ⟨some .simDrainK, { v with o1 := some (some true), b1 := none, flag := false }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .simCmpK) v S) = _
        simp [vStmt, TM2.stepAux, htr', hk, S₁]; rfl
      obtain ⟨v2, hfl2, h2⟩ := run_simDrainK rk rest _ S₁ (by simp [S₁])
      let S₂ := Function.update (Function.update S₁ (.inr .trace) rest) (.inr .traceTmp)
        (((encodeNat rk).map some).reverse ++ S₁ (.inr .traceTmp))
      obtain ⟨v3, hfl3, h3⟩ := run_moveBool .tmp1ToKIdxSim v2 S₂
      have hS2t : (S₂ (.inl .tmp1)).length = acc := by simp [S₂, S₁, htmp]
      have hcomb := iterate_succ_of_step hstep (iterate_trans h2 h3)
      refine ⟨(rk + 1 + ((S₂ (.inl .tmp1)).length + 1)) + 1, v3, by omega, ?_, ?_⟩
      · rw [hfl3, hfl2]; simp
      · refine hcomb.trans (vCfg_ext fun j => ?_)
        by_cases h1j : j = .inl .kIdxStk
        · subst h1j
          simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, htmp, List.reverse_replicate]
        · by_cases h2j : j = .inl .tmp1
          · subst h2j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h3j : j = .inr .traceTmp
            · subst h3j
              simp only [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_self,
                Function.update_of_ne h1j, Function.update_of_ne h2j]
              have hrev : ((encodeNat (rk + 1)).map some).reverse =
                  ((encodeNat rk).map some).reverse ++ [some true] := by
                simp [encodeNat, List.replicate_succ]
              rw [hrev]; simp [List.append_assoc]
            · by_cases h4j : j = .inr .trace
              · subst h4j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
              · simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
                  Function.update_of_ne h2j, Function.update_of_ne h3j, Function.update_of_ne h4j]
    | succ k =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inr .trace) ((encodeNat rk).map some ++ rest))
            (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
          (.inl .kIdxStk) (List.replicate k true))
        (.inl .tmp1) (List.replicate (acc + 1) true)
      have hstep : vTM.step ⟨some .simCmpK, v, S⟩ =
          some ⟨some .simCmpK, { v with o1 := some (some true), b1 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .simCmpK) v S) = _
        simp [vStmt, TM2.stepAux, htr', hk, htmp, S₁, List.replicate_succ]; rfl
      obtain ⟨t, v', ht, hfl, hrest⟩ := ih k (acc + 1)
        { v with o1 := some (some true), b1 := some true } S₁
        (by simp [S₁]) (by simp [S₁]) (by simp [S₁])
      refine ⟨t + 1, v', by omega, ?_, ?_⟩
      · simpa using hfl
      · have hcomb := iterate_succ_of_step hstep hrest
        refine hcomb.trans (vCfg_ext fun j => ?_)
        by_cases h1j : j = .inl .kIdxStk
        · subst h1j
          simp only [S₁, Function.update_self, Nat.add_assoc, Nat.add_comm 1 k]
        · by_cases h2j : j = .inl .tmp1
          · subst h2j; simp [S₁]
          · by_cases h3j : j = .inr .traceTmp
            · subst h3j
              simp only [S₁, Function.update_self, Function.update_of_ne h1j,
                Function.update_of_ne h2j]
              have hrev : ((encodeNat (rk + 1)).map some).reverse =
                  ((encodeNat rk).map some).reverse ++ [some true] := by
                simp [encodeNat, List.replicate_succ]
              rw [hrev]; simp [List.append_assoc]
            · by_cases h4j : j = .inr .trace
              · subst h4j; simp [S₁]
              · simp [S₁, Function.update_of_ne h1j, Function.update_of_ne h2j,
                  Function.update_of_ne h3j, Function.update_of_ne h4j]

lemma run_simPush (n : ℕ) (rest : List (Option Bool)) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .simPush, v, S⟩) =
        some ⟨some .simSkipRest, v',
          Function.update
            (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              (((encodeNat n).map some).reverse ++ S (.inr .traceTmp)))
            (.inl .simStk) (List.replicate n true ++ S (.inl .simStk))⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false) }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .simPush) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    simp [vStmt, TM2.stepAux, htr', encodeNat]
    apply vCfg_ext; intro j
    by_cases h1 : j = .inl .simStk
    · subst h1; simp
    · by_cases h2 : j = .inr .traceTmp
      · subst h2; simp
      · by_cases h3 : j = .inr .trace
        · subst h3; simp []
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    let S₁ := Function.update
      (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
        (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
      (.inl .simStk) (true :: S (.inl .simStk))
    have hstep : vTM.step ⟨some .simPush, v, S⟩ =
        some ⟨some .simPush, { v with o1 := some (some true) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simPush) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (vCfg_ext fun j => ?_)
    by_cases h1 : j = .inl .simStk
    · subst h1
      simp only [S₁, Function.update_self]
      clear * -; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    · by_cases h2 : j = .inr .traceTmp
      · subst h2
        simp only [S₁, Function.update_self, Function.update_of_ne h1]
        have hrev : ((encodeNat (n + 1)).map some).reverse =
            ((encodeNat n).map some).reverse ++ [some true] := by
          simp [encodeNat, List.replicate_succ]
        rw [hrev]; simp [List.append_assoc]
      · by_cases h3 : j = .inr .trace
        · subst h3; simp [S₁]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

lemma run_simPop_eq (n : ℕ) (rest : List (Option Bool)) (simRest : List Bool)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest)
    (hsim : S (.inl .simStk) = encodeNat n ++ simRest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[n + 1] (some ⟨some .simPop, v, S⟩) =
        some ⟨some .simSkipRest, v',
          Function.update
            (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
              (((encodeNat n).map some).reverse ++ S (.inr .traceTmp)))
            (.inl .simStk) simRest⟩ := by
  induction n generalizing v S with
  | zero =>
    refine ⟨{ v with o1 := some (some false), b1 := some false }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .simPop) v S) = _
    have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
    have hsim' : S (.inl .simStk) = false :: simRest := by simpa [encodeNat] using hsim
    simp [vStmt, TM2.stepAux, htr', hsim', encodeNat]; rfl
  | succ n ih =>
    have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
      simpa [encodeNat, List.replicate_succ] using htr
    have hsim' : S (.inl .simStk) = true :: (encodeNat n ++ simRest) := by
      simpa [encodeNat, List.replicate_succ] using hsim
    let S₁ := Function.update
      (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
        (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
      (.inl .simStk) (encodeNat n ++ simRest)
    have hstep : vTM.step ⟨some .simPop, v, S⟩ =
        some ⟨some .simPop, { v with o1 := some (some true), b1 := some true }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simPop) v S) = _
      simp [vStmt, TM2.stepAux, htr', hsim', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some true), b1 := some true } S₁
      (by simp [S₁]) (by simp [S₁])
    refine ⟨v', ?_⟩
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (vCfg_ext fun j => ?_)
    by_cases h1 : j = .inl .simStk
    · subst h1; simp [S₁]
    · by_cases h2 : j = .inr .traceTmp
      · subst h2
        simp only [S₁, Function.update_self, Function.update_of_ne h1]
        have hrev : ((encodeNat (n + 1)).map some).reverse =
            ((encodeNat n).map some).reverse ++ [some true] := by
          simp [encodeNat, List.replicate_succ]
        rw [hrev]; simp [List.append_assoc]
      · by_cases h3 : j = .inr .trace
        · subst h3; simp [S₁]
        · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

lemma run_simPop_fail (n : ℕ) (rest : List (Option Bool)) (stk : List ℕ)
    (hfail : match stk with | s :: _ => s ≠ n | [] => True)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeNat n).map some ++ rest)
    (hsim : S (.inl .simStk) = encodeStackBits stk) :
    HaltsWith false (n + totalSize S + 18) ⟨some .simPop, v, S⟩ := by
  cases stk with
  | nil =>
    have hsim' : S (.inl .simStk) = [] := by simpa [encodeStackBits] using hsim
    cases n with
    | zero =>
      have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
          (some false :: S (.inr .traceTmp)))
        (.inl .simStk) []
      have hstep : vTM.step ⟨some .simPop, v, S⟩ =
          some ⟨some (.finish false 0), { v with o1 := some (some false), b1 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .simPop) v S) = _
        simp [vStmt, TM2.stepAux, htr', hsim', S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inr .trace) rest
        set Sb := Function.update Sa (.inr .traceTmp) (some false :: S (.inr .traceTmp))
        have h1 := totalSize_update S (.inr .trace) rest
        have h2 := totalSize_update Sa (.inr .traceTmp) (some false :: S (.inr .traceTmp))
        have h3 := totalSize_update Sb (.inl .simStk) []
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .simStk) = [] := by simp [Sb, Sa, hsim']
        rw [hSa] at h2; rw [hSb] at h3
        change totalSize Sa + (S (.inr .trace)).length = totalSize S + rest.length at h1
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (some false :: S (.inr .traceTmp)).length at h2
        change totalSize S₁ + ([] : List Bool).length = totalSize Sb + ([] : List Bool).length at h3
        simp only [htr', List.length_cons, List.length_nil] at h1 h2 h3; omega
      have hfin := HaltsWith.of_finish false { v with o1 := some (some false), b1 := none } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
    | succ n =>
      have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
        simpa [encodeNat, List.replicate_succ] using htr
      let S₁ := Function.update
        (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
          (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
        (.inl .simStk) []
      have hstep : vTM.step ⟨some .simPop, v, S⟩ =
          some ⟨some (.finish false 0), { v with o1 := some (some true), b1 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .simPop) v S) = _
        simp [vStmt, TM2.stepAux, htr', hsim', S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inr .trace) ((encodeNat n).map some ++ rest)
        set Sb := Function.update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h1 := totalSize_update S (.inr .trace) ((encodeNat n).map some ++ rest)
        have h2 := totalSize_update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
        have h3 := totalSize_update Sb (.inl .simStk) []
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .simStk) = [] := by simp [Sb, Sa, hsim']
        rw [hSa] at h2; rw [hSb] at h3
        change totalSize Sa + (S (.inr .trace)).length =
          totalSize S + ((encodeNat n).map some ++ rest).length at h1
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (some true :: S (.inr .traceTmp)).length at h2
        change totalSize S₁ + ([] : List Bool).length = totalSize Sb + ([] : List Bool).length at h3
        simp only [htr', List.length_cons, List.length_nil] at h1 h2 h3; omega
      have hfin := HaltsWith.of_finish false { v with o1 := some (some true), b1 := none } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | cons s stk' =>
    simp only at hfail
    have hsim' : S (.inl .simStk) = encodeNat s ++ encodeStackBits stk' := hsim
    clear hsim
    induction n generalizing s v S with
    | zero =>
      cases s with
      | zero => exact absurd rfl hfail
      | succ s =>
        have htr' : S (.inr .trace) = some false :: rest := by simpa [encodeNat] using htr
        have hsim'' : S (.inl .simStk) = true :: (encodeNat s ++ encodeStackBits stk') := by
          simpa [encodeNat, List.replicate_succ] using hsim'
        let S₁ := Function.update
          (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            (some false :: S (.inr .traceTmp)))
          (.inl .simStk) (encodeNat s ++ encodeStackBits stk')
        have hstep : vTM.step ⟨some .simPop, v, S⟩ =
            some ⟨some (.finish false 0), { v with o1 := some (some false), b1 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .simPop) v S) = _
          simp [vStmt, TM2.stepAux, htr', hsim'', S₁]; rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          set Sa := Function.update S (.inr .trace) rest
          set Sb := Function.update Sa (.inr .traceTmp) (some false :: S (.inr .traceTmp))
          have h1 := totalSize_update S (.inr .trace) rest
          have h2 := totalSize_update Sa (.inr .traceTmp) (some false :: S (.inr .traceTmp))
          have h3 := totalSize_update Sb (.inl .simStk) (encodeNat s ++ encodeStackBits stk')
          have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
          have hSb : Sb (.inl .simStk) = true :: (encodeNat s ++ encodeStackBits stk') := by
            simp [Sb, Sa, hsim'']
          rw [hSa] at h2; rw [hSb] at h3
          change totalSize Sa + (S (.inr .trace)).length = totalSize S + rest.length at h1
          change totalSize Sb + (S (.inr .traceTmp)).length =
            totalSize Sa + (some false :: S (.inr .traceTmp)).length at h2
          change totalSize S₁ + (true :: (encodeNat s ++ encodeStackBits stk')).length =
            totalSize Sb + (encodeNat s ++ encodeStackBits stk').length at h3
          simp only [htr', List.length_cons] at h1 h2 h3; omega
        have hfin := HaltsWith.of_finish false { v with o1 := some (some false), b1 := some true } S₁
        exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
    | succ n ih =>
      have htr' : S (.inr .trace) = some true :: ((encodeNat n).map some ++ rest) := by
        simpa [encodeNat, List.replicate_succ] using htr
      cases s with
      | zero =>
        have hsim'' : S (.inl .simStk) = false :: encodeStackBits stk' := by
          simpa [encodeNat] using hsim'
        let S₁ := Function.update
          (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
            (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
          (.inl .simStk) (encodeStackBits stk')
        have hstep : vTM.step ⟨some .simPop, v, S⟩ =
            some ⟨some (.finish false 0), { v with o1 := some (some true), b1 := some false }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .simPop) v S) = _
          simp [vStmt, TM2.stepAux, htr', hsim'', S₁]; rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          set Sa := Function.update S (.inr .trace) ((encodeNat n).map some ++ rest)
          set Sb := Function.update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
          have h1 := totalSize_update S (.inr .trace) ((encodeNat n).map some ++ rest)
          have h2 := totalSize_update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
          have h3 := totalSize_update Sb (.inl .simStk) (encodeStackBits stk')
          have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
          have hSb : Sb (.inl .simStk) = false :: encodeStackBits stk' := by simp [Sb, Sa, hsim'']
          rw [hSa] at h2; rw [hSb] at h3
          change totalSize Sa + (S (.inr .trace)).length =
            totalSize S + ((encodeNat n).map some ++ rest).length at h1
          change totalSize Sb + (S (.inr .traceTmp)).length =
            totalSize Sa + (some true :: S (.inr .traceTmp)).length at h2
          change totalSize S₁ + (false :: encodeStackBits stk').length =
            totalSize Sb + (encodeStackBits stk').length at h3
          simp only [htr', List.length_cons] at h1 h2 h3; omega
        have hfin := HaltsWith.of_finish false { v with o1 := some (some true), b1 := some false } S₁
        exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
      | succ s =>
        have hsim'' : S (.inl .simStk) = true :: (encodeNat s ++ encodeStackBits stk') := by
          simpa [encodeNat, List.replicate_succ] using hsim'
        let S₁ := Function.update
          (Function.update (Function.update S (.inr .trace) ((encodeNat n).map some ++ rest))
            (.inr .traceTmp) (some true :: S (.inr .traceTmp)))
          (.inl .simStk) (encodeNat s ++ encodeStackBits stk')
        have hstep : vTM.step ⟨some .simPop, v, S⟩ =
            some ⟨some .simPop, { v with o1 := some (some true), b1 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .simPop) v S) = _
          simp [vStmt, TM2.stepAux, htr', hsim'', S₁]; rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          set Sa := Function.update S (.inr .trace) ((encodeNat n).map some ++ rest)
          set Sb := Function.update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
          have h1 := totalSize_update S (.inr .trace) ((encodeNat n).map some ++ rest)
          have h2 := totalSize_update Sa (.inr .traceTmp) (some true :: S (.inr .traceTmp))
          have h3 := totalSize_update Sb (.inl .simStk) (encodeNat s ++ encodeStackBits stk')
          have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
          have hSb : Sb (.inl .simStk) = true :: (encodeNat s ++ encodeStackBits stk') := by
            simp [Sb, Sa, hsim'']
          rw [hSa] at h2; rw [hSb] at h3
          change totalSize Sa + (S (.inr .trace)).length =
            totalSize S + ((encodeNat n).map some ++ rest).length at h1
          change totalSize Sb + (S (.inr .traceTmp)).length =
            totalSize Sa + (some true :: S (.inr .traceTmp)).length at h2
          change totalSize S₁ + (true :: (encodeNat s ++ encodeStackBits stk')).length =
            totalSize Sb + (encodeNat s ++ encodeStackBits stk').length at h3
          simp only [htr', List.length_cons] at h1 h2 h3; omega
        have hnext := ih { v with o1 := some (some true), b1 := some true } S₁
          (by simp [S₁]) s (by omega) (by simp [S₁])
        exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by omega)

lemma run_simSkipRest (bs : List Bool) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = bs.map some ++ [none] ++ rest) :
    ∃ v' : Vσ,
      (flip bind vTM.step)^[bs.length + 1] (some ⟨some .simSkipRest, v, S⟩) =
        some ⟨some .simStart, v',
          Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
            ((bs.map some ++ [none]).reverse ++ S (.inr .traceTmp))⟩ := by
  induction bs generalizing v S with
  | nil =>
    refine ⟨{ v with o1 := some none }, iterate_succ_of_step ?_ rfl⟩
    change some (TM2.stepAux (vStmt .simSkipRest) v S) = _
    simp only [vStmt, TM2.stepAux, htr, List.map_nil, List.nil_append, List.cons_append,
      List.head?_cons, List.tail_cons, List.reverse_cons, List.reverse_nil]
    have hbn : (some (none : Option Bool) == some none) = true := rfl
    simp only [hbn, Bool.cond_true]
    rfl
  | cons b bs ih =>
    have htr' : S (.inr .trace) = some b :: (bs.map some ++ [none] ++ rest) := by
      simpa [List.append_assoc] using htr
    let S₁ := Function.update (Function.update S (.inr .trace) (bs.map some ++ [none] ++ rest))
      (.inr .traceTmp) (some b :: S (.inr .traceTmp))
    have hstep : vTM.step ⟨some .simSkipRest, v, S⟩ =
        some ⟨some .simSkipRest, { v with o1 := some (some b) }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .simSkipRest) v S) = _
      simp [vStmt, TM2.stepAux, htr', S₁]; rfl
    obtain ⟨v', hrest⟩ := ih { v with o1 := some (some b) } S₁ (by simp [S₁])
    refine ⟨v', ?_⟩
    rw [List.length_cons]
    have hcomb := iterate_succ_of_step hstep hrest
    refine hcomb.trans (vCfg_ext fun j => ?_)
    by_cases h1 : j = .inr .traceTmp
    · subst h1; simp [S₁, List.reverse_cons, List.append_assoc]
    · by_cases h2 : j = .inr .trace
      · subst h2; simp [S₁]
      · simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]

lemma run_simReadOp_step (op : Op) (rest : List (Option Bool)) (v : Vσ)
    (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeOp op).map some ++ rest) :
    let S' := Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
      (((encodeOp op).map some).reverse ++ S (.inr .traceTmp))
    (v.flag = false →
      ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ = some ⟨some .simSkipRest, v', S'⟩) ∧
    (v.flag = true →
      match op with
      | .nop => ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ = some ⟨some .simSkipRest, v', S'⟩
      | .push => ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ =
          some ⟨some .simPush, v', Function.update S' (.inl .simStk) (false :: S (.inl .simStk))⟩
      | .pop => ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ = some ⟨some .simPop, v', S'⟩
      | .isEmpty =>
        if (S (.inl .simStk)).isEmpty then
          ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ = some ⟨some .simSkipRest, v', S'⟩
        else
          ∃ v' : Vσ, vTM.step ⟨some .simReadOp, v, S⟩ = some ⟨some (.finish false 0), v', S'⟩) := by
  intro S'
  have hS'_eq : ∀ (b1 b2 : Bool), encodeOp op = [b1, b2] →
      Function.update
        (Function.update
          (Function.update (Function.update S (.inr .trace) (some b2 :: rest))
            (.inr .traceTmp) (some b1 :: S (.inr .traceTmp)))
          (.inr .trace) rest)
        (.inr .traceTmp) (some b2 :: some b1 :: S (.inr .traceTmp)) = S' := by
    intro b1 b2 hop
    funext j
    by_cases h1 : j = .inr .traceTmp
    · subst h1; simp [S', hop]
    · by_cases h2 : j = .inr .trace
      · subst h2; simp [S']
      · simp [S', Function.update_of_ne h1, Function.update_of_ne h2]
  constructor
  · intro hfl
    cases op with
    | nop =>
      refine ⟨{ v with o1 := some (some false), b1 := some false, b2 := some false }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq false false rfl]; rfl
    | push =>
      refine ⟨{ v with o1 := some (some true), b1 := some false, b2 := some true }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq false true rfl]; rfl
    | pop =>
      refine ⟨{ v with o1 := some (some false), b1 := some true, b2 := some false }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq true false rfl]; rfl
    | isEmpty =>
      refine ⟨{ v with o1 := some (some true), b1 := some true, b2 := some true }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq true true rfl]; rfl
  · intro hfl
    cases op with
    | nop =>
      refine ⟨{ v with o1 := some (some false), b1 := some false, b2 := some false }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq false false rfl]; rfl
    | push =>
      refine ⟨{ v with o1 := some (some true), b1 := some false, b2 := some true }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]
      rw [hS'_eq false true rfl]; rfl
    | pop =>
      refine ⟨{ v with o1 := some (some false), b1 := some true, b2 := some false }, ?_⟩
      change some (TM2.stepAux (vStmt .simReadOp) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeOp, hfl]; rw [hS'_eq true false rfl]; rfl
    | isEmpty =>
      cases hsim : S (.inl .simStk) with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        refine ⟨{ v with o1 := some (some true), b1 := none, b2 := some true }, ?_⟩
        change some (TM2.stepAux (vStmt .simReadOp) v S) = _
        simp [vStmt, TM2.stepAux, htr, encodeOp, hfl, hsim]; rw [hS'_eq true true rfl]; rfl
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        refine ⟨{ v with o1 := some (some true), b1 := some b, b2 := some true }, ?_⟩
        change some (TM2.stepAux (vStmt .simReadOp) v S) = _
        simp [vStmt, TM2.stepAux, htr, encodeOp, hfl, hsim]; rw [hS'_eq true true rfl]; rfl

lemma run_simOneRule (k : ℕ) (stk : List ℕ) (r : Rule) (rest : List (Option Bool))
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = (encodeRule r).map some ++ [none] ++ rest)
    (hk : S (.inl .kIdxStk) = List.replicate k true)
    (htmp : S (.inl .tmp1) = [])
    (hsim : S (.inl .simStk) = encodeStackBits stk) :
    match stepStack k stk r with
    | some stk' =>
      ∃ (t : ℕ) (v' : Vσ), t ≤ 2 * (encodeRule r).length + k + 10 ∧
        (flip bind vTM.step)^[t] (some ⟨some .simStart, v, S⟩) =
          some ⟨some .simStart, v',
            Function.update
              (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
                (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
              (.inl .simStk) (encodeStackBits stk')⟩
    | none =>
      HaltsWith false (2 * (encodeRule r).length + k + totalSize S + 30)
        ⟨some .simStart, v, S⟩ := by
  rcases r with ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩
  have hop_len : (encodeOp r_op).length = 2 := by cases r_op <;> rfl
  have hr_len : (encodeRule ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩).length =
      r_st + r_k + r_sym + r_nextSt + 6 := by
    simp [encodeRule, length_encodeNat, hop_len]; omega
  have htr_ne : ((encodeRule ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩).map some ++ [none] ++ rest).head?.isNone = false := by
    simp [encodeRule, encodeNat]
  have hstep0 : vTM.step ⟨some .simStart, v, S⟩ =
      some ⟨some .simSkipSt,
        { v with o1 := ((encodeRule ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩).map some ++ [none] ++ rest).head? }, S⟩ := by
    change some (TM2.stepAux (vStmt .simStart) v S) = _
    simp only [vStmt, TM2.stepAux, htr, htr_ne, Bool.cond_false]; rfl
  have htr_split : S (.inr .trace) = (encodeNat r_st).map some ++
      ((encodeNat r_k).map some ++ (encodeOp r_op).map some ++
        (encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest) := by
    simpa [encodeRule, List.map_append, List.append_assoc] using htr
  obtain ⟨v1, h1⟩ := run_simSkipSt r_st _ _ S htr_split
  let S1 := Function.update
    (Function.update S (.inr .trace)
      ((encodeNat r_k).map some ++ (encodeOp r_op).map some ++
        (encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest))
    (.inr .traceTmp) (((encodeNat r_st).map some).reverse ++ S (.inr .traceTmp))
  obtain ⟨t2, v2, ht2, hfl2, h2⟩ := run_simCmpK_aux r_k k 0
    ((encodeOp r_op).map some ++ (encodeNat r_sym).map some ++
      (encodeNat r_nextSt).map some ++ [none] ++ rest) v1 S1
    (by simp [S1, List.append_assoc]) (by simp [S1, hk]) (by simp [S1, htmp])
  let S2 := Function.update
    (Function.update
      (Function.update (Function.update S1 (.inr .trace)
        ((encodeOp r_op).map some ++ (encodeNat r_sym).map some ++
          (encodeNat r_nextSt).map some ++ [none] ++ rest))
        (.inr .traceTmp) (((encodeNat r_k).map some).reverse ++ S1 (.inr .traceTmp)))
      (.inl .tmp1) [])
    (.inl .kIdxStk) (List.replicate (0 + k) true)
  have hS2_eq : S2 = Function.update
      (Function.update S (.inr .trace)
        ((encodeOp r_op).map some ++ (encodeNat r_sym).map some ++
          (encodeNat r_nextSt).map some ++ [none] ++ rest))
      (.inr .traceTmp)
      (((encodeNat r_st ++ encodeNat r_k).map some).reverse ++ S (.inr .traceTmp)) := by
    funext j
    by_cases h1j : j = .inl .kIdxStk
    · subst h1j; simp [S2, S1, hk]
    · by_cases h2j : j = .inl .tmp1
      · subst h2j; simp [S2, S1, htmp]
      · by_cases h3j : j = .inr .traceTmp
        · subst h3j; simp [S2, S1, List.map_append, List.reverse_append, List.append_assoc]
        · by_cases h4j : j = .inr .trace
          · subst h4j; simp [S2, S1]
          · simp [S2, S1, Function.update_of_ne h1j, Function.update_of_ne h2j,
              Function.update_of_ne h3j, Function.update_of_ne h4j]
  have hpre := iterate_succ_of_step hstep0 (iterate_trans h1 h2)
  have hrop := run_simReadOp_step r_op
    ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest)
    v2 S2 (by rw [hS2_eq]; simp [List.append_assoc])
  let S3 := Function.update
    (Function.update S2 (.inr .trace)
      ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest))
    (.inr .traceTmp) (((encodeOp r_op).map some).reverse ++ S2 (.inr .traceTmp))
  have hS3_eq : S3 = Function.update
      (Function.update S (.inr .trace)
        ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest))
      (.inr .traceTmp)
      (((encodeNat r_st ++ encodeNat r_k ++ encodeOp r_op).map some).reverse ++ S (.inr .traceTmp)) := by
    funext j
    dsimp only [S3]
    rw [hS2_eq]
    by_cases h1j : j = .inr .traceTmp
    · subst h1j; simp [List.map_append, List.reverse_append, List.append_assoc]
    · by_cases h2j : j = .inr .trace
      · subst h2j; simp []
      · simp [Function.update_of_ne h1j, Function.update_of_ne h2j]
  have hts3 : totalSize S3 = totalSize S := by
    rw [hS3_eq]
    set Sa := Function.update S (.inr .trace)
      ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest)
    have ha := totalSize_update S (.inr .trace)
      ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest)
    have hb := totalSize_update Sa (.inr .traceTmp)
      (((encodeNat r_st ++ encodeNat r_k ++ encodeOp r_op).map some).reverse ++ S (.inr .traceTmp))
    have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
    rw [hSa] at hb
    change totalSize Sa + (S (.inr .trace)).length =
      totalSize S + ((encodeNat r_sym).map some ++ (encodeNat r_nextSt).map some ++ [none] ++ rest).length at ha
    change totalSize _ + (S (.inr .traceTmp)).length =
      totalSize Sa + (((encodeNat r_st ++ encodeNat r_k ++ encodeOp r_op).map some).reverse ++
        S (.inr .traceTmp)).length at hb
    simp only [htr, List.length_append, List.length_reverse, List.length_map, List.length_singleton,
      hr_len, length_encodeNat, hop_len] at ha hb
    omega
  have hfinish_same : ∀ (v' : Vσ) (S' : ∀ j : VK, List (VΓ j)) (stk' : List ℕ) (t_pre : ℕ),
      (flip bind vTM.step)^[t_pre] (some ⟨some .simStart, v, S⟩) =
        some ⟨some .simSkipRest, v', S'⟩ →
      S' = Function.update
        (Function.update (Function.update S (.inr .trace)
          ((encodeNat r_sym ++ encodeNat r_nextSt).map some ++ [none] ++ rest))
          (.inr .traceTmp)
          (((encodeNat r_st ++ encodeNat r_k ++ encodeOp r_op).map some).reverse ++ S (.inr .traceTmp)))
        (.inl .simStk) (encodeStackBits stk') →
      t_pre ≤ r_st + r_k + k + 7 →
      ∃ (t : ℕ) (v'' : Vσ), t ≤ 2 * (encodeRule ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩).length + k + 10 ∧
        (flip bind vTM.step)^[t] (some ⟨some .simStart, v, S⟩) =
          some ⟨some .simStart, v'',
            Function.update
              (Function.update (Function.update S (.inr .trace) rest) (.inr .traceTmp)
                (((encodeRule ⟨r_st, r_k, r_op, r_sym, r_nextSt⟩).map some ++ [none]).reverse ++
                  S (.inr .traceTmp)))
              (.inl .simStk) (encodeStackBits stk')⟩ := by
    intro v' S' stk' t_pre hrun hS' htpre
    obtain ⟨v'', hskip⟩ := run_simSkipRest (encodeNat r_sym ++ encodeNat r_nextSt) rest v' S'
      (by rw [hS']; simp)
    refine ⟨t_pre + ((encodeNat r_sym ++ encodeNat r_nextSt).length + 1), v'', ?_, ?_⟩
    · simp only [List.length_append, length_encodeNat]; omega
    · refine (iterate_trans hrun hskip).trans (vCfg_ext fun j => ?_)
      rw [hS']
      by_cases h1j : j = .inl .simStk
      · subst h1j; simp
      · by_cases h2j : j = .inr .traceTmp
        · subst h2j
          simp [encodeRule, List.map_append, List.reverse_append, List.append_assoc]
        · by_cases h3j : j = .inr .trace
          · subst h3j; simp []
          · simp [Function.update_of_ne h1j, Function.update_of_ne h2j, Function.update_of_ne h3j]
  have hS3_same_sim : S3 = Function.update
      (Function.update (Function.update S (.inr .trace)
        ((encodeNat r_sym ++ encodeNat r_nextSt).map some ++ [none] ++ rest))
        (.inr .traceTmp)
        (((encodeNat r_st ++ encodeNat r_k ++ encodeOp r_op).map some).reverse ++ S (.inr .traceTmp)))
      (.inl .simStk) (encodeStackBits stk) := by
    rw [hS3_eq]
    funext j
    by_cases h1j : j = .inl .simStk
    · subst h1j; simp [hsim]
    · by_cases h2j : j = .inr .traceTmp
      · subst h2j; simp []
      · by_cases h3j : j = .inr .trace
        · subst h3j; simp [List.map_append,
            List.append_assoc]
        · simp [Function.update_of_ne h1j, Function.update_of_ne h2j, Function.update_of_ne h3j]
  unfold stepStack
  by_cases hkr : k = r_k
  · have hfl_true : v2.flag = true := by rw [hfl2]; simp [hkr]
    simp only [if_pos hkr]
    have hrop2 := hrop.2 hfl_true
    cases r_op with
    | nop =>
      obtain ⟨v3, h3⟩ := hrop2
      exact hfinish_same v3 S3 stk _ (iterate_trans hpre (iterate_one h3))
        hS3_same_sim (by omega)
    | push =>
      obtain ⟨v3, h3⟩ := hrop2
      have hS2sim : S2 (.inl .simStk) = encodeStackBits stk := by rw [hS2_eq]; simp [hsim]
      let S3p := Function.update S3 (.inl .simStk) (false :: S2 (.inl .simStk))
      obtain ⟨v4, h4⟩ := run_simPush r_sym ((encodeNat r_nextSt).map some ++ [none] ++ rest) v3 S3p
        (by simp [S3p, hS3_eq, List.append_assoc])
      let S4 := Function.update
        (Function.update (Function.update S3p (.inr .trace)
          ((encodeNat r_nextSt).map some ++ [none] ++ rest))
          (.inr .traceTmp) (((encodeNat r_sym).map some).reverse ++ S3p (.inr .traceTmp)))
        (.inl .simStk) (List.replicate r_sym true ++ S3p (.inl .simStk))
      obtain ⟨v5, h5⟩ := run_simSkipRest (encodeNat r_nextSt) rest v4 S4 (by simp [S4])
      have hcomb := iterate_trans (iterate_trans (iterate_trans hpre (iterate_one h3)) h4) h5
      refine ⟨(((r_st + 1 + t2 + 1) + 1) + (r_sym + 1)) + ((encodeNat r_nextSt).length + 1), v5, ?_, ?_⟩
      · simp only [length_encodeNat]; omega
      · refine hcomb.trans (vCfg_ext fun j => ?_)
        by_cases h1j : j = .inl .simStk
        · subst h1j
          simp [S4, S3p, hS2sim, encodeStackBits_cons, encodeNat]
        · by_cases h2j : j = .inr .traceTmp
          · subst h2j
            simp [S4, S3p, hS3_eq, encodeRule, List.map_append, List.reverse_append,
              List.append_assoc]
          · by_cases h3j : j = .inr .trace
            · subst h3j; simp [S4, S3p, hS3_eq]
            · simp [S4, S3p, hS3_eq, Function.update_of_ne h1j, Function.update_of_ne h2j,
                Function.update_of_ne h3j]
    | pop =>
      obtain ⟨v3, h3⟩ := hrop2
      have hS3sim : S3 (.inl .simStk) = encodeStackBits stk := by rw [hS3_eq]; simp [hsim]
      cases hstk : stk with
      | nil =>
        have hfail := run_simPop_fail r_sym ((encodeNat r_nextSt).map some ++ [none] ++ rest) []
          trivial v3 S3 (by rw [hS3_eq]; simp [List.append_assoc]) (by simpa [hstk] using hS3sim)
        rw [hts3] at hfail
        exact HaltsWith.mono (HaltsWith.trans (iterate_trans hpre (iterate_one h3)) hfail)
          (by omega)
      | cons s stk' =>
        by_cases hsn : s = r_sym
        · subst hsn
          simp only [↓reduceIte]
          obtain ⟨v4, h4⟩ := run_simPop_eq s ((encodeNat r_nextSt).map some ++ [none] ++ rest)
            (encodeStackBits stk') v3 S3 (by rw [hS3_eq]; simp [List.append_assoc])
            (by simpa [hstk, encodeStackBits_cons] using hS3sim)
          let S4 := Function.update
            (Function.update (Function.update S3 (.inr .trace)
              ((encodeNat r_nextSt).map some ++ [none] ++ rest))
              (.inr .traceTmp) (((encodeNat s).map some).reverse ++ S3 (.inr .traceTmp)))
            (.inl .simStk) (encodeStackBits stk')
          obtain ⟨v5, h5⟩ := run_simSkipRest (encodeNat r_nextSt) rest v4 S4 (by simp [S4])
          have hcomb := iterate_trans
            (iterate_trans (iterate_trans hpre (iterate_one h3)) h4) h5
          refine ⟨(((r_st + 1 + t2 + 1) + 1) + (s + 1)) + ((encodeNat r_nextSt).length + 1), v5, ?_, ?_⟩
          · simp only [length_encodeNat]; omega
          · refine hcomb.trans (vCfg_ext fun j => ?_)
            by_cases h1j : j = .inl .simStk
            · subst h1j; simp [S4]
            · by_cases h2j : j = .inr .traceTmp
              · subst h2j
                simp [S4, hS3_eq, encodeRule, List.map_append, List.reverse_append,
                  List.append_assoc]
              · by_cases h3j : j = .inr .trace
                · subst h3j; simp [S4, hS3_eq]
                · simp [S4, hS3_eq, Function.update_of_ne h1j, Function.update_of_ne h2j,
                    Function.update_of_ne h3j]
        · simp only [hsn, ↓reduceIte]
          have hfail := run_simPop_fail r_sym ((encodeNat r_nextSt).map some ++ [none] ++ rest)
            (s :: stk') hsn v3 S3 (by rw [hS3_eq]; simp [List.append_assoc])
            (by simpa [hstk] using hS3sim)
          rw [hts3] at hfail
          exact HaltsWith.mono
            (HaltsWith.trans (iterate_trans hpre (iterate_one h3)) hfail) (by omega)
    | isEmpty =>
      have hS2sim : S2 (.inl .simStk) = encodeStackBits stk := by rw [hS2_eq]; simp [hsim]
      cases hstk : stk with
      | nil =>
        have hem : (S2 (.inl .simStk)).isEmpty = true := by simp [hS2sim, hstk, encodeStackBits]
        simp only [hem, ↓reduceIte, List.isEmpty_nil] at hrop2 ⊢
        obtain ⟨v3, h3⟩ := hrop2
        exact hfinish_same v3 S3 [] _ (iterate_trans hpre (iterate_one h3))
          (by simpa [hstk] using hS3_same_sim) (by omega)
      | cons s stk' =>
        have hne : (S2 (.inl .simStk)).isEmpty = false := by
          simp [hS2sim, hstk, encodeStackBits, encodeNat]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons] at hrop2 ⊢
        obtain ⟨v3, h3⟩ := hrop2
        have hfin := HaltsWith.of_finish false v3 S3
        rw [hts3] at hfin
        exact HaltsWith.mono
          (HaltsWith.trans (iterate_trans hpre (iterate_one h3)) hfin) (by omega)
  · have hfl_false : v2.flag = false := by rw [hfl2]; simp [hkr]
    simp only [hkr, ↓reduceIte]
    obtain ⟨v3, h3⟩ := hrop.1 hfl_false
    exact hfinish_same v3 S3 stk _ (iterate_trans hpre (iterate_one h3))
      hS3_same_sim (by omega)

lemma stepStack_bits_le (k : ℕ) (stk stk' : List ℕ) (r : Rule)
    (h : stepStack k stk r = some stk') :
    (encodeStackBits stk').length ≤ (encodeStackBits stk).length + (encodeRule r).length := by
  unfold stepStack at h
  by_cases hkr : k = r.k
  · simp only [hkr, ↓reduceIte] at h
    cases hr_op : r.op with
    | nop => rw [hr_op] at h; cases h; omega
    | push =>
      rw [hr_op] at h; cases h
      have hsym_le : r.sym + 1 ≤ (encodeRule r).length := by
        simp [encodeRule, length_encodeNat]; omega
      simp [encodeStackBits_cons, length_encodeNat]; omega
    | pop =>
      rw [hr_op] at h
      cases stk with
      | nil => cases h
      | cons s rest =>
        simp only at h
        by_cases heq : s = r.sym
        · simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst h; simp [encodeStackBits_cons]; omega
        · simp [heq] at h
    | isEmpty =>
      rw [hr_op] at h
      by_cases hem : stk.isEmpty
      · simp only [hem, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [encodeStackBits]
      · simp [hem] at h
  · simp only [hkr, ↓reduceIte, Option.some.injEq] at h
    subst h; omega

lemma replayStack_bits_le (k : ℕ) (stk stk' : List ℕ) (rs : List Rule)
    (h : replayStack k stk rs = some stk') :
    (encodeStackBits stk').length ≤ (encodeStackBits stk).length + (encodeRulesOpt rs).length := by
  induction rs generalizing stk with
  | nil => cases h; simp [encodeRulesOpt]
  | cons r rs ih =>
    simp only [replayStack] at h
    cases hst : stepStack k stk r with
    | none => simp [hst] at h
    | some stk1 =>
      rw [hst, Option.bind_some] at h
      have h1 := stepStack_bits_le k stk stk1 r hst
      have h2 := ih stk1 h
      have hlen : (encodeRulesOpt (r :: rs)).length =
          (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
        simp [encodeRulesOpt]; omega
      omega

lemma run_simPass (k : ℕ) (stk : List ℕ) (rs : List Rule) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (htr : S (.inr .trace) = encodeRulesOpt rs)
    (hk : S (.inl .kIdxStk) = List.replicate k true)
    (htmp : S (.inl .tmp1) = [])
    (hsim : S (.inl .simStk) = encodeStackBits stk) :
    match replayStack k stk rs with
    | some stk' =>
      ∃ (t : ℕ) (v' : Vσ),
        t ≤ 3 * (encodeRulesOpt rs).length + rs.length * (k + 12) +
            (S (.inr .traceTmp)).length + 5 ∧
        (flip bind vTM.step)^[t] (some ⟨some .simStart, v, S⟩) =
          some ⟨some .checkFinalK1, v',
            Function.update
              (Function.update
                (Function.update S (.inr .traceTmp) [])
                (.inr .trace) ((S (.inr .traceTmp)).reverse ++ encodeRulesOpt rs))
              (.inl .simStk) (encodeStackBits stk')⟩
    | none =>
      HaltsWith false
        (3 * (encodeRulesOpt rs).length + rs.length * (k + 12) + totalSize S + 35)
        ⟨some .simStart, v, S⟩ := by
  induction rs generalizing stk v S with
  | nil =>
    simp only [replayStack]
    have hstep0 : vTM.step ⟨some .simStart, v, S⟩ =
        some ⟨some (.moveOpt .traceTmpToTraceSim), { v with o1 := none }, S⟩ := by
      change some (TM2.stepAux (vStmt .simStart) v S) = _
      simp [vStmt, TM2.stepAux, htr, encodeRulesOpt]; rfl
    obtain ⟨v1, _, h1⟩ := run_moveOpt .traceTmpToTraceSim { v with o1 := none } S
    have hcomb := iterate_succ_of_step hstep0 h1
    refine ⟨(S (.inr .traceTmp)).length + 1 + 1, v1, by simp []; omega, ?_⟩
    refine hcomb.trans (vCfg_ext fun j => ?_)
    by_cases h1j : j = .inl .simStk
    · subst h1j; simp [MoveOptCall.src, MoveOptCall.dst, hsim]
    · by_cases h2j : j = .inr .trace
      · subst h2j; simp [MoveOptCall.src, MoveOptCall.dst, htr, encodeRulesOpt]
      · by_cases h3j : j = .inr .traceTmp
        · subst h3j; simp [MoveOptCall.src, MoveOptCall.dst]
        · simp [MoveOptCall.src, MoveOptCall.dst, Function.update_of_ne h1j,
            Function.update_of_ne h2j, Function.update_of_ne h3j]
  | cons r rs ih =>
    have hone := run_simOneRule k stk r (encodeRulesOpt rs) v S htr hk htmp hsim
    have hlen_tr : (encodeRulesOpt (r :: rs)).length =
        (encodeRule r).length + 1 + (encodeRulesOpt rs).length := by
      simp [encodeRulesOpt]; omega
    simp only [replayStack]
    cases hst : stepStack k stk r with
    | none =>
      rw [hst] at hone
      simp only [Option.bind_none]
      exact HaltsWith.mono hone (by simp only [List.length_cons, Nat.add_mul]; omega)
    | some stk1 =>
      rw [hst] at hone
      simp only [Option.bind_some]
      obtain ⟨t1, v1, ht1, h1⟩ := hone
      let S1 := Function.update
        (Function.update (Function.update S (.inr .trace) (encodeRulesOpt rs)) (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)))
        (.inl .simStk) (encodeStackBits stk1)
      have hsim_grow : (encodeStackBits stk1).length ≤ (encodeStackBits stk).length + (encodeRule r).length :=
        stepStack_bits_le k stk stk1 r hst
      have hts1 : totalSize S1 ≤ totalSize S + (encodeRule r).length := by
        set Sa := Function.update S (.inr .trace) (encodeRulesOpt rs)
        set Sb := Function.update Sa (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
        have ha := totalSize_update S (.inr .trace) (encodeRulesOpt rs)
        have hb := totalSize_update Sa (.inr .traceTmp)
          (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp))
        have hc := totalSize_update Sb (.inl .simStk) (encodeStackBits stk1)
        have hSa : Sa (.inr .traceTmp) = S (.inr .traceTmp) := by simp [Sa]
        have hSb : Sb (.inl .simStk) = encodeStackBits stk := by simp [Sb, Sa, hsim]
        rw [hSa] at hb; rw [hSb] at hc
        change totalSize Sa + (S (.inr .trace)).length = totalSize S + (encodeRulesOpt rs).length at ha
        change totalSize Sb + (S (.inr .traceTmp)).length =
          totalSize Sa + (((encodeRule r).map some ++ [none]).reverse ++ S (.inr .traceTmp)).length at hb
        change totalSize S1 + (encodeStackBits stk).length =
          totalSize Sb + (encodeStackBits stk1).length at hc
        simp only [htr, hlen_tr, List.length_append, List.length_reverse, List.length_map,
          List.length_singleton] at ha hb
        omega
      have hrec := ih stk1 v1 S1 (by simp [S1]) (by simp [S1, hk]) (by simp [S1, htmp]) (by simp [S1])
      cases hrep : replayStack k stk1 rs with
      | none =>
        rw [hrep] at hrec
        refine HaltsWith.mono (HaltsWith.trans h1 hrec) ?_
        have hmul : (r :: rs).length * (k + 12) = (k + 12) + rs.length * (k + 12) := by
          simp [List.length_cons, Nat.add_mul]; omega
        omega
      | some stk' =>
        rw [hrep] at hrec
        obtain ⟨t2, v2, ht2, h2⟩ := hrec
        have hS1tt : (S1 (.inr .traceTmp)).length =
            (encodeRule r).length + 1 + (S (.inr .traceTmp)).length := by
          simp [S1]; omega
        refine ⟨t1 + t2, v2, ?_, ?_⟩
        · have hmul : (r :: rs).length * (k + 12) = (k + 12) + rs.length * (k + 12) := by
            simp [List.length_cons, Nat.add_mul]; omega
          omega
        · refine (iterate_trans h1 h2).trans (vCfg_ext fun j => ?_)
          by_cases h1j : j = .inl .simStk
          · subst h1j; simp [S1]
          · by_cases h2j : j = .inr .trace
            · subst h2j
              simp [S1, encodeRulesOpt, List.reverse_append, List.append_assoc]
            · by_cases h3j : j = .inr .traceTmp
              · subst h3j; simp [S1]
              · simp [S1, Function.update_of_ne h1j, Function.update_of_ne h2j,
                  Function.update_of_ne h3j]

lemma run_checkFinalK1_aux (k k1 acc : ℕ) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hk : S (.inl .kIdxStk) = List.replicate k true)
    (hk1 : S (.inl .k1Stk) = List.replicate k1 true)
    (ht1 : S (.inl .tmp1) = List.replicate acc true)
    (ht2 : S (.inl .tmp2) = List.replicate acc true) :
    ∃ (t : ℕ) (v' : Vσ), t ≤ 2 * (k + k1) + 2 * acc + 6 ∧ v'.flag = decide (k = k1) ∧
      (flip bind vTM.step)^[t] (some ⟨some .checkFinalK1, v, S⟩) =
        some ⟨some .checkFinalSim, v',
          Function.update
            (Function.update
              (Function.update (Function.update S (.inl .tmp1) []) (.inl .tmp2) [])
              (.inl .kIdxStk) (List.replicate (acc + k) true))
            (.inl .k1Stk) (List.replicate (acc + k1) true)⟩ := by
  induction k generalizing k1 acc v S with
  | zero =>
    cases k1 with
    | zero =>
      let S₁ := Function.update (Function.update S (.inl .kIdxStk) []) (.inl .k1Stk) []
      have hstep : vTM.step ⟨some .checkFinalK1, v, S⟩ =
          some ⟨some (.moveBool .tmp1ToKIdxFinal),
            { v with b1 := none, b2 := none, flag := true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalK1) v S) = _
        simp [vStmt, TM2.stepAux, hk, hk1, S₁]; rfl
      obtain ⟨v2, hfl2, h2⟩ := run_moveBool .tmp1ToKIdxFinal _ S₁
      let S₂ := Function.update (Function.update S₁ (.inl .tmp1) []) (.inl .kIdxStk)
        ((S₁ (.inl .tmp1)).reverse ++ S₁ (.inl .kIdxStk))
      obtain ⟨v3, hfl3, h3⟩ := run_moveBool .tmp2ToK1Final v2 S₂
      have hcomb := iterate_succ_of_step hstep (iterate_trans h2 h3)
      have ht1' : (S₁ (.inl .tmp1)).length = acc := by simp [S₁, ht1]
      have ht2' : (S₂ (.inl .tmp2)).length = acc := by simp [S₂, S₁, ht2]
      refine ⟨((S₁ (.inl .tmp1)).length + 1 + ((S₂ (.inl .tmp2)).length + 1)) + 1, v3,
        by simp [ht1', ht2']; omega, by rw [hfl3, hfl2]; simp, ?_⟩
      refine hcomb.trans (vCfg_ext fun j => ?_)
      by_cases h1j : j = .inl .k1Stk
      · subst h1j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, ht2, List.reverse_replicate]
      · by_cases h2j : j = .inl .kIdxStk
        · subst h2j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, ht1, List.reverse_replicate]
        · by_cases h3j : j = .inl .tmp2
          · subst h3j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h4j : j = .inl .tmp1
            · subst h4j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
            · simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
                Function.update_of_ne h2j, Function.update_of_ne h3j, Function.update_of_ne h4j]
    | succ k1 =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inl .kIdxStk) []) (.inl .k1Stk) (List.replicate k1 true))
        (.inl .tmp2) (List.replicate (acc + 1) true)
      have hstep : vTM.step ⟨some .checkFinalK1, v, S⟩ =
          some ⟨some (.moveBool .tmp1ToKIdxFinal),
            { v with b1 := none, b2 := some true, flag := false }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalK1) v S) = _
        simp [vStmt, TM2.stepAux, hk, hk1, ht2, S₁, List.replicate_succ]; rfl
      obtain ⟨v2, hfl2, h2⟩ := run_moveBool .tmp1ToKIdxFinal _ S₁
      let S₂ := Function.update (Function.update S₁ (.inl .tmp1) []) (.inl .kIdxStk)
        ((S₁ (.inl .tmp1)).reverse ++ S₁ (.inl .kIdxStk))
      obtain ⟨v3, hfl3, h3⟩ := run_moveBool .tmp2ToK1Final v2 S₂
      have hcomb := iterate_succ_of_step hstep (iterate_trans h2 h3)
      have ht1' : (S₁ (.inl .tmp1)).length = acc := by simp [S₁, ht1]
      have ht2' : (S₂ (.inl .tmp2)).length = acc + 1 := by simp [S₂, S₁]
      refine ⟨((S₁ (.inl .tmp1)).length + 1 + ((S₂ (.inl .tmp2)).length + 1)) + 1, v3,
        by simp [ht1', ht2']; omega, by rw [hfl3, hfl2]; simp, ?_⟩
      refine hcomb.trans (vCfg_ext fun j => ?_)
      by_cases h1j : j = .inl .k1Stk
      · subst h1j
        simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_replicate,
          Nat.add_assoc, Nat.add_comm 1 k1]
      · by_cases h2j : j = .inl .kIdxStk
        · subst h2j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, ht1, List.reverse_replicate]
        · by_cases h3j : j = .inl .tmp2
          · subst h3j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h4j : j = .inl .tmp1
            · subst h4j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
            · simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
                Function.update_of_ne h2j, Function.update_of_ne h3j, Function.update_of_ne h4j]
  | succ k ih =>
    cases k1 with
    | zero =>
      let S₁ := Function.update
        (Function.update (Function.update S (.inl .kIdxStk) (List.replicate k true)) (.inl .k1Stk) [])
        (.inl .tmp1) (List.replicate (acc + 1) true)
      have hstep : vTM.step ⟨some .checkFinalK1, v, S⟩ =
          some ⟨some (.moveBool .tmp1ToKIdxFinal),
            { v with b1 := some true, b2 := none, flag := false }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalK1) v S) = _
        simp [vStmt, TM2.stepAux, hk, hk1, ht1, S₁, List.replicate_succ]; rfl
      obtain ⟨v2, hfl2, h2⟩ := run_moveBool .tmp1ToKIdxFinal _ S₁
      let S₂ := Function.update (Function.update S₁ (.inl .tmp1) []) (.inl .kIdxStk)
        ((S₁ (.inl .tmp1)).reverse ++ S₁ (.inl .kIdxStk))
      obtain ⟨v3, hfl3, h3⟩ := run_moveBool .tmp2ToK1Final v2 S₂
      have hcomb := iterate_succ_of_step hstep (iterate_trans h2 h3)
      have ht1' : (S₁ (.inl .tmp1)).length = acc + 1 := by simp [S₁]
      have ht2' : (S₂ (.inl .tmp2)).length = acc := by simp [S₂, S₁, ht2]
      refine ⟨((S₁ (.inl .tmp1)).length + 1 + ((S₂ (.inl .tmp2)).length + 1)) + 1, v3,
        by simp [ht1', ht2']; omega, by rw [hfl3, hfl2]; simp, ?_⟩
      refine hcomb.trans (vCfg_ext fun j => ?_)
      by_cases h1j : j = .inl .k1Stk
      · subst h1j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, ht2, List.reverse_replicate]
      · by_cases h2j : j = .inl .kIdxStk
        · subst h2j
          simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, List.reverse_replicate,
            Nat.add_assoc, Nat.add_comm 1 k]
        · by_cases h3j : j = .inl .tmp2
          · subst h3j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
          · by_cases h4j : j = .inl .tmp1
            · subst h4j; simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst]
            · simp [S₂, S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
                Function.update_of_ne h2j, Function.update_of_ne h3j, Function.update_of_ne h4j]
    | succ k1 =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S (.inl .kIdxStk) (List.replicate k true))
            (.inl .k1Stk) (List.replicate k1 true))
          (.inl .tmp1) (List.replicate (acc + 1) true))
        (.inl .tmp2) (List.replicate (acc + 1) true)
      have hstep : vTM.step ⟨some .checkFinalK1, v, S⟩ =
          some ⟨some .checkFinalK1, { v with b1 := some true, b2 := some true }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalK1) v S) = _
        simp [vStmt, TM2.stepAux, hk, hk1, ht1, ht2, S₁, List.replicate_succ]; rfl
      obtain ⟨t, v', ht, hfl, hrest⟩ := ih k1 (acc + 1)
        { v with b1 := some true, b2 := some true } S₁
        (by simp [S₁]) (by simp [S₁]) (by simp [S₁]) (by simp [S₁])
      refine ⟨t + 1, v', by omega, by simpa using hfl, ?_⟩
      refine (iterate_succ_of_step hstep hrest).trans (vCfg_ext fun j => ?_)
      by_cases h1j : j = .inl .k1Stk
      · subst h1j; simp [S₁, Nat.add_assoc, Nat.add_comm 1 k1]
      · by_cases h2j : j = .inl .kIdxStk
        · subst h2j; simp [S₁, Nat.add_assoc, Nat.add_comm 1 k]
        · by_cases h3j : j = .inl .tmp2
          · subst h3j; simp [S₁]
          · by_cases h4j : j = .inl .tmp1
            · subst h4j; simp [S₁]
            · simp [S₁, Function.update_of_ne h1j, Function.update_of_ne h2j,
                Function.update_of_ne h3j, Function.update_of_ne h4j]

lemma run_checkFinalSim_eq (n acc : ℕ) (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hfl : v.flag = true)
    (hout : S (.inl .outSymStk) = List.replicate n true)
    (ht1 : S (.inl .tmp1) = List.replicate acc true)
    (hsim : S (.inl .simStk) = encodeNat n) :
    ∃ (t : ℕ) (v' : Vσ), t ≤ 2 * n + acc + 3 ∧
      (flip bind vTM.step)^[t] (some ⟨some .checkFinalSim, v, S⟩) =
        some ⟨some .nextStack, v',
          Function.update
            (Function.update (Function.update S (.inl .simStk) []) (.inl .tmp1) [])
            (.inl .outSymStk) (List.replicate (acc + n) true)⟩ := by
  induction n generalizing acc v S with
  | zero =>
    have hsim' : S (.inl .simStk) = [false] := by simpa [encodeNat] using hsim
    let S₁ := Function.update (Function.update S (.inl .outSymStk) []) (.inl .simStk) []
    have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
        some ⟨some (.moveBool .tmp1ToOutSym), { v with b1 := none, b2 := some false }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
      simp [vStmt, TM2.stepAux, hfl, hout, hsim', S₁]; rfl
    obtain ⟨v2, _, h2⟩ := run_moveBool .tmp1ToOutSym _ S₁
    have ht1' : (S₁ (.inl .tmp1)).length = acc := by simp [S₁, ht1]
    refine ⟨(S₁ (.inl .tmp1)).length + 1 + 1, v2, by omega, ?_⟩
    refine (iterate_succ_of_step hstep h2).trans (vCfg_ext fun j => ?_)
    by_cases h1j : j = .inl .outSymStk
    · subst h1j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst, ht1, List.reverse_replicate]
    · by_cases h2j : j = .inl .tmp1
      · subst h2j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst]
      · by_cases h3j : j = .inl .simStk
        · subst h3j; simp [S₁, MoveBoolCall.src, MoveBoolCall.dst]
        · simp [S₁, MoveBoolCall.src, MoveBoolCall.dst, Function.update_of_ne h1j,
            Function.update_of_ne h2j, Function.update_of_ne h3j]
  | succ n ih =>
    have hsim' : S (.inl .simStk) = true :: encodeNat n := by
      simpa [encodeNat, List.replicate_succ] using hsim
    let S₁ := Function.update
      (Function.update (Function.update S (.inl .outSymStk) (List.replicate n true))
        (.inl .simStk) (encodeNat n))
      (.inl .tmp1) (List.replicate (acc + 1) true)
    have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
        some ⟨some .checkFinalSim, { v with b1 := some true, b2 := some true }, S₁⟩ := by
      change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
      simp [vStmt, TM2.stepAux, hfl, hout, hsim', ht1, S₁, List.replicate_succ]; rfl
    obtain ⟨t, v', ht, hrest⟩ := ih (acc + 1) { v with b1 := some true, b2 := some true } S₁
      hfl (by simp [S₁]) (by simp [S₁]) (by simp [S₁])
    refine ⟨t + 1, v', by omega, ?_⟩
    refine (iterate_succ_of_step hstep hrest).trans (vCfg_ext fun j => ?_)
    by_cases h1j : j = .inl .outSymStk
    · subst h1j; simp [S₁, Nat.add_assoc, Nat.add_comm 1 n]
    · by_cases h2j : j = .inl .tmp1
      · subst h2j; simp [S₁]
      · by_cases h3j : j = .inl .simStk
        · subst h3j; simp [S₁]
        · simp [S₁, Function.update_of_ne h1j, Function.update_of_ne h2j, Function.update_of_ne h3j]

lemma run_checkFinalSim_ne (n : ℕ) (bs : List Bool) (hne : bs ≠ encodeNat n)
    (v : Vσ) (S : ∀ k : VK, List (VΓ k))
    (hfl : v.flag = true)
    (hout : S (.inl .outSymStk) = List.replicate n true)
    (hsim : S (.inl .simStk) = bs) :
    HaltsWith false (n + totalSize S + 20) ⟨some .checkFinalSim, v, S⟩ := by
  induction n generalizing bs v S with
  | zero =>
    cases bs with
    | nil =>
      let S₁ := Function.update (Function.update S (.inl .outSymStk) []) (.inl .simStk) []
      have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
          some ⟨some (.finish false 0), { v with b1 := none, b2 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
        simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁]; rfl
      have hts : totalSize S₁ = totalSize S := by
        set Sa := Function.update S (.inl .outSymStk) []
        have h1 := totalSize_update S (.inl .outSymStk) []
        have h2 := totalSize_update Sa (.inl .simStk) []
        have hSa : Sa (.inl .simStk) = [] := by simp [Sa, hsim]
        rw [hSa] at h2
        change totalSize Sa + (S (.inl .outSymStk)).length = totalSize S + 0 at h1
        change totalSize S₁ + 0 = totalSize Sa + 0 at h2
        simp only [hout, List.length_replicate] at h1; omega
      have hfin := HaltsWith.of_finish false { v with b1 := none, b2 := none } S₁
      rw [hts] at hfin
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
    | cons b bs =>
      cases b with
      | true =>
        let S₁ := Function.update (Function.update S (.inl .outSymStk) []) (.inl .simStk) bs
        have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
            some ⟨some (.finish false 0), { v with b1 := none, b2 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
          simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁]; rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          set Sa := Function.update S (.inl .outSymStk) []
          have h1 := totalSize_update S (.inl .outSymStk) []
          have h2 := totalSize_update Sa (.inl .simStk) bs
          have hSa : Sa (.inl .simStk) = true :: bs := by simp [Sa, hsim]
          rw [hSa] at h2
          change totalSize Sa + (S (.inl .outSymStk)).length = totalSize S + 0 at h1
          change totalSize S₁ + (true :: bs).length = totalSize Sa + bs.length at h2
          simp only [hout, List.length_replicate, List.length_cons] at h1 h2; omega
        have hfin := HaltsWith.of_finish false { v with b1 := none, b2 := some true } S₁
        exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
      | false =>
        cases bs with
        | nil => exact absurd rfl hne
        | cons c cs =>
          let S₁ := Function.update (Function.update S (.inl .outSymStk) []) (.inl .simStk) (c :: cs)
          have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
              some ⟨some (.finish false 0), { v with b1 := some c, b2 := some false }, S₁⟩ := by
            change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
            simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁]; rfl
          have hts : totalSize S₁ + 1 = totalSize S := by
            set Sa := Function.update S (.inl .outSymStk) []
            have h1 := totalSize_update S (.inl .outSymStk) []
            have h2 := totalSize_update Sa (.inl .simStk) (c :: cs)
            have hSa : Sa (.inl .simStk) = false :: c :: cs := by simp [Sa, hsim]
            rw [hSa] at h2
            change totalSize Sa + (S (.inl .outSymStk)).length = totalSize S + 0 at h1
            change totalSize S₁ + (false :: c :: cs).length = totalSize Sa + (c :: cs).length at h2
            simp only [hout, List.length_replicate, List.length_cons] at h1 h2; omega
          have hfin := HaltsWith.of_finish false { v with b1 := some c, b2 := some false } S₁
          exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
  | succ n ih =>
    cases bs with
    | nil =>
      let S₁ := Function.update (Function.update S (.inl .outSymStk) (List.replicate n true))
        (.inl .simStk) []
      have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
          some ⟨some (.finish false 0), { v with b1 := some true, b2 := none }, S₁⟩ := by
        change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
        simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁, List.replicate_succ]; rfl
      have hts : totalSize S₁ + 1 = totalSize S := by
        set Sa := Function.update S (.inl .outSymStk) (List.replicate n true)
        have h1 := totalSize_update S (.inl .outSymStk) (List.replicate n true)
        have h2 := totalSize_update Sa (.inl .simStk) []
        have hSa : Sa (.inl .simStk) = [] := by simp [Sa, hsim]
        rw [hSa] at h2
        change totalSize Sa + (S (.inl .outSymStk)).length =
          totalSize S + (List.replicate n true).length at h1
        change totalSize S₁ + 0 = totalSize Sa + 0 at h2
        simp only [hout, List.length_replicate] at h1; omega
      have hfin := HaltsWith.of_finish false { v with b1 := some true, b2 := none } S₁
      exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
    | cons b bs =>
      cases b with
      | false =>
        let S₁ := Function.update (Function.update S (.inl .outSymStk) (List.replicate n true))
          (.inl .simStk) bs
        have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
            some ⟨some (.finish false 0), { v with b1 := some true, b2 := some false }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
          simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁, List.replicate_succ]; rfl
        have hts : totalSize S₁ + 2 = totalSize S := by
          set Sa := Function.update S (.inl .outSymStk) (List.replicate n true)
          have h1 := totalSize_update S (.inl .outSymStk) (List.replicate n true)
          have h2 := totalSize_update Sa (.inl .simStk) bs
          have hSa : Sa (.inl .simStk) = false :: bs := by simp [Sa, hsim]
          rw [hSa] at h2
          change totalSize Sa + (S (.inl .outSymStk)).length =
            totalSize S + (List.replicate n true).length at h1
          change totalSize S₁ + (false :: bs).length = totalSize Sa + bs.length at h2
          simp only [hout, List.length_replicate, List.length_cons] at h1 h2; omega
        have hfin := HaltsWith.of_finish false { v with b1 := some true, b2 := some false } S₁
        exact HaltsWith.mono (HaltsWith.of_step hstep hfin) (by omega)
      | true =>
        have hne' : bs ≠ encodeNat n := by
          intro h; apply hne; simp [encodeNat, List.replicate_succ, h]
        let S₁ := Function.update
          (Function.update (Function.update S (.inl .outSymStk) (List.replicate n true))
            (.inl .simStk) bs)
          (.inl .tmp1) (true :: S (.inl .tmp1))
        have hstep : vTM.step ⟨some .checkFinalSim, v, S⟩ =
            some ⟨some .checkFinalSim, { v with b1 := some true, b2 := some true }, S₁⟩ := by
          change some (TM2.stepAux (vStmt .checkFinalSim) v S) = _
          simp [vStmt, TM2.stepAux, hfl, hout, hsim, S₁, List.replicate_succ]; rfl
        have hts : totalSize S₁ + 1 = totalSize S := by
          set Sa := Function.update S (.inl .outSymStk) (List.replicate n true)
          set Sb := Function.update Sa (.inl .simStk) bs
          have h1 := totalSize_update S (.inl .outSymStk) (List.replicate n true)
          have h2 := totalSize_update Sa (.inl .simStk) bs
          have h3 := totalSize_update Sb (.inl .tmp1) (true :: S (.inl .tmp1))
          have hSa : Sa (.inl .simStk) = true :: bs := by simp [Sa, hsim]
          have hSb : Sb (.inl .tmp1) = S (.inl .tmp1) := by simp [Sb, Sa]
          rw [hSa] at h2; rw [hSb] at h3
          change totalSize Sa + (S (.inl .outSymStk)).length =
            totalSize S + (List.replicate n true).length at h1
          change totalSize Sb + (true :: bs).length = totalSize Sa + bs.length at h2
          change totalSize S₁ + (S (.inl .tmp1)).length =
            totalSize Sb + (true :: S (.inl .tmp1)).length at h3
          simp only [hout, List.length_replicate, List.length_cons] at h1 h2 h3; omega
        have hnext := ih bs hne' { v with b1 := some true, b2 := some true } S₁
          hfl (by simp [S₁]) (by simp [S₁])
        exact HaltsWith.mono (HaltsWith.of_step hstep hnext) (by omega)

def checkStacksFrom (spec : FlatSpec) (x w : List Bool) (trace : List Rule) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, d + 1 => checkOneStack spec x w trace k && checkStacksFrom spec x w trace (k + 1) d

lemma checkStacksFrom_eq_range (spec : FlatSpec) (x w : List Bool) (trace : List Rule) :
    ∀ (d k : ℕ), checkStacksFrom spec x w trace k d =
      (List.range' k d).all (checkOneStack spec x w trace) := by
  intro d
  induction d with
  | zero => intro k; rfl
  | succ d ih =>
    intro k
    simp [checkStacksFrom, List.range'_succ, ih]

lemma checkStacksFrom_zero (spec : FlatSpec) (x w : List Bool) (trace : List Rule) :
    checkStacksFrom spec x w trace 0 spec.numStacks = checkAllStacks spec x w trace := by
  rw [checkStacksFrom_eq_range, checkAllStacks, List.range_eq_range']

lemma run_allStacksLoop (spec : FlatSpec) (x w : List Bool) (trace : List Rule) :
    ∀ (d k : ℕ), k + (d + 1) = spec.numStacks →
      ∀ (v : Vσ) (S : ∀ j : VK, List (VΓ j)),
        S (.inr .trace) = encodeRulesOpt trace →
        S (.inr .traceTmp) = [] →
        S (.inl .numStk) = List.replicate (d + 1) true →
        S (.inl .kIdxStk) = List.replicate k true →
        S (.inl .k1Stk) = List.replicate spec.k1 true →
        S (.inl .outSymStk) = List.replicate spec.outTrueSym true →
        S (.inl .tmp1) = [] →
        S (.inl .tmp2) = [] →
        S (.inl .simStk) = encodeStackBits (initStack x w k) →
        HaltsWith (checkStacksFrom spec x w trace k (d + 1))
          ((d + 1) * (4 * (encodeRulesOpt trace).length + trace.length * (spec.numStacks + 12) +
              2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 40) + totalSize S + 40)
          ⟨some .simStart, v, S⟩ := by
  intro d
  induction d with
  | zero =>
    intro k hk_eq v S htr htrTmp hnum hk hk1 hout ht1 ht2 hsim
    have hk_lt : k < spec.numStacks := by omega
    have hpass := run_simPass k (initStack x w k) trace v S htr hk ht1 hsim
    simp only [checkStacksFrom, Bool.and_true, checkOneStack]
    cases hrep : replayStack k (initStack x w k) trace with
    | none =>
      rw [hrep] at hpass
      refine HaltsWith.mono hpass ?_
      have h1 : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    | some stk' =>
      rw [hrep] at hpass
      obtain ⟨t1, v1, ht1_le, h1⟩ := hpass
      simp only [htrTmp, List.length_nil] at ht1_le
      let S1 := Function.update
        (Function.update (Function.update S (.inr .traceTmp) []) (.inr .trace)
          ((S (.inr .traceTmp)).reverse ++ encodeRulesOpt trace))
        (.inl .simStk) (encodeStackBits stk')
      have hS1_eq : S1 = Function.update S (.inl .simStk) (encodeStackBits stk') := by
        funext j
        by_cases h1j : j = .inl .simStk
        · subst h1j; simp [S1]
        · by_cases h2j : j = .inr .trace
          · subst h2j; simp [S1, htrTmp, htr]
          · by_cases h3j : j = .inr .traceTmp
            · subst h3j; simp [S1, htrTmp]
            · simp [S1, Function.update_of_ne h1j, Function.update_of_ne h2j,
                Function.update_of_ne h3j]
      have hts1 : totalSize S1 ≤ totalSize S + (encodeRulesOpt trace).length := by
        have hstk'_le := replayStack_bits_le k (initStack x w k) stk' trace hrep
        rw [hS1_eq]
        have h := totalSize_update S (.inl .simStk) (encodeStackBits stk')
        rw [hsim] at h; omega
      obtain ⟨t2, v2, ht2_le, hfl2, h2⟩ := run_checkFinalK1_aux k spec.k1 0 v1 S1
        (by simp [S1, hk]) (by simp [S1, hk1]) (by simp [S1, ht1]) (by simp [S1, ht2])
      let S2 := Function.update
        (Function.update
          (Function.update (Function.update S1 (.inl .tmp1) []) (.inl .tmp2) [])
          (.inl .kIdxStk) (List.replicate (0 + k) true))
        (.inl .k1Stk) (List.replicate (0 + spec.k1) true)
      have hS2_eq : S2 = S1 := by
        funext j
        by_cases h1j : j = .inl .k1Stk
        · subst h1j; simp [S2, S1, hk1]
        · by_cases h2j : j = .inl .kIdxStk
          · subst h2j; simp [S2, S1, hk]
          · by_cases h3j : j = .inl .tmp2
            · subst h3j; simp [S2, S1, ht2]
            · by_cases h4j : j = .inl .tmp1
              · subst h4j; simp [S2, S1, ht1]
              · simp [S2, Function.update_of_ne h1j, Function.update_of_ne h2j,
                  Function.update_of_ne h3j, Function.update_of_ne h4j]
      have hts2 : totalSize S2 = totalSize S1 := by rw [hS2_eq]
      have hpre := iterate_trans h1 h2
      by_cases hkk1 : k = spec.k1
      · have hfl_t : v2.flag = true := by rw [hfl2]; simp [hkk1]
        simp only [hkk1, ↓reduceIte]
        by_cases hstk_eq : stk' = [spec.outTrueSym]
        · simp only [hstk_eq, decide_true]
          obtain ⟨t3, v3, ht3_le, h3⟩ := run_checkFinalSim_eq spec.outTrueSym 0 v2 S2 hfl_t
            (by rw [hS2_eq]; simp [S1, hout]) (by rw [hS2_eq]; simp [S1, ht1])
            (by rw [hS2_eq]; simp [S1, hstk_eq, encodeStackBits])
          let S3 := Function.update
            (Function.update (Function.update S2 (.inl .simStk) []) (.inl .tmp1) [])
            (.inl .outSymStk) (List.replicate (0 + spec.outTrueSym) true)
          let S4 := Function.update S3 (.inl .numStk) []
          have hS3_eq : S3 = Function.update S1 (.inl .simStk) [] := by
            funext j
            dsimp only [S3]
            rw [hS2_eq]
            by_cases h1j : j = .inl .outSymStk
            · subst h1j; simp [S1, hout]
            · by_cases h2j : j = .inl .tmp1
              · subst h2j; simp [S1, ht1]
              · by_cases h3j : j = .inl .simStk
                · subst h3j; simp
                · simp [Function.update_of_ne h1j, Function.update_of_ne h2j, Function.update_of_ne h3j]
          have hstep4 : vTM.step ⟨some .nextStack, v3, S3⟩ =
              some ⟨some (.finish true 0), { v3 with b1 := none }, S4⟩ := by
            change some (TM2.stepAux (vStmt .nextStack) v3 S3) = _
            have hS3num : S3 (.inl .numStk) = [true] := by rw [hS3_eq]; simp [S1, hnum]
            simp [vStmt, TM2.stepAux, hS3num, S4]; rfl
          have hts4 : totalSize S4 ≤ totalSize S1 := by
            have h1 := totalSize_update S1 (.inl .simStk) []
            have h2 := totalSize_update S3 (.inl .numStk) []
            rw [← hS3_eq] at h1
            simp only [List.length_nil] at h1 h2
            change totalSize S4 + (S3 (.inl .numStk)).length = totalSize S3 + 0 at h2
            omega
          have hfin := HaltsWith.of_finish true { v3 with b1 := none } S4
          refine HaltsWith.mono
            (HaltsWith.trans (iterate_trans hpre h3) (HaltsWith.of_step hstep4 hfin)) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        · simp only [decide_eq_false hstk_eq]
          have hne_bits : encodeStackBits stk' ≠ encodeNat spec.outTrueSym := by
            intro h; exact hstk_eq ((encodeStackBits_eq_encodeNat_iff stk' spec.outTrueSym).mp h)
          have hfail := run_checkFinalSim_ne spec.outTrueSym (encodeStackBits stk') hne_bits v2 S2
            hfl_t (by rw [hS2_eq]; simp [S1, hout]) (by rw [hS2_eq]; simp [S1])
          refine HaltsWith.mono (HaltsWith.trans hpre hfail) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      · have hfl_f : v2.flag = false := by rw [hfl2]; simp [hkk1]
        simp only [hkk1, ↓reduceIte]
        cases hstk' : stk' with
        | nil =>
          simp only [List.isEmpty_nil]
          have hstep3 : vTM.step ⟨some .checkFinalSim, v2, S2⟩ =
              some ⟨some .nextStack, { v2 with b1 := none }, S2⟩ := by
            change some (TM2.stepAux (vStmt .checkFinalSim) v2 S2) = _
            have hS2sim : S2 (.inl .simStk) = [] := by
              rw [hS2_eq]; simp [S1, hstk', encodeStackBits]
            simp [vStmt, TM2.stepAux, hfl_f, hS2sim]; rfl
          let S4 := Function.update S2 (.inl .numStk) []
          have hstep4 : vTM.step ⟨some .nextStack, { v2 with b1 := none }, S2⟩ =
              some ⟨some (.finish true 0), { v2 with b1 := none }, S4⟩ := by
            change some (TM2.stepAux (vStmt .nextStack) _ S2) = _
            have hS2num : S2 (.inl .numStk) = [true] := by rw [hS2_eq]; simp [S1, hnum]
            simp [vStmt, TM2.stepAux, hS2num, S4]; rfl
          have hts4 : totalSize S4 ≤ totalSize S1 := by
            have := totalSize_update S2 (.inl .numStk) []
            change totalSize S4 + (S2 (.inl .numStk)).length = totalSize S2 + 0 at this
            omega
          have hfin := HaltsWith.of_finish true { v2 with b1 := none } S4
          refine HaltsWith.mono
            (HaltsWith.trans hpre (HaltsWith.of_step hstep3 (HaltsWith.of_step hstep4 hfin))) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        | cons s rest =>
          simp only [List.isEmpty_cons]
          have hS2sim : S2 (.inl .simStk) = encodeNat s ++ encodeStackBits rest := by
            rw [hS2_eq]; simp [S1, hstk', encodeStackBits_cons]
          have hhead : (S2 (.inl .simStk)).head?.isNone = false := by
            rw [hS2sim]; simp [encodeNat]
          have hstep3 : vTM.step ⟨some .checkFinalSim, v2, S2⟩ =
              some ⟨some (.finish false 0), { v2 with b1 := (S2 (.inl .simStk)).head? }, S2⟩ := by
            change some (TM2.stepAux (vStmt .checkFinalSim) v2 S2) = _
            simp [vStmt, TM2.stepAux, hfl_f, hhead]; rfl
          have hfin := HaltsWith.of_finish false { v2 with b1 := (S2 (.inl .simStk)).head? } S2
          refine HaltsWith.mono (HaltsWith.trans hpre (HaltsWith.of_step hstep3 hfin)) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
  | succ d ih =>
    intro k hk_eq v S htr htrTmp hnum hk hk1 hout ht1 ht2 hsim
    have hk_lt : k < spec.numStacks := by omega
    have hpass := run_simPass k (initStack x w k) trace v S htr hk ht1 hsim
    set B := 4 * (encodeRulesOpt trace).length + trace.length * (spec.numStacks + 12) +
      2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 40
    have hmul_B : (d + 1 + 1) * B = B + (d + 1) * B := by ring
    rw [checkStacksFrom]
    simp only [checkOneStack]
    cases hrep : replayStack k (initStack x w k) trace with
    | none =>
      rw [hrep] at hpass
      simp only [Bool.false_and]
      refine HaltsWith.mono hpass ?_
      have h1 : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    | some stk' =>
      rw [hrep] at hpass
      obtain ⟨t1, v1, ht1_le, h1⟩ := hpass
      simp only [htrTmp, List.length_nil] at ht1_le
      let S1 := Function.update
        (Function.update (Function.update S (.inr .traceTmp) []) (.inr .trace)
          ((S (.inr .traceTmp)).reverse ++ encodeRulesOpt trace))
        (.inl .simStk) (encodeStackBits stk')
      have hS1_eq : S1 = Function.update S (.inl .simStk) (encodeStackBits stk') := by
        funext j
        by_cases h1j : j = .inl .simStk
        · subst h1j; simp [S1]
        · by_cases h2j : j = .inr .trace
          · subst h2j; simp [S1, htrTmp, htr]
          · by_cases h3j : j = .inr .traceTmp
            · subst h3j; simp [S1, htrTmp]
            · simp [S1, Function.update_of_ne h1j, Function.update_of_ne h2j,
                Function.update_of_ne h3j]
      have hts1 : totalSize S1 ≤ totalSize S + (encodeRulesOpt trace).length := by
        have hstk'_le := replayStack_bits_le k (initStack x w k) stk' trace hrep
        rw [hS1_eq]
        have h := totalSize_update S (.inl .simStk) (encodeStackBits stk')
        rw [hsim] at h; omega
      obtain ⟨t2, v2, ht2_le, hfl2, h2⟩ := run_checkFinalK1_aux k spec.k1 0 v1 S1
        (by simp [S1, hk]) (by simp [S1, hk1]) (by simp [S1, ht1]) (by simp [S1, ht2])
      let S2 := Function.update
        (Function.update
          (Function.update (Function.update S1 (.inl .tmp1) []) (.inl .tmp2) [])
          (.inl .kIdxStk) (List.replicate (0 + k) true))
        (.inl .k1Stk) (List.replicate (0 + spec.k1) true)
      have hS2_eq : S2 = S1 := by
        funext j
        by_cases h1j : j = .inl .k1Stk
        · subst h1j; simp [S2, S1, hk1]
        · by_cases h2j : j = .inl .kIdxStk
          · subst h2j; simp [S2, S1, hk]
          · by_cases h3j : j = .inl .tmp2
            · subst h3j; simp [S2, S1, ht2]
            · by_cases h4j : j = .inl .tmp1
              · subst h4j; simp [S2, S1, ht1]
              · simp [S2, Function.update_of_ne h1j, Function.update_of_ne h2j,
                  Function.update_of_ne h3j, Function.update_of_ne h4j]
      have hts2 : totalSize S2 = totalSize S1 := by rw [hS2_eq]
      have hpre := iterate_trans h1 h2
      have hnext_from : ∀ (v3 : Vσ) (S3 : ∀ j : VK, List (VΓ j)) (t3 : ℕ),
          (flip bind vTM.step)^[t3] (some ⟨some .simStart, v, S⟩) = some ⟨some .nextStack, v3, S3⟩ →
          S3 = Function.update S (.inl .simStk) [] →
          t3 ≤ 3 * (encodeRulesOpt trace).length + trace.length * (spec.numStacks + 12) +
            2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 25 →
          HaltsWith (checkStacksFrom spec x w trace (k + 1) (d + 1))
            ((d + 1 + 1) * B + totalSize S + 40) ⟨some .simStart, v, S⟩ := by
        intro v3 S3 t3 hrun3 hS3 ht3
        let S4 := Function.update (Function.update S3 (.inl .numStk) (List.replicate (d + 1) true))
          (.inl .kIdxStk) (List.replicate (k + 1) true)
        have hstep4 : vTM.step ⟨some .nextStack, v3, S3⟩ =
            some ⟨some .simStart, { v3 with b1 := some true }, S4⟩ := by
          change some (TM2.stepAux (vStmt .nextStack) v3 S3) = _
          have hS3num : S3 (.inl .numStk) = true :: List.replicate (d + 1) true := by
            rw [hS3]; simp [hnum, List.replicate_succ]
          have hS3k : S3 (.inl .kIdxStk) = List.replicate k true := by rw [hS3]; simp [hk]
          simp [vStmt, TM2.stepAux, hS3num, hS3k, S4, List.replicate_succ]; rfl
        have hts4 : totalSize S4 ≤ totalSize S := by
          have ha := totalSize_update S (.inl .simStk) []
          have hb := totalSize_update S3 (.inl .numStk) (List.replicate (d + 1) true)
          have hc := totalSize_update (Function.update S3 (.inl .numStk) (List.replicate (d + 1) true))
            (.inl .kIdxStk) (List.replicate (k + 1) true)
          rw [← hS3] at ha
          have hS3num : S3 (.inl .numStk) = List.replicate (d + 2) true := by rw [hS3]; simp [hnum]
          have hS3k : (Function.update S3 (.inl .numStk) (List.replicate (d + 1) true)) (.inl .kIdxStk) =
              List.replicate k true := by simp [hS3, hk]
          rw [hS3num] at hb; rw [hS3k] at hc
          change totalSize S4 + (List.replicate k true).length =
            totalSize (Function.update S3 (.inl .numStk) (List.replicate (d + 1) true)) +
              (List.replicate (k + 1) true).length at hc
          simp only [List.length_nil, List.length_replicate] at ha hb hc
          omega
        have hrec := ih (k + 1) (by omega) { v3 with b1 := some true } S4
          (by simp [S4, hS3, htr]) (by simp [S4, hS3, htrTmp]) (by simp [S4]) (by simp [S4])
          (by simp [S4, hS3, hk1]) (by simp [S4, hS3, hout]) (by simp [S4, hS3, ht1])
          (by simp [S4, hS3, ht2]) (by simp [S4, hS3, initStack, encodeStackBits])
        refine HaltsWith.mono (HaltsWith.trans hrun3 (HaltsWith.of_step hstep4 hrec)) ?_
        omega
      by_cases hkk1 : k = spec.k1
      · have hfl_t : v2.flag = true := by rw [hfl2]; simp [hkk1]
        simp only [if_pos hkk1]
        by_cases hstk_eq : stk' = [spec.outTrueSym]
        · simp only [hstk_eq, decide_true, Bool.true_and]
          obtain ⟨t3, v3, ht3_le, h3⟩ := run_checkFinalSim_eq spec.outTrueSym 0 v2 S2 hfl_t
            (by rw [hS2_eq]; simp [S1, hout]) (by rw [hS2_eq]; simp [S1, ht1])
            (by rw [hS2_eq]; simp [S1, hstk_eq, encodeStackBits])
          let S3 := Function.update
            (Function.update (Function.update S2 (.inl .simStk) []) (.inl .tmp1) [])
            (.inl .outSymStk) (List.replicate (0 + spec.outTrueSym) true)
          have hS3_eq : S3 = Function.update S (.inl .simStk) [] := by
            funext j
            dsimp only [S3]
            rw [hS2_eq, hS1_eq]
            by_cases h1j : j = .inl .outSymStk
            · subst h1j; simp [hout]
            · by_cases h2j : j = .inl .tmp1
              · subst h2j; simp [ht1]
              · by_cases h3j : j = .inl .simStk
                · subst h3j; simp
                · simp [Function.update_of_ne h1j, Function.update_of_ne h2j, Function.update_of_ne h3j]
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          exact hnext_from v3 S3 _ (iterate_trans hpre h3) hS3_eq (by omega)
        · simp only [decide_eq_false hstk_eq, Bool.false_and]
          have hne_bits : encodeStackBits stk' ≠ encodeNat spec.outTrueSym := by
            intro h; exact hstk_eq ((encodeStackBits_eq_encodeNat_iff stk' spec.outTrueSym).mp h)
          have hfail := run_checkFinalSim_ne spec.outTrueSym (encodeStackBits stk') hne_bits v2 S2
            hfl_t (by rw [hS2_eq]; simp [S1, hout]) (by rw [hS2_eq]; simp [S1])
          refine HaltsWith.mono (HaltsWith.trans hpre hfail) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      · have hfl_f : v2.flag = false := by rw [hfl2]; simp [hkk1]
        simp only [if_neg hkk1]
        cases hstk' : stk' with
        | nil =>
          simp only [List.isEmpty_nil, Bool.true_and]
          have hS2_nil : S2 = Function.update S (.inl .simStk) [] := by
            rw [hS2_eq, hS1_eq, hstk']; rfl
          have hstep3 : vTM.step ⟨some .checkFinalSim, v2, S2⟩ =
              some ⟨some .nextStack, { v2 with b1 := none }, S2⟩ := by
            change some (TM2.stepAux (vStmt .checkFinalSim) v2 S2) = _
            have hS2sim : S2 (.inl .simStk) = [] := by rw [hS2_nil]; simp
            simp [vStmt, TM2.stepAux, hfl_f, hS2sim]; rfl
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          exact hnext_from { v2 with b1 := none } S2 _
            (iterate_trans hpre (iterate_one hstep3)) hS2_nil (by omega)
        | cons s rest =>
          simp only [List.isEmpty_cons, Bool.false_and]
          have hS2sim : S2 (.inl .simStk) = encodeNat s ++ encodeStackBits rest := by
            rw [hS2_eq]; simp [S1, hstk', encodeStackBits_cons]
          have hhead : (S2 (.inl .simStk)).head?.isNone = false := by
            rw [hS2sim]; simp [encodeNat]
          have hstep3 : vTM.step ⟨some .checkFinalSim, v2, S2⟩ =
              some ⟨some (.finish false 0), { v2 with b1 := (S2 (.inl .simStk)).head? }, S2⟩ := by
            change some (TM2.stepAux (vStmt .checkFinalSim) v2 S2) = _
            simp [vStmt, TM2.stepAux, hfl_f, hhead]; rfl
          have hfin := HaltsWith.of_finish false { v2 with b1 := (S2 (.inl .simStk)).head? } S2
          refine HaltsWith.mono (HaltsWith.trans hpre (HaltsWith.of_step hstep3 hfin)) ?_
          have hmul : trace.length * (k + 12) ≤ trace.length * (spec.numStacks + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          omega

/-! ### Master Polynomial-Time Correctness Proof for `vTM` -/

noncomputable def vTimePoly : Polynomial ℕ :=
  Polynomial.C 200 * (Polynomial.X + 1) ^ 3

lemma length_rules_le_encodeRulesOpt (rs : List Rule) :
    rs.length ≤ (encodeRulesOpt rs).length := by
  induction rs with
  | nil => simp [encodeRulesOpt]
  | cons r rs ih =>
    simp only [encodeRulesOpt, List.length_cons, List.length_append, List.length_map]
    omega

lemma length_encodeRulesOpt_le_of_parseRules :
    ∀ (N : ℕ) {s rest : List Bool} {rs : List Rule}, s.length ≤ N →
      parseRules s = some (rs, rest) →
      (encodeRulesOpt rs).length + rest.length ≤ s.length := by
  intro N
  induction N with
  | zero =>
    intro s rest rs hle h
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; unfold parseRules at h; simp at h
  | succ n ih =>
    intro s rest rs hle h
    cases s with
    | nil => unfold parseRules at h; simp at h
    | cons b s' =>
      cases b with
      | false =>
        unfold parseRules at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [encodeRulesOpt]
      | true =>
        rw [parseRules_true] at h
        cases hpr : parseRule s' with
        | none => simp [hpr] at h
        | some p =>
          rcases p with ⟨r, s''⟩
          simp only [hpr] at h
          cases hprs : parseRules s'' with
          | none => simp [hprs] at h
          | some p2 =>
            rcases p2 with ⟨rs', rest'⟩
            simp only [hprs, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hs'_eq := parseRule_some_eq hpr
            have hlt : s''.length < s'.length := parseRule_length_lt hpr
            have hrec := ih (by simp at hle; omega) hprs
            have hs_len : (true :: s').length = 1 + (encodeRule r).length + s''.length := by
              simp [hs'_eq]; omega
            have henc : (encodeRulesOpt (r :: rs')).length =
                (encodeRule r).length + 1 + (encodeRulesOpt rs').length := by
              simp [encodeRulesOpt]; omega
            omega

lemma le_cube_add_one (M : ℕ) : M + 1 ≤ (M + 1) ^ 3 :=
  Nat.le_self_pow (by decide) (M + 1)

lemma sq_le_cube_add_one (M : ℕ) : (M + 1) ^ 2 ≤ (M + 1) ^ 3 :=
  Nat.pow_le_pow_right (Nat.succ_pos M) (by decide)

lemma le_sq_add_one (M : ℕ) : M + 1 ≤ (M + 1) ^ 2 :=
  Nat.le_self_pow (by decide) (M + 1)

lemma length_encodeStackBits_initStack0 (x w : List Bool) :
    (encodeStackBits (initStack0 x w)).length ≤ 4 * x.length + 2 * w.length + 2 := by
  have h1 : ∀ l : List Bool, (encodeStackBits (l.map (fun b => if b then 1 else 0))).length ≤
      2 * l.length := by
    intro l
    induction l with
    | nil => simp [encodeStackBits]
    | cons b l ih =>
      simp only [List.map_cons, encodeStackBits_cons, List.length_append, List.length_cons]
      cases b <;> (simp [encodeNat]; omega)
  have h2 := h1 (encodeBitPair (x, w))
  have h3 : (encodeBitPair (x, w)).length = 2 * x.length + 1 + w.length := by
    simp [encodeBitPair, length_encodeBitsWithEnd]
  unfold initStack0
  omega

lemma run_vTM_full (u cert : List Bool) :
    HaltsWith (V_U (u, cert)) (vTimePoly.eval (encodeBitPair (u, cert)).length)
      (initList vTM (encodeBitPair (u, cert))) := by
  let M := (encodeBitPair (u, cert)).length
  have hM : M = 2 * u.length + 1 + cert.length := by
    simp [M, encodeBitPair, length_encodeBitsWithEnd]
  have hpoly : vTimePoly.eval M = 200 * (M + 1) ^ 3 := by
    simp [vTimePoly]
  rw [hpoly]
  let S0 := (initList vTM (encodeBitPair (u, cert))).stk
  have hS0_inp : S0 (.inl .inp) = encodeBitsWithEnd u ++ cert := by simp [S0, initList, encodeBitPair]
  have hS0_ne : ∀ k : VK, k ≠ .inl .inp → S0 k = [] := fun k hk => by simp [S0, initList, hk]
  -- Phase 0: splitU + uRevToU
  obtain ⟨v0, h0⟩ := run_splitU u cert [] {} S0 hS0_inp (hS0_ne (.inl .xRev) (by decide))
  let S1 := Function.update (Function.update S0 (.inl .inp) cert) (.inl .xRev) (u.reverse ++ [])
  obtain ⟨v1, _, h1⟩ := run_moveBool .uRevToU v0 S1
  let S2 := Function.update (Function.update S1 (.inl .xRev) []) (.inl .uStk)
    ((S1 (.inl .xRev)).reverse ++ S1 (.inl .uStk))
  have hS2_u : S2 (.inl .uStk) = u := by simp [S2, S1, hS0_ne (.inl .uStk) (by decide)]
  have hS2_inp : S2 (.inl .inp) = cert := by simp [S2, S1]
  have hS2_other : ∀ k : VK, k ≠ .inl .inp → k ≠ .inl .uStk → S2 k = [] := by
    intro k h1k h2k
    by_cases h3k : k = .inl .xRev
    · subst h3k; simp [S2]
    · simp [S2, S1, Function.update_of_ne h1k, Function.update_of_ne h2k, Function.update_of_ne h3k,
        hS0_ne k h1k]
  have hts2 : totalSize S2 = u.length + cert.length := by
    have h0' : totalSize S0 = M := totalSize_initList _
    have hS2_eq : S2 = Function.update (Function.update (fun _ : VK => ([] : List (VΓ _))) (.inl .inp) cert) (.inl .uStk) u := by
      funext k
      by_cases h1k : k = .inl .uStk
      · subst h1k; simp [hS2_u]
      · by_cases h2k : k = .inl .inp
        · subst h2k; simp [hS2_inp]
        · simp [hS2_other k h2k h1k, Function.update_of_ne h1k, Function.update_of_ne h2k]
    rw [hS2_eq]
    have ha := totalSize_update (fun _ : VK => ([] : List (VΓ _))) (.inl .inp) cert
    have hb := totalSize_update (Function.update (fun _ : VK => ([] : List (VΓ _))) (.inl .inp) cert)
      (.inl .uStk) u
    have hzero : totalSize (fun _ : VK => ([] : List (VΓ _))) = 0 := by simp [totalSize]
    have hu_ne_i : (Sum.inl BoolK.uStk : VK) ≠ Sum.inl BoolK.inp := by decide
    simp only [hzero, Function.update_of_ne hu_ne_i, List.length_nil] at ha hb
    omega
  have hph0 : (flip bind vTM.step)^[(u.length + 1) + (u.length + 1)]
      (some (initList vTM (encodeBitPair (u, cert)))) = some ⟨some (.readUnary .num), v1, S2⟩ := by
    have hinit : initList vTM (encodeBitPair (u, cert)) = ⟨some .splitU, {}, S0⟩ := rfl
    rw [hinit]
    have hS1x : (S1 (.inl .xRev)).length = u.length := by simp [S1]
    have hc := iterate_trans h0 h1
    simpa [MoveBoolCall.src, MoveBoolCall.dst, MoveBoolCall.next, hS1x, S2] using hc
  have hMcube := le_cube_add_one M
  have hMsq := le_sq_add_one M
  -- Phase 1: parseSpec u
  unfold V_U parseInput parseSpec
  cases hp_num : parseNat u with
  | none =>
    have hn := run_readUnary_none .num u hp_num v1 S2 hS2_u
    refine HaltsWith.mono (HaltsWith.trans hph0 hn) ?_
    omega
  | some p_num =>
    rcases p_num with ⟨numStacks, s1⟩
    dsimp only
    have hu_eq := parseNat_some_eq hp_num
    obtain ⟨v_num, h_num⟩ := run_readUnary_some .num numStacks s1 v1 S2 (hS2_u.trans hu_eq)
    let S_num := Function.update (Function.update S2 (.inl .uStk) s1) (.inl .numStk)
      (List.replicate numStacks true ++ S2 (.inl .numStk))
    have hts_num : totalSize S_num ≤ u.length + cert.length := by
      set Sa := Function.update S2 (.inl .uStk) s1
      have ha := totalSize_update S2 (.inl .uStk) s1
      have hb := totalSize_update Sa (.inl .numStk) (List.replicate numStacks true ++ S2 (.inl .numStk))
      have hSa : Sa (.inl .numStk) = S2 (.inl .numStk) := by simp [Sa]
      rw [hSa] at hb
      change totalSize Sa + (S2 (.inl .uStk)).length = totalSize S2 + s1.length at ha
      change totalSize S_num + (S2 (.inl .numStk)).length =
        totalSize Sa + (List.replicate numStacks true ++ S2 (.inl .numStk)).length at hb
      simp only [hS2_u, hu_eq, List.length_append, length_encodeNat, List.length_replicate] at ha hb
      omega
    have hu_len1 : u.length = numStacks + 1 + s1.length := by
      rw [hu_eq, List.length_append, length_encodeNat]
    by_cases hnum0 : numStacks = 0
    · subst hnum0
      simp only [↓reduceIte]
      have hstep_pos : vTM.step ⟨some .checkNumPos, v_num, S_num⟩ =
          some ⟨some (.finish false 0), { v_num with b1 := none }, S_num⟩ := by
        change some (TM2.stepAux (vStmt .checkNumPos) v_num S_num) = _
        have hsn : S_num (.inl .numStk) = [] := by simp [S_num, hS2_other (.inl .numStk) (by decide) (by decide)]
        simp [vStmt, TM2.stepAux, hsn]; rfl
      have hfin := HaltsWith.of_finish false { v_num with b1 := none } S_num
      refine HaltsWith.mono (HaltsWith.trans (iterate_trans hph0 h_num)
        (HaltsWith.of_step hstep_pos hfin)) ?_
      omega
    · simp only [hnum0, ↓reduceIte]
      have hnum_pos : 0 < numStacks := Nat.pos_of_ne_zero hnum0
      obtain ⟨d_num, hd_num⟩ : ∃ d, numStacks = d + 1 := Nat.exists_eq_succ_of_ne_zero hnum0
      have hstep_pos : vTM.step ⟨some .checkNumPos, v_num, S_num⟩ =
          some ⟨some (.readUnary .k1), { v_num with b1 := some true }, S_num⟩ := by
        change some (TM2.stepAux (vStmt .checkNumPos) v_num S_num) = _
        have hsn : S_num (.inl .numStk) = true :: List.replicate d_num true := by
          simp [S_num, hS2_other (.inl .numStk) (by decide) (by decide), hd_num, List.replicate_succ]
        simp [vStmt, TM2.stepAux, hsn]; rfl
      have hph1a := iterate_trans (iterate_trans hph0 h_num) (iterate_one hstep_pos)
      cases hp_k1 : parseNat s1 with
      | none =>
        have hn := run_readUnary_none .k1 s1 hp_k1 { v_num with b1 := some true } S_num (by simp [S_num])
        refine HaltsWith.mono (HaltsWith.trans hph1a hn) ?_
        omega
      | some p_k1 =>
        rcases p_k1 with ⟨k1, s2⟩
        dsimp only
        have hs1_eq := parseNat_some_eq hp_k1
        have hu_len2 : s1.length = k1 + 1 + s2.length := by
          rw [hs1_eq, List.length_append, length_encodeNat]
        obtain ⟨v_k1, h_k1⟩ := run_readUnary_some .k1 k1 s2 { v_num with b1 := some true } S_num
          (by simp [S_num, hs1_eq])
        let S_k1 := Function.update (Function.update S_num (.inl .uStk) s2) (.inl .k1Stk)
          (List.replicate k1 true ++ S_num (.inl .k1Stk))
        have hts_k1 : totalSize S_k1 ≤ u.length + cert.length := by
          set Sa := Function.update S_num (.inl .uStk) s2
          have ha := totalSize_update S_num (.inl .uStk) s2
          have hb := totalSize_update Sa (.inl .k1Stk) (List.replicate k1 true ++ S_num (.inl .k1Stk))
          have hSa : Sa (.inl .k1Stk) = S_num (.inl .k1Stk) := by simp [Sa]
          have hSu : S_num (.inl .uStk) = encodeNat k1 ++ s2 := by simp [S_num, hs1_eq]
          rw [hSa] at hb
          change totalSize Sa + (S_num (.inl .uStk)).length = totalSize S_num + s2.length at ha
          change totalSize S_k1 + (S_num (.inl .k1Stk)).length =
            totalSize Sa + (List.replicate k1 true ++ S_num (.inl .k1Stk)).length at hb
          simp only [hSu, List.length_append, length_encodeNat, List.length_replicate] at ha hb
          omega
        have hph1b := iterate_trans hph1a h_k1
        cases hp_os : parseNat s2 with
        | none =>
          have hn := run_readUnary_none .outSym s2 hp_os v_k1 S_k1 (by simp [S_k1])
          refine HaltsWith.mono (HaltsWith.trans hph1b hn) ?_
          omega
        | some p_os =>
          rcases p_os with ⟨outTrueSym, s3⟩
          dsimp only
          have hs2_eq := parseNat_some_eq hp_os
          have hu_len3 : s2.length = outTrueSym + 1 + s3.length := by
            rw [hs2_eq, List.length_append, length_encodeNat]
          obtain ⟨v_os, h_os⟩ := run_readUnary_some .outSym outTrueSym s3 v_k1 S_k1
            (by simp [S_k1, hs2_eq])
          let S_os := Function.update (Function.update S_k1 (.inl .uStk) s3) (.inl .outSymStk)
            (List.replicate outTrueSym true ++ S_k1 (.inl .outSymStk))
          have hts_os : totalSize S_os ≤ u.length + cert.length := by
            set Sa := Function.update S_k1 (.inl .uStk) s3
            have ha := totalSize_update S_k1 (.inl .uStk) s3
            have hb := totalSize_update Sa (.inl .outSymStk)
              (List.replicate outTrueSym true ++ S_k1 (.inl .outSymStk))
            have hSa : Sa (.inl .outSymStk) = S_k1 (.inl .outSymStk) := by simp [Sa]
            have hSu : S_k1 (.inl .uStk) = encodeNat outTrueSym ++ s3 := by simp [S_k1, hs2_eq]
            rw [hSa] at hb
            change totalSize Sa + (S_k1 (.inl .uStk)).length = totalSize S_k1 + s3.length at ha
            change totalSize S_os + (S_k1 (.inl .outSymStk)).length =
              totalSize Sa + (List.replicate outTrueSym true ++ S_k1 (.inl .outSymStk)).length at hb
            simp only [hSu, List.length_append, length_encodeNat, List.length_replicate] at ha hb
            omega
          have hph1c := iterate_trans hph1b h_os
          cases hp_pad : parseNat s3 with
          | none =>
            have hn := run_readUnary_none .pad s3 hp_pad v_os S_os (by simp [S_os])
            refine HaltsWith.mono (HaltsWith.trans hph1c hn) ?_
            omega
          | some p_pad =>
            rcases p_pad with ⟨pad, s4⟩
            dsimp only
            have hs3_eq := parseNat_some_eq hp_pad
            have hu_len4 : s3.length = pad + 1 + s4.length := by
              rw [hs3_eq, List.length_append, length_encodeNat]
            obtain ⟨v_pad, h_pad⟩ := run_readUnary_some .pad pad s4 v_os S_os
              (by simp [S_os, hs3_eq])
            let S_pad := Function.update S_os (.inl .uStk) s4
            have hts_pad : totalSize S_pad ≤ u.length + cert.length := by
              have ha := totalSize_update S_os (.inl .uStk) s4
              have hSu : S_os (.inl .uStk) = encodeNat pad ++ s4 := by simp [S_os, hs3_eq]
              change totalSize S_pad + (S_os (.inl .uStk)).length = totalSize S_os + s4.length at ha
              simp only [hSu, List.length_append, length_encodeNat] at ha
              omega
            have hph1d := iterate_trans hph1c h_pad
            have hr_spec := run_parseRules .specRules s4.length s4 le_rfl v_pad S_pad
              (by simp [S_pad, ParseRulesCall.src])
            cases hp_rules : parseRules s4 with
            | none =>
              rw [hp_rules] at hr_spec
              dsimp only at hr_spec ⊢
              refine HaltsWith.mono (HaltsWith.trans hph1d hr_spec) ?_
              omega
            | some p_rules =>
              rcases p_rules with ⟨rules, x⟩
              dsimp only
              rw [hp_rules] at hr_spec
              obtain ⟨t_rul, v_rul, ht_rul, h_rul⟩ := hr_spec
              have hrules_len := length_encodeRulesOpt_le_of_parseRules s4.length le_rfl hp_rules
              let spec : FlatSpec := ⟨numStacks, k1, outTrueSym, pad, rules⟩
              let S_rul := Function.update (Function.update S_pad (.inl .uStk) x) (.inr .rulesTmp)
                ((encodeRulesOpt rules).reverse ++ S_pad (.inr .rulesTmp))
              obtain ⟨v_rm, _, h_rm⟩ := run_moveOpt .rulesTmpToRulesInit v_rul S_rul
              let S_rm := Function.update (Function.update S_rul (.inr .rulesTmp) []) (.inr .rules)
                ((S_rul (.inr .rulesTmp)).reverse ++ S_rul (.inr .rules))
              obtain ⟨v_xm, _, h_xm⟩ := run_moveBool .uToXRev v_rm S_rm
              let S_xm := Function.update (Function.update S_rm (.inl .uStk) []) (.inl .xRev)
                ((S_rm (.inl .uStk)).reverse ++ S_rm (.inl .xRev))
              have hS_xm_inp : S_xm (.inl .inp) = cert := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num, hS2_inp]
              have hS_xm_x : S_xm (.inl .xRev) = x.reverse := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num, hS2_other (.inl .xRev) (by decide) (by decide)]
              have hS_xm_num : S_xm (.inl .numStk) = List.replicate numStacks true := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num, hS2_other (.inl .numStk) (by decide) (by decide)]
              have hS_xm_k1 : S_xm (.inl .k1Stk) = List.replicate k1 true := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num, hS2_other (.inl .k1Stk) (by decide) (by decide)]
              have hS_xm_os : S_xm (.inl .outSymStk) = List.replicate outTrueSym true := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num, hS2_other (.inl .outSymStk) (by decide) (by decide)]
              have hS_xm_rul : S_xm (.inr .rules) = encodeRulesOpt rules := by
                simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num,
                  hS2_other (.inr .rules) (by decide) (by decide),
                  hS2_other (.inr .rulesTmp) (by decide) (by decide)]
              have hS_xm_empty : ∀ k : VK,
                  k ≠ .inl .inp → k ≠ .inl .xRev → k ≠ .inl .numStk → k ≠ .inl .k1Stk →
                  k ≠ .inl .outSymStk → k ≠ .inr .rules → S_xm k = [] := by
                intro k h1k h2k h3k h4k h5k h6k
                by_cases hu : k = .inl .uStk
                · subst hu; simp [S_xm]
                · by_cases hrt : k = .inr .rulesTmp
                  · subst hrt; simp [S_xm, S_rm]
                  · simp [S_xm, S_rm, S_rul, S_pad, S_os, S_k1, S_num,
                      Function.update_of_ne h2k,
                      Function.update_of_ne h3k, Function.update_of_ne h4k,
                      Function.update_of_ne h5k, Function.update_of_ne h6k,
                      Function.update_of_ne hu, Function.update_of_ne hrt,
                      hS2_other k h1k hu]
              have hts_xm : totalSize S_xm ≤ u.length + cert.length := by
                set Sa := Function.update S_pad (.inl .uStk) x
                have ha := totalSize_update S_pad (.inl .uStk) x
                have hb := totalSize_update Sa (.inr .rulesTmp)
                  ((encodeRulesOpt rules).reverse ++ S_pad (.inr .rulesTmp))
                have hSa : Sa (.inr .rulesTmp) = S_pad (.inr .rulesTmp) := by simp [Sa]
                have hSpu : S_pad (.inl .uStk) = s4 := by simp [S_pad]
                rw [hSa] at hb
                change totalSize Sa + (S_pad (.inl .uStk)).length = totalSize S_pad + x.length at ha
                change totalSize S_rul + (S_pad (.inr .rulesTmp)).length =
                  totalSize Sa + ((encodeRulesOpt rules).reverse ++ S_pad (.inr .rulesTmp)).length at hb
                simp only [hSpu, List.length_append, List.length_reverse] at ha hb
                have hts_rul : totalSize S_rul ≤ totalSize S_pad := by omega
                have hc1 := totalSize_update S_rul (.inr .rulesTmp) []
                have hc2 := totalSize_update (Function.update S_rul (.inr .rulesTmp) []) (.inr .rules)
                  ((S_rul (.inr .rulesTmp)).reverse ++ S_rul (.inr .rules))
                have hcr : (Function.update S_rul (.inr .rulesTmp) []) (.inr .rules) = S_rul (.inr .rules) := by simp
                rw [hcr] at hc2
                change totalSize S_rm + (S_rul (.inr .rules)).length =
                  totalSize (Function.update S_rul (.inr .rulesTmp) []) +
                    ((S_rul (.inr .rulesTmp)).reverse ++ S_rul (.inr .rules)).length at hc2
                simp only [List.length_nil, List.length_append, List.length_reverse] at hc1 hc2
                have hts_rm : totalSize S_rm = totalSize S_rul := by omega
                have hd1 := totalSize_update S_rm (.inl .uStk) []
                have hd2 := totalSize_update (Function.update S_rm (.inl .uStk) []) (.inl .xRev)
                  ((S_rm (.inl .uStk)).reverse ++ S_rm (.inl .xRev))
                have hdx : (Function.update S_rm (.inl .uStk) []) (.inl .xRev) = S_rm (.inl .xRev) := by simp
                rw [hdx] at hd2
                change totalSize S_xm + (S_rm (.inl .xRev)).length =
                  totalSize (Function.update S_rm (.inl .uStk) []) +
                    ((S_rm (.inl .uStk)).reverse ++ S_rm (.inl .xRev)).length at hd2
                simp only [List.length_nil, List.length_append, List.length_reverse] at hd1 hd2
                omega
              have hS_rul_rt : (S_rul (.inr .rulesTmp)).length = (encodeRulesOpt rules).length := by
                simp [S_rul, S_pad, S_os, S_k1, S_num, hS2_other (.inr .rulesTmp) (by decide) (by decide)]
              have hS_rm_u : (S_rm (.inl .uStk)).length = x.length := by simp [S_rm, S_rul]
              have hph1 := iterate_trans (iterate_trans (iterate_trans hph1d h_rul) h_rm) h_xm
              -- Phase 2: parseCert cert
              unfold parseCert
              have hw_run := run_parseW cert.length cert le_rfl v_xm S_xm hS_xm_inp
              cases hp_w : parseBitsWithEnd cert with
              | none =>
                rw [hp_w] at hw_run
                dsimp only at hw_run ⊢
                refine HaltsWith.mono (HaltsWith.trans hph1 hw_run) ?_
                simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u]
                omega
              | some p_w =>
                rcases p_w with ⟨w, c_rest⟩
                dsimp only
                rw [hp_w] at hw_run
                obtain ⟨t_w, v_w, ht_w, h_w⟩ := hw_run
                have hcert_eq := parseBitsWithEnd_some_eq hp_w
                have hcert_len : cert.length = 2 * w.length + 1 + c_rest.length := by
                  rw [hcert_eq, List.length_append, length_encodeBitsWithEnd]
                let S_w := Function.update (Function.update S_xm (.inl .inp) c_rest) (.inl .wRev)
                  (w.reverse ++ S_xm (.inl .wRev))
                have hts_w : totalSize S_w ≤ u.length + cert.length := by
                  set Sa := Function.update S_xm (.inl .inp) c_rest
                  have ha := totalSize_update S_xm (.inl .inp) c_rest
                  have hb := totalSize_update Sa (.inl .wRev) (w.reverse ++ S_xm (.inl .wRev))
                  have hSa : Sa (.inl .wRev) = S_xm (.inl .wRev) := by simp [Sa]
                  rw [hSa] at hb
                  change totalSize Sa + (S_xm (.inl .inp)).length = totalSize S_xm + c_rest.length at ha
                  change totalSize S_w + (S_xm (.inl .wRev)).length =
                    totalSize Sa + (w.reverse ++ S_xm (.inl .wRev)).length at hb
                  simp only [hS_xm_inp, hcert_len, List.length_append, List.length_reverse] at ha hb
                  omega
                have hph2a := iterate_trans hph1 h_w
                have htr_run := run_parseRules .certTrace c_rest.length c_rest le_rfl v_w S_w
                  (by simp [S_w, ParseRulesCall.src])
                cases hp_tr : parseRules c_rest with
                | none =>
                  rw [hp_tr] at htr_run
                  dsimp only at htr_run ⊢
                  refine HaltsWith.mono (HaltsWith.trans hph2a htr_run) ?_
                  simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u]
                  omega
                | some p_tr =>
                  rcases p_tr with ⟨trace, rem⟩
                  dsimp only
                  rw [hp_tr] at htr_run
                  obtain ⟨t_tr, v_tr, ht_tr, h_tr⟩ := htr_run
                  have htr_len := length_encodeRulesOpt_le_of_parseRules c_rest.length le_rfl hp_tr
                  let S_tr := Function.update (Function.update S_w (.inl .inp) rem) (.inr .traceTmp)
                    ((encodeRulesOpt trace).reverse ++ S_w (.inr .traceTmp))
                  have hts_tr : totalSize S_tr ≤ u.length + cert.length := by
                    set Sa := Function.update S_w (.inl .inp) rem
                    have ha := totalSize_update S_w (.inl .inp) rem
                    have hb := totalSize_update Sa (.inr .traceTmp)
                      ((encodeRulesOpt trace).reverse ++ S_w (.inr .traceTmp))
                    have hSa : Sa (.inr .traceTmp) = S_w (.inr .traceTmp) := by simp [Sa]
                    have hSwi : S_w (.inl .inp) = c_rest := by simp [S_w]
                    rw [hSa] at hb
                    change totalSize Sa + (S_w (.inl .inp)).length = totalSize S_w + rem.length at ha
                    change totalSize S_tr + (S_w (.inr .traceTmp)).length =
                      totalSize Sa + ((encodeRulesOpt trace).reverse ++ S_w (.inr .traceTmp)).length at hb
                    simp only [hSwi, List.length_append, List.length_reverse] at ha hb
                    omega
                  have hph2b := iterate_trans hph2a h_tr
                  cases hrem : rem with
                  | cons b bs =>
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                    have hstep_ce : vTM.step ⟨some .checkCertEnd, v_tr, S_tr⟩ =
                        some ⟨some (.finish false 0), { v_tr with b1 := some b }, S_tr⟩ := by
                      change some (TM2.stepAux (vStmt .checkCertEnd) v_tr S_tr) = _
                      have hi : S_tr (.inl .inp) = b :: bs := by simp [S_tr, hrem]
                      simp [vStmt, TM2.stepAux, hi]; rfl
                    have hfin := HaltsWith.of_finish false { v_tr with b1 := some b } S_tr
                    refine HaltsWith.mono (HaltsWith.trans hph2b (HaltsWith.of_step hstep_ce hfin)) ?_
                    simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u]
                    omega
                  | nil =>
                    simp only [List.isEmpty_nil, ↓reduceIte]
                    have hstep_ce : vTM.step ⟨some .checkCertEnd, v_tr, S_tr⟩ =
                        some ⟨some (.moveOpt .traceTmpToTraceInit), { v_tr with b1 := none }, S_tr⟩ := by
                      change some (TM2.stepAux (vStmt .checkCertEnd) v_tr S_tr) = _
                      have hi : S_tr (.inl .inp) = [] := by simp [S_tr, hrem]
                      simp [vStmt, TM2.stepAux, hi]; rfl
                    obtain ⟨v_tm, _, h_tm⟩ := run_moveOpt .traceTmpToTraceInit { v_tr with b1 := none } S_tr
                    let S_tm := Function.update (Function.update S_tr (.inr .traceTmp) []) (.inr .trace)
                      ((S_tr (.inr .traceTmp)).reverse ++ S_tr (.inr .trace))
                    have hS_tr_tt : (S_tr (.inr .traceTmp)).length = (encodeRulesOpt trace).length := by
                      simp [S_tr, S_w, hS_xm_empty (.inr .traceTmp) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide)]
                    have hts_tm : totalSize S_tm ≤ u.length + cert.length := by
                      have ha := totalSize_update S_tr (.inr .traceTmp) []
                      have hb := totalSize_update (Function.update S_tr (.inr .traceTmp) []) (.inr .trace)
                        ((S_tr (.inr .traceTmp)).reverse ++ S_tr (.inr .trace))
                      have hSr : (Function.update S_tr (.inr .traceTmp) []) (.inr .trace) =
                          S_tr (.inr .trace) := by simp
                      rw [hSr] at hb
                      change totalSize S_tm + (S_tr (.inr .trace)).length =
                        totalSize (Function.update S_tr (.inr .traceTmp) []) +
                          ((S_tr (.inr .traceTmp)).reverse ++ S_tr (.inr .trace)).length at hb
                      simp only [List.length_nil, List.length_append, List.length_reverse] at ha hb
                      omega
                    have hS_tm_w : S_tm (.inl .wRev) = w.reverse := by
                      simp [S_tm, S_tr, S_w, hS_xm_empty (.inl .wRev) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide)]
                    have hS_tm_x : S_tm (.inl .xRev) = x.reverse := by
                      simp [S_tm, S_tr, S_w, hS_xm_x]
                    have hS_tm_tr : S_tm (.inr .trace) = encodeRulesOpt trace := by
                      simp [S_tm, S_tr, S_w,
                        hS_xm_empty (.inr .trace) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                        hS_xm_empty (.inr .traceTmp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    have hS_tm_rul : S_tm (.inr .rules) = encodeRulesOpt rules := by
                      simp [S_tm, S_tr, S_w, hS_xm_rul]
                    have hS_tm_num : S_tm (.inl .numStk) = List.replicate numStacks true := by
                      simp [S_tm, S_tr, S_w, hS_xm_num]
                    have hS_tm_k1 : S_tm (.inl .k1Stk) = List.replicate k1 true := by
                      simp [S_tm, S_tr, S_w, hS_xm_k1]
                    have hS_tm_os : S_tm (.inl .outSymStk) = List.replicate outTrueSym true := by
                      simp [S_tm, S_tr, S_w, hS_xm_os]
                    have hS_tm_empty : ∀ k : VK,
                        k ≠ .inl .xRev → k ≠ .inl .wRev → k ≠ .inl .numStk → k ≠ .inl .k1Stk →
                        k ≠ .inl .outSymStk → k ≠ .inr .rules → k ≠ .inr .trace → S_tm k = [] := by
                      intro k h1k h2k h3k h4k h5k h6k h7k
                      by_cases hi : k = .inl .inp
                      · subst hi; simp [S_tm, S_tr, hrem]
                      · by_cases htt : k = .inr .traceTmp
                        · subst htt; simp [S_tm]
                        · simp [S_tm, S_tr, S_w, Function.update_of_ne h2k,
                            
                            
                            Function.update_of_ne h7k, Function.update_of_ne hi,
                            Function.update_of_ne htt,
                            hS_xm_empty k hi h1k h3k h4k h5k h6k]
                    have hph2c := iterate_trans hph2b (iterate_succ_of_step hstep_ce h_tm)
                    -- Check w.length ≤ x.length
                    unfold checkTrace
                    by_cases hwx : w.length ≤ x.length
                    · simp only [decide_eq_true hwx, Bool.true_and]
                      obtain ⟨v_wl, h_wl⟩ := run_checkWLeX_le w.reverse x.reverse v_tm S_tm
                        hS_tm_w hS_tm_x (by simp [hwx])
                      let S_wl := Function.update
                        (Function.update
                          (Function.update (Function.update S_tm (.inl .wRev) [])
                            (.inl .xRev) (x.reverse.drop w.reverse.length))
                          (.inl .tmp1) ((x.reverse.take w.reverse.length).reverse ++ S_tm (.inl .tmp1)))
                        (.inl .tmp2) (w.reverse.reverse ++ S_tm (.inl .tmp2))
                      obtain ⟨v_rx, _, h_rx⟩ := run_moveBool .tmp1ToXRev v_wl S_wl
                      let S_rx := Function.update (Function.update S_wl (.inl .tmp1) []) (.inl .xRev)
                        ((S_wl (.inl .tmp1)).reverse ++ S_wl (.inl .xRev))
                      obtain ⟨v_rw, _, h_rw⟩ := run_moveBool .tmp2ToWRev v_rx S_rx
                      let S_rw := Function.update (Function.update S_rx (.inl .tmp2) []) (.inl .wRev)
                        ((S_rx (.inl .tmp2)).reverse ++ S_rx (.inl .wRev))
                      have hS_rw_eq : S_rw = S_tm := by
                        have ht1e : S_tm (.inl .tmp1) = [] := hS_tm_empty (.inl .tmp1) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        have ht2e : S_tm (.inl .tmp2) = [] := hS_tm_empty (.inl .tmp2) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        funext j
                        by_cases h1j : j = .inl .wRev
                        · subst h1j; simp [S_rw, S_rx, S_wl, ht2e, hS_tm_w]
                        · by_cases h2j : j = .inl .tmp2
                          · subst h2j; simp [S_rw, ht2e]
                          · by_cases h3j : j = .inl .xRev
                            · subst h3j
                              simp [S_rw, S_rx, S_wl, ht1e, hS_tm_x, List.take_append_drop]
                            · by_cases h4j : j = .inl .tmp1
                              · subst h4j; simp [S_rw, S_rx, ht1e]
                              · simp [S_rw, S_rx, S_wl, Function.update_of_ne h1j,
                                  Function.update_of_ne h2j, Function.update_of_ne h3j,
                                  Function.update_of_ne h4j]
                      have hS_wl_t1 : (S_wl (.inl .tmp1)).length ≤ w.length := by
                        have ht1e : S_tm (.inl .tmp1) = [] := hS_tm_empty (.inl .tmp1) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        simp [S_wl, ht1e]
                      have hS_rx_t2 : (S_rx (.inl .tmp2)).length = w.length := by
                        have ht2e : S_tm (.inl .tmp2) = [] := hS_tm_empty (.inl .tmp2) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        simp [S_rx, S_wl, ht2e]
                      -- initSimW + initSimX
                      obtain ⟨v_sw, h_sw⟩ := run_initSimW w v_rw S_rw (by rw [hS_rw_eq]; exact hS_tm_w)
                      let S_sw := Function.update (Function.update S_rw (.inl .wRev) []) (.inl .simStk)
                        (false :: encodeStackBits (w.map (fun b => if b then 1 else 0)) ++ S_rw (.inl .simStk))
                      obtain ⟨v_sx, h_sx⟩ := run_initSimX x v_sw S_sw
                        (by simp [S_sw, hS_rw_eq, hS_tm_x])
                      let S_sx := Function.update
                        (Function.update (Function.update S_sw (.inl .xRev) []) (.inl .simStk)
                          (encodeStackBits (x.flatMap (fun b => [1, if b then 1 else 0])) ++ S_sw (.inl .simStk)))
                        (.inl .curSt) (true :: S_sw (.inl .curSt))
                      have hS_sx_sim : S_sx (.inl .simStk) = encodeStackBits (initStack0 x w) := by
                        have hsime : S_tm (.inl .simStk) = [] := hS_tm_empty (.inl .simStk) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        simp only [S_sx, S_sw, hS_rw_eq, hsime, Function.update_self,
                          List.append_nil]
                        exact initStack0_bits_eq x w
                      have hS_sx_cur : S_sx (.inl .curSt) = [true] := by
                        have hcure : S_tm (.inl .curSt) = [] := hS_tm_empty (.inl .curSt) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide)
                        simp [S_sx, S_sw, hS_rw_eq, hcure]
                      have hS_sx_tr : S_sx (.inr .trace) = encodeRulesOpt trace := by
                        simp [S_sx, S_sw, hS_rw_eq, hS_tm_tr]
                      have hts_sx : totalSize S_sx ≤ 5 * u.length + 3 * cert.length + 3 := by
                        have hS_sx_eq : S_sx = Function.update
                            (Function.update
                              (Function.update (Function.update S_tm (.inl .wRev) []) (.inl .xRev) [])
                              (.inl .simStk) (encodeStackBits (initStack0 x w)))
                            (.inl .curSt) [true] := by
                          funext j
                          by_cases h1j : j = .inl .curSt
                          · subst h1j; simp [hS_sx_cur]
                          · by_cases h2j : j = .inl .simStk
                            · subst h2j; simp [hS_sx_sim]
                            · by_cases h3j : j = .inl .xRev
                              · subst h3j; simp [S_sx]
                              · by_cases h4j : j = .inl .wRev
                                · subst h4j; simp [S_sx, S_sw]
                                · simp [S_sx, S_sw, hS_rw_eq, Function.update_of_ne h1j,
                                    Function.update_of_ne h2j, Function.update_of_ne h3j,
                                    Function.update_of_ne h4j]
                        rw [hS_sx_eq]
                        set Sa := Function.update S_tm (.inl .wRev) []
                        set Sb := Function.update Sa (.inl .xRev) []
                        set Sc := Function.update Sb (.inl .simStk) (encodeStackBits (initStack0 x w))
                        have ha := totalSize_update S_tm (.inl .wRev) []
                        have hb := totalSize_update Sa (.inl .xRev) []
                        have hc := totalSize_update Sb (.inl .simStk) (encodeStackBits (initStack0 x w))
                        have hd := totalSize_update Sc (.inl .curSt) [true]
                        change totalSize Sa + _ = totalSize S_tm + _ at ha
                        change totalSize Sb + _ = totalSize Sa + _ at hb
                        change totalSize Sc + _ = totalSize Sb + _ at hc
                        have hsim_len := length_encodeStackBits_initStack0 x w
                        simp only [List.length_nil, List.length_singleton] at ha hb hc hd
                        omega
                      have hph2 := iterate_trans
                        (iterate_trans (iterate_trans (iterate_trans (iterate_trans hph2c h_wl) h_rx) h_rw)
                          h_sw) h_sx
                      -- Phase 3a: chainTag
                      have hchain_run := run_chainTag trace 1 v_sx S_sx hS_sx_tr hS_sx_cur
                      cases hch : checkChain trace with
                      | false =>
                        change checkChainAux 1 trace = false at hch
                        simp only [hch, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hchain_run ⊢
                        refine HaltsWith.mono (HaltsWith.trans hph2 hchain_run) ?_
                        simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u, hS_tr_tt,
                          hS_rx_t2, List.length_reverse]
                        have htr_rlen := length_rules_le_encodeRulesOpt trace
                        omega
                      | true =>
                        change checkChainAux 1 trace = true at hch
                        simp only [hch, ↓reduceIte, Bool.true_and] at hchain_run ⊢
                        obtain ⟨t_ch, v_ch, ht_ch, h_ch⟩ := hchain_run
                        let S_ch := Function.update
                          (Function.update (Function.update S_sx (.inr .trace) []) (.inr .traceTmp)
                            ((encodeRulesOpt trace).reverse ++ S_sx (.inr .traceTmp)))
                          (.inl .curSt) []
                        obtain ⟨v_chm, _, h_chm⟩ := run_moveOpt .traceTmpToTraceChain v_ch S_ch
                        let S_chm := Function.update (Function.update S_ch (.inr .traceTmp) []) (.inr .trace)
                          ((S_ch (.inr .traceTmp)).reverse ++ S_ch (.inr .trace))
                        have hS_ch_tt : (S_ch (.inr .traceTmp)).length = (encodeRulesOpt trace).length := by
                          have htte : S_tm (.inr .traceTmp) = [] := hS_tm_empty (.inr .traceTmp) (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide)
                          simp [S_ch, S_sx, S_sw, hS_rw_eq, htte]
                        have hS_chm_eq : S_chm = Function.update S_sx (.inl .curSt) [] := by
                          have htte : S_tm (.inr .traceTmp) = [] := hS_tm_empty (.inr .traceTmp) (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide)
                          funext j
                          by_cases h1j : j = .inl .curSt
                          · subst h1j; simp [S_chm, S_ch]
                          · by_cases h2j : j = .inr .trace
                            · subst h2j; simp [S_chm, S_ch, S_sx, S_sw, hS_rw_eq, htte, hS_tm_tr]
                            · by_cases h3j : j = .inr .traceTmp
                              · subst h3j; simp [S_chm, S_sx, S_sw, hS_rw_eq, htte]
                              · simp [S_chm, S_ch, Function.update_of_ne h1j, Function.update_of_ne h2j,
                                  Function.update_of_ne h3j]
                        have hts_chm : totalSize S_chm ≤ 5 * u.length + 3 * cert.length + 3 := by
                          rw [hS_chm_eq]
                          have := totalSize_update S_sx (.inl .curSt) []
                          simp only [List.length_nil] at this; omega
                        have hph3a := iterate_trans (iterate_trans hph2 h_ch) h_chm
                        -- Phase 3b: memStart
                        have hmem_run := run_memStart rules trace v_chm S_chm
                          (by rw [hS_chm_eq]; simp [hS_sx_tr])
                          (by rw [hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_rul])
                          (by rw [hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inr .rulesTmp) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                          (by rw [hS_chm_eq]; simp)
                          (by rw [hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inl .tmp1) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                        have htr_rlen := length_rules_le_encodeRulesOpt trace
                        have hrul_rlen := length_rules_le_encodeRulesOpt rules
                        have hmem_poly :
                            trace.length * ((rules.length + 1) * (3 * (encodeRulesOpt trace).length +
                                (encodeRulesOpt rules).length + 10) +
                              4 * (encodeRulesOpt trace).length + 20) ≤ 40 * (M + 1) ^ 3 := by
                          have h1 : 3 * (encodeRulesOpt trace).length + (encodeRulesOpt rules).length + 10 ≤
                              10 * (M + 1) := by omega
                          have h2 : (rules.length + 1) * (3 * (encodeRulesOpt trace).length +
                              (encodeRulesOpt rules).length + 10) ≤ (M + 1) * (10 * (M + 1)) :=
                            Nat.mul_le_mul (by omega) h1
                          have h2' : (M + 1) * (10 * (M + 1)) = 10 * (M + 1) ^ 2 := by ring
                          have h3 : (rules.length + 1) * (3 * (encodeRulesOpt trace).length +
                                (encodeRulesOpt rules).length + 10) +
                              4 * (encodeRulesOpt trace).length + 20 ≤ 40 * (M + 1) ^ 2 := by
                            omega
                          calc trace.length * ((rules.length + 1) * (3 * (encodeRulesOpt trace).length +
                                  (encodeRulesOpt rules).length + 10) +
                                4 * (encodeRulesOpt trace).length + 20)
                              ≤ (M + 1) * (40 * (M + 1) ^ 2) := Nat.mul_le_mul (by omega) h3
                            _ = 40 * (M + 1) ^ 3 := by ring
                        cases hm : checkMem rules trace with
                        | false =>
                          simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hmem_run ⊢
                          refine HaltsWith.mono (HaltsWith.trans hph3a hmem_run) ?_
                          simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u, hS_tr_tt,
                            hS_rx_t2, hS_ch_tt, List.length_reverse]
                          omega
                        | true =>
                          simp only [hm, ↓reduceIte, Bool.true_and] at hmem_run ⊢
                          obtain ⟨t_mem, v_mem, ht_mem, h_mem⟩ := hmem_run
                          let S_mem := Function.update (Function.update S_chm (.inr .trace) [])
                            (.inr .traceTmp) ((encodeRulesOpt trace).reverse ++ S_chm (.inr .traceTmp))
                          obtain ⟨v_mm, _, h_mm⟩ := run_moveOpt .traceTmpToTraceMem v_mem S_mem
                          let S_mm := Function.update (Function.update S_mem (.inr .traceTmp) [])
                            (.inr .trace) ((S_mem (.inr .traceTmp)).reverse ++ S_mem (.inr .trace))
                          have hS_mem_tt : (S_mem (.inr .traceTmp)).length = (encodeRulesOpt trace).length := by
                            have htte : S_tm (.inr .traceTmp) = [] := hS_tm_empty (.inr .traceTmp) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide)
                            simp [S_mem, hS_chm_eq, S_sx, S_sw, hS_rw_eq, htte]
                          have hS_mm_eq : S_mm = S_chm := by
                            have htte : S_tm (.inr .traceTmp) = [] := hS_tm_empty (.inr .traceTmp) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide)
                            funext j
                            by_cases h1j : j = .inr .trace
                            · subst h1j; simp [S_mm, S_mem, hS_chm_eq, S_sx, S_sw, hS_rw_eq, htte, hS_tm_tr]
                            · by_cases h2j : j = .inr .traceTmp
                              · subst h2j; simp [S_mm, hS_chm_eq, S_sx, S_sw, hS_rw_eq, htte]
                              · simp [S_mm, S_mem, Function.update_of_ne h1j, Function.update_of_ne h2j]
                          have hph3b := iterate_trans (iterate_trans hph3a h_mem) h_mm
                          -- Phase 4: allStacksLoop
                          have hloop := run_allStacksLoop spec x w trace d_num 0 (by simp [spec, hd_num])
                            v_mm S_mm
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [hS_sx_tr])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inr .traceTmp)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_num, hd_num])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inl .kIdxStk)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_k1, spec])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_os, spec])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inl .tmp1)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [S_sx, S_sw, hS_rw_eq, hS_tm_empty (.inl .tmp2)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                            (by rw [hS_mm_eq, hS_chm_eq]; simp [hS_sx_sim, initStack])
                          have hloop_eq : checkStacksFrom spec x w trace 0 (d_num + 1) =
                              checkAllStacks spec x w trace := by
                            have := checkStacksFrom_zero spec x w trace
                            simpa [spec, hd_num] using this
                          have hts_mm : totalSize S_mm = totalSize S_chm := by rw [hS_mm_eq]
                          rw [hloop_eq] at hloop
                          refine HaltsWith.mono (HaltsWith.trans hph3b hloop) ?_
                          simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u, hS_tr_tt,
                            hS_rx_t2, hS_ch_tt, hS_mem_tt, List.length_reverse]
                          have hsim_poly :
                              (d_num + 1) * (4 * (encodeRulesOpt trace).length +
                                  trace.length * (spec.numStacks + 12) +
                                  2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 40) ≤
                                60 * (M + 1) ^ 3 := by
                            have h1 : trace.length * (spec.numStacks + 12) ≤ (M + 1) * (12 * (M + 1)) :=
                              Nat.mul_le_mul (by omega) (by simp [spec]; omega)
                            have h1' : (M + 1) * (12 * (M + 1)) = 12 * (M + 1) ^ 2 := by ring
                            have h2 : 4 * (encodeRulesOpt trace).length +
                                  trace.length * (spec.numStacks + 12) +
                                  2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 40 ≤
                                60 * (M + 1) ^ 2 := by
                              simp only [spec] at h1 ⊢; omega
                            calc (d_num + 1) * (4 * (encodeRulesOpt trace).length +
                                    trace.length * (spec.numStacks + 12) +
                                    2 * spec.numStacks + 2 * spec.k1 + 2 * spec.outTrueSym + 40)
                                ≤ (M + 1) * (60 * (M + 1) ^ 2) := Nat.mul_le_mul (by omega) h2
                              _ = 60 * (M + 1) ^ 3 := by ring
                          omega
                    · simp only [decide_eq_false hwx, Bool.false_and]
                      have hgt : x.reverse.length < w.reverse.length := by simp; omega
                      have hfail := run_checkWLeX_gt w.reverse x.reverse v_tm S_tm
                        hS_tm_w hS_tm_x hgt
                      refine HaltsWith.mono (HaltsWith.trans hph2c hfail) ?_
                      simp only [MoveOptCall.src, MoveBoolCall.src, hS_rul_rt, hS_rm_u, hS_tr_tt,
                        List.length_reverse]
                      omega

noncomputable def vTM_computable :
    TM2ComputableInPolyTime encodeBitPair encodeBool V_U where
  tm := vTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := vTimePoly
  outputsFun := fun ⟨u, cert⟩ =>
    let h := run_vTM_full u cert
    { steps := Classical.choose h
      evals_in_steps := by
        simpa [encodeBool, List.map_id] using (Classical.choose_spec h).2
      steps_le_m := (Classical.choose_spec h).1 }

lemma U_mem_NPClass : U ∈ NPClass := by
  refine ⟨certBoundPoly, V_U, ⟨vTM_computable⟩, fun u => ?_⟩
  simp [U]

end VerifierTM

end OMA.R_opg_p_vs_np_R6.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R6.H2 := by
  refine ⟨OMA.R_opg_p_vs_np_R6.H2Proof.U, OMA.R_opg_p_vs_np_R6.H2Proof.U_mem_NPClass, ?_⟩
  rintro L ⟨a, R, c, htime, hL⟩
  let spec := OMA.R_opg_p_vs_np_R6.H2Proof.compileSpec c a
  let H := OMA.R_opg_p_vs_np_R6.H2Proof.encodeSpec spec
  refine ⟨fun x => H ++ x, H.length + 1, ?_, ?_, ?_⟩
  · refine ⟨OMA.R_opg_p_vs_np_R6.H2Proof.prefixComputable H, fun n => ?_⟩
    simp only [OMA.R_opg_p_vs_np_R6.H2Proof.prefixComputable]
    have : 1 ≤ (H.length + 1) * (n + 1) := by nlinarith
    exact this
  · intro x
    simp only [List.length_append]
    nlinarith
  · intro x
    exact OMA.R_opg_p_vs_np_R6.H2Proof.compileSpec_equiv c htime hL x
