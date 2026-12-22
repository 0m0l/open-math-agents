import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1
import Mathlib

/-!
# Proof of H3 for ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1

Given a polynomial-time function `D : List Bool → List Bool`, we build a
polynomial-time TM2 machine that loops over the queries
`y ++ (List.replicate i true ++ List.replicate (y.length - i) false)`,
extracts `headD false` from each answer, and outputs the resulting list.
-/

namespace OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H3

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition
open scoped Classical

lemma bitEncode_list_eq (l : List Bool) :
    bitEncode l = (l.map fun b => [true, b, false]).flatten := by
  change ((l.map (fun b : Bool => [b])).map delimit).flatten = _
  rw [List.map_map]
  rfl

lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := by
  simp [bitEncode_list_eq]

lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  simp [bitEncode_list_eq]

lemma length_bitEncode_list (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

lemma poly_eval_coeff_bound (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * m ^ i
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * (m + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      have hid : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact le_trans (Nat.pow_le_pow_left (Nat.le_succ m) i)
        (Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) hid)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) *
          (m + 1) ^ p.natDegree := by
      rw [Finset.sum_mul]

lemma replicate_succ_append {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ (a :: l) = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons a) ih

def EvalsIn {α : Type*} (f : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime f a b m)

lemma evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsIn f a b m₁) (hle : m₁ ≤ m₂) : EvalsIn f a b m₂ :=
  h.map fun e => ⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩

lemma evalsStep {α : Type*} (f : α → Option α) {a b : α} (h : f a = some b) :
    EvalsIn f a (some b) 1 :=
  ⟨⟨⟨1, by simp [flip, h]⟩, le_rfl⟩⟩

lemma evalsTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsIn f a (some b) m₁) (h₂ : EvalsIn f b c m₂) :
    EvalsIn f a c (m₁ + m₂) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  have htr := EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂
  exact ⟨⟨htr.toEvalsTo, le_trans htr.steps_le_m (by omega)⟩⟩

def stmtPushMax {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushMax q
  | .peek _ _ q => stmtPushMax q
  | .pop _ _ q => stmtPushMax q
  | .load _ q => stmtPushMax q
  | .branch _ q₁ q₂ => max (stmtPushMax q₁) (stmtPushMax q₂)
  | .goto _ => 0
  | .halt => 0

lemma initList_stk_gen (tm : FinTM2) (L : List (tm.Γ tm.k₀)) :
    (initList tm L).stk =
      Function.update (fun k : tm.K => ([] : List (tm.Γ k))) tm.k₀ L := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    simp [initList, Function.update]
  · simp [initList, h, Function.update]

lemma haltList_stk_gen (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk =
      Function.update (fun k : tm.K => ([] : List (tm.Γ k))) tm.k₁ L := by
  funext k
  by_cases h : k = tm.k₁
  · subst h
    simp [haltList, Function.update]
  · simp [haltList, h, Function.update]

noncomputable section Builder

variable (M : FinTM2)

local instance : DecidableEq M.K := M.kDecidableEq
local instance : Fintype M.K := M.kFin
local instance : Fintype M.Λ := M.ΛFin
local instance : Fintype M.σ := M.σFin
local instance : DecidableEq M.Λ := Classical.decEq _
local instance : DecidableEq M.σ := Classical.decEq _
local instance : Fintype (M.Γ M.k₀) := M.Γk₀Fin

noncomputable def eK : M.K ≃ Fin (Fintype.card M.K) := Fintype.equivFin M.K

abbrev NumStk : ℕ := Fintype.card M.K
abbrev ClearIdx : Type := Fin (Fintype.card M.K + 1)

inductive Ctl
  | inp | out | prefixRev | onesRev | zerosRev | tmp | count | outRev
  deriving DecidableEq

instance : Fintype Ctl :=
  ⟨{.inp, .out, .prefixRev, .onesRev, .zerosRev, .tmp, .count, .outRev},
    by intro c; cases c <;> simp⟩

abbrev TK : Type := M.K ⊕ Ctl

abbrev G : TK M → Type
  | Sum.inl k => M.Γ k
  | Sum.inr Ctl.inp => Bool
  | Sum.inr Ctl.out => Bool
  | Sum.inr Ctl.prefixRev => M.Γ M.k₀
  | Sum.inr Ctl.onesRev => M.Γ M.k₀
  | Sum.inr Ctl.zerosRev => M.Γ M.k₀
  | Sum.inr Ctl.tmp => M.Γ M.k₀
  | Sum.inr Ctl.count => Unit
  | Sum.inr Ctl.outRev => Bool

abbrev St : Type := M.σ × Bool × Bool

inductive Phase
  | parse | loopCheck
  | loadZeros | restoreZeros | loadOnes | restoreOnes
  | loadPrefix | restorePrefix | runM | collectM | update
  | emitOutput | cleanPrefix | cleanOnes | cleanZeros | done
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.parse, .loopCheck, .loadZeros, .restoreZeros, .loadOnes, .restoreOnes,
    .loadPrefix, .restorePrefix, .runM, .collectM, .update,
    .emitOutput, .cleanPrefix, .cleanOnes, .cleanZeros, .done},
    by intro p; cases p <;> simp⟩

abbrev Lbl : Type := Phase ⊕ (ClearIdx M ⊕ M.Λ)

def lblC (p : Phase) : Lbl M := Sum.inl p
def lblClear (i : ClearIdx M) : Lbl M := Sum.inr (Sum.inl i)
def lblM (l : M.Λ) : Lbl M := Sum.inr (Sum.inr l)

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (Lbl M) (St M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2.1, v.2.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => lblM M (f v.1))
  | .halt => .goto (fun _ => lblC M Phase.collectM)

def stmtParseTail (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .push (Sum.inr Ctl.zerosRev) (fun _ => inA.invFun true)
    (.push (Sum.inr Ctl.zerosRev) (fun _ => inA.invFun false)
      (.push (Sum.inr Ctl.zerosRev) (fun _ => inA.invFun false)
        (.push (Sum.inr Ctl.count) (fun _ => ())
          (.goto (fun _ => lblC M Phase.parse)))))

def stmtParsePrefix (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .push (Sum.inr Ctl.prefixRev) (fun _ => inA.invFun true)
    (.push (Sum.inr Ctl.prefixRev) (fun v => inA.invFun v.2.2)
      (.push (Sum.inr Ctl.prefixRev) (fun _ => inA.invFun false)
        (stmtParseTail M inA)))

def stmtParse (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.inp)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.pop (Sum.inr Ctl.inp)
        (fun v o => (v.1, o.isSome, o.getD false))
        (.pop (Sum.inr Ctl.inp)
          (fun v o => (v.1, false, v.2.2))
          (stmtParsePrefix M inA)))
      (.goto (fun _ => lblC M Phase.loopCheck)))

def stmtLoopCheck : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.count)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.goto (fun _ => lblC M Phase.loadZeros))
      (.goto (fun _ => lblC M Phase.emitOutput)))

def stmtLoadZeros (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.zerosRev)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inl M.k₀) (fun v => inA.invFun v.2.2)
        (.push (Sum.inr Ctl.tmp) (fun v => inA.invFun v.2.2)
          (.goto (fun _ => lblC M Phase.loadZeros))))
      (.goto (fun _ => lblC M Phase.restoreZeros)))

def stmtRestoreZeros (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.tmp)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inr Ctl.zerosRev) (fun v => inA.invFun v.2.2)
        (.goto (fun _ => lblC M Phase.restoreZeros)))
      (.goto (fun _ => lblC M Phase.loadOnes)))

def stmtLoadOnes (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.onesRev)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inl M.k₀) (fun v => inA.invFun v.2.2)
        (.push (Sum.inr Ctl.tmp) (fun v => inA.invFun v.2.2)
          (.goto (fun _ => lblC M Phase.loadOnes))))
      (.goto (fun _ => lblC M Phase.restoreOnes)))

def stmtRestoreOnes (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.tmp)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inr Ctl.onesRev) (fun v => inA.invFun v.2.2)
        (.goto (fun _ => lblC M Phase.restoreOnes)))
      (.goto (fun _ => lblC M Phase.loadPrefix)))

def stmtLoadPrefix (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.prefixRev)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inl M.k₀) (fun v => inA.invFun v.2.2)
        (.push (Sum.inr Ctl.tmp) (fun v => inA.invFun v.2.2)
          (.goto (fun _ => lblC M Phase.loadPrefix))))
      (.goto (fun _ => lblC M Phase.restorePrefix)))

def stmtRestorePrefix (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.tmp)
    (fun v o => (v.1, o.isSome, (o.map (fun s => inA s)).getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inr Ctl.prefixRev) (fun v => inA.invFun v.2.2)
        (.goto (fun _ => lblC M Phase.restorePrefix)))
      (.goto (fun _ => lblC M Phase.runM)))

def stmtRunM : TM2.Stmt (G M) (Lbl M) (St M) :=
  .load (fun _ => (M.initialState, false, false))
    (.goto (fun _ => lblM M M.main))

def stmtCollectM (outA : M.Γ M.k₁ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inl M.k₁)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.pop (Sum.inl M.k₁)
        (fun v o => (v.1, false, (o.map (fun s => outA s)).getD false))
        (.push (Sum.inr Ctl.outRev) (fun v => v.2.2)
          (.goto (fun _ => lblClear M ⟨0, Nat.succ_pos _⟩))))
      (.push (Sum.inr Ctl.outRev) (fun _ => false)
        (.goto (fun _ => lblClear M ⟨0, Nat.succ_pos _⟩))))

def stmtUpdate (inA : M.Γ M.k₀ ≃ Bool) : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.zerosRev) (fun v _ => v)
    (.pop (Sum.inr Ctl.zerosRev) (fun v _ => v)
      (.pop (Sum.inr Ctl.zerosRev) (fun v _ => v)
        (.push (Sum.inr Ctl.onesRev) (fun _ => inA.invFun true)
          (.push (Sum.inr Ctl.onesRev) (fun _ => inA.invFun true)
            (.push (Sum.inr Ctl.onesRev) (fun _ => inA.invFun false)
              (.goto (fun _ => lblC M Phase.loopCheck)))))))

def stmtEmitOutput : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.outRev)
    (fun v o => (v.1, o.isSome, o.getD false))
    (.branch (fun v => v.2.1)
      (.push (Sum.inr Ctl.out) (fun _ => false)
        (.push (Sum.inr Ctl.out) (fun v => v.2.2)
          (.push (Sum.inr Ctl.out) (fun _ => true)
            (.goto (fun _ => lblC M Phase.emitOutput)))))
      (.goto (fun _ => lblC M Phase.cleanPrefix)))

def stmtDone : TM2.Stmt (G M) (Lbl M) (St M) := .halt

def stmtCleanPrefix : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.prefixRev)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.goto (fun _ => lblC M Phase.cleanPrefix))
      (.goto (fun _ => lblC M Phase.cleanOnes)))

def stmtCleanOnes : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.onesRev)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.goto (fun _ => lblC M Phase.cleanOnes))
      (.goto (fun _ => lblC M Phase.cleanZeros)))

def stmtCleanZeros : TM2.Stmt (G M) (Lbl M) (St M) :=
  .pop (Sum.inr Ctl.zerosRev)
    (fun v o => (v.1, o.isSome, false))
    (.branch (fun v => v.2.1)
      (.goto (fun _ => lblC M Phase.cleanZeros))
      (.goto (fun _ => lblC M Phase.done)))

def stmtClear (i : ClearIdx M) : TM2.Stmt (G M) (Lbl M) (St M) :=
  if h : i.val < Fintype.card M.K then
    let k : M.K := (eK M).symm ⟨i.val, h⟩
    .pop (Sum.inl k) (fun v o => (v.1, o.isSome, false))
      (.branch (fun v => v.2.1)
        (.goto (fun _ => lblClear M i))
        (.goto (fun _ => lblClear M ⟨i.val + 1, by have := i.isLt; omega⟩)))
  else
    .load (fun v => (v.1, false, false))
      (.goto (fun _ => lblC M Phase.update))

def ctrlStmt (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) (p : Phase) :
    TM2.Stmt (G M) (Lbl M) (St M) :=
  match p with
  | Phase.parse => stmtParse M inA
  | Phase.loopCheck => stmtLoopCheck M
  | Phase.loadZeros => stmtLoadZeros M inA
  | Phase.restoreZeros => stmtRestoreZeros M inA
  | Phase.loadOnes => stmtLoadOnes M inA
  | Phase.restoreOnes => stmtRestoreOnes M inA
  | Phase.loadPrefix => stmtLoadPrefix M inA
  | Phase.restorePrefix => stmtRestorePrefix M inA
  | Phase.runM => stmtRunM M
  | Phase.collectM => stmtCollectM M outA
  | Phase.update => stmtUpdate M inA
  | Phase.emitOutput => stmtEmitOutput M
  | Phase.cleanPrefix => stmtCleanPrefix M
  | Phase.cleanOnes => stmtCleanOnes M
  | Phase.cleanZeros => stmtCleanZeros M
  | Phase.done => stmtDone M

def prog (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    Lbl M → TM2.Stmt (G M) (Lbl M) (St M)
  | Sum.inl p => ctrlStmt M inA outA p
  | Sum.inr (Sum.inl i) => stmtClear M i
  | Sum.inr (Sum.inr l) => liftStmt M (M.m l)

def machine (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) : FinTM2 where
  K := TK M
  k₀ := Sum.inr Ctl.inp
  k₁ := Sum.inr Ctl.out
  Γ := G M
  Λ := Lbl M
  main := lblC M Phase.parse
  σ := St M
  initialState := (M.initialState, false, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog M inA outA

structure CS (M : FinTM2) where
  inp : List Bool
  out : List Bool
  prefixRev : List (M.Γ M.k₀)
  onesRev : List (M.Γ M.k₀)
  zerosRev : List (M.Γ M.k₀)
  tmp : List (M.Γ M.k₀)
  count : List Unit
  outRev : List Bool

def emptyCS : CS M where
  inp := []
  out := []
  prefixRev := []
  onesRev := []
  zerosRev := []
  tmp := []
  count := []
  outRev := []

lemma cs_ext {A B : CS M}
    (h1 : A.inp = B.inp) (h2 : A.out = B.out) (h3 : A.prefixRev = B.prefixRev)
    (h4 : A.onesRev = B.onesRev) (h5 : A.zerosRev = B.zerosRev) (h6 : A.tmp = B.tmp)
    (h7 : A.count = B.count) (h8 : A.outRev = B.outRev) : A = B := by
  cases A; cases B; simp_all

@[simp] def mix (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : TK M, List (G M k)
  | Sum.inl k => S k
  | Sum.inr Ctl.inp => C.inp
  | Sum.inr Ctl.out => C.out
  | Sum.inr Ctl.prefixRev => C.prefixRev
  | Sum.inr Ctl.onesRev => C.onesRev
  | Sum.inr Ctl.zerosRev => C.zerosRev
  | Sum.inr Ctl.tmp => C.tmp
  | Sum.inr Ctl.count => C.count
  | Sum.inr Ctl.outRev => C.outRev

def mkCfg (l : Option (Lbl M)) (v : St M) (C : CS M)
    (S : ∀ k : M.K, List (M.Γ k)) : TM2.Cfg (G M) (Lbl M) (St M) :=
  ⟨l, v, mix M C S⟩

lemma cfg_ext {c₁ c₂ : TM2.Cfg (G M) (Lbl M) (St M)}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

lemma update_ctl (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) (c : Ctl)
    (v : List (G M (Sum.inr c))) :
    Function.update (mix M C S) (Sum.inr c) v =
      mix M (match c with
        | .inp => { C with inp := v }
        | .out => { C with out := v }
        | .prefixRev => { C with prefixRev := cast (by rfl) v }
        | .onesRev => { C with onesRev := cast (by rfl) v }
        | .zerosRev => { C with zerosRev := cast (by rfl) v }
        | .tmp => { C with tmp := cast (by rfl) v }
        | .count => { C with count := v }
        | .outRev => { C with outRev := v }) S := by
  funext k
  cases k with
  | inl _ => rfl
  | inr c' =>
    cases c <;> cases c' <;> simp [mix, Function.update] <;> rfl

lemma update_inl (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    Function.update (mix M C S) (Sum.inl k) v =
      mix M C (Function.update S k v) := by
  funext j
  cases j with
  | inl k' =>
    by_cases h : k' = k
    · subst h
      simp [mix]
    · have hne : (Sum.inl k' : TK M) ≠ Sum.inl k := by
        intro hh; exact h (Sum.inl.inj hh)
      rw [Function.update_of_ne hne]
      simp only [mix]
      rw [Function.update_of_ne h]
  | inr c =>
    have hne : (Sum.inl k : TK M) ≠ Sum.inr c := by intro h; cases h
    cases c <;> simp [mix, Function.update_of_ne hne]

lemma update_update_same {α : Type*} {β : α → Type*} [DecidableEq α]
    (f : ∀ a, β a) (a : α) (b c : β a) :
    Function.update (Function.update f a b) a c = Function.update f a c := by
  funext x
  by_cases h : x = a <;> simp [Function.update, h]

def symList (inA : M.Γ M.k₀ ≃ Bool) (L : List Bool) : List (M.Γ M.k₀) :=
  L.map fun b => inA.invFun b

lemma apply_invFun (inA : M.Γ M.k₀ ≃ Bool) (b : Bool) : inA (inA.invFun b) = b := by
  simp

lemma symList_nil (inA : M.Γ M.k₀ ≃ Bool) : symList M inA [] = [] := rfl

lemma symList_cons (inA : M.Γ M.k₀ ≃ Bool) (b : Bool) (L : List Bool) :
    symList M inA (b :: L) = inA.invFun b :: symList M inA L := rfl

lemma symList_append (inA : M.Γ M.k₀ ≃ Bool) (A B : List Bool) :
    symList M inA (A ++ B) = symList M inA A ++ symList M inA B := by
  simp [symList]

lemma symList_reverse (inA : M.Γ M.k₀ ≃ Bool) (L : List Bool) :
    symList M inA L.reverse = (symList M inA L).reverse := by
  simp [symList, List.map_reverse]

def encM (inA : M.Γ M.k₀ ≃ Bool) (l : List Bool) : List (M.Γ M.k₀) :=
  (bitEncode l).map (fun b => inA.invFun b)

lemma encM_append (inA : M.Γ M.k₀ ≃ Bool) (l₁ l₂ : List Bool) :
    encM M inA (l₁ ++ l₂) = encM M inA l₁ ++ encM M inA l₂ := by
  simp [encM, bitEncode_list_append]

lemma encM_reverse (inA : M.Γ M.k₀ ≃ Bool) (l : List Bool) :
    (encM M inA l).reverse = symList M inA (bitEncode l).reverse := by
  simp [encM, symList, List.map_reverse]

lemma replicate_succ_append_list {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      List.replicate (n + 1 + 1) a = a :: List.replicate (n + 1) a := by
        rw [List.replicate_succ]
      _ = a :: (List.replicate n a ++ [a]) := by rw [ih]
      _ = (a :: List.replicate n a) ++ [a] := by rw [List.cons_append]
      _ = List.replicate (n + 1) a ++ [a] := by rw [List.replicate_succ]

lemma flatten_replicate_append {α : Type*} (n : ℕ) (z : List α) :
    (List.replicate (n + 1) z).flatten = (List.replicate n z).flatten ++ z := by
  rw [replicate_succ_append_list n z, List.flatten_append]
  simp

def zeroChunk (inA : M.Γ M.k₀ ≃ Bool) : List (M.Γ M.k₀) :=
  [inA.invFun false, inA.invFun false, inA.invFun true]

lemma bitEncode_false_cons_reverse (l : List Bool) :
    (bitEncode (false :: l)).reverse = (bitEncode l).reverse ++ [false, false, true] := by
  rw [bitEncode_list_cons]
  simp

lemma symList_bitEncode_replicate_false_reverse (inA : M.Γ M.k₀ ≃ Bool) (k : ℕ) :
    symList M inA (bitEncode (List.replicate k false)).reverse =
      (List.replicate k (zeroChunk M inA)).flatten := by
  induction k with
  | zero => simp [zeroChunk, symList, bitEncode_list_nil]
  | succ k ih =>
    rw [List.replicate_succ, bitEncode_false_cons_reverse, symList_append, ih]
    rw [flatten_replicate_append]
    rfl

lemma bitEncode_replicate_true_succ_reverse (i : ℕ) :
    (bitEncode (List.replicate (i + 1) true)).reverse =
      (bitEncode [true]).reverse ++ (bitEncode (List.replicate i true)).reverse := by
  have hrep : List.replicate (i + 1) true = List.replicate i true ++ [true] :=
    replicate_succ_append_list i (true : Bool)
  rw [hrep, bitEncode_list_append, List.reverse_append]

lemma step_parse_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (p : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.parse)) v
        { C with inp := bitEncode (b :: p) } S) =
      some (mkCfg M (some (lblC M Phase.parse)) (v.1, false, b)
        { C with inp := bitEncode p, prefixRev := symList M inA [false, b, true] ++ C.prefixRev, zerosRev := zeroChunk M inA ++ C.zerosRev, count := () :: C.count } S) := by
  rw [bitEncode_list_cons]
  simp [prog, ctrlStmt, stmtParse, stmtParsePrefix, stmtParseTail, mkCfg, lblC,
    TM2.step, TM2.stepAux, mix, update_ctl, Function.update, symList, zeroChunk]

lemma step_parse_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.parse)) v
        { C with inp := bitEncode ([] : List Bool) } S) =
      some (mkCfg M (some (lblC M Phase.loopCheck)) (v.1, false, false)
        { C with inp := [] } S) := by
  simp [prog, ctrlStmt, stmtParse, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, bitEncode_list_nil, Function.update]

lemma run_parse (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (p : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.parse)) v
        { C with inp := bitEncode p } S)
      (some (mkCfg M (some (lblC M Phase.loopCheck)) (v.1, false, false)
        { C with inp := [], prefixRev := symList M inA (bitEncode p).reverse ++ C.prefixRev, zerosRev := symList M inA (bitEncode (List.replicate p.length false)).reverse ++ C.zerosRev, count := List.replicate p.length () ++ C.count } S))
      (p.length + 1) := by
  induction p generalizing v C with
  | nil =>
    simpa [bitEncode_list_nil, symList] using evalsStep _ (step_parse_nil M inA outA v C S)
  | cons b p ih =>
    have h1 := evalsStep _ (step_parse_cons M inA outA b p v C S)
    let C1 : CS M := { C with inp := bitEncode p, prefixRev := symList M inA [false, b, true] ++ C.prefixRev, zerosRev := zeroChunk M inA ++ C.zerosRev, count := () :: C.count }
    have h2 := ih (v.1, false, b) C1
    have hcomb := evalsTrans h1 h2
    have hpre : symList M inA (bitEncode p).reverse ++
        (symList M inA [false, b, true] ++ C.prefixRev) =
        symList M inA (bitEncode (b :: p)).reverse ++ C.prefixRev := by
      rw [bitEncode_list_cons, List.reverse_cons, symList_append]
      simp [symList, List.append_assoc]
    have hzero : symList M inA (bitEncode (List.replicate p.length false)).reverse ++
        (zeroChunk M inA ++ C.zerosRev) =
        symList M inA (bitEncode (List.replicate (b :: p).length false)).reverse ++
          C.zerosRev := by
      have hL : symList M inA (bitEncode (List.replicate p.length false)).reverse =
          (List.replicate p.length (zeroChunk M inA)).flatten :=
        symList_bitEncode_replicate_false_reverse M inA p.length
      have hR : symList M inA (bitEncode (List.replicate (b :: p).length false)).reverse =
          (List.replicate (p.length + 1) (zeroChunk M inA)).flatten := by
        rw [List.length_cons]
        exact symList_bitEncode_replicate_false_reverse M inA (p.length + 1)
      rw [hL, hR, flatten_replicate_append, List.append_assoc]
    have hcnt : List.replicate p.length () ++ (() :: C.count) =
        List.replicate (b :: p).length () ++ C.count := by
      rw [List.length_cons]
      exact replicate_succ_append p.length () C.count
    have hdest : mkCfg M (some (lblC M Phase.loopCheck)) (v.1, false, false)
          { C1 with inp := [], prefixRev := symList M inA (bitEncode p).reverse ++ C1.prefixRev, zerosRev := symList M inA (bitEncode (List.replicate p.length false)).reverse ++ C1.zerosRev, count := List.replicate p.length () ++ C1.count } S =
        mkCfg M (some (lblC M Phase.loopCheck)) (v.1, false, false)
          { C with inp := [], prefixRev := symList M inA (bitEncode (b :: p)).reverse ++ C.prefixRev, zerosRev := symList M inA (bitEncode (List.replicate (b :: p).length false)).reverse ++ C.zerosRev, count := List.replicate (b :: p).length () ++ C.count } S := by
      simp only [C1, hpre, hzero, hcnt]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_restoreZeros_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreZeros)) v
        { C with tmp := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, true, b)
        { C with tmp := symList M inA L, zerosRev := inA.invFun b :: C.zerosRev } S) := by
  simp [prog, ctrlStmt, stmtRestoreZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update, symList, apply_invFun]

lemma step_restoreZeros_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreZeros)) v { C with tmp := [] } S) =
      some (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false)
        { C with tmp := [] } S) := by
  simp [prog, ctrlStmt, stmtRestoreZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_restoreZeros (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restoreZeros)) v
        { C with tmp := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false)
        { C with tmp := [], zerosRev := (symList M inA L).reverse ++ C.zerosRev } S))
      (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa [symList] using evalsStep _ (step_restoreZeros_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_restoreZeros_cons M inA outA b L v C S)
    let C1 : CS M := { C with tmp := symList M inA L, zerosRev := inA.invFun b :: C.zerosRev }
    have h2 := ih (v.1, true, b) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, true, b)
          { C1 with tmp := symList M inA L } S)
        (some (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false)
          { C1 with tmp := [], zerosRev := (symList M inA L).reverse ++ C1.zerosRev } S))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false)
          { C1 with tmp := [], zerosRev := (symList M inA L).reverse ++ C1.zerosRev } S =
        mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false)
          { C with tmp := [], zerosRev := (symList M inA (b :: L)).reverse ++ C.zerosRev } S := by
      simp [C1, symList_cons, List.reverse_cons, List.append_assoc]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_loadZeros_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadZeros)) v
        { C with zerosRev := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.loadZeros)) (v.1, true, b)
        { C with zerosRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
        (Function.update S M.k₀ (inA.invFun b :: S M.k₀))) := by
  simp [prog, ctrlStmt, stmtLoadZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, update_inl, Function.update, symList, apply_invFun]

lemma step_loadZeros_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadZeros)) v { C with zerosRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
        { C with zerosRev := [] } S) := by
  simp [prog, ctrlStmt, stmtLoadZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_loadZeros (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadZeros)) v
        { C with zerosRev := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
        { C with zerosRev := [], tmp := (symList M inA L).reverse ++ C.tmp }
        (Function.update S M.k₀ ((symList M inA L).reverse ++ S M.k₀))))
      (L.length + 1) := by
  induction L generalizing v C S with
  | nil =>
    simpa [symList] using evalsStep _ (step_loadZeros_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_loadZeros_cons M inA outA b L v C S)
    let C1 : CS M := { C with zerosRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
    let S1 : ∀ k : M.K, List (M.Γ k) := Function.update S M.k₀ (inA.invFun b :: S M.k₀)
    have h2 := ih (v.1, true, b) C1 S1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loadZeros)) (v.1, true, b)
          { C1 with zerosRev := symList M inA L } S1)
        (some (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
          { C1 with zerosRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀))))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
          { C1 with zerosRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀)) =
        mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
          { C with zerosRev := [], tmp := (symList M inA (b :: L)).reverse ++ C.tmp }
          (Function.update S M.k₀ ((symList M inA (b :: L)).reverse ++ S M.k₀)) := by
      simp only [C1, S1, symList_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, Function.update_self]
      rw [update_update_same]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_loadOnes_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadOnes)) v
        { C with onesRev := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, true, b)
        { C with onesRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
        (Function.update S M.k₀ (inA.invFun b :: S M.k₀))) := by
  simp [prog, ctrlStmt, stmtLoadOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, update_inl, Function.update, symList, apply_invFun]

lemma step_loadOnes_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadOnes)) v { C with onesRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
        { C with onesRev := [] } S) := by
  simp [prog, ctrlStmt, stmtLoadOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_loadOnes (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadOnes)) v
        { C with onesRev := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
        { C with onesRev := [], tmp := (symList M inA L).reverse ++ C.tmp }
        (Function.update S M.k₀ ((symList M inA L).reverse ++ S M.k₀))))
      (L.length + 1) := by
  induction L generalizing v C S with
  | nil =>
    simpa [symList] using evalsStep _ (step_loadOnes_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_loadOnes_cons M inA outA b L v C S)
    let C1 : CS M := { C with onesRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
    let S1 : ∀ k : M.K, List (M.Γ k) := Function.update S M.k₀ (inA.invFun b :: S M.k₀)
    have h2 := ih (v.1, true, b) C1 S1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, true, b)
          { C1 with onesRev := symList M inA L } S1)
        (some (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
          { C1 with onesRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀))))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
          { C1 with onesRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀)) =
        mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
          { C with onesRev := [], tmp := (symList M inA (b :: L)).reverse ++ C.tmp }
          (Function.update S M.k₀ ((symList M inA (b :: L)).reverse ++ S M.k₀)) := by
      simp only [C1, S1, symList_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, Function.update_self]
      rw [update_update_same]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_restoreOnes_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreOnes)) v
        { C with tmp := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, true, b)
        { C with tmp := symList M inA L, onesRev := inA.invFun b :: C.onesRev } S) := by
  simp [prog, ctrlStmt, stmtRestoreOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update, symList, apply_invFun]

lemma step_restoreOnes_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreOnes)) v { C with tmp := [] } S) =
      some (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false)
        { C with tmp := [] } S) := by
  simp [prog, ctrlStmt, stmtRestoreOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_restoreOnes (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restoreOnes)) v
        { C with tmp := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false)
        { C with tmp := [], onesRev := (symList M inA L).reverse ++ C.onesRev } S))
      (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa [symList] using evalsStep _ (step_restoreOnes_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_restoreOnes_cons M inA outA b L v C S)
    let C1 : CS M := { C with tmp := symList M inA L, onesRev := inA.invFun b :: C.onesRev }
    have h2 := ih (v.1, true, b) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, true, b)
          { C1 with tmp := symList M inA L } S)
        (some (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false)
          { C1 with tmp := [], onesRev := (symList M inA L).reverse ++ C1.onesRev } S))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false)
          { C1 with tmp := [], onesRev := (symList M inA L).reverse ++ C1.onesRev } S =
        mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false)
          { C with tmp := [], onesRev := (symList M inA (b :: L)).reverse ++ C.onesRev } S := by
      simp [C1, symList_cons, List.reverse_cons, List.append_assoc]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_loadPrefix_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadPrefix)) v
        { C with prefixRev := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, true, b)
        { C with prefixRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
        (Function.update S M.k₀ (inA.invFun b :: S M.k₀))) := by
  simp [prog, ctrlStmt, stmtLoadPrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, update_inl, Function.update, symList, apply_invFun]

lemma step_loadPrefix_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loadPrefix)) v { C with prefixRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
        { C with prefixRev := [] } S) := by
  simp [prog, ctrlStmt, stmtLoadPrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_loadPrefix (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadPrefix)) v
        { C with prefixRev := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
        { C with prefixRev := [], tmp := (symList M inA L).reverse ++ C.tmp }
        (Function.update S M.k₀ ((symList M inA L).reverse ++ S M.k₀))))
      (L.length + 1) := by
  induction L generalizing v C S with
  | nil =>
    simpa [symList] using evalsStep _ (step_loadPrefix_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_loadPrefix_cons M inA outA b L v C S)
    let C1 : CS M := { C with prefixRev := symList M inA L, tmp := inA.invFun b :: C.tmp }
    let S1 : ∀ k : M.K, List (M.Γ k) := Function.update S M.k₀ (inA.invFun b :: S M.k₀)
    have h2 := ih (v.1, true, b) C1 S1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, true, b)
          { C1 with prefixRev := symList M inA L } S1)
        (some (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
          { C1 with prefixRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀))))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
          { C1 with prefixRev := [], tmp := (symList M inA L).reverse ++ C1.tmp }
          (Function.update S1 M.k₀ ((symList M inA L).reverse ++ S1 M.k₀)) =
        mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
          { C with prefixRev := [], tmp := (symList M inA (b :: L)).reverse ++ C.tmp }
          (Function.update S M.k₀ ((symList M inA (b :: L)).reverse ++ S M.k₀)) := by
      simp only [C1, S1, symList_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, Function.update_self]
      rw [update_update_same]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_restorePrefix_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restorePrefix)) v
        { C with tmp := symList M inA (b :: L) } S) =
      some (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, true, b)
        { C with tmp := symList M inA L, prefixRev := inA.invFun b :: C.prefixRev } S) := by
  simp [prog, ctrlStmt, stmtRestorePrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update, symList, apply_invFun]

lemma step_restorePrefix_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restorePrefix)) v { C with tmp := [] } S) =
      some (mkCfg M (some (lblC M Phase.runM)) (v.1, false, false)
        { C with tmp := [] } S) := by
  simp [prog, ctrlStmt, stmtRestorePrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_restorePrefix (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restorePrefix)) v
        { C with tmp := symList M inA L } S)
      (some (mkCfg M (some (lblC M Phase.runM)) (v.1, false, false)
        { C with tmp := [], prefixRev := (symList M inA L).reverse ++ C.prefixRev } S))
      (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa [symList] using evalsStep _ (step_restorePrefix_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_restorePrefix_cons M inA outA b L v C S)
    let C1 : CS M := { C with tmp := symList M inA L, prefixRev := inA.invFun b :: C.prefixRev }
    have h2 := ih (v.1, true, b) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, true, b)
          { C1 with tmp := symList M inA L } S)
        (some (mkCfg M (some (lblC M Phase.runM)) (v.1, false, false)
          { C1 with tmp := [], prefixRev := (symList M inA L).reverse ++ C1.prefixRev } S))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.runM)) (v.1, false, false)
          { C1 with tmp := [], prefixRev := (symList M inA L).reverse ++ C1.prefixRev } S =
        mkCfg M (some (lblC M Phase.runM)) (v.1, false, false)
          { C with tmp := [], prefixRev := (symList M inA (b :: L)).reverse ++ C.prefixRev } S := by
      simp [C1, symList_cons, List.reverse_cons, List.append_assoc]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

def embedM (v2 : Bool × Bool) (C : CS M) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (G M) (Lbl M) (St M) where
  l := match c.l with
    | none => some (lblC M Phase.collectM)
    | some l => some (lblM M l)
  var := (c.var, v2.1, v2.2)
  stk := mix M C c.stk

lemma stepAux_liftStmt (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (v2 : Bool × Bool)
    (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, v2.1, v2.2) (mix M C S) =
      embedM M v2 C (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, update_inl]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, update_inl]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    simp [liftStmt, TM2.stepAux, embedM, lblM]
  | halt =>
    simp [liftStmt, TM2.stepAux, embedM, lblC]

lemma step_embedM (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v2 : Bool × Bool) (C : CS M) (l : M.Λ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA) (embedM M v2 C ⟨some l, v, S⟩) =
      some (embedM M v2 C (TM2.stepAux (M.m l) v S)) := by
  simp only [TM2.step, prog, embedM, lblM, Option.some.injEq]
  congr 1
  exact stepAux_liftStmt M (M.m l) v v2 C S

lemma simulateM (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v2 : Bool × Bool) (C : CS M) :
    ∀ (n : ℕ) (cfg1 cfg2 : TM2.Cfg M.Γ M.Λ M.σ),
      (flip Option.bind (TM2.step M.m))^[n] (some cfg1) = some cfg2 →
      EvalsIn (TM2.step (prog M inA outA))
        (embedM M v2 C cfg1) (some (embedM M v2 C cfg2)) n
  | 0, cfg1, cfg2, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨EvalsToInTime.refl _ _⟩
  | n + 1, cfg1, cfg2, h => by
    rw [Function.iterate_succ_apply] at h
    rcases cfg1 with ⟨l, v, S⟩
    cases l with
    | none =>
      have hnone : (flip Option.bind (TM2.step M.m))
          (some (⟨none, v, S⟩ : TM2.Cfg M.Γ M.Λ M.σ)) = none := rfl
      rw [hnone] at h
      have hiter_none : ∀ k,
          (flip Option.bind (TM2.step M.m))^[k]
            (none : Option (TM2.Cfg M.Γ M.Λ M.σ)) = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply]; exact ih
      rw [hiter_none] at h
      cases h
    | some l =>
      have hsome : (flip Option.bind (TM2.step M.m))
          (some (⟨some l, v, S⟩ : TM2.Cfg M.Γ M.Λ M.σ)) =
          some (TM2.stepAux (M.m l) v S) := rfl
      rw [hsome] at h
      have hstep := step_embedM M inA outA v2 C l v S
      have h1 : EvalsIn (TM2.step (prog M inA outA))
          (embedM M v2 C ⟨some l, v, S⟩)
          (some (embedM M v2 C (TM2.stepAux (M.m l) v S))) 1 :=
        evalsStep _ hstep
      have hrest := simulateM inA outA v2 C n (TM2.stepAux (M.m l) v S) cfg2 h
      have htr := evalsTrans h1 hrest
      simpa [Nat.add_comm] using htr

lemma step_runM (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.runM)) v C S) =
      some (embedM M (false, false) C ⟨some M.main, M.initialState, S⟩) := by
  simp [prog, ctrlStmt, stmtRunM, embedM, mkCfg, lblC, lblM, TM2.step, TM2.stepAux, mix]

lemma step_collectM_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (rest : List (M.Γ M.k₁)) (v : St M) (C : CS M)
    (S : ∀ k : M.K, List (M.Γ k))
    (hS : S M.k₁ = outA.invFun true :: outA.invFun b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.collectM)) v C S) =
      some (mkCfg M (some (lblClear M ⟨0, Nat.succ_pos _⟩)) (v.1, false, b)
        { C with outRev := b :: C.outRev } (Function.update S M.k₁ rest)) := by
  simp [prog, ctrlStmt, stmtCollectM, mkCfg, lblC, lblClear, TM2.step, TM2.stepAux, mix,
    update_ctl, update_inl, Function.update, update_update_same, apply_invFun, hS]

lemma step_collectM_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hS : S M.k₁ = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.collectM)) v C S) =
      some (mkCfg M (some (lblClear M ⟨0, Nat.succ_pos _⟩)) (v.1, false, false)
        { C with outRev := false :: C.outRev } (Function.update S M.k₁ [])) := by
  simp [prog, ctrlStmt, stmtCollectM, mkCfg, lblC, lblClear, TM2.step, TM2.stepAux, mix,
    update_ctl, update_inl, Function.update, hS]

lemma step_update (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (a0 a1 a2 : M.Γ M.k₀) (rest : List (M.Γ M.k₀))
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.update)) v
        { C with zerosRev := a0 :: a1 :: a2 :: rest } S) =
      some (mkCfg M (some (lblC M Phase.loopCheck)) v
        { C with zerosRev := rest, onesRev := [inA.invFun false, inA.invFun true, inA.invFun true] ++ C.onesRev } S) := by
  simp [prog, ctrlStmt, stmtUpdate, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma step_emitOutput_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.emitOutput)) v { C with outRev := b :: L } S) =
      some (mkCfg M (some (lblC M Phase.emitOutput)) (v.1, true, b)
        { C with outRev := L, out := bitEncode [b] ++ C.out } S) := by
  simp [prog, ctrlStmt, stmtEmitOutput, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update, bitEncode_list_cons, bitEncode_list_nil]

lemma step_emitOutput_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.emitOutput)) v { C with outRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, false, false)
        { C with outRev := [] } S) := by
  simp [prog, ctrlStmt, stmtEmitOutput, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_emitOutput (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.emitOutput)) v { C with outRev := L } S)
      (some (mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, false, false)
        { C with outRev := [], out := bitEncode L.reverse ++ C.out } S))
      (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa [bitEncode_list_nil] using evalsStep _ (step_emitOutput_nil M inA outA v C S)
  | cons b L ih =>
    have h1 := evalsStep _ (step_emitOutput_cons M inA outA b L v C S)
    let C1 : CS M := { C with outRev := L, out := bitEncode [b] ++ C.out }
    have h2 := ih (v.1, true, b) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.emitOutput)) (v.1, true, b)
          { C1 with outRev := L } S)
        (some (mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, false, false)
          { C1 with outRev := [], out := bitEncode L.reverse ++ C1.out } S))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, false, false)
          { C1 with outRev := [], out := bitEncode L.reverse ++ C1.out } S =
        mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, false, false)
          { C with outRev := [], out := bitEncode (b :: L).reverse ++ C.out } S := by
      simp [C1, bitEncode_list_append, List.reverse_cons, List.append_assoc]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_done (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.done)) v C S) =
      some { l := none, var := v, stk := mix M C S } := by
  simp [prog, ctrlStmt, stmtDone, mkCfg, lblC, TM2.step, TM2.stepAux]

lemma step_cleanPrefix_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (a : M.Γ M.k₀) (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanPrefix)) v { C with prefixRev := a :: L } S) =
      some (mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, true, false)
        { C with prefixRev := L } S) := by
  simp [prog, ctrlStmt, stmtCleanPrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma step_cleanPrefix_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanPrefix)) v { C with prefixRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, false, false)
        { C with prefixRev := [] } S) := by
  simp [prog, ctrlStmt, stmtCleanPrefix, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_cleanPrefix (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanPrefix)) v { C with prefixRev := L } S)
      (some (mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, false, false)
        { C with prefixRev := [] } S)) (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa using evalsStep _ (step_cleanPrefix_nil M inA outA v C S)
  | cons a L ih =>
    have h1 := evalsStep _ (step_cleanPrefix_cons M inA outA a L v C S)
    let C1 : CS M := { C with prefixRev := L }
    have h2 := ih (v.1, true, false) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.cleanPrefix)) (v.1, true, false)
          { C1 with prefixRev := L } S)
        (some (mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, false, false)
          { C1 with prefixRev := [] } S)) (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, false, false)
          { C1 with prefixRev := [] } S =
        mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, false, false)
          { C with prefixRev := [] } S := by
      simp [C1]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_cleanOnes_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (a : M.Γ M.k₀) (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanOnes)) v { C with onesRev := a :: L } S) =
      some (mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, true, false)
        { C with onesRev := L } S) := by
  simp [prog, ctrlStmt, stmtCleanOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma step_cleanOnes_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanOnes)) v { C with onesRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, false, false)
        { C with onesRev := [] } S) := by
  simp [prog, ctrlStmt, stmtCleanOnes, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_cleanOnes (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanOnes)) v { C with onesRev := L } S)
      (some (mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, false, false)
        { C with onesRev := [] } S)) (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa using evalsStep _ (step_cleanOnes_nil M inA outA v C S)
  | cons a L ih =>
    have h1 := evalsStep _ (step_cleanOnes_cons M inA outA a L v C S)
    let C1 : CS M := { C with onesRev := L }
    have h2 := ih (v.1, true, false) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.cleanOnes)) (v.1, true, false)
          { C1 with onesRev := L } S)
        (some (mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, false, false)
          { C1 with onesRev := [] } S)) (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, false, false)
          { C1 with onesRev := [] } S =
        mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, false, false)
          { C with onesRev := [] } S := by
      simp [C1]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_cleanZeros_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (a : M.Γ M.k₀) (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanZeros)) v { C with zerosRev := a :: L } S) =
      some (mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, true, false)
        { C with zerosRev := L } S) := by
  simp [prog, ctrlStmt, stmtCleanZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma step_cleanZeros_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanZeros)) v { C with zerosRev := [] } S) =
      some (mkCfg M (some (lblC M Phase.done)) (v.1, false, false)
        { C with zerosRev := [] } S) := by
  simp [prog, ctrlStmt, stmtCleanZeros, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma run_cleanZeros (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List (M.Γ M.k₀)) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanZeros)) v { C with zerosRev := L } S)
      (some (mkCfg M (some (lblC M Phase.done)) (v.1, false, false)
        { C with zerosRev := [] } S)) (L.length + 1) := by
  induction L generalizing v C with
  | nil =>
    simpa using evalsStep _ (step_cleanZeros_nil M inA outA v C S)
  | cons a L ih =>
    have h1 := evalsStep _ (step_cleanZeros_cons M inA outA a L v C S)
    let C1 : CS M := { C with zerosRev := L }
    have h2 := ih (v.1, true, false) C1
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.cleanZeros)) (v.1, true, false)
          { C1 with zerosRev := L } S)
        (some (mkCfg M (some (lblC M Phase.done)) (v.1, false, false)
          { C1 with zerosRev := [] } S)) (L.length + 1) := h2
    have hcomb := evalsTrans h1 h2'
    have hdest : mkCfg M (some (lblC M Phase.done)) (v.1, false, false)
          { C1 with zerosRev := [] } S =
        mkCfg M (some (lblC M Phase.done)) (v.1, false, false)
          { C with zerosRev := [] } S := by
      simp [C1]
    rw [hdest] at hcomb
    simpa [Nat.add_comm] using hcomb

lemma step_clear_cons (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (j : ClearIdx M) (hj : j.val < Fintype.card M.K)
    (a : M.Γ ((eK M).symm ⟨j.val, hj⟩)) (L : List (M.Γ ((eK M).symm ⟨j.val, hj⟩)))
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblClear M j)) v C
        (Function.update S ((eK M).symm ⟨j.val, hj⟩) (a :: L))) =
      some (mkCfg M (some (lblClear M j)) (v.1, true, false) C
        (Function.update S ((eK M).symm ⟨j.val, hj⟩) L)) := by
  simp [prog, stmtClear, hj, mkCfg, lblClear, TM2.step, TM2.stepAux, mix,
    update_inl, update_ctl, Function.update]

lemma step_clear_nil (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (j : ClearIdx M) (hj : j.val < Fintype.card M.K)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblClear M j)) v C
        (Function.update S ((eK M).symm ⟨j.val, hj⟩) [])) =
      some (mkCfg M (some (lblClear M ⟨j.val + 1, by have := j.isLt; omega⟩))
        (v.1, false, false) C (Function.update S ((eK M).symm ⟨j.val, hj⟩) [])) := by
  simp [prog, stmtClear, hj, mkCfg, lblClear, TM2.step, TM2.stepAux, mix,
    update_inl, update_ctl, Function.update]

lemma step_clear_last (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (j : ClearIdx M) (hjn : ¬ j.val < Fintype.card M.K)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblClear M j)) v C S) =
      some (mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C S) := by
  simp [prog, stmtClear, hjn, mkCfg, lblClear, lblC, TM2.step, TM2.stepAux, mix,
    update_inl, update_ctl, Function.update]

lemma run_clearStack (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (j : ClearIdx M) (hj : j.val < Fintype.card M.K)
    (L : List (M.Γ ((eK M).symm ⟨j.val, hj⟩)))
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblClear M j)) v C
        (Function.update S ((eK M).symm ⟨j.val, hj⟩) L))
      (some (mkCfg M (some (lblClear M ⟨j.val + 1, by have := j.isLt; omega⟩))
        (v.1, false, false) C (Function.update S ((eK M).symm ⟨j.val, hj⟩) [])))
      (L.length + 1) := by
  induction L generalizing v with
  | nil =>
    simpa using evalsStep _ (step_clear_nil M inA outA j hj v C S)
  | cons a L ih =>
    have h1 := evalsStep _ (step_clear_cons M inA outA j hj a L v C S)
    have h1' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblClear M j)) v C
          (Function.update S ((eK M).symm ⟨j.val, hj⟩) (a :: L)))
        (some (mkCfg M (some (lblClear M j)) (v.1, true, false) C
          (Function.update S ((eK M).symm ⟨j.val, hj⟩) L))) 1 := h1
    have h2 := ih (v.1, true, false)
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblClear M j)) (v.1, true, false) C
          (Function.update S ((eK M).symm ⟨j.val, hj⟩) L))
        (some (mkCfg M (some (lblClear M ⟨j.val + 1, by have := j.isLt; omega⟩))
          (v.1, false, false) C (Function.update S ((eK M).symm ⟨j.val, hj⟩) [])))
        (L.length + 1) := h2
    have hcomb := evalsTrans h1' h2'
    simpa [Nat.add_comm] using hcomb

lemma run_clearAll_from (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (B : ℕ) (m : ℕ) :
    ∀ (j : ClearIdx M) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)),
      j.val ≤ Fintype.card M.K → m = Fintype.card M.K - j.val →
      (∀ k, (eK M k).val < j.val → S k = []) →
      (∀ k, (S k).length ≤ B) →
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblClear M j)) v C S)
        (some (mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C
          (fun _ => [])))
        ((Fintype.card M.K - j.val) * (B + 1) + 1) := by
  induction m with
  | zero =>
    intro j v C S hjle hfuel hclear hbound
    have hjn : ¬ j.val < Fintype.card M.K := by omega
    have hSempty : S = fun _ => [] := by
      funext k
      have hk : (eK M k).val < j.val := by
        have := (eK M k).isLt
        omega
      exact hclear k hk
    have hstep := evalsStep _ (step_clear_last M inA outA j hjn v C S)
    have hdest : mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C S =
        mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C (fun _ => []) := by
      rw [hSempty]
    rw [hdest] at hstep
    have hbd : 1 ≤ (Fintype.card M.K - j.val) * (B + 1) + 1 := by omega
    exact evalsMono hstep hbd
  | succ m ih =>
    intro j v C S hjle hfuel hclear hbound
    have hj : j.val < Fintype.card M.K := by omega
    let k : M.K := (eK M).symm ⟨j.val, hj⟩
    have hkval : (eK M k).val = j.val := by simp [k]
    have hSself : Function.update S k (S k) = S := by
      funext x
      by_cases hx : x = k
      · subst hx; simp
      · simp [Function.update, hx]
    have h1 := run_clearStack M inA outA j hj (S k) v C S
    have h1' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblClear M j)) v C S)
        (some (mkCfg M (some (lblClear M ⟨j.val + 1, by have := j.isLt; omega⟩))
          (v.1, false, false) C (Function.update S k [])))
        ((S k).length + 1) := by
      dsimp only [k] at h1 hSself ⊢
      rw [hSself] at h1
      exact h1
    let Cj : ClearIdx M := ⟨j.val + 1, by have := j.isLt; omega⟩
    let S' : ∀ k : M.K, List (M.Γ k) := Function.update S k []
    have hclear' : ∀ k', (eK M k').val < Cj.val → S' k' = [] := by
      intro k' hlt
      by_cases hkx : k' = k
      · subst hkx; simp [S']
      · have hne : (eK M k').val ≠ j.val := by
          intro hv
          apply hkx
          apply (eK M).injective
          exact Fin.ext (by rw [hv, hkval])
        have hlt2 : (eK M k').val < j.val + 1 := by simpa [Cj] using hlt
        have hlt' : (eK M k').val < j.val := by omega
        simp [S', Function.update, hkx, hclear k' hlt']
    have hbound' : ∀ k', (S' k').length ≤ B := by
      intro k'
      by_cases hkx : k' = k
      · subst hkx; simp [S']
      · simp [S', Function.update, hkx, hbound k']
    have h2 := ih Cj (v.1, false, false) C S' (by simp [Cj]; omega) (by simp [Cj]; omega)
      hclear' hbound'
    have h2' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblClear M Cj)) (v.1, false, false) C S')
        (some (mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C
          (fun _ => [])))
        ((Fintype.card M.K - Cj.val) * (B + 1) + 1) := h2
    have hcomb := evalsTrans h1' h2'
    have hbd : (S k).length + 1 + ((Fintype.card M.K - Cj.val) * (B + 1) + 1) ≤
        (Fintype.card M.K - j.val) * (B + 1) + 1 := by
      have hlen : (S k).length ≤ B := hbound k
      have hsub : Fintype.card M.K - j.val = (Fintype.card M.K - Cj.val) + 1 := by simp [Cj]; omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    exact evalsMono hcomb hbd

lemma run_clearAll (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (B : ℕ) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hbound : ∀ k, (S k).length ≤ B) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblClear M ⟨0, Nat.succ_pos _⟩)) v C S)
      (some (mkCfg M (some (lblC M Phase.update)) (v.1, false, false) C
        (fun _ => [])))
      (Fintype.card M.K * (B + 1) + 1) := by
  have hclear : ∀ k, (eK M k).val < (⟨0, Nat.succ_pos (Fintype.card M.K)⟩ : ClearIdx M).val → S k = [] := by
    intro k hk
    simp at hk
  have h := run_clearAll_from M inA outA B (Fintype.card M.K)
    (⟨0, Nat.succ_pos (Fintype.card M.K)⟩ : ClearIdx M) v C S (by simp) (by simp) hclear hbound
  simpa using h

def totalLen (S : ∀ k : M.K, List (M.Γ k)) : ℕ :=
  ∑ k ∈ (Finset.univ : Finset M.K), (S k).length

lemma totalLen_update_add (S : ∀ k : M.K, List (M.Γ k)) (k : M.K)
    (L : List (M.Γ k)) :
    totalLen M (Function.update S k L) + (S k).length = totalLen M S + L.length := by
  unfold totalLen
  rw [← Finset.add_sum_erase Finset.univ
    (fun x => (Function.update S k L x).length) (Finset.mem_univ k)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun x => (S x).length) (Finset.mem_univ k)]
  have herase : ∑ x ∈ Finset.univ.erase k, (Function.update S k L x).length =
      ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    simp [Function.update, hne]
  rw [herase]
  simp [Function.update]
  omega

lemma totalLen_update_cons (S : ∀ k : M.K, List (M.Γ k)) (k : M.K)
    (a : M.Γ k) :
    totalLen M (Function.update S k (a :: S k)) = totalLen M S + 1 := by
  have h := totalLen_update_add M S k (a :: S k)
  simp [List.length_cons] at h
  omega

lemma totalLen_update_tail_le (S : ∀ k : M.K, List (M.Γ k)) (k : M.K) :
    totalLen M (Function.update S k (S k).tail) ≤ totalLen M S := by
  have h := totalLen_update_add M S k (S k).tail
  have hlen : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

lemma stepAux_totalLen_le (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    totalLen M (TM2.stepAux q v S).stk ≤ totalLen M S + stmtPushMax q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    have h := ih v (Function.update S k (f v :: S k))
    have hup := totalLen_update_cons M S k (f v)
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    have h := ih (f v (S k).head?) S
    omega
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hup := totalLen_update_tail_le M S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushMax]
    cases f v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto f =>
    simp [TM2.stepAux, stmtPushMax]
  | halt =>
    simp [TM2.stepAux, stmtPushMax]

def Mpush : ℕ :=
  ∑ l : M.Λ, stmtPushMax (M.m l)

lemma stmtPushMax_le_Mpush (l : M.Λ) : stmtPushMax (M.m l) ≤ Mpush M := by
  unfold Mpush
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (stmtPushMax (M.m x)))
    (Finset.mem_univ l)

lemma stepM_totalLen_le (l : M.Λ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    totalLen M (TM2.stepAux (M.m l) v S).stk ≤ totalLen M S + Mpush M :=
  le_trans (stepAux_totalLen_le M (M.m l) v S)
    (Nat.add_le_add_left (stmtPushMax_le_Mpush M l) _)

lemma iter_totalLen_le (c : TM2.Cfg M.Γ M.Λ M.σ) :
    ∀ (k : ℕ) (c' : TM2.Cfg M.Γ M.Λ M.σ),
      (flip Option.bind (TM2.step M.m))^[k] (some c) = some c' →
      totalLen M c'.stk ≤ totalLen M c.stk + k * Mpush M := by
  intro k
  induction k with
  | zero =>
    intro c' h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    intro c' h
    rw [Function.iterate_succ_apply'] at h
    cases hk : (flip Option.bind (TM2.step M.m))^[k] (some c) with
    | none => rw [hk] at h; simp [flip] at h
    | some c1 =>
      rw [hk] at h
      have hstep : TM2.step M.m c1 = some c' := by simpa [flip] using h
      have h1 := ih c1 hk
      have h2 : totalLen M c'.stk ≤ totalLen M c1.stk + Mpush M := by
        rcases c1 with ⟨l, v, S⟩
        cases l with
        | none => simp [TM2.step] at hstep
        | some lab =>
          simp only [TM2.step, Option.some.injEq] at hstep
          subst hstep
          exact stepM_totalLen_le M lab v S
      calc totalLen M c'.stk ≤ totalLen M c1.stk + Mpush M := h2
        _ ≤ totalLen M c.stk + k * Mpush M + Mpush M := Nat.add_le_add_right h1 _
        _ = totalLen M c.stk + (k + 1) * Mpush M := by ring

lemma totalLen_initList (L : List (M.Γ M.k₀)) :
    totalLen M (initList M L).stk = L.length := by
  rw [initList_stk_gen]
  have h0 : totalLen M (fun _ : M.K => ([] : List (M.Γ _))) = 0 := by
    simp [totalLen]
  have h := totalLen_update_add M (fun _ : M.K => ([] : List (M.Γ _))) M.k₀ L
  rw [h0] at h
  simpa using h

lemma totalLen_point_le (S : ∀ k : M.K, List (M.Γ k)) (k : M.K) :
    (S k).length ≤ totalLen M S := by
  unfold totalLen
  exact Finset.single_le_sum (fun x _ => Nat.zero_le ((S x).length)) (Finset.mem_univ k)

lemma step_loopCheck_some (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (c : List Unit) (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loopCheck)) v { C with count := () :: c } S) =
      some (mkCfg M (some (lblC M Phase.loadZeros)) (v.1, true, false)
        { C with count := c } S) := by
  simp [prog, ctrlStmt, stmtLoopCheck, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma step_loopCheck_none (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.loopCheck)) v { C with count := [] } S) =
      some (mkCfg M (some (lblC M Phase.emitOutput)) (v.1, false, false)
        { C with count := [] } S) := by
  simp [prog, ctrlStmt, stmtLoopCheck, mkCfg, lblC, TM2.step, TM2.stepAux, mix,
    update_ctl, Function.update]

lemma mcfg_ext {c₁ c₂ : TM2.Cfg M.Γ M.Λ M.σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

def queryOf (y : List Bool) (i : ℕ) : List Bool :=
  y ++ (List.replicate i true ++ List.replicate (y.length - i) false)

def loopCS (inA : M.Γ M.k₀ ≃ Bool) (y : List Bool) (i : ℕ)
    (outRev out : List Bool) (c : List Unit) : CS M where
  inp := []
  out := out
  prefixRev := symList M inA (bitEncode y).reverse
  onesRev := symList M inA (bitEncode (List.replicate i true)).reverse
  zerosRev := symList M inA (bitEncode (List.replicate (y.length - i) false)).reverse
  tmp := []
  count := c
  outRev := outRev

def outAcc (D : List Bool → List Bool) (y : List Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => outAcc D y (i + 1) n ++ [(D (queryOf y i)).headD false]

lemma outAcc_reverse_ofFn (D : List Bool → List Bool) (y : List Bool) :
    ∀ (n i : ℕ), (outAcc D y i n).reverse =
      List.ofFn (fun j : Fin n => (D (queryOf y (i + j.val))).headD false)
  | 0, i => by simp [outAcc]
  | n + 1, i => by
    rw [outAcc, List.reverse_append, outAcc_reverse_ofFn D y n (i + 1)]
    rw [List.reverse_singleton, List.ofFn_succ]
    simp only [List.singleton_append]
    congr 1
    apply congrArg List.ofFn
    funext j
    congr 1
    simp [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma outAcc_length (D : List Bool → List Bool) (y : List Bool) :
    ∀ (n i : ℕ), (outAcc D y i n).length = n
  | 0, i => rfl
  | n + 1, i => by
    simp [outAcc, outAcc_length D y n (i + 1)]

lemma run_iteration_some (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (D : List Bool → List Bool) (t : List Bool → ℕ)
    (hM : ∀ x : List Bool, EvalsToInTime (TM2.step M.m)
      (initList M (List.map inA.invFun (bitEncode x)))
      (some (haltList M (List.map outA.invFun (bitEncode (D x))))) (t x))
    (y : List Bool) (i : ℕ) (hi : i < y.length)
    (c : List Unit) (out outRev : List Bool) (v : St M) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loopCheck)) v
        (loopCS M inA y i outRev out (() :: c)) (fun _ => []))
      (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        (loopCS M inA y (i + 1) ((D (queryOf y i)).headD false :: outRev) out c)
        (fun _ => [])))
      (12 * y.length + 11 + t (queryOf y i) +
        Fintype.card M.K * (6 * y.length + t (queryOf y i) * Mpush M + 1)) := by
  let n : ℕ := y.length
  let x : List Bool := queryOf y i
  let tm : ℕ := t x
  let Ly : List Bool := (bitEncode y).reverse
  let Lo : List Bool := (bitEncode (List.replicate i true)).reverse
  let Lz : List Bool := (bitEncode (List.replicate (n - i) false)).reverse
  let Linput : List (M.Γ M.k₀) := List.map inA.invFun (bitEncode x)
  let B : ℕ := 6 * n + tm * Mpush M
  let S0 : ∀ k : M.K, List (M.Γ k) := fun _ => []
  let S1 : ∀ k : M.K, List (M.Γ k) := Function.update S0 M.k₀ ((symList M inA Lz).reverse)
  let S2 : ∀ k : M.K, List (M.Γ k) := Function.update S1 M.k₀
    ((symList M inA Lo).reverse ++ S1 M.k₀)
  let S3 : ∀ k : M.K, List (M.Γ k) := Function.update S2 M.k₀
    ((symList M inA Ly).reverse ++ S2 M.k₀)
  let C0 : CS M := loopCS M inA y i outRev out (() :: c)
  let C1 : CS M := loopCS M inA y i outRev out c
  have h1 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loopCheck)) v C0 S0)
      (some (mkCfg M (some (lblC M Phase.loadZeros)) (v.1, true, false) C1 S0)) 1 := by
    have h := evalsStep _ (step_loopCheck_some M inA outA c v C1 S0)
    simpa [C0, C1, loopCS] using h
  have h2 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadZeros)) (v.1, true, false) C1 S0)
      (some (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
        { C1 with zerosRev := [], tmp := (symList M inA Lz).reverse } S1))
      (Lz.length + 1) := by
    have h := run_loadZeros M inA outA Lz (v.1, true, false)
      { C1 with zerosRev := [] } S0
    simpa [C1, Lz, loopCS, S0, S1] using h
  have h3 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restoreZeros)) (v.1, false, false)
        { C1 with zerosRev := [], tmp := (symList M inA Lz).reverse } S1)
      (some (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false) C1 S1))
      (Lz.reverse.length + 1) := by
    have h := run_restoreZeros M inA outA Lz.reverse (v.1, false, false)
      { C1 with zerosRev := [], tmp := [] } S1
    simpa [C1, Lz, loopCS, symList_reverse] using h
  have h4 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadOnes)) (v.1, false, false) C1 S1)
      (some (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
        { C1 with onesRev := [], tmp := (symList M inA Lo).reverse } S2))
      (Lo.length + 1) := by
    have h := run_loadOnes M inA outA Lo (v.1, false, false)
      { C1 with tmp := [] } S1
    simpa [C1, Lo, loopCS, S1, S2] using h
  have h5 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restoreOnes)) (v.1, false, false)
        { C1 with onesRev := [], tmp := (symList M inA Lo).reverse } S2)
      (some (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false) C1 S2))
      (Lo.reverse.length + 1) := by
    have h := run_restoreOnes M inA outA Lo.reverse (v.1, false, false)
      { C1 with onesRev := [], tmp := [] } S2
    simpa [C1, Lo, loopCS, symList_reverse] using h
  have h6 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loadPrefix)) (v.1, false, false) C1 S2)
      (some (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
        { C1 with prefixRev := [], tmp := (symList M inA Ly).reverse } S3))
      (Ly.length + 1) := by
    have h := run_loadPrefix M inA outA Ly (v.1, false, false)
      { C1 with tmp := [] } S2
    simpa [C1, Ly, loopCS, S2, S3] using h
  have h7 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.restorePrefix)) (v.1, false, false)
        { C1 with prefixRev := [], tmp := (symList M inA Ly).reverse } S3)
      (some (mkCfg M (some (lblC M Phase.runM)) (v.1, false, false) C1 S3))
      (Ly.reverse.length + 1) := by
    have h := run_restorePrefix M inA outA Ly.reverse (v.1, false, false)
      { C1 with prefixRev := [], tmp := [] } S3
    simpa [C1, Ly, loopCS, symList_reverse] using h
  have hLz_rev : (symList M inA Lz).reverse =
      encM M inA (List.replicate (n - i) false) := by
    have h := encM_reverse M inA (List.replicate (n - i) false)
    have h' := congrArg List.reverse h
    simpa [Lz, n, List.reverse_reverse] using h'.symm
  have hLo_rev : (symList M inA Lo).reverse =
      encM M inA (List.replicate i true) := by
    have h := encM_reverse M inA (List.replicate i true)
    have h' := congrArg List.reverse h
    simpa [Lo, List.reverse_reverse] using h'.symm
  have hLy_rev : (symList M inA Ly).reverse = encM M inA y := by
    have h := encM_reverse M inA y
    have h' := congrArg List.reverse h
    simpa [Ly, List.reverse_reverse] using h'.symm
  have hArg : (symList M inA Ly).reverse ++ ((symList M inA Lo).reverse ++
      (symList M inA Lz).reverse) = Linput := by
    rw [hLy_rev, hLo_rev, hLz_rev]
    dsimp only [x, queryOf, encM, Linput, n]
    rw [bitEncode_list_append, bitEncode_list_append]
    simp [List.map_append]
  have hS3_val : S3 = Function.update S0 M.k₀
      ((symList M inA Ly).reverse ++ ((symList M inA Lo).reverse ++
        (symList M inA Lz).reverse)) := by
    funext k
    dsimp only [S3, S2, S1]
    by_cases hk : k = M.k₀
    · subst hk
      simp [Function.update, List.append_assoc]
    · simp [Function.update, hk]
  have hS3_init : S3 = (initList M Linput).stk := by
    rw [hS3_val, hArg, initList_stk_gen]
  have hinit_eq : (⟨some M.main, M.initialState, S3⟩ : TM2.Cfg M.Γ M.Λ M.σ) =
      initList M Linput := by
    apply mcfg_ext M
    · rfl
    · rfl
    · exact hS3_init
  have hrun : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.runM)) (v.1, false, false) C1 S3)
      (some (embedM M (false, false) C1 (initList M Linput))) 1 := by
    have h := evalsStep _ (step_runM M inA outA (v.1, false, false) C1 S3)
    rw [hinit_eq] at h
    exact h
  let Lhalt : List (M.Γ M.k₁) := List.map outA.invFun (bitEncode (D x))
  have hMx := hM x
  have hsim_tm : EvalsIn (TM2.step (prog M inA outA))
      (embedM M (false, false) C1 (initList M Linput))
      (some (embedM M (false, false) C1 (haltList M Lhalt))) tm := by
    have h := simulateM M inA outA (false, false) C1 hMx.steps
      (initList M Linput) (haltList M Lhalt) hMx.evals_in_steps
    exact evalsMono h (by simpa [tm, x, Lhalt] using hMx.steps_le_m)
  have hsim_cfg : EvalsIn (TM2.step (prog M inA outA))
      (embedM M (false, false) C1 (initList M Linput))
      (some (mkCfg M (some (lblC M Phase.collectM)) (M.initialState, false, false)
        C1 (haltList M Lhalt).stk)) tm := by
    have h := hsim_tm
    have heq : embedM M (false, false) C1 (haltList M Lhalt) =
        mkCfg M (some (lblC M Phase.collectM)) (M.initialState, false, false)
          C1 (haltList M Lhalt).stk := by
      simp [embedM, mkCfg, haltList]
    rw [heq] at h
    exact h
  have hLinput_len : Linput.length = 6 * n := by
    have hxlen : x.length = 2 * n := by
      dsimp only [x, queryOf]
      simp [n, List.length_append, List.length_replicate]
      omega
    dsimp only [Linput]
    rw [List.length_map, length_bitEncode_list, hxlen]
    omega
  have hHalt_tot : totalLen M (haltList M Lhalt).stk ≤ B := by
    have h := iter_totalLen_le M (initList M Linput) hMx.steps
      (haltList M Lhalt) hMx.evals_in_steps
    rw [totalLen_initList M Linput, hLinput_len] at h
    have hsteps : hMx.steps * Mpush M ≤ tm * Mpush M :=
      Nat.mul_le_mul_right (Mpush M) hMx.steps_le_m
    dsimp only [B]
    omega
  let restZ : List (M.Γ M.k₀) :=
    symList M inA (bitEncode (List.replicate (y.length - (i + 1)) false)).reverse
  have hdecomp : C1.zerosRev =
      inA.invFun false :: inA.invFun false :: inA.invFun true :: restZ := by
    dsimp only [C1, loopCS, restZ]
    rw [show y.length - i = (y.length - (i + 1)) + 1 by omega]
    rw [symList_bitEncode_replicate_false_reverse]
    rw [List.replicate_succ, List.flatten_cons]
    rw [← symList_bitEncode_replicate_false_reverse M inA (y.length - (i + 1))]
    simp [zeroChunk]
  have hones : inA.symm false :: inA.symm true :: inA.symm true ::
      symList M inA (bitEncode (List.replicate i true)).reverse =
      symList M inA (bitEncode (List.replicate (i + 1) true)).reverse := by
    rw [bitEncode_replicate_true_succ_reverse, symList_append]
    simp [symList, bitEncode_list_cons, bitEncode_list_nil, List.cons_append]
  cases hdx : D x with
  | nil =>
    have hLhalt_nil : Lhalt = [] := by
      dsimp only [Lhalt]
      rw [hdx, bitEncode_list_nil, List.map_nil]
    have hS_halt : (haltList M Lhalt).stk M.k₁ = [] := by
      rw [hLhalt_nil, haltList_stk_gen]
      simp [Function.update]
    let Scol : ∀ k : M.K, List (M.Γ k) :=
      Function.update (haltList M Lhalt).stk M.k₁ []
    let Ccol : CS M := { C1 with outRev := false :: outRev }
    have hcol : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.collectM)) (M.initialState, false, false)
          C1 (haltList M Lhalt).stk)
        (some (mkCfg M (some (lblClear M ⟨0, Nat.succ_pos _⟩))
          (M.initialState, false, false) Ccol Scol)) 1 := by
      have h := evalsStep _ (step_collectM_nil M inA outA
        (M.initialState, false, false) C1 (haltList M Lhalt).stk hS_halt)
      simpa [Scol, Ccol, C1, loopCS] using h
    have hScol_eq : Scol = (haltList M Lhalt).stk := by
      funext k
      dsimp only [Scol]
      by_cases hk : k = M.k₁
      · subst hk
        simp [Function.update, hS_halt]
      · simp [Function.update, hk]
    have hSle : totalLen M Scol ≤ B := by
      rw [hScol_eq]
      exact hHalt_tot
    have hbound : ∀ k, (Scol k).length ≤ B := fun k =>
      le_trans (totalLen_point_le M Scol k) hSle
    have hclear := run_clearAll M inA outA B (M.initialState, false, false)
      Ccol Scol hbound
    have hmod : ({ Ccol with zerosRev :=
        (inA.invFun false :: inA.invFun false :: inA.invFun true :: restZ) } : CS M) =
        Ccol := by
      apply cs_ext <;> simp [hdecomp, Ccol, C1]
    have hupd : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
          Ccol (fun _ => []))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + 1) (false :: outRev) out c) (fun _ => []))) 1 := by
      have h := evalsStep _ (step_update M inA outA
        (inA.invFun false) (inA.invFun false) (inA.invFun true) restZ
        (M.initialState, false, false) Ccol (fun _ => []))
      have hstart : mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
          { Ccol with zerosRev :=
            (inA.invFun false :: inA.invFun false :: inA.invFun true :: restZ) }
          (fun _ => []) =
          mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
            Ccol (fun _ => []) := by
        simp only [mkCfg, hmod]
      rw [hstart] at h
      have hCtarget : ({ Ccol with zerosRev := restZ, onesRev := [inA.invFun false, inA.invFun true, inA.invFun true] ++ Ccol.onesRev } : CS M) =
          loopCS M inA y (i + 1) (false :: outRev) out c := by
        apply cs_ext <;> simp [Ccol, C1, loopCS, restZ, hones, List.cons_append]
      simpa [Ccol, C1, loopCS, restZ, hones, List.cons_append] using h
    have hcomb0 := evalsTrans h1 h2
    have hcomb1 := evalsTrans hcomb0 h3
    have hcomb2 := evalsTrans hcomb1 h4
    have hcomb3 := evalsTrans hcomb2 h5
    have hcomb4 := evalsTrans hcomb3 h6
    have hcomb5 := evalsTrans hcomb4 h7
    have hcomb6 := evalsTrans hcomb5 hrun
    have hcomb7 := evalsTrans hcomb6 hsim_cfg
    have hcomb8 := evalsTrans hcomb7 hcol
    have hcomb9 := evalsTrans hcomb8 hclear
    have hAll := evalsTrans hcomb9 hupd
    have hLz_len : Lz.length = 3 * (n - i) := by
      simp [Lz, length_bitEncode_list]
    have hLzr_len : Lz.reverse.length = 3 * (n - i) := by
      simp [Lz, length_bitEncode_list]
    have hLo_len : Lo.length = 3 * i := by
      simp [Lo, length_bitEncode_list]
    have hLor_len : Lo.reverse.length = 3 * i := by
      simp [Lo, length_bitEncode_list]
    have hLy_len : Ly.length = 3 * y.length := by
      simp [Ly, n, length_bitEncode_list]
    have hLyr_len : Ly.reverse.length = 3 * y.length := by
      simp [Ly, n, length_bitEncode_list]
    have hbd : (1 + (Lz.length + 1) + (Lz.reverse.length + 1) +
        (Lo.length + 1) + (Lo.reverse.length + 1) +
        (Ly.length + 1) + (Ly.reverse.length + 1) + 1 + tm + 1 +
        (Fintype.card M.K * (B + 1) + 1) + 1) ≤
        12 * y.length + 11 + t (queryOf y i) +
          Fintype.card M.K * (6 * y.length + t (queryOf y i) * Mpush M + 1) := by
      rw [hLz_len, hLzr_len, hLo_len, hLor_len, hLy_len, hLyr_len]
      dsimp only [B, tm, n, x]
      omega
    have hD0 : D (queryOf y i) = [] := by simpa [x] using hdx
    have hbit : (D (queryOf y i)).headD false = false := by
      rw [hD0]
      rfl
    simpa [hbit] using evalsMono hAll hbd
  | cons b restL =>
    let restSym : List (M.Γ M.k₁) :=
      List.map outA.invFun (false :: bitEncode restL)
    have hLhalt_cons : Lhalt = outA.invFun true :: outA.invFun b :: restSym := by
      dsimp only [Lhalt, restSym]
      rw [hdx, bitEncode_list_cons]
      simp
    have hS_halt : (haltList M Lhalt).stk M.k₁ =
        outA.invFun true :: outA.invFun b :: restSym := by
      rw [haltList_stk_gen]
      simp [hLhalt_cons, Function.update]
    let Scol : ∀ k : M.K, List (M.Γ k) :=
      Function.update (haltList M Lhalt).stk M.k₁ restSym
    let Ccol : CS M := { C1 with outRev := b :: outRev }
    have hcol : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.collectM)) (M.initialState, false, false)
          C1 (haltList M Lhalt).stk)
        (some (mkCfg M (some (lblClear M ⟨0, Nat.succ_pos _⟩))
          (M.initialState, false, b) Ccol Scol)) 1 := by
      have h := evalsStep _ (step_collectM_cons M inA outA b restSym
        (M.initialState, false, false) C1 (haltList M Lhalt).stk hS_halt)
      simpa [Scol, Ccol, C1, loopCS] using h
    have hSle : totalLen M Scol ≤ B := by
      have hupd := totalLen_update_add M (haltList M Lhalt).stk M.k₁ restSym
      have hlen : ((haltList M Lhalt).stk M.k₁).length = restSym.length + 2 := by
        rw [hS_halt]
        simp
      dsimp only [Scol]
      omega
    have hbound : ∀ k, (Scol k).length ≤ B := fun k =>
      le_trans (totalLen_point_le M Scol k) hSle
    have hclear := run_clearAll M inA outA B (M.initialState, false, b)
      Ccol Scol hbound
    have hmod : ({ Ccol with zerosRev :=
        (inA.invFun false :: inA.invFun false :: inA.invFun true :: restZ) } : CS M) =
        Ccol := by
      apply cs_ext <;> simp [hdecomp, Ccol, C1]
    have hupd : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
          Ccol (fun _ => []))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + 1) (b :: outRev) out c) (fun _ => []))) 1 := by
      have h := evalsStep _ (step_update M inA outA
        (inA.invFun false) (inA.invFun false) (inA.invFun true) restZ
        (M.initialState, false, false) Ccol (fun _ => []))
      have hstart : mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
          { Ccol with zerosRev :=
            (inA.invFun false :: inA.invFun false :: inA.invFun true :: restZ) }
          (fun _ => []) =
          mkCfg M (some (lblC M Phase.update)) (M.initialState, false, false)
            Ccol (fun _ => []) := by
        simp only [mkCfg, hmod]
      rw [hstart] at h
      have hCtarget : ({ Ccol with zerosRev := restZ, onesRev := [inA.invFun false, inA.invFun true, inA.invFun true] ++ Ccol.onesRev } : CS M) =
          loopCS M inA y (i + 1) (b :: outRev) out c := by
        apply cs_ext <;> simp [Ccol, C1, loopCS, restZ, hones, List.cons_append]
      simpa [Ccol, C1, loopCS, restZ, hones, List.cons_append] using h
    have hcomb0 := evalsTrans h1 h2
    have hcomb1 := evalsTrans hcomb0 h3
    have hcomb2 := evalsTrans hcomb1 h4
    have hcomb3 := evalsTrans hcomb2 h5
    have hcomb4 := evalsTrans hcomb3 h6
    have hcomb5 := evalsTrans hcomb4 h7
    have hcomb6 := evalsTrans hcomb5 hrun
    have hcomb7 := evalsTrans hcomb6 hsim_cfg
    have hcomb8 := evalsTrans hcomb7 hcol
    have hcomb9 := evalsTrans hcomb8 hclear
    have hAll := evalsTrans hcomb9 hupd
    have hLz_len : Lz.length = 3 * (n - i) := by
      simp [Lz, length_bitEncode_list]
    have hLzr_len : Lz.reverse.length = 3 * (n - i) := by
      simp [Lz, length_bitEncode_list]
    have hLo_len : Lo.length = 3 * i := by
      simp [Lo, length_bitEncode_list]
    have hLor_len : Lo.reverse.length = 3 * i := by
      simp [Lo, length_bitEncode_list]
    have hLy_len : Ly.length = 3 * y.length := by
      simp [Ly, n, length_bitEncode_list]
    have hLyr_len : Ly.reverse.length = 3 * y.length := by
      simp [Ly, n, length_bitEncode_list]
    have hbd : (1 + (Lz.length + 1) + (Lz.reverse.length + 1) +
        (Lo.length + 1) + (Lo.reverse.length + 1) +
        (Ly.length + 1) + (Ly.reverse.length + 1) + 1 + tm + 1 +
        (Fintype.card M.K * (B + 1) + 1) + 1) ≤
        12 * y.length + 11 + t (queryOf y i) +
          Fintype.card M.K * (6 * y.length + t (queryOf y i) * Mpush M + 1) := by
      rw [hLz_len, hLzr_len, hLo_len, hLor_len, hLy_len, hLyr_len]
      dsimp only [B, tm, n, x]
      omega
    have hDc : D (queryOf y i) = b :: restL := by simpa [x] using hdx
    have hbit : (D (queryOf y i)).headD false = b := by
      rw [hDc]
      rfl
    simpa [hbit] using evalsMono hAll hbd

lemma run_loop (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (D : List Bool → List Bool) (t : List Bool → ℕ)
    (hM : ∀ x : List Bool, EvalsToInTime (TM2.step M.m)
      (initList M (List.map inA.invFun (bitEncode x)))
      (some (haltList M (List.map outA.invFun (bitEncode (D x))))) (t x))
    (y : List Bool) (τ : ℕ) (i n : ℕ) (out outRev : List Bool)
    (hi : i + n ≤ y.length)
    (hτ : ∀ j, j < n → t (queryOf y (i + j)) ≤ τ) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        (loopCS M inA y i outRev out (List.replicate n ()))
        (fun _ : M.K => ([] : List (M.Γ _))))
      (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        (loopCS M inA y (i + n) (outAcc D y i n ++ outRev) out (List.replicate 0 ()))
        (fun _ : M.K => ([] : List (M.Γ _)))))
      (n * (12 * y.length + 11 + τ +
        Fintype.card M.K * (6 * y.length + τ * Mpush M + 1))) := by
  let T : ℕ := 12 * y.length + 11 + τ +
    Fintype.card M.K * (6 * y.length + τ * Mpush M + 1)
  induction n generalizing i outRev with
  | zero =>
    have hrefl : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y i outRev out (List.replicate 0 ()))
          (fun _ : M.K => ([] : List (M.Γ _))))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y i outRev out (List.replicate 0 ()))
          (fun _ : M.K => ([] : List (M.Γ _))))) 0 :=
      ⟨EvalsToInTime.refl _ _⟩
    simpa [outAcc] using hrefl
  | succ n ih =>
    have hτ0 : t (queryOf y i) ≤ τ := by
      have h := hτ 0 (by omega)
      simpa using h
    have hiter_raw := run_iteration_some M inA outA D t hM y i (by omega)
      (List.replicate n ()) out outRev (M.initialState, false, false)
    have hiter0 : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y i outRev out (List.replicate (n + 1) ()))
          (fun _ : M.K => ([] : List (M.Γ _))))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + 1) ((D (queryOf y i)).headD false :: outRev) out
            (List.replicate n ()))
          (fun _ : M.K => ([] : List (M.Γ _)))))
        (12 * y.length + 11 + t (queryOf y i) +
          Fintype.card M.K * (6 * y.length + t (queryOf y i) * Mpush M + 1)) := by
      simpa [List.replicate_succ] using hiter_raw
    have hiter : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y i outRev out (List.replicate (n + 1) ()))
          (fun _ : M.K => ([] : List (M.Γ _))))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + 1) ((D (queryOf y i)).headD false :: outRev) out
            (List.replicate n ()))
          (fun _ : M.K => ([] : List (M.Γ _))))) T := by
      apply evalsMono hiter0
      have hmul : t (queryOf y i) * Mpush M ≤ τ * Mpush M :=
        Nat.mul_le_mul_right (Mpush M) hτ0
      have hinner : 6 * y.length + t (queryOf y i) * Mpush M + 1 ≤
          6 * y.length + τ * Mpush M + 1 := by omega
      have hKle : Fintype.card M.K *
            (6 * y.length + t (queryOf y i) * Mpush M + 1) ≤
          Fintype.card M.K * (6 * y.length + τ * Mpush M + 1) :=
        Nat.mul_le_mul_left (Fintype.card M.K) hinner
      dsimp only [T]
      omega
    have hτ' : ∀ j, j < n → t (queryOf y ((i + 1) + j)) ≤ τ := by
      intro j hj
      have h := hτ (j + 1) (by omega)
      have heq : i + 1 + j = i + (j + 1) := by omega
      rwa [heq]
    have hrec := ih (i + 1) ((D (queryOf y i)).headD false :: outRev)
      (by omega) hτ'
    have hrec' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + 1) ((D (queryOf y i)).headD false :: outRev) out
            (List.replicate n ()))
          (fun _ : M.K => ([] : List (M.Γ _))))
        (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (i + (n + 1)) (outAcc D y i (n + 1) ++ outRev) out
            (List.replicate 0 ()))
          (fun _ : M.K => ([] : List (M.Γ _))))) (n * T) := by
      have h := hrec
      have hcfg : mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
            (loopCS M inA y ((i + 1) + n)
              (outAcc D y (i + 1) n ++
                ((D (queryOf y i)).headD false :: outRev)) out (List.replicate 0 ()))
            (fun _ : M.K => ([] : List (M.Γ _))) =
          mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
            (loopCS M inA y (i + (n + 1))
              (outAcc D y i (n + 1) ++ outRev) out (List.replicate 0 ()))
            (fun _ : M.K => ([] : List (M.Γ _))) := by
        simp [outAcc, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hcfg] at h
      simpa [T] using h
    have hcomb := evalsTrans hiter hrec'
    have hsum : T + n * T = (n + 1) * T := by ring
    rw [← hsum]
    simpa [T] using hcomb

def finalCS (L : List Bool) : CS M := { emptyCS M with out := L }

lemma run_whole (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (D : List Bool → List Bool) (t : List Bool → ℕ)
    (hM : ∀ x : List Bool, EvalsToInTime (TM2.step M.m)
      (initList M (List.map inA.invFun (bitEncode x)))
      (some (haltList M (List.map outA.invFun (bitEncode (D x))))) (t x))
    (y : List Bool) (τ : ℕ)
    (hτ : ∀ j, j < y.length → t (queryOf y j) ≤ τ) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.parse)) (M.initialState, false, false)
        { emptyCS M with inp := bitEncode y }
        (fun _ : M.K => ([] : List (M.Γ _))))
      (some (mkCfg M none (M.initialState, false, false)
        (finalCS M (bitEncode (List.ofFn fun j : Fin y.length =>
          (D (queryOf y j.val)).headD false)))
        (fun _ : M.K => ([] : List (M.Γ _)))))
      (y.length * (12 * y.length + 11 + τ +
          Fintype.card M.K * (6 * y.length + τ * Mpush M + 1)) +
        8 * y.length + 7) := by
  let n : ℕ := y.length
  let S0 : ∀ k : M.K, List (M.Γ k) := fun _ => []
  let Tloop : ℕ := 12 * n + 11 + τ +
    Fintype.card M.K * (6 * n + τ * Mpush M + 1)
  let Cstart : CS M := loopCS M inA y 0 [] [] (List.replicate n ())
  have h1 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.parse)) (M.initialState, false, false)
        { emptyCS M with inp := bitEncode y } S0)
      (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        Cstart S0)) (n + 1) := by
    have h := run_parse M inA outA y (M.initialState, false, false) (emptyCS M) S0
    simpa [Cstart, loopCS, emptyCS, n, bitEncode_list_nil, symList] using h
  have hτ0 : ∀ j, j < n → t (queryOf y (0 + j)) ≤ τ := by
    intro j hj
    have h := hτ j (by simpa [n] using hj)
    simpa using h
  let Cend : CS M := loopCS M inA y n (outAcc D y 0 n) [] []
  have h2 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        Cstart S0)
      (some (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        Cend S0)) (n * Tloop) := by
    have h := run_loop M inA outA D t hM y τ 0 n [] [] (by omega) hτ0
    have hcfg : mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          (loopCS M inA y (0 + n) (outAcc D y 0 n ++ []) [] (List.replicate 0 ())) S0 =
        mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
          Cend S0 := by
      simp [Cend, loopCS, List.append_nil]
    rw [hcfg] at h
    simpa [Cstart, Tloop, n, S0] using h
  have h3 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.loopCheck)) (M.initialState, false, false)
        Cend S0)
      (some (mkCfg M (some (lblC M Phase.emitOutput)) (M.initialState, false, false)
        Cend S0)) 1 := by
    have h := evalsStep _ (step_loopCheck_none M inA outA
      (M.initialState, false, false) Cend S0)
    simpa [Cend, loopCS] using h
  let Lout : List Bool := bitEncode (List.ofFn fun j : Fin n =>
    (D (queryOf y j.val)).headD false)
  let Cemit : CS M := { Cend with outRev := [], out := Lout }
  have hout_eq : bitEncode (outAcc D y 0 n).reverse = Lout := by
    rw [outAcc_reverse_ofFn D y n 0]
    simp [Lout]
  have h4 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.emitOutput)) (M.initialState, false, false)
        Cend S0)
      (some (mkCfg M (some (lblC M Phase.cleanPrefix)) (M.initialState, false, false)
        Cemit S0)) (n + 1) := by
    have h := run_emitOutput M inA outA (outAcc D y 0 n)
      (M.initialState, false, false) { Cend with outRev := [] } S0
    rw [hout_eq, outAcc_length D y n 0] at h
    simpa [Cemit, Cend, loopCS, S0] using h
  let Cmid : CS M := { Cemit with prefixRev := [] }
  have h5 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanPrefix)) (M.initialState, false, false)
        Cemit S0)
      (some (mkCfg M (some (lblC M Phase.cleanOnes)) (M.initialState, false, false)
        Cmid S0)) (Cemit.prefixRev.length + 1) := by
    have h := run_cleanPrefix M inA outA Cemit.prefixRev
      (M.initialState, false, false) Cmid S0
    simpa [Cmid, Cemit, Cend, loopCS, emptyCS] using h
  let Cmid2 : CS M := { Cmid with onesRev := [] }
  have h6 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanOnes)) (M.initialState, false, false)
        Cmid S0)
      (some (mkCfg M (some (lblC M Phase.cleanZeros)) (M.initialState, false, false)
        Cmid2 S0)) (Cmid.onesRev.length + 1) := by
    have h := run_cleanOnes M inA outA Cmid.onesRev
      (M.initialState, false, false) Cmid2 S0
    simpa [Cmid2, Cmid, Cemit, Cend, loopCS, emptyCS] using h
  let Cfin : CS M := finalCS M Lout
  have h7 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.cleanZeros)) (M.initialState, false, false)
        Cmid2 S0)
      (some (mkCfg M (some (lblC M Phase.done)) (M.initialState, false, false)
        Cfin S0)) (Cmid2.zerosRev.length + 1) := by
    have h := run_cleanZeros M inA outA Cmid2.zerosRev
      (M.initialState, false, false) Cmid2 S0
    have hCfin : ({ Cmid2 with zerosRev := [] } : CS M) = Cfin := by
      apply cs_ext <;> simp [Cmid2, Cmid, Cemit, Cend, Cfin, finalCS, loopCS, emptyCS, n]
    have hzero : Cmid2.zerosRev = [] := by
      simp [Cmid2, Cmid, Cemit, Cend, loopCS, symList, n, bitEncode_list_nil]
    have hCsame : ({ Cmid2 with zerosRev := Cmid2.zerosRev } : CS M) = Cmid2 := by
      apply cs_ext <;> simp
    simpa [hCsame, hCfin] using h
  have h8 : EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.done)) (M.initialState, false, false)
        Cfin S0)
      (some (mkCfg M none (M.initialState, false, false) Cfin S0)) 1 := by
    have h := evalsStep _ (step_done M inA outA
      (M.initialState, false, false) Cfin S0)
    simpa [mkCfg] using h
  have hpref_len : Cemit.prefixRev.length = 3 * n := by
    simp [Cemit, Cend, loopCS, symList, length_bitEncode_list, n]
  have hones_len : Cmid.onesRev.length = 3 * n := by
    simp [Cmid, Cemit, Cend, loopCS, symList, length_bitEncode_list, n]
  have hzeros_len : Cmid2.zerosRev.length = 0 := by
    simp [Cmid2, Cmid, Cemit, Cend, loopCS, symList, n, bitEncode_list_nil]
  have hcomb0 := evalsTrans h1 h2
  have hcomb1 := evalsTrans hcomb0 h3
  have hcomb2 := evalsTrans hcomb1 h4
  have hcomb3 := evalsTrans hcomb2 h5
  have hcomb4 := evalsTrans hcomb3 h6
  have hcomb5 := evalsTrans hcomb4 h7
  have hAll := evalsTrans hcomb5 h8
  have hbd : (n + 1) + n * Tloop + 1 + (n + 1) +
      (Cemit.prefixRev.length + 1) + (Cmid.onesRev.length + 1) +
      (Cmid2.zerosRev.length + 1) + 1 =
      n * Tloop + 8 * n + 7 := by
    rw [hpref_len, hones_len, hzeros_len]
    omega
  have hfinal : mkCfg M none (M.initialState, false, false) Cfin S0 =
      mkCfg M none (M.initialState, false, false)
        (finalCS M (bitEncode (List.ofFn fun j : Fin y.length =>
          (D (queryOf y j.val)).headD false))) S0 := by
    simp [Cfin, Lout, n]
  rw [hfinal] at hAll
  exact evalsMono hAll (le_of_eq hbd)

lemma initList_machine_eq (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (y : List Bool) :
    initList (machine M inA outA) (bitEncode y) =
      mkCfg M (some (lblC M Phase.parse)) (M.initialState, false, false)
        { emptyCS M with inp := bitEncode y }
        (fun _ : M.K => ([] : List (M.Γ _))) := by
  dsimp only [machine]
  apply cfg_ext
  · rfl
  · rfl
  · rw [initList_stk_gen]
    funext k
    cases k with
    | inl _ => rfl
    | inr c =>
      cases c <;>
        simp [mkCfg, mix, emptyCS, machine, G, Ctl, Function.update]

lemma final_machine_eq (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) :
    mkCfg M none (M.initialState, false, false) (finalCS M L)
        (fun _ : M.K => ([] : List (M.Γ _))) =
      haltList (machine M inA outA) L := by
  dsimp only [machine]
  apply cfg_ext
  · rfl
  · rfl
  · rw [haltList_stk_gen]
    funext k
    cases k with
    | inl _ => rfl
    | inr c =>
      cases c <;>
        simp [mkCfg, mix, finalCS, emptyCS, machine, G, Ctl, Function.update]

end Builder

end OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H3

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition in
open OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H3 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1.H3 := by
  intro D hD
  change IsPolyTime (fun y : List Bool => List.ofFn fun i : Fin y.length =>
    (D (y ++ (List.replicate i.val true ++
      List.replicate (y.length - i.val) false))).headD false)
  obtain ⟨cD⟩ := hD
  let M : FinTM2 := cD.tm
  letI : DecidableEq M.K := M.kDecidableEq
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  let inA : M.Γ M.k₀ ≃ Bool := cD.inputAlphabet
  let outA : M.Γ M.k₁ ≃ Bool := cD.outputAlphabet
  let t : List Bool → ℕ := fun x => cD.time.eval (bitEncode x).length
  have hM : ∀ x : List Bool, EvalsToInTime (TM2.step M.m)
      (initList M (List.map inA.invFun (bitEncode x)))
      (some (haltList M (List.map outA.invFun (bitEncode (D x))))) (t x) := by
    intro x
    have h := cD.outputsFun x
    change EvalsToInTime (TM2.step cD.tm.m)
      (initList cD.tm (List.map cD.inputAlphabet.invFun (bitEncode x)))
      (some (haltList cD.tm
        (List.map cD.outputAlphabet.invFun (bitEncode (D x)))))
      (cD.time.eval (bitEncode x).length) at h
    simpa [M, inA, outA, t, FinTM2.Cfg] using h
  let K : ℕ := Fintype.card M.K
  let Pc : ℕ := Mpush M
  let d : ℕ := cD.time.natDegree
  let Csum : ℕ := ∑ i ∈ Finset.range (d + 1), cD.time.coeff i
  let Cbase : ℕ := Csum * 4 ^ d
  let Cfinal : ℕ := K * Pc * Cbase + Cbase + 10 * K + 50
  let timePoly : Polynomial ℕ :=
    Polynomial.C Cfinal * (Polynomial.X + Polynomial.C 1) ^ (d + 3)
  refine ⟨{
    tm := machine M inA outA
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := ?_ }⟩
  intro y
  dsimp only [machine, G, Ctl]
  have hrefl_inv : (Equiv.refl Bool).invFun = id := by
    funext b
    simp
  rw [hrefl_inv, List.map_id, List.map_id]
  change EvalsToInTime (TM2.step (machine M inA outA).m)
    (initList (machine M inA outA) (bitEncode y))
    (some (haltList (machine M inA outA)
      (bitEncode (List.ofFn fun i : Fin y.length =>
        (D (queryOf y i.val)).headD false))))
    (timePoly.eval (bitEncode y).length)
  let N : ℕ := (bitEncode y).length
  let τ : ℕ := Cbase * (N + 1) ^ d
  have hN_eq : N = 3 * y.length := by
    simp [N, length_bitEncode_list]
  have hτ : ∀ j, j < y.length → t (queryOf y j) ≤ τ := by
    intro j hj
    let m : ℕ := (bitEncode (queryOf y j)).length
    have hpoly := poly_eval_coeff_bound cD.time m
    have hCsum_eq : (∑ i ∈ Finset.range (cD.time.natDegree + 1), cD.time.coeff i) = Csum := by
      simp [Csum, d]
    rw [hCsum_eq] at hpoly
    have hm1 : m + 1 ≤ 4 * (N + 1) := by
      simp only [m, N, queryOf, length_bitEncode_list, List.length_append,
        List.length_replicate]
      omega
    have hpow : (m + 1) ^ d ≤ (4 * (N + 1)) ^ d := Nat.pow_le_pow_left hm1 d
    have hmul : Csum * (m + 1) ^ d ≤ Csum * (4 * (N + 1)) ^ d :=
      Nat.mul_le_mul_left Csum hpow
    have hτeq : Csum * (4 * (N + 1)) ^ d = τ := by
      simp only [τ, Cbase]
      rw [mul_pow]
      ring
    have hbound : t (queryOf y j) ≤ τ := by
      rw [show t (queryOf y j) = cD.time.eval m from rfl]
      exact le_trans hpoly (le_trans hmul (le_of_eq hτeq))
    exact hbound
  have hrun := run_whole M inA outA D t hM y τ hτ
  have hinit := initList_machine_eq M inA outA y
  have hfinal := final_machine_eq M inA outA
    (bitEncode (List.ofFn fun j : Fin y.length =>
      (D (queryOf y j.val)).headD false))
  have hrun0 : EvalsIn (TM2.step (prog M inA outA))
      (initList (machine M inA outA) (bitEncode y))
      (some (haltList (machine M inA outA)
        (bitEncode (List.ofFn fun j : Fin y.length =>
          (D (queryOf y j.val)).headD false))))
      (y.length * (12 * y.length + 11 + τ +
          K * (6 * y.length + τ * Pc + 1)) + 8 * y.length + 7) := by
    have h := hrun
    rw [← hinit, hfinal] at h
    simpa [K, Pc] using h
  have hnZ : y.length ≤ N + 1 := by omega
  have hZpos : 1 ≤ N + 1 := by omega
  let B : ℕ := (12 + 6 * K) * (N + 1) +
    (1 + K * Pc) * (Cbase * (N + 1) ^ d) + (K + 11)
  have hτeq' : Cbase * (N + 1) ^ d = τ := rfl
  have hTloop_le : 12 * y.length + 11 + τ +
      K * (6 * y.length + τ * Pc + 1) ≤ B := by
    have h1 : 12 * y.length ≤ 12 * (N + 1) := Nat.mul_le_mul_left 12 hnZ
    have h2 : 6 * K * y.length ≤ 6 * K * (N + 1) :=
      Nat.mul_le_mul_left (6 * K) hnZ
    have h3 : τ ≤ Cbase * (N + 1) ^ d := le_of_eq hτeq'.symm
    have h4 : K * Pc * τ ≤ K * Pc * (Cbase * (N + 1) ^ d) :=
      Nat.mul_le_mul_left (K * Pc) h3
    have hL : 12 * y.length + 11 + τ + K * (6 * y.length + τ * Pc + 1) =
        (12 * y.length + 6 * K * y.length + τ + K * Pc * τ) + (K + 11) := by
      ring
    have hR : B =
        (12 * (N + 1) + 6 * K * (N + 1) + Cbase * (N + 1) ^ d +
          K * Pc * (Cbase * (N + 1) ^ d)) + (K + 11) := by
      dsimp only [B]
      ring
    rw [hL, hR]
    have hs := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    exact Nat.add_le_add_right hs (K + 11)
  have hnT : y.length * (12 * y.length + 11 + τ +
      K * (6 * y.length + τ * Pc + 1)) ≤ (N + 1) * B :=
    Nat.mul_le_mul hnZ hTloop_le
  have hpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ (d + 3) :=
    Nat.pow_le_pow_right hZpos (by omega : 2 ≤ d + 3)
  have hpowd1 : (N + 1) ^ (d + 1) ≤ (N + 1) ^ (d + 3) :=
    Nat.pow_le_pow_right hZpos (by omega : d + 1 ≤ d + 3)
  have hpow1 : N + 1 ≤ (N + 1) ^ (d + 3) := by
    simpa using Nat.pow_le_pow_right hZpos (by omega : 1 ≤ d + 3)
  have hZB : (N + 1) * B ≤
      ((12 + 6 * K) + (1 + K * Pc) * Cbase + (K + 11)) *
        (N + 1) ^ (d + 3) := by
    have hAeq : (N + 1) * ((12 + 6 * K) * (N + 1)) =
        (12 + 6 * K) * (N + 1) ^ 2 := by ring
    have hA : (N + 1) * ((12 + 6 * K) * (N + 1)) ≤
        (12 + 6 * K) * (N + 1) ^ (d + 3) := by
      rw [hAeq]
      exact Nat.mul_le_mul_left _ hpow2
    have hBeq : (N + 1) * ((1 + K * Pc) * (Cbase * (N + 1) ^ d)) =
        (1 + K * Pc) * Cbase * (N + 1) ^ (d + 1) := by
      rw [show d + 1 = d + 1 by rfl, pow_succ]
      ring
    have hB : (N + 1) * ((1 + K * Pc) * (Cbase * (N + 1) ^ d)) ≤
        (1 + K * Pc) * Cbase * (N + 1) ^ (d + 3) := by
      rw [hBeq]
      exact Nat.mul_le_mul_left _ hpowd1
    have hC : (N + 1) * (K + 11) ≤ (K + 11) * (N + 1) ^ (d + 3) := by
      rw [Nat.mul_comm (N + 1) (K + 11)]
      exact Nat.mul_le_mul_left (K + 11) hpow1
    have hdist : (N + 1) * B =
        (N + 1) * ((12 + 6 * K) * (N + 1)) +
        (N + 1) * ((1 + K * Pc) * (Cbase * (N + 1) ^ d)) +
        (N + 1) * (K + 11) := by
      dsimp only [B]
      ring
    rw [hdist]
    have hsum := add_le_add (add_le_add hA hB) hC
    have hcombR : (12 + 6 * K) * (N + 1) ^ (d + 3) +
        (1 + K * Pc) * Cbase * (N + 1) ^ (d + 3) +
        (K + 11) * (N + 1) ^ (d + 3) =
        ((12 + 6 * K) + (1 + K * Pc) * Cbase + (K + 11)) *
          (N + 1) ^ (d + 3) := by ring
    exact le_trans hsum (le_of_eq hcombR)
  have hcoef : (12 + 6 * K) + (1 + K * Pc) * Cbase + (K + 11) =
      K * Pc * Cbase + Cbase + 7 * K + 23 := by ring
  have hZB' : (N + 1) * B ≤
      (K * Pc * Cbase + Cbase + 7 * K + 23) * (N + 1) ^ (d + 3) := by
    rwa [hcoef] at hZB
  have hextra : 8 * y.length + 7 ≤ 15 * (N + 1) ^ (d + 3) := by
    have h8 : 8 * y.length ≤ 8 * (N + 1) := Nat.mul_le_mul_left 8 hnZ
    have h7 : 7 ≤ 7 * (N + 1) := by
      simpa using Nat.mul_le_mul_left 7 hZpos
    have hs := add_le_add h8 h7
    calc 8 * y.length + 7 ≤ 8 * (N + 1) + 7 * (N + 1) := hs
      _ = 15 * (N + 1) := by ring
      _ ≤ 15 * (N + 1) ^ (d + 3) := Nat.mul_le_mul_left 15 hpow1
  have htotal_le : y.length * (12 * y.length + 11 + τ +
      K * (6 * y.length + τ * Pc + 1)) + 8 * y.length + 7 ≤
      (K * Pc * Cbase + Cbase + 7 * K + 23 + 15) *
        (N + 1) ^ (d + 3) := by
    have hs := add_le_add (le_trans hnT hZB') hextra
    calc y.length * (12 * y.length + 11 + τ +
          K * (6 * y.length + τ * Pc + 1)) + 8 * y.length + 7
        = y.length * (12 * y.length + 11 + τ +
            K * (6 * y.length + τ * Pc + 1)) + (8 * y.length + 7) := by ring
      _ ≤ (K * Pc * Cbase + Cbase + 7 * K + 23) * (N + 1) ^ (d + 3) +
            15 * (N + 1) ^ (d + 3) := hs
      _ = (K * Pc * Cbase + Cbase + 7 * K + 23 + 15) *
            (N + 1) ^ (d + 3) := by ring
  have hcoefle : K * Pc * Cbase + Cbase + 7 * K + 23 + 15 ≤ Cfinal := by
    dsimp only [Cfinal]
    omega
  have hall_le : y.length * (12 * y.length + 11 + τ +
      K * (6 * y.length + τ * Pc + 1)) + 8 * y.length + 7 ≤
      Cfinal * (N + 1) ^ (d + 3) :=
    le_trans htotal_le (Nat.mul_le_mul_right _ hcoefle)
  have htime_eval : timePoly.eval (bitEncode y).length =
      Cfinal * (N + 1) ^ (d + 3) := by
    simp [timePoly, N]
  classical
  let e : EvalsToInTime (TM2.step (prog M inA outA))
      (initList (machine M inA outA) (bitEncode y))
      (some (haltList (machine M inA outA)
        (bitEncode (List.ofFn fun j : Fin y.length =>
          (D (queryOf y j.val)).headD false))))
      (y.length * (12 * y.length + 11 + τ +
          K * (6 * y.length + τ * Pc + 1)) + 8 * y.length + 7) :=
    Classical.choice hrun0
  have hstep : EvalsToInTime (TM2.step (machine M inA outA).m)
      (initList (machine M inA outA) (bitEncode y))
      (some (haltList (machine M inA outA)
        (bitEncode (List.ofFn fun j : Fin y.length =>
          (D (queryOf y j.val)).headD false))))
      (Cfinal * (N + 1) ^ (d + 3)) :=
    ⟨e.toEvalsTo, le_trans e.steps_le_m hall_le⟩
  simpa [htime_eval, queryOf] using hstep
