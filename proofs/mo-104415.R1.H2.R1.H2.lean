import OMAReductions.R_mo_104415_R1_H2_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Proof of mo-104415.R1.H2.R1.H2: Subcubic Word-RAM signed-lift encoder

Given a symmetric loopless matrix `F` of bounded factor lists (`L.prod <= n^C`)
encoded in memory, we construct the canonical oriented signed edge list `lift n F`
and emit `n :: E.length :: E.flatMap ...` at offset `reg 0` in `O(n^2 * max 4^k * log^2 n)`
word-RAM steps.

Key idea: every sorted subset `A` of `L` with `2 <= g` for all `g in A` and `L.prod <= n^C`
encodes injectively in base 4 (digits 1, 2 for binary bits, digit 3 as element separator)
into a single natural number `< L.prod^6 <= n^(6*C)`. Pairing with vertex index `i` and
parity `|A| % 2` fits every vertex key `(i, A)` in a single word (choosing `d = 6*C + 10`),
so both vertex canonicalization and edge deduplication reduce to a single reusable
iterative bottom-up merge sort + deduplication + binary search over 1-word arrays.
-/

namespace OMA.P_mo_104415_R1_H2_R1_H2

open OMA.S_mo_104415
open OMA.R_mo_104415_R1_H2_R1

/-! ## Section 1: Structured Imperative Language and Verified Compiler -/

inductive Stmt where
  | nop
  | instr (i : Instr)
  | seq (a b : Stmt)
  | ifLT (l r : ℕ) (thn els : Stmt)
  | whileLT (l r : ℕ) (body : Stmt)

def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .instr _ => 1
  | .seq a b => a.len + b.len
  | .ifLT _ _ thn els => 2 + els.len + thn.len
  | .whileLT _ _ body => 3 + body.len

def compile (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .instr i => [i]
  | .seq a b =>
      let ca := compile base a
      ca ++ compile (base + a.len) b
  | .ifLT l r thn els =>
      let elsBase := base + 1
      let ce := compile elsBase els
      let thnBase := base + 2 + els.len
      let ct := compile thnBase thn
      let endLabel := thnBase + thn.len
      [.jumpLT l r thnBase] ++ ce ++ [.jump endLabel] ++ ct
  | .whileLT l r body =>
      let bodyBase := base + 2
      let cb := compile bodyBase body
      let endLabel := base + 3 + body.len
      [.jumpLT l r bodyBase, .jump endLabel] ++ cb ++ [.jump base]

lemma compile_length (base : ℕ) (s : Stmt) : (compile base s).length = s.len := by
  induction s generalizing base with
  | nop => rfl
  | instr _ => rfl
  | seq a b iha ihb => simp [compile, Stmt.len, iha, ihb]
  | ifLT l r thn els iht ihe =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, iht, ihe]
      omega
  | whileLT l r body ihb =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, ihb]
      omega

def CodeAt (prog : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i (hi : i < code.length), prog[base + i]? = some code[i]

lemma codeAt_self (code suffix : List Instr) : CodeAt (code ++ suffix) 0 code := by
  intro i hi
  simp only [Nat.zero_add]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

lemma codeAt_append_left {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog base c1 := by
  intro i hi
  have hi' : i < (c1 ++ c2).length := by simp only [List.length_append]; omega
  have h1 := h i hi'
  rw [List.getElem_append_left hi] at h1
  exact h1

lemma codeAt_append_right {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog (base + c1.length) c2 := by
  intro i hi
  have hi' : c1.length + i < (c1 ++ c2).length := by simp only [List.length_append]; omega
  have h1 := h (c1.length + i) hi'
  have hle : c1.length ≤ c1.length + i := Nat.le_add_right _ _
  rw [List.getElem_append_right hle] at h1
  simp only [Nat.add_sub_cancel_left] at h1
  rw [← Nat.add_assoc] at h1
  exact h1

lemma codeAt_singleton {prog : List Instr} {base : ℕ} {x : Instr}
    (h : CodeAt prog base [x]) : prog[base]? = some x := by
  have h0 := h 0 (by simp)
  simpa using h0

structure State where
  reg : ℕ → ℕ
  mem : ℕ → ℕ

inductive Eval (M : ℕ) : Stmt → State → State → ℕ → Prop where
  | nop (st : State) : Eval M .nop st st 0
  | const (dst val : ℕ) (st : State) :
      Eval M (.instr (.const dst val)) st
        { st with reg := Function.update st.reg dst (val % M) } 1
  | binop (op : WordOp) (dst l r : ℕ) (st : State) :
      Eval M (.instr (.calc op dst l r)) st
        { st with reg := Function.update st.reg dst (wordOp M op (st.reg l) (st.reg r)) } 1
  | load (dst addr : ℕ) (st : State) :
      Eval M (.instr (.load dst addr)) st
        { st with reg := Function.update st.reg dst (st.mem (st.reg addr)) } 1
  | store (addr src : ℕ) (st : State) :
      Eval M (.instr (.store addr src)) st
        { st with mem := Function.update st.mem (st.reg addr) (st.reg src) } 1
  | seq {a b : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      Eval M a st1 st2 t1 → Eval M b st2 st3 t2 → Eval M (.seq a b) st1 st3 (t1 + t2)
  | ifLT_true {l r : ℕ} {thn els : Stmt} {st st' : State} {t : ℕ} :
      st.reg l < st.reg r → Eval M thn st st' t → Eval M (.ifLT l r thn els) st st' (1 + t)
  | ifLT_false {l r : ℕ} {thn els : Stmt} {st st' : State} {t : ℕ} :
      ¬ (st.reg l < st.reg r) → Eval M els st st' t →
      Eval M (.ifLT l r thn els) st st' (1 + t + 1)
  | whileLT_false {l r : ℕ} {body : Stmt} {st : State} :
      ¬ (st.reg l < st.reg r) → Eval M (.whileLT l r body) st st 2
  | whileLT_true {l r : ℕ} {body : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      st1.reg l < st1.reg r → Eval M body st1 st2 t1 →
      Eval M (.whileLT l r body) st2 st3 t2 →
      Eval M (.whileLT l r body) st1 st3 (1 + t1 + 1 + t2)

theorem eval_sound {M : ℕ} {s : Stmt} {st st' : State} {t : ℕ}
    (h : Eval M s st st' t) :
    ∀ prog base, CodeAt prog base (compile base s) →
      (step prog M)^[t] ⟨base, st.reg, st.mem, false⟩ =
        ⟨base + s.len, st'.reg, st'.mem, false⟩ := by
  induction h with
  | nop st => intro prog base _; simp [Stmt.len]
  | const dst val st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | binop op dst l r st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | load dst addr st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | store addr src st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, Stmt.len, hi]
  | @seq a b st1 st2 st3 t1 t2 ha hb iha ihb =>
      intro prog base hc
      have hca : CodeAt prog base (compile base a) := codeAt_append_left hc
      have hcb : CodeAt prog (base + a.len) (compile (base + a.len) b) := by
        have h1 := codeAt_append_right hc
        rwa [compile_length] at h1
      rw [Nat.add_comm t1 t2, Function.iterate_add_apply, iha prog base hca, ihb prog _ hcb]
      simp [Stmt.len, Nat.add_assoc]
  | @ifLT_true l r thn els st st' t hlt ht iht =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2 + els.len)] ++ compile (base + 1) els) ++
           ([.jump (base + 2 + els.len + thn.len)] ++ compile (base + 2 + els.len) thn)) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hct : CodeAt prog (base + 2 + els.len) (compile (base + 2 + els.len) thn) := by
        have h1 := codeAt_append_right hc'
        have h2 := codeAt_append_right h1
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h2
        have heq : base + (1 + els.len) + 1 = base + 2 + els.len := by omega
        rwa [heq] at h2
      rw [Nat.add_comm 1 t, Function.iterate_add_apply, Function.iterate_one]
      have hstep : step prog M ⟨base, st.reg, st.mem, false⟩ =
          ⟨base + 2 + els.len, st.reg, st.mem, false⟩ := by
        simp [step, h0, hlt]
      rw [hstep, iht prog _ hct]
      simp [Stmt.len, Nat.add_assoc]
  | @ifLT_false l r thn els st st' t hlt he ihe =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2 + els.len)] ++ compile (base + 1) els) ++
           ([.jump (base + 2 + els.len + thn.len)] ++ compile (base + 2 + els.len) thn)) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hce : CodeAt prog (base + 1) (compile (base + 1) els) := by
        have h1 := codeAt_append_right (codeAt_append_left hc')
        simpa using h1
      have hj : prog[base + 1 + els.len]? = some (.jump (base + 2 + els.len + thn.len)) := by
        have h1 := codeAt_append_left (codeAt_append_right hc')
        have h2 := codeAt_singleton h1
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h2
        have heq : base + (1 + els.len) = base + 1 + els.len := by omega
        rwa [heq] at h2
      have hstep1 : step prog M ⟨base, st.reg, st.mem, false⟩ =
          ⟨base + 1, st.reg, st.mem, false⟩ := by
        simp [step, h0, hlt]
      have hstep2 : step prog M ⟨base + 1 + els.len, st'.reg, st'.mem, false⟩ =
          ⟨base + 2 + els.len + thn.len, st'.reg, st'.mem, false⟩ := by
        simp [step, hj]
      calc
        (step prog M)^[1 + t + 1] ⟨base, st.reg, st.mem, false⟩
            = step prog M ((step prog M)^[t] (step prog M ⟨base, st.reg, st.mem, false⟩)) := by
              rw [Function.iterate_succ_apply', Nat.add_comm 1 t, Function.iterate_add_apply,
                  Function.iterate_one]
        _ = step prog M ((step prog M)^[t] ⟨base + 1, st.reg, st.mem, false⟩) := by rw [hstep1]
        _ = step prog M ⟨base + 1 + els.len, st'.reg, st'.mem, false⟩ := by rw [ihe prog _ hce]
        _ = ⟨base + (2 + els.len + thn.len), st'.reg, st'.mem, false⟩ := by
              rw [hstep2]; simp [Nat.add_assoc]
  | @whileLT_false l r body st hlt =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2)] ++ [.jump (base + 3 + body.len)]) ++
           (compile (base + 2) body ++ [.jump base])) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have h1 : prog[base + 1]? = some (.jump (base + 3 + body.len)) := by
        have h := codeAt_singleton (codeAt_append_right (codeAt_append_left hc'))
        simpa using h
      simp [Function.iterate_succ_apply, step, h0, h1, hlt, Stmt.len, Nat.add_assoc]
  | @whileLT_true l r body st1 st2 st3 t1 t2 hlt hb hw ihb ihw =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2)] ++ [.jump (base + 3 + body.len)]) ++
           (compile (base + 2) body ++ [.jump base])) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hcb : CodeAt prog (base + 2) (compile (base + 2) body) := by
        have h := codeAt_append_left (codeAt_append_right hc')
        simpa using h
      have hback : prog[base + 2 + body.len]? = some (.jump base) := by
        have h := codeAt_singleton (codeAt_append_right (codeAt_append_right hc'))
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h
        have heq : base + (1 + 1) + body.len = base + 2 + body.len := by omega
        rwa [heq] at h
      have hstep1 : step prog M ⟨base, st1.reg, st1.mem, false⟩ =
          ⟨base + 2, st1.reg, st1.mem, false⟩ := by
        simp [step, h0, hlt]
      have hstep2 : step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩ =
          ⟨base, st2.reg, st2.mem, false⟩ := by
        simp [step, hback]
      calc
        (step prog M)^[1 + t1 + 1 + t2] ⟨base, st1.reg, st1.mem, false⟩
            = (step prog M)^[t2] (step prog M ((step prog M)^[t1]
                (step prog M ⟨base, st1.reg, st1.mem, false⟩))) := by
              rw [Nat.add_comm (1 + t1 + 1) t2, Function.iterate_add_apply,
                  Function.iterate_succ_apply', Nat.add_comm 1 t1, Function.iterate_add_apply,
                  Function.iterate_one]
        _ = (step prog M)^[t2] (step prog M ((step prog M)^[t1] ⟨base + 2, st1.reg, st1.mem, false⟩)) := by
              rw [hstep1]
        _ = (step prog M)^[t2] (step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩) := by
              rw [ihb prog _ hcb]
        _ = (step prog M)^[t2] ⟨base, st2.reg, st2.mem, false⟩ := by rw [hstep2]
        _ = ⟨base + (3 + body.len), st3.reg, st3.mem, false⟩ := ihw prog base hc

theorem eval_program_halt {M : ℕ} {s : Stmt} {st0 st1 : State} {t : ℕ}
    (h : Eval M s st0 st1 t) :
    let prog := compile 0 s ++ [.halt]
    (step prog M)^[t + 1] ⟨0, st0.reg, st0.mem, false⟩ =
      ⟨s.len, st1.reg, st1.mem, true⟩ := by
  intro prog
  have hc : CodeAt prog 0 (compile 0 s) := codeAt_self _ _
  have hrun := eval_sound h prog 0 hc
  simp only [Nat.zero_add] at hrun
  have hhalt : prog[s.len]? = some .halt := by
    have hlen : (compile 0 s).length = s.len := compile_length 0 s
    rw [show prog = compile 0 s ++ [.halt] from rfl]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]
  rw [Function.iterate_succ_apply', hrun]
  simp [step, hhalt]

def Stmt.writesReg (r : ℕ) : Stmt → Bool
  | .nop => false
  | .instr (.const d _) => decide (d = r)
  | .instr (.calc _ d _ _) => decide (d = r)
  | .instr (.load d _) => decide (d = r)
  | .instr _ => false
  | .seq a b => a.writesReg r || b.writesReg r
  | .ifLT _ _ t e => t.writesReg r || e.writesReg r
  | .whileLT _ _ b => b.writesReg r

lemma Eval.reg_unchanged {M : ℕ} {s : Stmt} {st st' : State} {t r : ℕ}
    (h : Eval M s st st' t) (hr : s.writesReg r = false) : st'.reg r = st.reg r := by
  induction h with
  | nop _ => rfl
  | const dst _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | binop _ dst _ _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | load dst _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | store _ _ _ => rfl
  | seq _ _ iha ihb =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      rw [ihb hr.2, iha hr.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      exact iht hr.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      exact ihe hr.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesReg] at hr
      rw [ihw hr, ihb hr]

def Stmt.writesRegLt (bound : ℕ) : Stmt → Bool
  | .nop => false
  | .instr (.const d _) => decide (d < bound)
  | .instr (.calc _ d _ _) => decide (d < bound)
  | .instr (.load d _) => decide (d < bound)
  | .instr _ => false
  | .seq a b => a.writesRegLt bound || b.writesRegLt bound
  | .ifLT _ _ t e => t.writesRegLt bound || e.writesRegLt bound
  | .whileLT _ _ b => b.writesRegLt bound

lemma Eval.reg_unchanged_lt {M bound : ℕ} {s : Stmt} {st st' : State} {t r : ℕ}
    (h : Eval M s st st' t) (hs : s.writesRegLt bound = false) (hr : r < bound) :
    st'.reg r = st.reg r := by
  induction h with
  | nop _ => rfl
  | const dst _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | binop _ dst _ _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | load dst _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | store _ _ _ => rfl
  | seq _ _ iha ihb =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      rw [ihb hs.2, iha hs.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      exact iht hs.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      exact ihe hs.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesRegLt] at hs
      rw [ihw hs, ihb hs]

def Stmt.writesMem : Stmt → Bool
  | .nop => false
  | .instr (.store _ _) => true
  | .instr _ => false
  | .seq a b => a.writesMem || b.writesMem
  | .ifLT _ _ t e => t.writesMem || e.writesMem
  | .whileLT _ _ b => b.writesMem

lemma Eval.mem_unchanged {M : ℕ} {s : Stmt} {st st' : State} {t : ℕ}
    (h : Eval M s st st' t) (hm : s.writesMem = false) : st'.mem = st.mem := by
  induction h with
  | nop _ => rfl
  | const _ _ _ => rfl
  | binop _ _ _ _ _ => rfl
  | load _ _ _ => rfl
  | store _ _ _ => simp [Stmt.writesMem] at hm
  | seq _ _ iha ihb =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      rw [ihb hm.2, iha hm.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      exact iht hm.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      exact ihe hm.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesMem] at hm
      rw [ihw hm, ihb hm]

def stmts : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: rest => .seq s (stmts rest)

def sConst (dst val : ℕ) : Stmt := .instr (.const dst val)
def sAdd (dst l r : ℕ) : Stmt := .instr (.calc .add dst l r)
def sSub (dst l r : ℕ) : Stmt := .instr (.calc .sub dst l r)
def sMul (dst l r : ℕ) : Stmt := .instr (.calc .mul dst l r)
def sDiv (dst l r : ℕ) : Stmt := .instr (.calc .div dst l r)
def sRem (dst l r : ℕ) : Stmt := .instr (.calc .rem dst l r)
def sLoad (dst addr : ℕ) : Stmt := .instr (.load dst addr)
def sStore (addr src : ℕ) : Stmt := .instr (.store addr src)

def ifLE (l r : ℕ) (thn els : Stmt) : Stmt := .ifLT r l els thn

def whileInc (idx stop rOne : ℕ) (body : Stmt) : Stmt :=
  .whileLT idx stop (.seq body (sAdd idx idx rOne))

lemma eval_whileInc {M idx stop rOne : ℕ} {body : Stmt}
    (Inv : ℕ → State → Prop) (bound : ℕ → ℕ)
    (hidx_ne_stop : idx ≠ stop) (hidx_ne_one : idx ≠ rOne)
    (hi_le : ∀ {i st}, Inv i st → st.reg idx = i → st.reg rOne = 1 →
      i < st.reg stop → st.reg stop < M →
      ∃ st' t, Eval M body st st' t ∧ t ≤ bound i ∧
        st'.reg idx = i ∧ st'.reg stop = st.reg stop ∧ st'.reg rOne = 1 ∧
        Inv (i + 1) { st' with reg := Function.update st'.reg idx (i + 1) }) :
    ∀ {lo hi : ℕ} {st : State},
      lo ≤ hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' := by
  intro lo hi
  suffices ∀ d (lo : ℕ) (st : State),
      lo + d = hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' by
    intro st hle hhi hidx hstop hone hinv
    exact this (hi - lo) lo st (by omega) hhi hidx hstop hone hinv
  intro d
  induction d with
  | zero =>
      intro lo st heq hhi hidx hstop hone hinv
      subst heq
      refine ⟨st, 2, Eval.whileLT_false (by rw [hidx, hstop]; omega), by simp,
        hidx, hstop, hone, hinv⟩
  | succ d ih =>
      intro lo st heq hhi hidx hstop hone hinv
      have hlt : lo < st.reg stop := by rw [hstop]; omega
      obtain ⟨st1, t1, hb, ht1, hidx1, hstop1, hone1, hinv1⟩ :=
        hi_le hinv hidx hone hlt (by rw [hstop]; exact hhi)
      have hmod : (lo + 1) % M = lo + 1 := Nat.mod_eq_of_lt (by omega)
      have hinc : Eval M (sAdd idx idx rOne) st1
          { st1 with reg := Function.update st1.reg idx (lo + 1) } 1 := by
        have h := Eval.binop (M := M) .add idx idx rOne st1
        simp only [wordOp, hidx1, hone1, hmod] at h
        exact h
      set st2 : State := { st1 with reg := Function.update st1.reg idx (lo + 1) }
      have hidx2 : st2.reg idx = lo + 1 := by simp [st2]
      have hstop2 : st2.reg stop = hi := by
        simp [st2, Function.update_of_ne (Ne.symm hidx_ne_stop), hstop1, hstop]
      have hone2 : st2.reg rOne = 1 := by
        simp [st2, Function.update_of_ne (Ne.symm hidx_ne_one), hone1]
      obtain ⟨st3, t2, hw, ht2, hidx3, hstop3, hone3, hinv3⟩ :=
        ih (lo + 1) st2 (by omega) hhi hidx2 hstop2 hone2 hinv1
      have hsum : ∑ i ∈ Finset.Ico lo hi, (bound i + 3) =
          (bound lo + 3) + ∑ i ∈ Finset.Ico (lo + 1) hi, (bound i + 3) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      refine ⟨st3, 1 + (t1 + 1) + 1 + t2,
        Eval.whileLT_true (by rw [hidx, hstop]; omega) (Eval.seq hb hinc) hw, ?_,
        hidx3, hstop3, hone3, hinv3⟩
      omega

/-! ## Section 2: Pure Base-4 Subset Encoding and Canonical Signed Lift -/

def ofDigits (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => acc * 4 + d) 0

lemma ofDigits_foldl (ds : List ℕ) (acc : ℕ) :
    ds.foldl (fun a d => a * 4 + d) acc = acc * 4 ^ ds.length + ofDigits ds := by
  induction ds generalizing acc with
  | nil => simp [ofDigits]
  | cons d rest ih =>
      simp only [ofDigits, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (acc * 4 + d), ih d]
      ring

lemma ofDigits_append (ds1 ds2 : List ℕ) :
    ofDigits (ds1 ++ ds2) = ofDigits ds1 * 4 ^ ds2.length + ofDigits ds2 := by
  unfold ofDigits
  rw [List.foldl_append]
  exact ofDigits_foldl ds2 (ofDigits ds1)

lemma ofDigits_concat (ds : List ℕ) (d : ℕ) :
    ofDigits (ds ++ [d]) = ofDigits ds * 4 + d := by
  simp [ofDigits]

lemma ofDigits_lt (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ 3) :
    ofDigits ds < 4 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [ofDigits]
  | append_singleton xs d ih =>
      rw [ofDigits_concat, List.length_append, List.length_singleton, pow_succ]
      have hxs : ofDigits xs < 4 ^ xs.length := ih (fun x hx => h x (by simp [hx]))
      have hd : d ≤ 3 := h d (by simp)
      omega

lemma ofDigits_pos_of_nonempty {ds : List ℕ} (hne : ds ≠ [])
    (h1 : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 3) : 0 < ofDigits ds := by
  induction ds using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs d _ =>
      rw [ofDigits_concat]
      have hd := (h1 d (by simp)).1
      omega

lemma ofDigits_inj {ds1 ds2 : List ℕ}
    (h1 : ∀ d ∈ ds1, 1 ≤ d ∧ d ≤ 3) (h2 : ∀ d ∈ ds2, 1 ≤ d ∧ d ≤ 3)
    (heq : ofDigits ds1 = ofDigits ds2) : ds1 = ds2 := by
  induction ds1 using List.reverseRecOn generalizing ds2 with
  | nil =>
      cases ds2 with
      | nil => rfl
      | cons d rest =>
          exfalso
          have hpos := ofDigits_pos_of_nonempty (List.cons_ne_nil d rest) h2
          have h0 : ofDigits [] = 0 := rfl
          omega
  | append_singleton xs1 d1 ih =>
      induction ds2 using List.reverseRecOn with
      | nil =>
          exfalso
          have hpos := ofDigits_pos_of_nonempty (by simp) h1
          have h0 : ofDigits [] = 0 := rfl
          omega
      | append_singleton xs2 d2 _ =>
          rw [ofDigits_concat, ofDigits_concat] at heq
          have hd1 := h1 d1 (by simp)
          have hd2 := h2 d2 (by simp)
          have hd_eq : d1 = d2 := by omega
          have hxs_eq : ofDigits xs1 = ofDigits xs2 := by omega
          have hxs := ih (fun x hx => h1 x (by simp [hx]))
            (fun x hx => h2 x (by simp [hx])) hxs_eq
          simp [hxs, hd_eq]

def digitsOfNat (a : ℕ) : List ℕ :=
  if h : a = 0 then []
  else (a % 2 + 1) :: digitsOfNat (a / 2)
termination_by a
decreasing_by omega

lemma digitsOfNat_zero : digitsOfNat 0 = [] := by
  rw [digitsOfNat]; simp

lemma digitsOfNat_of_pos {a : ℕ} (ha : 0 < a) :
    digitsOfNat a = (a % 2 + 1) :: digitsOfNat (a / 2) := by
  rw [digitsOfNat]
  simp [Nat.ne_of_gt ha]

lemma digitsOfNat_mem {a d : ℕ} (hd : d ∈ digitsOfNat a) : d = 1 ∨ d = 2 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases ha : a = 0
      · subst ha; rw [digitsOfNat_zero] at hd; simp at hd
      · rw [digitsOfNat_of_pos (by omega)] at hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · omega
        · exact ih (a / 2) (by omega) hd'

lemma digitsOfNat_inj {a b : ℕ} (h : digitsOfNat a = digitsOfNat b) : a = b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
      by_cases ha : a = 0
      · subst ha
        rw [digitsOfNat_zero] at h
        by_contra hb
        rw [digitsOfNat_of_pos (a := b) (by omega)] at h
        simp at h
      · have hda := digitsOfNat_of_pos (a := a) (by omega)
        by_cases hb : b = 0
        · subst hb; rw [hda, digitsOfNat_zero] at h; simp at h
        · have hdb := digitsOfNat_of_pos (a := b) (by omega)
          rw [hda, hdb] at h
          injection h with hhead htail
          have hdiv : a / 2 = b / 2 := ih (a / 2) (by omega) htail
          omega

lemma four_pow_digitsOfNat_le {a : ℕ} (ha : 2 ≤ a) :
    4 ^ ((digitsOfNat a).length + 1) ≤ a ^ 6 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases h4 : a < 4
      · interval_cases a
        · rw [digitsOfNat_of_pos (a := 2) (by omega),
              digitsOfNat_of_pos (a := 1) (by omega), digitsOfNat_zero]
          norm_num
        · rw [digitsOfNat_of_pos (a := 3) (by omega),
              digitsOfNat_of_pos (a := 1) (by omega), digitsOfNat_zero]
          norm_num
      · have hhalf : 2 ≤ a / 2 := by omega
        have hrec := ih (a / 2) (by omega) hhalf
        rw [digitsOfNat_of_pos (a := a) (by omega), List.length_cons]
        have hmul : 4 ^ ((digitsOfNat (a / 2)).length + 1 + 1) =
            4 * 4 ^ ((digitsOfNat (a / 2)).length + 1) := by rw [pow_succ']
        rw [hmul]
        calc 4 * 4 ^ ((digitsOfNat (a / 2)).length + 1)
            ≤ 4 * (a / 2) ^ 6 := Nat.mul_le_mul_left 4 hrec
          _ ≤ 2 ^ 6 * (a / 2) ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (2 * (a / 2)) ^ 6 := by rw [mul_pow]
          _ ≤ a ^ 6 := Nat.pow_le_pow_left (by omega) 6

lemma two_pow_digitsOfNat_le {a : ℕ} (ha : 1 ≤ a) :
    2 ^ (digitsOfNat a).length ≤ 2 * a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases h2 : a < 2
      · have ha1 : a = 1 := by omega
        subst ha1
        rw [digitsOfNat_of_pos (a := 1) (by omega), digitsOfNat_zero]
        simp
      · rw [digitsOfNat_of_pos (a := a) (by omega), List.length_cons, pow_succ']
        have hrec := ih (a / 2) (by omega) (by omega)
        omega

lemma digitsOfNat_length_le_log2 {a : ℕ} (ha : 1 ≤ a) :
    (digitsOfNat a).length ≤ a.log2 + 1 := by
  by_contra hgt
  have h1 : a.log2 + 2 ≤ (digitsOfNat a).length := by omega
  have h2 : 2 ^ (a.log2 + 2) ≤ 2 ^ (digitsOfNat a).length := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ^ (digitsOfNat a).length ≤ 2 * a := two_pow_digitsOfNat_le ha
  have h4 : a < 2 ^ (a.log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self a.log2)
  have h5 : 2 ^ (a.log2 + 2) = 2 * 2 ^ (a.log2 + 1) := by rw [pow_succ']
  omega

def encElemStep (a val mul : ℕ) : ℕ × ℕ :=
  if h : a = 0 then (val, mul)
  else encElemStep (a / 2) (val * 4 + (a % 2 + 1)) (mul * 4)
termination_by a
decreasing_by omega

def encElem (a : ℕ) : ℕ × ℕ := encElemStep a 3 4

lemma ofDigits_cons (d : ℕ) (ds : List ℕ) :
    ofDigits (d :: ds) = d * 4 ^ ds.length + ofDigits ds := by
  unfold ofDigits
  rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact ofDigits_foldl ds d

lemma encElemStep_eq (a val mul : ℕ) :
    encElemStep a val mul =
      (val * 4 ^ (digitsOfNat a).length + ofDigits (digitsOfNat a),
       mul * 4 ^ (digitsOfNat a).length) := by
  induction a using Nat.strong_induction_on generalizing val mul with
  | h a ih =>
      by_cases ha : a = 0
      · subst ha
        rw [encElemStep, digitsOfNat_zero]
        simp [ofDigits]
      · rw [encElemStep]
        simp only [ha, ↓reduceDIte]
        rw [ih (a / 2) (by omega)]
        rw [digitsOfNat_of_pos (a := a) (by omega), List.length_cons, ofDigits_cons, pow_succ']
        ext <;> ring

lemma encElem_eq (a : ℕ) :
    encElem a = (ofDigits (3 :: digitsOfNat a), 4 ^ ((digitsOfNat a).length + 1)) := by
  unfold encElem
  rw [encElemStep_eq, ofDigits_cons, pow_succ']

def digitsOfList (L : List ℕ) : List ℕ :=
  L.flatMap (fun a => 3 :: digitsOfNat a)

def encList (L : List ℕ) : ℕ :=
  L.foldl (fun acc a => acc * (encElem a).2 + (encElem a).1) 0

lemma encList_foldl (L : List ℕ) (acc : ℕ) :
    L.foldl (fun x a => x * (encElem a).2 + (encElem a).1) acc =
      acc * 4 ^ (digitsOfList L).length + ofDigits (digitsOfList L) := by
  induction L generalizing acc with
  | nil => simp [digitsOfList, ofDigits]
  | cons a rest ih =>
      rw [List.foldl_cons, ih, encElem_eq]
      simp only [digitsOfList, List.flatMap_cons, List.length_append, List.length_cons]
      rw [ofDigits_append, pow_add]
      ring

lemma encList_eq_ofDigits (L : List ℕ) : encList L = ofDigits (digitsOfList L) := by
  unfold encList
  rw [encList_foldl]
  simp

lemma digitsOfList_mem {L : List ℕ} {d : ℕ} (hd : d ∈ digitsOfList L) : 1 ≤ d ∧ d ≤ 3 := by
  simp only [digitsOfList, List.mem_flatMap, List.mem_cons] at hd
  obtain ⟨a, _, rfl | ha⟩ := hd
  · omega
  · rcases digitsOfNat_mem ha with rfl | rfl <;> omega

lemma split_digitsOfNat_prefix {a b : ℕ} {r1 r2 : List ℕ}
    (hr1 : r1 = [] ∨ r1.head? = some 3) (hr2 : r2 = [] ∨ r2.head? = some 3)
    (heq : digitsOfNat a ++ r1 = digitsOfNat b ++ r2) :
    digitsOfNat a = digitsOfNat b ∧ r1 = r2 := by
  have hno3a : ∀ x ∈ digitsOfNat a, x ≠ 3 := fun x hx => by
    rcases digitsOfNat_mem hx with rfl | rfl <;> omega
  have hno3b : ∀ x ∈ digitsOfNat b, x ≠ 3 := fun x hx => by
    rcases digitsOfNat_mem hx with rfl | rfl <;> omega
  generalize hda : digitsOfNat a = da at heq hno3a
  generalize hdb : digitsOfNat b = db at heq hno3b
  clear hda hdb a b
  induction da generalizing db with
  | nil =>
      cases db with
      | nil => simpa using heq
      | cons y ys =>
          exfalso
          simp only [List.nil_append, List.cons_append] at heq
          rcases hr1 with rfl | hh
          · simp at heq
          · rw [heq] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            exact hno3b y (List.mem_cons_self ..) hh
  | cons x xs ih =>
      cases db with
      | nil =>
          exfalso
          simp only [List.cons_append, List.nil_append] at heq
          rcases hr2 with rfl | hh
          · simp at heq
          · rw [← heq] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            exact hno3a x (List.mem_cons_self ..) hh
      | cons y ys =>
          simp only [List.cons_append] at heq
          injection heq with hxy htail
          subst hxy
          have ⟨h1, h2⟩ := ih (fun z hz => hno3a z (List.mem_cons_of_mem _ hz))
            ys htail (fun z hz => hno3b z (List.mem_cons_of_mem _ hz))
          exact ⟨by rw [h1], h2⟩

lemma digitsOfList_head? (L : List ℕ) :
    digitsOfList L = [] ∨ (digitsOfList L).head? = some 3 := by
  cases L with
  | nil => left; rfl
  | cons a rest => right; simp [digitsOfList]

lemma digitsOfList_inj {L1 L2 : List ℕ} (h : digitsOfList L1 = digitsOfList L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
      cases L2 with
      | nil => rfl
      | cons b _ => simp [digitsOfList] at h
  | cons a r1 ih =>
      cases L2 with
      | nil => simp [digitsOfList] at h
      | cons b r2 =>
          simp only [digitsOfList, List.flatMap_cons, List.cons_append] at h
          injection h with _ htail
          have ⟨hd, hr⟩ := split_digitsOfNat_prefix (digitsOfList_head? r1) (digitsOfList_head? r2) htail
          rw [digitsOfNat_inj hd, ih hr]

lemma encList_inj {L1 L2 : List ℕ} (h : encList L1 = encList L2) : L1 = L2 := by
  rw [encList_eq_ofDigits, encList_eq_ofDigits] at h
  exact digitsOfList_inj (ofDigits_inj (fun _ hd => digitsOfList_mem hd)
    (fun _ hd => digitsOfList_mem hd) h)

lemma four_pow_digitsOfList_le {L : List ℕ} (h2 : ∀ g ∈ L, 2 ≤ g) :
    4 ^ (digitsOfList L).length ≤ L.prod ^ 6 := by
  induction L with
  | nil => simp [digitsOfList]
  | cons a rest ih =>
      simp only [digitsOfList, List.flatMap_cons, List.length_append, List.length_cons,
        List.prod_cons, pow_add, mul_pow]
      have ha : 4 ^ ((digitsOfNat a).length + 1) ≤ a ^ 6 :=
        four_pow_digitsOfNat_le (h2 a (List.mem_cons_self ..))
      have hr : 4 ^ (digitsOfList rest).length ≤ rest.prod ^ 6 :=
        ih (fun g hg => h2 g (List.mem_cons_of_mem _ hg))
      exact Nat.mul_le_mul ha hr

lemma encList_lt {L : List ℕ} (h2 : ∀ g ∈ L, 2 ≤ g) : encList L < L.prod ^ 6 := by
  rw [encList_eq_ofDigits]
  exact lt_of_lt_of_le (ofDigits_lt _ (fun _ hd => (digitsOfList_mem hd).2))
    (four_pow_digitsOfList_le h2)

/-! ### Sorted-list uniqueness and bitmask subsets -/

lemma eq_of_pairwise_lt {L1 L2 : List ℕ}
    (h1 : L1.Pairwise (· < ·)) (h2 : L2.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
      cases L2 with
      | nil => rfl
      | cons b _ =>
          exfalso
          exact (List.not_mem_nil (a := b)) ((hmem b).mpr (List.mem_cons_self ..))
  | cons a t1 ih =>
      cases L2 with
      | nil =>
          exfalso
          exact (List.not_mem_nil (a := a)) ((hmem a).mp (List.mem_cons_self ..))
      | cons b t2 =>
          rw [List.pairwise_cons] at h1 h2
          have ha : a ∈ b :: t2 := (hmem a).mp (List.mem_cons_self ..)
          have hb : b ∈ a :: t1 := (hmem b).mpr (List.mem_cons_self ..)
          have hab : a = b := by
            rcases List.mem_cons.mp ha with rfl | ha'
            · rfl
            · rcases List.mem_cons.mp hb with rfl | hb'
              · rfl
              · have := h2.1 a ha'
                have := h1.1 b hb'
                omega
          subst hab
          congr 1
          apply ih h1.2 h2.2
          intro x
          constructor
          · intro hx
            have hx' : x ∈ a :: t2 := (hmem x).mp (List.mem_cons_of_mem _ hx)
            rcases List.mem_cons.mp hx' with rfl | hx''
            · exact absurd (h1.1 x hx) (lt_irrefl _)
            · exact hx''
          · intro hx
            have hx' : x ∈ a :: t1 := (hmem x).mpr (List.mem_cons_of_mem _ hx)
            rcases List.mem_cons.mp hx' with rfl | hx''
            · exact absurd (h2.1 x hx) (lt_irrefl _)
            · exact hx''

lemma finset_sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  exact List.Pairwise.imp_of_mem (fun {a b} _ _ h => lt_of_le_of_ne h.1 h.2)
    (hle.and hnd)

lemma eq_finset_sort_of_pairwise_lt {L : List ℕ} {s : Finset ℕ}
    (hp : L.Pairwise (· < ·)) (hm : ∀ x, x ∈ L ↔ x ∈ s) :
    L = s.sort (· ≤ ·) :=
  eq_of_pairwise_lt hp (finset_sort_pairwise_lt s)
    (fun x => (hm x).trans (Finset.mem_sort (· ≤ ·)).symm)

def maskSublist : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, m =>
      if m % 2 = 1 then a :: maskSublist rest (m / 2)
      else maskSublist rest (m / 2)

lemma maskSublist_sublist (L : List ℕ) (m : ℕ) : (maskSublist L m).Sublist L := by
  induction L generalizing m with
  | nil => simp [maskSublist]
  | cons a rest ih =>
      simp only [maskSublist]
      split_ifs
      · exact List.Sublist.cons_cons a (ih (m / 2))
      · exact List.Sublist.cons a (ih (m / 2))

lemma maskSublist_toFinset_subset (L : List ℕ) (m : ℕ) :
    (maskSublist L m).toFinset ⊆ L.toFinset := by
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact (maskSublist_sublist L m).subset hx

lemma maskSublist_pairwise_lt {L : List ℕ} (h : L.Pairwise (· < ·)) (m : ℕ) :
    (maskSublist L m).Pairwise (· < ·) :=
  h.sublist (maskSublist_sublist L m)

lemma maskSublist_eq_sort {L : List ℕ} (h : L.Pairwise (· < ·)) (m : ℕ) :
    maskSublist L m = (maskSublist L m).toFinset.sort (· ≤ ·) :=
  eq_finset_sort_of_pairwise_lt (maskSublist_pairwise_lt h m) (fun _ => List.mem_toFinset.symm)

lemma maskSublist_length_eq_card {L : List ℕ} (h : L.Pairwise (· < ·)) (m : ℕ) :
    (maskSublist L m).length = (maskSublist L m).toFinset.card :=
  (List.toFinset_card_of_nodup (maskSublist_pairwise_lt h m).nodup).symm

lemma exists_mask_of_subset {L : List ℕ} (h : L.Pairwise (· < ·)) {A : Finset ℕ}
    (hA : A ⊆ L.toFinset) :
    ∃ m < 2 ^ L.length, (maskSublist L m).toFinset = A := by
  induction L generalizing A with
  | nil =>
      have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
      refine ⟨0, by simp, by simp [maskSublist, hAe]⟩
  | cons a rest ih =>
      rw [List.pairwise_cons] at h
      have hA' : A.erase a ⊆ rest.toFinset := by
        intro x hx
        have ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
        have hxL := List.mem_toFinset.mp (hA hxA)
        rcases List.mem_cons.mp hxL with rfl | hxr
        · exact absurd rfl hne
        · exact List.mem_toFinset.mpr hxr
      obtain ⟨m', hm', heq⟩ := ih h.2 hA'
      by_cases ha : a ∈ A
      · refine ⟨2 * m' + 1, by simp only [List.length_cons, pow_succ']; omega, ?_⟩
        simp only [maskSublist, show (2 * m' + 1) % 2 = 1 by omega, ↓reduceIte,
          show (2 * m' + 1) / 2 = m' by omega, List.toFinset_cons, heq]
        exact Finset.insert_erase ha
      · refine ⟨2 * m', by simp only [List.length_cons, pow_succ']; omega, ?_⟩
        simp only [maskSublist, show (2 * m') % 2 ≠ 1 by omega, ↓reduceIte,
          show (2 * m') / 2 = m' by omega, heq]
        exact Finset.erase_eq_of_notMem ha

/-! ### Canonical vertex keys, labels, and lifted edge list -/

def vKey (n : ℕ) (v : Fin n × Finset ℕ) : ℕ :=
  (encList (v.2.sort (· ≤ ·)) * n + v.1.val) * 2 + v.2.card % 2

lemma vKey_inj (n : ℕ) {v1 v2 : Fin n × Finset ℕ} (h : vKey n v1 = vKey n v2) :
    v1 = v2 := by
  unfold vKey at h
  have h1 : encList (v1.2.sort (· ≤ ·)) * n + v1.1.val =
      encList (v2.2.sort (· ≤ ·)) * n + v2.1.val := by omega
  have hi1 : v1.1.val < n := v1.1.isLt
  have hi2 : v2.1.val < n := v2.1.isLt
  have hmod : (encList (v1.2.sort (· ≤ ·)) * n + v1.1.val) % n =
      (encList (v2.2.sort (· ≤ ·)) * n + v2.1.val) % n := congrArg (· % n) h1
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
  have hfst : v1.1 = v2.1 := Fin.ext hmod
  have hdiv : encList (v1.2.sort (· ≤ ·)) = encList (v2.2.sort (· ≤ ·)) := by
    have hn : 0 < n := Nat.zero_lt_of_lt hi1
    nlinarith
  have hsort : v1.2.sort (· ≤ ·) = v2.2.sort (· ≤ ·) := encList_inj hdiv
  have hsnd : v1.2 = v2.2 := by
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort, Finset.mem_sort (r := (· ≤ ·))]
  exact Prod.ext hfst hsnd

def liftV (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : Finset (Fin n × Finset ℕ) :=
  Finset.univ.biUnion (fun i : Fin n =>
    Finset.univ.biUnion (fun j : Fin n =>
      match F i j with
      | none => ∅
      | some L => L.toFinset.powerset.image (fun A => (i, A))))

lemma mem_liftV {n : ℕ} {F : Fin n → Fin n → Option (List ℕ)} {i : Fin n} {A : Finset ℕ} :
    (i, A) ∈ liftV n F ↔ ∃ j L, F i j = some L ∧ A ⊆ L.toFinset := by
  simp only [liftV, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', j, hmem⟩
    cases hF : F i' j with
    | none => rw [hF] at hmem; simp at hmem
    | some L =>
        rw [hF] at hmem
        obtain ⟨A', hA', hpair⟩ := Finset.mem_image.mp hmem
        injection hpair with hi hA
        subst hi; subst hA
        exact ⟨j, L, hF, Finset.mem_powerset.mp hA'⟩
  · rintro ⟨j, L, hF, hA⟩
    refine ⟨i, j, ?_⟩
    rw [hF]
    exact Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hA, rfl⟩

def uniqVList (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : List ℕ :=
  ((liftV n F).image (vKey n)).sort (· ≤ ·)

lemma uniqVList_length (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    (uniqVList n F).length = (liftV n F).card := by
  unfold uniqVList
  rw [Finset.length_sort]
  exact Finset.card_image_of_injective _ (fun _ _ h => vKey_inj n h)

def liftLbl (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (v : Fin n × Finset ℕ) : ℕ :=
  2 * (uniqVList n F).idxOf (vKey n v) + v.2.card % 2

lemma liftLbl_spec (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    (∀ v1 ∈ liftV n F, ∀ v2 ∈ liftV n F, liftLbl n F v1 = liftLbl n F v2 → v1 = v2) ∧
    (∀ v ∈ liftV n F, liftLbl n F v % 2 = v.2.card % 2 ∧ liftLbl n F v < 2 * (liftV n F).card) := by
  have hmem : ∀ v ∈ liftV n F, vKey n v ∈ uniqVList n F := fun v hv => by
    unfold uniqVList
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  constructor
  · intro v1 hv1 v2 hv2 heq
    unfold liftLbl at heq
    have hidx : (uniqVList n F).idxOf (vKey n v1) = (uniqVList n F).idxOf (vKey n v2) := by omega
    have h1 := List.idxOf_lt_length_iff.mpr (hmem v1 hv1)
    have h2 := List.idxOf_lt_length_iff.mpr (hmem v2 hv2)
    have hg1 : (uniqVList n F)[(uniqVList n F).idxOf (vKey n v1)] = vKey n v1 :=
      List.getElem_idxOf h1
    have hg2 : (uniqVList n F)[(uniqVList n F).idxOf (vKey n v2)] = vKey n v2 :=
      List.getElem_idxOf h2
    have hkeq : vKey n v1 = vKey n v2 := by rw [← hg1, ← hg2]; simp [hidx]
    exact vKey_inj n hkeq
  · intro v hv
    unfold liftLbl
    have hlt : (uniqVList n F).idxOf (vKey n v) < (liftV n F).card := by
      rw [← uniqVList_length]
      exact List.idxOf_lt_length_iff.mpr (hmem v hv)
    omega

def edgeBase (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : ℕ :=
  2 * (liftV n F).card

def liftEFinset (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : Finset (ℕ × ℕ) :=
  (Finset.univ.biUnion (fun i : Fin n =>
    Finset.univ.biUnion (fun j : Fin n =>
      match F i j with
      | none => ∅
      | some L =>
        (L.toFinset.powerset ×ˢ L.toFinset.powerset).image
          (fun p => (liftLbl n F (i, p.1), liftLbl n F (j, p.2)))))).filter (fun e => e.1 < e.2)

lemma mem_liftEFinset {n : ℕ} {F : Fin n → Fin n → Option (List ℕ)} {u v : ℕ} :
    (u, v) ∈ liftEFinset n F ↔ u < v ∧
      ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
        liftLbl n F (i, A) = u ∧ liftLbl n F (j, B) = v := by
  simp only [liftEFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j, hmem⟩, hlt⟩
    cases hF : F i j with
    | none => rw [hF] at hmem; simp at hmem
    | some L =>
        rw [hF] at hmem
        obtain ⟨⟨A, B⟩, hAB, hpair⟩ := Finset.mem_image.mp hmem
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
        injection hpair with hu hv
        exact ⟨hlt, i, j, L, A, B, hF, Finset.mem_powerset.mp hA, Finset.mem_powerset.mp hB, hu, hv⟩
  · rintro ⟨hlt, i, j, L, A, B, hF, hA, hB, hu, hv⟩
    refine ⟨⟨i, j, ?_⟩, hlt⟩
    rw [hF]
    exact Finset.mem_image.mpr ⟨(A, B),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA, Finset.mem_powerset.mpr hB⟩,
      Prod.ext hu hv⟩

lemma liftEFinset_lt_edgeBase {n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i) {e : ℕ × ℕ} (he : e ∈ liftEFinset n F) :
    e.1 < edgeBase n F ∧ e.2 < edgeBase n F := by
  rcases e with ⟨u, v⟩
  obtain ⟨_, i, j, L, A, B, hF, hA, hB, rfl, rfl⟩ := mem_liftEFinset.mp he
  have hv1 : (i, A) ∈ liftV n F := mem_liftV.mpr ⟨j, L, hF, hA⟩
  have hv2 : (j, B) ∈ liftV n F := mem_liftV.mpr ⟨i, L, by rwa [hsym], hB⟩
  exact ⟨((liftLbl_spec n F).2 _ hv1).2, ((liftLbl_spec n F).2 _ hv2).2⟩

def uniqEList (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : List ℕ :=
  ((liftEFinset n F).image (fun e => e.1 * edgeBase n F + e.2)).sort (· ≤ ·)

def lift (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : List (ℕ × ℕ) :=
  let B := edgeBase n F
  (uniqEList n F).map (fun code => (code / B, code % B))

lemma lift_spec (n : ℕ) (F : Fin n → Fin n → Option (List ℕ))
    (hsym : ∀ i j, F i j = F j i) :
    (lift n F).Nodup ∧ (∀ e ∈ lift n F, e.1 < e.2) ∧
    (∀ u v, (u, v) ∈ lift n F ↔ u < v ∧
      ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
        liftLbl n F (i, A) = u ∧ liftLbl n F (j, B) = v) := by
  set B := edgeBase n F
  have hdec : ∀ e ∈ liftEFinset n F,
      ((e.1 * B + e.2) / B, (e.1 * B + e.2) % B) = e := by
    intro e he
    have ⟨_, h2⟩ := liftEFinset_lt_edgeBase hsym he
    have hBpos : 0 < B := Nat.zero_lt_of_lt h2
    ext
    · rw [mul_comm e.1 B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h2, Nat.add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
  have hmem_lift : ∀ e : ℕ × ℕ, e ∈ lift n F ↔ e ∈ liftEFinset n F := by
    intro e
    simp only [lift, List.mem_map, uniqEList, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨code, ⟨e', he', rfl⟩, hpair⟩
      have := hdec e' he'
      rw [hpair] at this
      rwa [this]
    · intro he
      exact ⟨e.1 * B + e.2, ⟨e, he, rfl⟩, hdec e he⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold lift
    apply List.Nodup.map_on
    · intro c1 hc1 c2 hc2 heq
      simp only [uniqEList, Finset.mem_sort, Finset.mem_image] at hc1 hc2
      obtain ⟨e1, he1, rfl⟩ := hc1
      obtain ⟨e2, he2, rfl⟩ := hc2
      rw [hdec e1 he1, hdec e2 he2] at heq
      rw [heq]
    · exact Finset.sort_nodup _ (· ≤ ·)
  · intro e he
    have he' := (hmem_lift e).mp he
    exact (mem_liftEFinset.mp he').1
  · intro u v
    rw [hmem_lift (u, v), mem_liftEFinset]

/-! ### Flat input encoding indexing helpers -/

def cellEnc (o : Option (List ℕ)) : List ℕ :=
  match o with
  | none => [0]
  | some L => (L.length + 1) :: L

def rowEnc (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) : List ℕ :=
  (List.finRange n).flatMap (fun j => cellEnc (F i j))

def matEnc (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : List ℕ :=
  n :: (List.finRange n).flatMap (rowEnc n F)

def rowPrefLen (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  (((List.finRange n).take j).flatMap (fun j' => cellEnc (F i j'))).length

def matPrefLen (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : ℕ) : ℕ :=
  1 + (((List.finRange n).take i).flatMap (rowEnc n F)).length

def cellPtr (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  matPrefLen n F i.val + rowPrefLen n F i j

lemma list_take_succ_finRange {n k : ℕ} (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange n).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hlen]
  simp

lemma matPrefLen_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matPrefLen n F 0 = 1 := by
  simp [matPrefLen]

lemma rowPrefLen_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowPrefLen n F i 0 = 0 := by
  simp [rowPrefLen]

lemma rowPrefLen_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n)
    {j : ℕ} (hj : j < n) :
    rowPrefLen n F i (j + 1) = rowPrefLen n F i j + (cellEnc (F i ⟨j, hj⟩)).length := by
  simp only [rowPrefLen, list_take_succ_finRange hj, List.flatMap_append, List.flatMap_singleton,
    List.length_append]

lemma rowPrefLen_end (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowPrefLen n F i n = (rowEnc n F i).length := by
  unfold rowPrefLen rowEnc
  rw [List.take_of_length_le (by simp)]

lemma matPrefLen_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) {i : ℕ} (hi : i < n) :
    matPrefLen n F (i + 1) = matPrefLen n F i + (rowEnc n F ⟨i, hi⟩).length := by
  simp only [matPrefLen, list_take_succ_finRange hi, List.flatMap_append, List.flatMap_singleton,
    List.length_append]
  omega

lemma matPrefLen_end (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matPrefLen n F n = (matEnc n F).length := by
  unfold matPrefLen matEnc
  rw [List.take_of_length_le (by simp), List.length_cons]
  omega

lemma matEnc_getD_cell {n : ℕ} (F : Fin n → Fin n → Option (List ℕ))
    (i : Fin n) (j : Fin n) {t : ℕ} (ht : t < (cellEnc (F i j)).length) :
    (matEnc n F).getD (cellPtr n F i j.val + t) 0 = (cellEnc (F i j))[t] := by
  have hrow_split : List.finRange n =
      (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
    have := (List.take_append_drop (i.val + 1) (List.finRange n)).symm
    rw [list_take_succ_finRange i.isLt] at this
    exact this
  have hcol_split : List.finRange n =
      (List.finRange n).take j.val ++ [j] ++ (List.finRange n).drop (j.val + 1) := by
    have := (List.take_append_drop (j.val + 1) (List.finRange n)).symm
    rw [list_take_succ_finRange j.isLt] at this
    exact this
  have hmat : matEnc n F =
      (n :: ((List.finRange n).take i.val).flatMap (rowEnc n F) ++
        ((List.finRange n).take j.val).flatMap (fun j' => cellEnc (F i j'))) ++
      cellEnc (F i j) ++
      (((List.finRange n).drop (j.val + 1)).flatMap (fun j' => cellEnc (F i j')) ++
        ((List.finRange n).drop (i.val + 1)).flatMap (rowEnc n F)) := by
    unfold matEnc
    conv_lhs => rw [hrow_split]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    unfold rowEnc
    conv_lhs =>
      arg 2; arg 1; arg 2
      rw [hcol_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    simp [List.append_assoc]
  set pref := n :: ((List.finRange n).take i.val).flatMap (rowEnc n F) ++
      ((List.finRange n).take j.val).flatMap (fun j' => cellEnc (F i j'))
  have hpref_len : pref.length = cellPtr n F i j.val := by
    simp only [pref, List.length_cons, List.length_append, cellPtr, matPrefLen, rowPrefLen]
    omega
  rw [hmat, List.append_assoc]
  rw [List.getD_eq_getElem?_getD]
  rw [← hpref_len, List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  rfl

lemma matEnc_getD_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    (matEnc n F).getD 0 0 = n := by
  simp [matEnc]

lemma matEnc_getD_none {n : ℕ} (F : Fin n → Fin n → Option (List ℕ))
    (i j : Fin n) (hF : F i j = none) :
    (matEnc n F).getD (cellPtr n F i j.val) 0 = 0 := by
  have h := matEnc_getD_cell F i j (t := 0) (by simp [cellEnc, hF])
  simpa [cellEnc, hF] using h

lemma matEnc_getD_some_head {n : ℕ} (F : Fin n → Fin n → Option (List ℕ))
    (i j : Fin n) {L : List ℕ} (hF : F i j = some L) :
    (matEnc n F).getD (cellPtr n F i j.val) 0 = L.length + 1 := by
  have h := matEnc_getD_cell F i j (t := 0) (by simp [cellEnc, hF])
  simpa [cellEnc, hF] using h

lemma matEnc_getD_some_elem {n : ℕ} (F : Fin n → Fin n → Option (List ℕ))
    (i j : Fin n) {L : List ℕ} (hF : F i j = some L) {t : ℕ} (ht : t < L.length) :
    (matEnc n F).getD (cellPtr n F i j.val + 1 + t) 0 = L[t] := by
  have h := matEnc_getD_cell F i j (t := t + 1) (by simp [cellEnc, hF]; omega)
  have hidx : cellPtr n F i j.val + (t + 1) = cellPtr n F i j.val + 1 + t := by omega
  rw [hidx] at h
  simpa [cellEnc, hF] using h

/-! ## Section 3: Register Layout and Verified Word-RAM Subroutines -/

abbrev R_OUT : ℕ := 0
abbrev R_ZERO : ℕ := 1
abbrev R_ONE : ℕ := 2
abbrev R_TWO : ℕ := 3
abbrev R_THREE : ℕ := 4
abbrev R_FOUR : ℕ := 5
abbrev R_N : ℕ := 6
abbrev R_ENC_END : ℕ := 7
abbrev R_MAX_K : ℕ := 8
abbrev R_MAX_2K : ℕ := 9
abbrev R_TOT_RAWV : ℕ := 10
abbrev R_TOT_RAWE : ℕ := 11
abbrev R_BUF_BASE : ℕ := 12
abbrev R_VAL_BASE : ℕ := 13
abbrev R_MUL_BASE : ℕ := 14
abbrev R_LBLI_BASE : ℕ := 15
abbrev R_LBLJ_BASE : ℕ := 16
abbrev R_RAWV_BASE : ℕ := 17
abbrev R_TMPV_BASE : ℕ := 18
abbrev R_UNIQV_BASE : ℕ := 19
abbrev R_RAWE_BASE : ℕ := 20
abbrev R_TMPE_BASE : ℕ := 21
abbrev R_UNIQE_BASE : ℕ := 22
abbrev R_OUT_BASE : ℕ := 23
abbrev R_NUM_V : ℕ := 24
abbrev R_EDGE_B : ℕ := 25
abbrev R_NUM_RAWE : ℕ := 26
abbrev R_NUM_E : ℕ := 27

abbrev R_I : ℕ := 30
abbrev R_J : ℕ := 31
abbrev R_PTR : ℕ := 32
abbrev R_LEN1 : ℕ := 33
abbrev R_K : ℕ := 34
abbrev R_TWOK : ℕ := 35
abbrev R_MASK : ℕ := 36
abbrev R_MASKB : ℕ := 37
abbrev R_WPOS : ℕ := 38
abbrev R_CODE : ℕ := 39
abbrev R_PAR : ℕ := 40
abbrev R_UKEY : ℕ := 41
abbrev R_U : ℕ := 42
abbrev R_V : ℕ := 43
abbrev R_TMP : ℕ := 44

abbrev R_S0 : ℕ := 50
abbrev R_S1 : ℕ := 51
abbrev R_S2 : ℕ := 52
abbrev R_S3 : ℕ := 53
abbrev R_S4 : ℕ := 54
abbrev R_S5 : ℕ := 55
abbrev R_S6 : ℕ := 56
abbrev R_S7 : ℕ := 57
abbrev R_S8 : ℕ := 58
abbrev R_S9 : ℕ := 59
abbrev R_S10 : ℕ := 60
abbrev R_S11 : ℕ := 61

/-! ### Helper: strict sorted array equals Finset.sort -/

lemma sorted_strict_array_eq_finset_sort {mem : ℕ → ℕ} {base m : ℕ} {S : Finset ℕ}
    (hstrict : ∀ a b, a < b → b < m → mem (base + a) < mem (base + b))
    (hmem : ∀ x, (∃ a < m, mem (base + a) = x) ↔ x ∈ S) :
    m = S.card ∧ ∀ t (ht : t < (S.sort (· ≤ ·)).length),
      mem (base + t) = (S.sort (· ≤ ·))[t] := by
  let L : List ℕ := List.ofFn (fun i : Fin m => mem (base + i.val))
  have hlen : L.length = m := List.length_ofFn
  have hget : ∀ t (ht : t < m), L[t]'(by omega) = mem (base + t) := fun t ht => by
    simp [L]
  have hp : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hlen] at hi hj
    rw [hget i hi, hget j hj]
    exact hstrict i j hij hj
  have hLm : ∀ x, x ∈ L ↔ x ∈ S := by
    intro x
    rw [← hmem x, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hlen] at hi
      exact ⟨i, hi, (hget i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, hget i hi⟩
  have heq : L = S.sort (· ≤ ·) := eq_finset_sort_of_pairwise_lt hp hLm
  refine ⟨?_, ?_⟩
  · rw [← Finset.length_sort (r := (· ≤ ·)), ← heq, hlen]
  · intro t ht
    have htm : t < m := by rw [← hlen, heq]; exact ht
    have := hget t htm
    rw [← this]
    simp [heq]

/-! ### Subroutine 1: `pow2Stmt` -/

def pow2Stmt (kReg outReg : ℕ) : Stmt :=
  stmts [
    sConst outReg 1,
    sConst R_S0 0,
    whileInc R_S0 kReg R_ONE (sAdd outReg outReg outReg)
  ]

lemma eval_pow2Stmt {M kReg outReg k : ℕ} {st : State}
    (hk_ne_s0 : kReg ≠ R_S0) (hout_ne_s0 : outReg ≠ R_S0)
    (hout_ne_k : outReg ≠ kReg) (hout_ne_one : outReg ≠ R_ONE)
    (hone : st.reg R_ONE = 1) (hk : st.reg kReg = k) (hM : 2 ^ k < M) :
    ∃ st' t, Eval M (pow2Stmt kReg outReg) st st' t ∧
      t ≤ 4 * k + 4 ∧ st'.mem = st.mem ∧
      (∀ r, r ≠ outReg → r ≠ R_S0 → st'.reg r = st.reg r) ∧
      st'.reg outReg = 2 ^ k := by
  have hkM : k < M := lt_trans Nat.lt_two_pow_self hM
  have h1M : 1 < M := lt_of_le_of_lt (Nat.one_le_pow k 2 (by omega)) hM
  have h0M : 0 < M := by omega
  have he1 := Eval.const (M := M) outReg 1 st
  set st1 : State := { st with reg := Function.update st.reg outReg (1 % M) }
  have he2 := Eval.const (M := M) R_S0 0 st1
  set st2 : State := { st1 with reg := Function.update st1.reg R_S0 (0 % M) }
  have hinv0 : st2.reg outReg = 2 ^ 0 ∧ st2.mem = st.mem ∧
      (∀ r, r ≠ outReg → r ≠ R_S0 → st2.reg r = st.reg r) := by
    refine ⟨?_, rfl, ?_⟩
    · simp [st2, st1, Function.update_of_ne hout_ne_s0, Nat.mod_eq_of_lt h1M]
    · intro r hro hrs
      simp [st2, st1, Function.update_of_ne hrs, Function.update_of_ne hro]
  have hloop := eval_whileInc (M := M) (idx := R_S0) (stop := kReg) (rOne := R_ONE)
    (body := sAdd outReg outReg outReg)
    (Inv := fun i s => s.reg outReg = 2 ^ i ∧ s.mem = st.mem ∧
      (∀ r, r ≠ outReg → r ≠ R_S0 → s.reg r = st.reg r))
    (bound := fun _ => 1)
    (Ne.symm hk_ne_s0) (by decide)
    (by
      intro i s ⟨hout, hmem, hreg⟩ hidx hone' hlt hstop
      have hi : i < k := by
        have hk' : s.reg kReg = k := by rw [hreg kReg (Ne.symm hout_ne_k) hk_ne_s0, hk]
        omega
      have hpow : 2 ^ i + 2 ^ i < M := by
        have : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at this
        omega
      have hstep := Eval.binop (M := M) .add outReg outReg outReg s
      refine ⟨_, 1, hstep, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_of_ne (Ne.symm hout_ne_s0), hidx]
      · simp [Function.update_of_ne (Ne.symm hout_ne_k)]
      · simp [Function.update_of_ne (Ne.symm hout_ne_one), hone']
      · refine ⟨?_, hmem, ?_⟩
        · simp [Function.update_of_ne hout_ne_s0, wordOp, hout, Nat.mod_eq_of_lt hpow, pow_succ']
          omega
        · intro r hro hrs
          simp [Function.update_of_ne hrs, Function.update_of_ne hro, hreg r hro hrs])
    (lo := 0) (hi := k) (st := st2) (Nat.zero_le k) hkM
    (by simp [st2, Nat.mod_eq_of_lt h0M])
    (by simp [st2, st1, Function.update_of_ne hk_ne_s0, Function.update_of_ne (Ne.symm hout_ne_k), hk])
    (by simp [st2, st1, Function.update_of_ne (by decide : R_ONE ≠ R_S0),
          Function.update_of_ne (Ne.symm hout_ne_one), hone])
    hinv0
  obtain ⟨st3, t3, he3, ht3, _, _, _, hout3, hmem3, hreg3⟩ := hloop
  refine ⟨st3, 1 + (1 + t3), Eval.seq he1 (Eval.seq he2 he3), ?_, hmem3, hreg3, hout3⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht3
  omega

/-! ### Subroutine 2: `sortBufStmt` (copy + bubble sort) -/

def copyBufStmt : Stmt :=
  stmts [
    sConst R_S0 0,
    whileInc R_S0 R_K R_ONE (stmts [
      sAdd R_S1 R_PTR R_S0,
      sLoad R_S2 R_S1,
      sAdd R_S3 R_BUF_BASE R_S0,
      sStore R_S3 R_S2
    ])
  ]

def bubbleBufStmt : Stmt :=
  .ifLT R_ONE R_K (stmts [
    sSub R_S4 R_K R_ONE,
    sConst R_S0 0,
    whileInc R_S0 R_K R_ONE (stmts [
      sConst R_S1 0,
      whileInc R_S1 R_S4 R_ONE (stmts [
        sAdd R_S2 R_BUF_BASE R_S1,
        sAdd R_S3 R_S2 R_ONE,
        sLoad R_S5 R_S2,
        sLoad R_S6 R_S3,
        .ifLT R_S6 R_S5 (stmts [
          sStore R_S2 R_S6,
          sStore R_S3 R_S5
        ]) .nop
      ])
    ])
  ]) .nop

def sortBufStmt : Stmt := .seq copyBufStmt bubbleBufStmt

lemma copyBufStmt_writesRegLt : copyBufStmt.writesRegLt 50 = false := rfl
lemma bubbleBufStmt_writesRegLt : bubbleBufStmt.writesRegLt 50 = false := rfl
lemma sortBufStmt_writesRegLt : sortBufStmt.writesRegLt 50 = false := rfl

lemma eval_copyBufStmt {M ptr bufBase k : ℕ} {L : List ℕ} {st : State}
    (hone : st.reg R_ONE = 1) (hptr : st.reg R_PTR = ptr)
    (hk : st.reg R_K = k) (hbuf : st.reg R_BUF_BASE = bufBase)
    (hlen : L.length = k)
    (hsrc : ∀ t (ht : t < k), st.mem (ptr + t) = L[t]'(by omega))
    (hdisj : ptr + k ≤ bufBase) (hM : bufBase + k < M) :
    ∃ st' t, Eval M copyBufStmt st st' t ∧
      t ≤ 7 * k + 3 ∧
      (∀ r < 50, st'.reg r = st.reg r) ∧
      (∀ a, a < bufBase ∨ bufBase + k ≤ a → st'.mem a = st.mem a) ∧
      (∀ t (ht : t < k), st'.mem (bufBase + t) = L[t]'(by omega)) := by
  have hkM : k < M := by omega
  have h0M : 0 < M := by omega
  have he0 := Eval.const (M := M) R_S0 0 st
  set st0 : State := { st with reg := Function.update st.reg R_S0 (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R_S0) (stop := R_K) (rOne := R_ONE)
    (body := stmts [
      sAdd R_S1 R_PTR R_S0,
      sLoad R_S2 R_S1,
      sAdd R_S3 R_BUF_BASE R_S0,
      sStore R_S3 R_S2
    ])
    (Inv := fun i s =>
      (∀ r < 50, s.reg r = st.reg r) ∧
      (∀ a, a < bufBase ∨ bufBase + k ≤ a → s.mem a = st.mem a) ∧
      (∀ t (ht : t < i) (htk : t < k), s.mem (bufBase + t) = L[t]'(by omega)))
    (bound := fun _ => 4)
    (by decide) (by decide)
    (by
      intro i s ⟨hreg, hframe, hdone⟩ hi0 hone' hlt hstop
      have hik : i < k := by rw [hreg R_K (by decide), hk] at hlt; exact hlt
      have hs_ptr : s.reg R_PTR = ptr := by rw [hreg R_PTR (by decide), hptr]
      have hs_buf : s.reg R_BUF_BASE = bufBase := by rw [hreg R_BUF_BASE (by decide), hbuf]
      have h1 := Eval.binop (M := M) .add R_S1 R_PTR R_S0 s
      set s1 : State := { s with reg := Function.update s.reg R_S1 (wordOp M .add (s.reg R_PTR) (s.reg R_S0)) }
      have hs1_addr : s1.reg R_S1 = ptr + i := by
        simp [s1, wordOp, hs_ptr, hi0, Nat.mod_eq_of_lt (by omega : ptr + i < M)]
      have h2 := Eval.load (M := M) R_S2 R_S1 s1
      set s2 : State := { s1 with reg := Function.update s1.reg R_S2 (s1.mem (s1.reg R_S1)) }
      have hs2_val : s2.reg R_S2 = L[i]'(by omega) := by
        simp only [s2, Function.update_self, hs1_addr]
        simp only [s1]
        rw [hframe (ptr + i) (by left; omega), hsrc i hik]
      have h3 := Eval.binop (M := M) .add R_S3 R_BUF_BASE R_S0 s2
      set s3 : State := { s2 with reg := Function.update s2.reg R_S3 (wordOp M .add (s2.reg R_BUF_BASE) (s2.reg R_S0)) }
      have hs3_addr : s3.reg R_S3 = bufBase + i := by
        simp [s3, s2, s1, wordOp, hs_buf, hi0, Nat.mod_eq_of_lt (by omega : bufBase + i < M)]
      have h4 := Eval.store (M := M) R_S3 R_S2 s3
      set s4 : State := { s3 with mem := Function.update s3.mem (s3.reg R_S3) (s3.reg R_S2) }
      have hbody : Eval M (stmts [sAdd R_S1 R_PTR R_S0, sLoad R_S2 R_S1,
          sAdd R_S3 R_BUF_BASE R_S0, sStore R_S3 R_S2]) s s4 (1 + (1 + (1 + 1))) :=
        Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4))
      refine ⟨s4, 4, hbody, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp [s4, s3, s2, s1, hi0]
      · simp [s4, s3, s2, s1]
      · simp [s4, s3, s2, s1, hone']
      · refine ⟨?_, ?_, ?_⟩
        · intro r hr
          simp [s4, s3, s2, s1, Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega),
            Function.update_of_ne (show r ≠ R_S3 by dsimp only [R_S3]; omega),
            Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega),
            Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega), hreg r hr]
        · intro a ha
          have hne : a ≠ bufBase + i := by omega
          simp only [s4, hs3_addr, Function.update_of_ne hne]
          simp only [s3, s2, s1]
          exact hframe a ha
        · intro t ht htk
          by_cases hti : t = i
          · subst hti
            simp only [s4, hs3_addr, Function.update_self]
            simp only [s3, Function.update_of_ne (by decide : R_S2 ≠ R_S3), hs2_val]
          · have hne : bufBase + t ≠ bufBase + i := by omega
            simp only [s4, hs3_addr, Function.update_of_ne hne]
            simp only [s3, s2, s1]
            exact hdone t (by omega) htk)
    (lo := 0) (hi := k) (st := st0) (Nat.zero_le k) hkM
    (by simp [st0, Nat.mod_eq_of_lt h0M])
    (by simp [st0, Function.update_of_ne (by decide : R_K ≠ R_S0), hk])
    (by simp [st0, Function.update_of_ne (by decide : R_ONE ≠ R_S0), hone])
    ⟨fun r hr => by simp [st0, Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega)],
     fun _ _ => rfl, fun _ ht _ => absurd ht (Nat.not_lt_zero _)⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hframe1, hdone1⟩ := hloop
  refine ⟨st1, 1 + t1, Eval.seq he0 he1, ?_, hreg1, hframe1, fun t ht => hdone1 t ht ht⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1
  omega

lemma eval_sortBufStmt {M ptr bufBase k : ℕ} {L : List ℕ} {st : State}
    (hone : st.reg R_ONE = 1) (hptr : st.reg R_PTR = ptr)
    (hk : st.reg R_K = k) (hbuf : st.reg R_BUF_BASE = bufBase)
    (hlen : L.length = k) (hnd : L.Nodup)
    (hsrc : ∀ t (ht : t < k), st.mem (ptr + t) = L[t]'(by omega))
    (hdisj : ptr + k ≤ bufBase) (hM : bufBase + k < M) (hM2 : 2 ≤ M) :
    ∃ st' t, Eval M sortBufStmt st st' t ∧
      t ≤ 20 * k * k + 30 ∧
      (∀ r < 50, st'.reg r = st.reg r) ∧
      (∀ a, a < bufBase ∨ bufBase + k ≤ a → st'.mem a = st.mem a) ∧
      (∀ t (ht : t < (L.toFinset.sort (· ≤ ·)).length),
        st'.mem (bufBase + t) = (L.toFinset.sort (· ≤ ·))[t]) := by
  obtain ⟨st1, t1, he1, ht1, hreg1, hframe1, hbuf1⟩ :=
    eval_copyBufStmt hone hptr hk hbuf hlen hsrc hdisj hM
  have hdist1 : ∀ a < k, ∀ b < k, a ≠ b → st1.mem (bufBase + a) ≠ st1.mem (bufBase + b) := by
    intro a ha b hb hab
    rw [hbuf1 a ha, hbuf1 b hb]
    exact fun heq => hab ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hmem1 : ∀ x, (∃ a < k, st1.mem (bufBase + a) = x) ↔ x ∈ L.toFinset := by
    intro x
    rw [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, by omega, (hbuf1 a ha).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, by omega, hbuf1 a (by omega)⟩
  by_cases hk1 : 1 < k
  · -- Bubble sort branch
    have hsub := Eval.binop (M := M) .sub R_S4 R_K R_ONE st1
    set st2 : State := { st1 with reg := Function.update st1.reg R_S4 (wordOp M .sub (st1.reg R_K) (st1.reg R_ONE)) }
    have hs4_val : st2.reg R_S4 = k - 1 := by
      have hk1' : st1.reg R_K = k := by rw [hreg1 R_K (by decide), hk]
      have ho1' : st1.reg R_ONE = 1 := by rw [hreg1 R_ONE (by decide), hone]
      simp only [st2, Function.update_self, wordOp, hk1', ho1']
      have heq : k + M - 1 = (k - 1) + M := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hc0 := Eval.const (M := M) R_S0 0 st2
    set st3 : State := { st2 with reg := Function.update st2.reg R_S0 (0 % M) }
    let OuterInv (pass : ℕ) (s : State) : Prop :=
      (∀ r < 50, s.reg r = st.reg r) ∧
      s.reg R_S4 = k - 1 ∧
      (∀ a, a < bufBase ∨ bufBase + k ≤ a → s.mem a = st.mem a) ∧
      (∀ a < k, ∀ b < k, a ≠ b → s.mem (bufBase + a) ≠ s.mem (bufBase + b)) ∧
      (∀ x, (∃ a < k, s.mem (bufBase + a) = x) ↔ x ∈ L.toFinset) ∧
      (∀ a b, a ≤ b → b < k → k - pass ≤ b → s.mem (bufBase + a) ≤ s.mem (bufBase + b))
    have houter := eval_whileInc (M := M) (idx := R_S0) (stop := R_K) (rOne := R_ONE)
      (body := stmts [
        sConst R_S1 0,
        whileInc R_S1 R_S4 R_ONE (stmts [
          sAdd R_S2 R_BUF_BASE R_S1,
          sAdd R_S3 R_S2 R_ONE,
          sLoad R_S5 R_S2,
          sLoad R_S6 R_S3,
          .ifLT R_S6 R_S5 (stmts [
            sStore R_S2 R_S6,
            sStore R_S3 R_S5
          ]) .nop
        ])
      ])
      (Inv := OuterInv)
      (bound := fun _ => 1 + (2 + (k - 1) * (8 + 3)))
      (by decide) (by decide)
      (by
        intro pass s ⟨hreg, hs4, hframe, hdist, hmem, hsuf⟩ hpass hone' hlt _
        have hpass_lt : pass < k := by rw [hreg R_K (by decide), hk] at hlt; exact hlt
        have hc1 := Eval.const (M := M) R_S1 0 s
        set sa : State := { s with reg := Function.update s.reg R_S1 (0 % M) }
        let InnerInv (pos : ℕ) (u : State) : Prop :=
          (∀ r < 50, u.reg r = st.reg r) ∧
          u.reg R_S0 = pass ∧
          u.reg R_S4 = k - 1 ∧
          (∀ a, a < bufBase ∨ bufBase + k ≤ a → u.mem a = st.mem a) ∧
          (∀ a < k, ∀ b < k, a ≠ b → u.mem (bufBase + a) ≠ u.mem (bufBase + b)) ∧
          (∀ x, (∃ a < k, u.mem (bufBase + a) = x) ↔ x ∈ L.toFinset) ∧
          (∀ a b, a ≤ b → b < k → k - pass ≤ b → u.mem (bufBase + a) ≤ u.mem (bufBase + b)) ∧
          (pos < k - pass → ∀ a ≤ pos, u.mem (bufBase + a) ≤ u.mem (bufBase + pos)) ∧
          (k - 1 - pass ≤ pos → ∀ a ≤ k - 1 - pass, u.mem (bufBase + a) ≤ u.mem (bufBase + (k - 1 - pass)))
        have hinner := eval_whileInc (M := M) (idx := R_S1) (stop := R_S4) (rOne := R_ONE)
          (body := stmts [
            sAdd R_S2 R_BUF_BASE R_S1,
            sAdd R_S3 R_S2 R_ONE,
            sLoad R_S5 R_S2,
            sLoad R_S6 R_S3,
            .ifLT R_S6 R_S5 (stmts [
              sStore R_S2 R_S6,
              sStore R_S3 R_S5
            ]) .nop
          ])
          (Inv := InnerInv)
          (bound := fun _ => 8)
          (by decide) (by decide)
          (by
            intro pos u ⟨ureg, us0, us4, uframe, udist, umem, usuf, umax, utarg⟩ upos uone ult _
            have hpos_lt : pos < k - 1 := by omega
            have ubuf : u.reg R_BUF_BASE = bufBase := by rw [ureg R_BUF_BASE (by decide), hbuf]
            have hb1 := Eval.binop (M := M) .add R_S2 R_BUF_BASE R_S1 u
            set u1 : State := { u with reg := Function.update u.reg R_S2 (wordOp M .add (u.reg R_BUF_BASE) (u.reg R_S1)) }
            have hu1_s2 : u1.reg R_S2 = bufBase + pos := by
              simp [u1, wordOp, ubuf, upos, Nat.mod_eq_of_lt (by omega : bufBase + pos < M)]
            have hb2 := Eval.binop (M := M) .add R_S3 R_S2 R_ONE u1
            set u2 : State := { u1 with reg := Function.update u1.reg R_S3 (wordOp M .add (u1.reg R_S2) (u1.reg R_ONE)) }
            have hu2_s3 : u2.reg R_S3 = bufBase + (pos + 1) := by
              simp only [u2, Function.update_self, wordOp, hu1_s2]
              simp [u1, uone, Nat.add_assoc, Nat.mod_eq_of_lt (by omega : bufBase + (pos + 1) < M)]
            have hb3 := Eval.load (M := M) R_S5 R_S2 u2
            set u3 : State := { u2 with reg := Function.update u2.reg R_S5 (u2.mem (u2.reg R_S2)) }
            have hu3_s5 : u3.reg R_S5 = u.mem (bufBase + pos) := by
              simp only [u3, Function.update_self]
              simp only [u2, Function.update_of_ne (by decide : R_S2 ≠ R_S3), hu1_s2]
              simp only [u1]
            have hb4 := Eval.load (M := M) R_S6 R_S3 u3
            set u4 : State := { u3 with reg := Function.update u3.reg R_S6 (u3.mem (u3.reg R_S3)) }
            have hu4_s6 : u4.reg R_S6 = u.mem (bufBase + (pos + 1)) := by
              simp only [u4, Function.update_self]
              simp only [u3, Function.update_of_ne (by decide : R_S3 ≠ R_S5), hu2_s3]
              simp only [u2, u1]
            have hu4_s5 : u4.reg R_S5 = u.mem (bufBase + pos) := by
              simp [u4, hu3_s5]
            have hu4_s2 : u4.reg R_S2 = bufBase + pos := by
              simp [u4, u3, u2, hu1_s2]
            have hu4_s3 : u4.reg R_S3 = bufBase + (pos + 1) := by
              simp [u4, u3, hu2_s3]
            have hu4_reg : ∀ r < 50, u4.reg r = st.reg r := fun r hr => by
              simp [u4, u3, u2, u1,
                Function.update_of_ne (show r ≠ R_S6 by unfold R_S6; omega),
                Function.update_of_ne (show r ≠ R_S5 by unfold R_S5; omega),
                Function.update_of_ne (show r ≠ R_S3 by unfold R_S3; omega),
                Function.update_of_ne (show r ≠ R_S2 by unfold R_S2; omega), ureg r hr]
            have hu4_s1 : u4.reg R_S1 = pos := by simp [u4, u3, u2, u1, upos, R_S1, R_S2, R_S3, R_S5, R_S6]
            have hu4_s0 : u4.reg R_S0 = pass := by simp [u4, u3, u2, u1, us0, R_S0, R_S2, R_S3, R_S5, R_S6]
            have hu4_s4 : u4.reg R_S4 = k - 1 := by simp [u4, u3, u2, u1, us4, R_S4, R_S2, R_S3, R_S5, R_S6]
            have hu4_one : u4.reg R_ONE = 1 := by rw [hu4_reg R_ONE (by decide), hone]
            by_cases hswap : u.mem (bufBase + (pos + 1)) < u.mem (bufBase + pos)
            · -- Swap happens, which forces pos + 1 < k - pass!
              have hlt_cut : pos + 1 < k - pass := by
                by_contra hge
                have := usuf pos (pos + 1) (by omega) (by omega) (by omega)
                omega
              have hs1 := Eval.store (M := M) R_S2 R_S6 u4
              set u5 : State := { u4 with mem := Function.update u4.mem (u4.reg R_S2) (u4.reg R_S6) }
              have hs2 := Eval.store (M := M) R_S3 R_S5 u5
              set u6 : State := { u5 with mem := Function.update u5.mem (u5.reg R_S3) (u5.reg R_S5) }
              have hu6_mem : ∀ a, u6.mem a =
                  if a = bufBase + (pos + 1) then u.mem (bufBase + pos)
                  else if a = bufBase + pos then u.mem (bufBase + (pos + 1))
                  else u.mem a := by
                intro a
                simp only [u6, u5, hu4_s3, hu4_s2, hu4_s5, hu4_s6]
                simp only [u4, u3, u2, u1]
                by_cases ha1 : a = bufBase + (pos + 1)
                · simp [ha1]
                · by_cases ha2 : a = bufBase + pos
                  · simp [ha1, ha2]
                  · simp [ha1, ha2, Function.update_of_ne ha1, Function.update_of_ne ha2]
              refine ⟨u6, 1 + (1 + (1 + (1 + (1 + (1 + 1))))),
                Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4
                  (Eval.ifLT_true (by rw [hu4_s6, hu4_s5]; exact hswap) (Eval.seq hs1 hs2))))),
                by omega, hu4_s1, by rw [hu4_s4, us4], hu4_one, ?_⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro r hr; simp [u6, u5, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hu4_reg r hr]
              · simp [u6, u5, hu4_s0]
              · simp [u6, u5, hu4_s4]
              · intro a ha
                rw [hu6_mem a]
                have h1 : a ≠ bufBase + (pos + 1) := by omega
                have h2 : a ≠ bufBase + pos := by omega
                simp [h1, h2, uframe a ha]
              · intro a ha b hb hab
                rw [hu6_mem (bufBase + a), hu6_mem (bufBase + b)]
                split_ifs with h1 h2 h3 h4 h5 h6
                all_goals (try omega)
                all_goals exact udist _ (by omega) _ (by omega) (by omega)
              · intro x
                rw [← umem x]
                constructor
                · rintro ⟨a, ha, rfl⟩
                  rw [hu6_mem (bufBase + a)]
                  split_ifs
                  · exact ⟨pos, by omega, rfl⟩
                  · exact ⟨pos + 1, by omega, rfl⟩
                  · exact ⟨a, ha, rfl⟩
                · rintro ⟨a, ha, rfl⟩
                  by_cases h1 : a = pos
                  · rw [h1]; refine ⟨pos + 1, by omega, ?_⟩; rw [hu6_mem]; simp
                  · by_cases h2 : a = pos + 1
                    · rw [h2]; refine ⟨pos, by omega, ?_⟩
                      rw [hu6_mem]; simp [show bufBase + pos ≠ bufBase + (pos + 1) by omega]
                    · refine ⟨a, ha, ?_⟩
                      rw [hu6_mem]; simp [h1, h2]
              · intro a b hab hbk hcut
                rw [hu6_mem (bufBase + a), hu6_mem (bufBase + b)]
                have hb1 : bufBase + b ≠ bufBase + (pos + 1) := by omega
                have hb2 : bufBase + b ≠ bufBase + pos := by omega
                simp only [hb1, hb2, ↓reduceIte]
                split_ifs
                · exact usuf pos b (by omega) hbk hcut
                · exact usuf (pos + 1) b (by omega) hbk hcut
                · exact usuf a b hab hbk hcut
              · intro _ a ha
                rw [hu6_mem (bufBase + a), hu6_mem (bufBase + (pos + 1))]
                simp only [↓reduceIte]
                split_ifs with h1 h2
                · exact le_rfl
                · omega
                · exact umax (by omega) a (by omega)
              · intro hge a ha
                have heq : pos + 1 = k - 1 - pass := by omega
                rw [← heq] at ha ⊢
                rw [hu6_mem (bufBase + a), hu6_mem (bufBase + (pos + 1))]
                simp only [↓reduceIte]
                split_ifs with h1 h2
                · exact le_rfl
                · omega
                · exact umax (by omega) a (by omega)
            · -- No swap: mem unchanged!
              refine ⟨u4, 1 + (1 + (1 + (1 + (1 + 0 + 1)))),
                Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4
                  (Eval.ifLT_false (by rw [hu4_s6, hu4_s5]; exact hswap) (Eval.nop u4))))),
                by omega, hu4_s1, by rw [hu4_s4, us4], hu4_one, ?_⟩
              refine ⟨?_, ?_, ?_, uframe, udist, umem, usuf, ?_, ?_⟩
              · intro r hr; simp [Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hu4_reg r hr]
              · simp [hu4_s0]
              · simp [hu4_s4]
              · intro hlt' a ha
                simp only [u4, u3, u2, u1]
                by_cases hap : a = pos + 1
                · rw [hap]
                · exact le_trans (umax (by omega) a (by omega)) (by omega)
              · intro hge a ha
                simp only [u4, u3, u2, u1]
                by_cases hge0 : k - 1 - pass ≤ pos
                · exact utarg hge0 a ha
                · have heq : pos + 1 = k - 1 - pass := by omega
                  rw [← heq] at ha ⊢
                  by_cases hap : a = pos + 1
                  · rw [hap]
                  · exact le_trans (umax (by omega) a (by omega)) (by omega))
          (lo := 0) (hi := k - 1) (st := sa) (Nat.zero_le _) (by omega)
          (by simp [sa, Nat.mod_eq_of_lt (by omega : 0 < M)])
          (by simp [sa, Function.update_of_ne (by decide : R_S4 ≠ R_S1), hs4])
          (by simp [sa, Function.update_of_ne (by decide : R_ONE ≠ R_S1), hone'])
          ⟨fun r hr => by simp [sa, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hreg r hr],
           by simp [sa, Function.update_of_ne (by decide : R_S0 ≠ R_S1), hpass],
           by simp [sa, Function.update_of_ne (by decide : R_S4 ≠ R_S1), hs4],
           hframe, hdist, hmem, hsuf,
           fun _ a ha => by
             have ha0 : a = 0 := by omega
             rw [ha0],
           fun hge a ha => by
             have ha0 : a = 0 := by omega
             have h0 : k - 1 - pass = 0 := by omega
             rw [ha0, h0]⟩
        obtain ⟨sb, tb, heb, htb, _, _, honeb, breg, bs0, bs4, bframe, bdist, bmem, bsuf, _, btarg⟩ := hinner
        refine ⟨sb, 1 + tb, Eval.seq hc1 heb, ?_, bs0, ?_, honeb, ?_⟩
        · simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at htb
          omega
        · rw [breg R_K (by decide), hreg R_K (by decide)]
        · refine ⟨?_, ?_, bframe, bdist, bmem, ?_⟩
          · intro r hr; simp [Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega), breg r hr]
          · simp [Function.update_of_ne (by decide : R_S4 ≠ R_S0), bs4]
          · intro a b hab hbk hcut
            by_cases hb' : k - pass ≤ b
            · exact bsuf a b hab hbk hb'
            · have hbeq : b = k - 1 - pass := by omega
              rw [hbeq] at hab ⊢
              exact btarg (by omega) a hab)
      (lo := 0) (hi := k) (st := st3) (Nat.zero_le k) (by omega)
      (by simp [st3, Nat.mod_eq_of_lt (by omega : 0 < M)])
      (by simp [st3, st2, Function.update_of_ne (by decide : R_K ≠ R_S0),
            Function.update_of_ne (by decide : R_K ≠ R_S4), hreg1 R_K (by decide), hk])
      (by simp [st3, st2, Function.update_of_ne (by decide : R_ONE ≠ R_S0),
            Function.update_of_ne (by decide : R_ONE ≠ R_S4), hreg1 R_ONE (by decide), hone])
      ⟨fun r hr => by simp [st3, st2, Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega),
            Function.update_of_ne (show r ≠ R_S4 by unfold R_S4; omega), hreg1 r hr],
       by simp [st3, Function.update_of_ne (by decide : R_S4 ≠ R_S0), hs4_val],
       hframe1, hdist1, hmem1, fun _ b _ hbk hcut => by omega⟩
    obtain ⟨st4, t4, he4, ht4, _, _, _, hreg4, _, hframe4, hdist4, hmem4, hsort4⟩ := houter
    have hstrict4 : ∀ a b, a < b → b < k → st4.mem (bufBase + a) < st4.mem (bufBase + b) :=
      fun a b hab hbk => lt_of_le_of_ne (hsort4 a b (by omega) hbk (by omega))
        (hdist4 a (by omega) b hbk (by omega))
    have ⟨_, hfin4⟩ := sorted_strict_array_eq_finset_sort hstrict4 hmem4
    refine ⟨st4, t1 + (1 + (1 + (1 + t4))),
      Eval.seq he1 (Eval.ifLT_true
        (by rw [hreg1 R_ONE (by decide), hone, hreg1 R_K (by decide), hk]; exact hk1)
        (Eval.seq hsub (Eval.seq hc0 he4))),
      ?_, hreg4, hframe4, hfin4⟩
    simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht4
    have hk_eq : k * (k - 1) + k = k * k := by
      have : k = (k - 1) + 1 := by omega
      calc k * (k - 1) + k = k * (k - 1) + k * 1 := by rw [mul_one]
        _ = k * ((k - 1) + 1) := by rw [← mul_add]
        _ = k * k := by rw [← this]
    have hkk : k ≤ k * k := Nat.le_mul_self k
    have hexp : k * (1 + (2 + (k - 1) * (8 + 3)) + 3) = 11 * (k * (k - 1)) + 6 * k := by ring
    have h20 : 20 * k * k = 20 * (k * k) := by ring
    omega
  · -- k <= 1: already sorted!
    have hstrict1 : ∀ a b, a < b → b < k → st1.mem (bufBase + a) < st1.mem (bufBase + b) := by
      intro a b hab hbk; omega
    have ⟨_, hfin1⟩ := sorted_strict_array_eq_finset_sort hstrict1 hmem1
    refine ⟨st1, t1 + (1 + 0 + 1),
      Eval.seq he1 (Eval.ifLT_false
        (by rw [hreg1 R_ONE (by decide), hone, hreg1 R_K (by decide), hk]; exact hk1)
        (Eval.nop st1)),
      ?_, hreg1, hframe1, hfin1⟩
    omega

/-! ### Subroutine 3: `precompValMulStmt` -/

def precompValMulStmt : Stmt :=
  stmts [
    sConst R_S0 0,
    whileInc R_S0 R_K R_ONE (stmts [
      sAdd R_S1 R_BUF_BASE R_S0,
      sLoad R_S2 R_S1,
      sConst R_S3 3,
      sConst R_S4 4,
      .whileLT R_ZERO R_S2 (stmts [
        sRem R_S5 R_S2 R_TWO,
        sAdd R_S5 R_S5 R_ONE,
        sMul R_S3 R_S3 R_FOUR,
        sAdd R_S3 R_S3 R_S5,
        sMul R_S4 R_S4 R_FOUR,
        sDiv R_S2 R_S2 R_TWO
      ]),
      sAdd R_S6 R_VAL_BASE R_S0,
      sStore R_S6 R_S3,
      sAdd R_S7 R_MUL_BASE R_S0,
      sStore R_S7 R_S4
    ])
  ]

lemma precompValMulStmt_writesRegLt : precompValMulStmt.writesRegLt 50 = false := rfl

lemma eval_encElemLoop {M a0 val0 mul0 : ℕ} {st : State}
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1)
    (htwo : st.reg R_TWO = 2) (hfour : st.reg R_FOUR = 4)
    (ha : st.reg R_S2 = a0) (hval : st.reg R_S3 = val0) (hmul : st.reg R_S4 = mul0)
    (hvm : val0 < mul0)
    (hM : mul0 * 4 ^ (digitsOfNat a0).length < M) :
    ∃ st' t, Eval M (.whileLT R_ZERO R_S2 (stmts [
        sRem R_S5 R_S2 R_TWO,
        sAdd R_S5 R_S5 R_ONE,
        sMul R_S3 R_S3 R_FOUR,
        sAdd R_S3 R_S3 R_S5,
        sMul R_S4 R_S4 R_FOUR,
        sDiv R_S2 R_S2 R_TWO
      ])) st st' t ∧
      t ≤ 8 * (digitsOfNat a0).length + 2 ∧
      st'.mem = st.mem ∧
      (∀ r < 52, st'.reg r = st.reg r) ∧
      st'.reg R_S3 = (encElemStep a0 val0 mul0).1 ∧
      st'.reg R_S4 = (encElemStep a0 val0 mul0).2 := by
  induction a0 using Nat.strong_induction_on generalizing val0 mul0 st with
  | h a ih =>
      by_cases ha0 : a = 0
      · subst ha0
        have hstop := Eval.whileLT_false (M := M) (l := R_ZERO) (r := R_S2)
          (body := stmts [sRem R_S5 R_S2 R_TWO, sAdd R_S5 R_S5 R_ONE, sMul R_S3 R_S3 R_FOUR,
            sAdd R_S3 R_S3 R_S5, sMul R_S4 R_S4 R_FOUR, sDiv R_S2 R_S2 R_TWO])
          (by rw [hzero, ha]; omega)
        refine ⟨st, 2, hstop, by simp [digitsOfNat_zero], rfl, fun _ _ => rfl, ?_, ?_⟩
        · rw [encElemStep]; simp [hval]
        · rw [encElemStep]; simp [hmul]
      · have hdig : (digitsOfNat a).length = (digitsOfNat (a / 2)).length + 1 := by
          rw [digitsOfNat_of_pos (a := a) (by omega), List.length_cons]
        have hmul4 : mul0 * 4 * 4 ^ (digitsOfNat (a / 2)).length < M := by
          rw [hdig, pow_succ'] at hM
          linarith
        have hpow_ge1 : 1 ≤ 4 ^ (digitsOfNat (a / 2)).length := Nat.one_le_pow _ _ (by omega)
        have hmul4_lt : mul0 * 4 < M := by nlinarith
        have hval4_lt : val0 * 4 + (a % 2 + 1) < mul0 * 4 := by omega
        have hdigit_lt : a % 2 + 1 < M := by omega
        have hb1 := Eval.binop (M := M) .rem R_S5 R_S2 R_TWO st
        set s1 : State := { st with reg := Function.update st.reg R_S5 (wordOp M .rem (st.reg R_S2) (st.reg R_TWO)) }
        have hs1_s5 : s1.reg R_S5 = a % 2 := by simp [s1, wordOp, ha, htwo]
        have hb2 := Eval.binop (M := M) .add R_S5 R_S5 R_ONE s1
        set s2 : State := { s1 with reg := Function.update s1.reg R_S5 (wordOp M .add (s1.reg R_S5) (s1.reg R_ONE)) }
        have hs2_s5 : s2.reg R_S5 = a % 2 + 1 := by
          simp only [s2, Function.update_self, wordOp, hs1_s5]
          simp [s1, hone, Nat.mod_eq_of_lt hdigit_lt]
        have hb3 := Eval.binop (M := M) .mul R_S3 R_S3 R_FOUR s2
        set s3 : State := { s2 with reg := Function.update s2.reg R_S3 (wordOp M .mul (s2.reg R_S3) (s2.reg R_FOUR)) }
        have hs3_s3 : s3.reg R_S3 = val0 * 4 := by
          simp [s3, s2, s1, wordOp, hval, hfour, Nat.mod_eq_of_lt (by omega : val0 * 4 < M)]
        have hb4 := Eval.binop (M := M) .add R_S3 R_S3 R_S5 s3
        set s4 : State := { s3 with reg := Function.update s3.reg R_S3 (wordOp M .add (s3.reg R_S3) (s3.reg R_S5)) }
        have hs4_s3 : s4.reg R_S3 = val0 * 4 + (a % 2 + 1) := by
          simp only [s4, Function.update_self, wordOp, hs3_s3]
          simp [s3, hs2_s5, Nat.mod_eq_of_lt (by omega : val0 * 4 + (a % 2 + 1) < M)]
        have hb5 := Eval.binop (M := M) .mul R_S4 R_S4 R_FOUR s4
        set s5 : State := { s4 with reg := Function.update s4.reg R_S4 (wordOp M .mul (s4.reg R_S4) (s4.reg R_FOUR)) }
        have hs5_s4 : s5.reg R_S4 = mul0 * 4 := by
          simp [s5, s4, s3, s2, s1, wordOp, hmul, hfour, R_S4, R_S3, R_S5, R_FOUR,
            Nat.mod_eq_of_lt hmul4_lt]
        have hb6 := Eval.binop (M := M) .div R_S2 R_S2 R_TWO s5
        set s6 : State := { s5 with reg := Function.update s5.reg R_S2 (wordOp M .div (s5.reg R_S2) (s5.reg R_TWO)) }
        have hs6_s2 : s6.reg R_S2 = a / 2 := by
          simp [s6, s5, s4, s3, s2, s1, wordOp, ha, htwo, R_S2, R_S4, R_S3, R_S5, R_TWO]
        have hs6_reg : ∀ r < 52, s6.reg r = st.reg r := fun r hr => by
          simp [s6, s5, s4, s3, s2, s1,
            Function.update_of_ne (show r ≠ R_S2 by unfold R_S2; omega),
            Function.update_of_ne (show r ≠ R_S4 by unfold R_S4; omega),
            Function.update_of_ne (show r ≠ R_S3 by unfold R_S3; omega),
            Function.update_of_ne (show r ≠ R_S5 by unfold R_S5; omega)]
        have hbody := Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4 (Eval.seq hb5 hb6))))
        obtain ⟨s7, t7, he7, ht7, hm7, hr7, hv7, hmu7⟩ :=
          ih (a / 2) (by omega)
            (by rw [hs6_reg R_ZERO (by decide), hzero])
            (by rw [hs6_reg R_ONE (by decide), hone])
            (by rw [hs6_reg R_TWO (by decide), htwo])
            (by rw [hs6_reg R_FOUR (by decide), hfour])
            hs6_s2
            (by simp [s6, s5, hs4_s3, R_S3, R_S4, R_S2])
            (by simp [s6, hs5_s4, R_S4, R_S2])
            hval4_lt hmul4
        refine ⟨s7, 1 + (1 + (1 + (1 + (1 + (1 + 1))))) + 1 + t7,
          Eval.whileLT_true (by rw [hzero, ha]; omega) hbody he7, ?_, hm7,
          fun r hr => by rw [hr7 r hr, hs6_reg r hr], ?_, ?_⟩
        · rw [hdig]; omega
        · rw [hv7]; conv_rhs => rw [encElemStep]; simp [ha0]
        · rw [hmu7]; conv_rhs => rw [encElemStep]; simp [ha0]

lemma eval_precompValMulStmt {M bufBase valBase mulBase k : ℕ} {S : List ℕ} {st : State}
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1)
    (htwo : st.reg R_TWO = 2) (hfour : st.reg R_FOUR = 4)
    (hk : st.reg R_K = k)
    (hbuf : st.reg R_BUF_BASE = bufBase)
    (hval : st.reg R_VAL_BASE = valBase)
    (hmul : st.reg R_MUL_BASE = mulBase)
    (hlen : S.length = k) (h2 : ∀ g ∈ S, 2 ≤ g)
    (hS : ∀ t (ht : t < k), st.mem (bufBase + t) = S[t]'(by omega))
    (hdisj1 : bufBase + k ≤ valBase) (hdisj2 : valBase + k ≤ mulBase)
    (hM_addr : mulBase + k < M) (hM_prod : S.prod ^ 6 < M) (hM4 : 4 < M) :
    ∃ st' t, Eval M precompValMulStmt st st' t ∧
      t ≤ 10 + ∑ i ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD i 2).log2 + 1)) ∧
      (∀ r < 50, st'.reg r = st.reg r) ∧
      (∀ a, a < valBase ∨ mulBase + k ≤ a → st'.mem a = st.mem a) ∧
      (∀ t (ht : t < k),
        st'.mem (valBase + t) = (encElem (S[t]'(by omega))).1 ∧
        st'.mem (mulBase + t) = (encElem (S[t]'(by omega))).2) := by
  have he0 := Eval.const (M := M) R_S0 0 st
  set st0 : State := { st with reg := Function.update st.reg R_S0 (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R_S0) (stop := R_K) (rOne := R_ONE)
    (body := stmts [
      sAdd R_S1 R_BUF_BASE R_S0,
      sLoad R_S2 R_S1,
      sConst R_S3 3,
      sConst R_S4 4,
      .whileLT R_ZERO R_S2 (stmts [
        sRem R_S5 R_S2 R_TWO,
        sAdd R_S5 R_S5 R_ONE,
        sMul R_S3 R_S3 R_FOUR,
        sAdd R_S3 R_S3 R_S5,
        sMul R_S4 R_S4 R_FOUR,
        sDiv R_S2 R_S2 R_TWO
      ]),
      sAdd R_S6 R_VAL_BASE R_S0,
      sStore R_S6 R_S3,
      sAdd R_S7 R_MUL_BASE R_S0,
      sStore R_S7 R_S4
    ])
    (Inv := fun i s =>
      (∀ r < 50, s.reg r = st.reg r) ∧
      (∀ a, a < valBase ∨ mulBase + k ≤ a → s.mem a = st.mem a) ∧
      (∀ t (ht : t < i) (htk : t < k),
        s.mem (valBase + t) = (encElem (S[t]'(by omega))).1 ∧
        s.mem (mulBase + t) = (encElem (S[t]'(by omega))).2))
    (bound := fun i => 17 + 8 * ((S.getD i 2).log2 + 1))
    (by decide) (by decide)
    (by
      intro i s ⟨hreg, hframe, hdone⟩ hi0 hone' hlt _
      have hik : i < k := by rw [hreg R_K (by decide), hk] at hlt; exact hlt
      have hs_buf : s.reg R_BUF_BASE = bufBase := by rw [hreg R_BUF_BASE (by decide), hbuf]
      have hs_val : s.reg R_VAL_BASE = valBase := by rw [hreg R_VAL_BASE (by decide), hval]
      have hs_mul : s.reg R_MUL_BASE = mulBase := by rw [hreg R_MUL_BASE (by decide), hmul]
      set g := S[i]'(by omega)
      have hg_mem : g ∈ S := List.getElem_mem (by omega)
      have hg2 : 2 ≤ g := h2 g hg_mem
      have hg_le_prod : g ≤ S.prod := Nat.le_of_dvd (List.prod_pos (fun x hx => by have := h2 x hx; omega)) (List.dvd_prod hg_mem)
      have hg_pow6 : 4 * 4 ^ (digitsOfNat g).length < M := by
        have h4 := four_pow_digitsOfNat_le hg2
        rw [pow_succ'] at h4
        calc 4 * 4 ^ (digitsOfNat g).length
            ≤ g ^ 6 := h4
          _ ≤ S.prod ^ 6 := Nat.pow_le_pow_left hg_le_prod 6
          _ < M := hM_prod
      have hb1 := Eval.binop (M := M) .add R_S1 R_BUF_BASE R_S0 s
      set s1 : State := { s with reg := Function.update s.reg R_S1 (wordOp M .add (s.reg R_BUF_BASE) (s.reg R_S0)) }
      have hs1_s1 : s1.reg R_S1 = bufBase + i := by
        simp [s1, wordOp, hs_buf, hi0, Nat.mod_eq_of_lt (by omega : bufBase + i < M)]
      have hb2 := Eval.load (M := M) R_S2 R_S1 s1
      set s2 : State := { s1 with reg := Function.update s1.reg R_S2 (s1.mem (s1.reg R_S1)) }
      have hs2_s2 : s2.reg R_S2 = g := by
        simp only [s2, Function.update_self, hs1_s1]
        simp only [s1]
        rw [hframe (bufBase + i) (by left; omega), hS i hik]
      have hb3 := Eval.const (M := M) R_S3 3 s2
      set s3 : State := { s2 with reg := Function.update s2.reg R_S3 (3 % M) }
      have hb4 := Eval.const (M := M) R_S4 4 s3
      set s4 : State := { s3 with reg := Function.update s3.reg R_S4 (4 % M) }
      have hs4_reg : ∀ r < 50, s4.reg r = st.reg r := fun r hr => by
        simp [s4, s3, s2, s1,
          Function.update_of_ne (show r ≠ R_S4 by unfold R_S4; omega),
          Function.update_of_ne (show r ≠ R_S3 by unfold R_S3; omega),
          Function.update_of_ne (show r ≠ R_S2 by unfold R_S2; omega),
          Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hreg r hr]
      have hs4_s0 : s4.reg R_S0 = i := by simp [s4, s3, s2, s1, hi0, R_S0, R_S1, R_S2, R_S3, R_S4]
      obtain ⟨s5, t5, he5, ht5, hm5, hr5, hv5, hmu5⟩ := eval_encElemLoop (M := M) (a0 := g)
        (val0 := 3) (mul0 := 4) (st := s4)
        (by rw [hs4_reg R_ZERO (by decide), hzero])
        (by rw [hs4_reg R_ONE (by decide), hone])
        (by rw [hs4_reg R_TWO (by decide), htwo])
        (by rw [hs4_reg R_FOUR (by decide), hfour])
        (by simp [s4, s3, hs2_s2, R_S2, R_S3, R_S4])
        (by simp [s4, s3, R_S3, R_S4, Nat.mod_eq_of_lt (by omega : 3 < M)])
        (by simp [s4, Nat.mod_eq_of_lt hM4])
        (by omega) hg_pow6
      have hs5_reg : ∀ r < 50, s5.reg r = st.reg r := fun r hr => by
        rw [hr5 r (by omega), hs4_reg r hr]
      have hs5_s0 : s5.reg R_S0 = i := by rw [hr5 R_S0 (by decide), hs4_s0]
      have hb6 := Eval.binop (M := M) .add R_S6 R_VAL_BASE R_S0 s5
      set s6 : State := { s5 with reg := Function.update s5.reg R_S6 (wordOp M .add (s5.reg R_VAL_BASE) (s5.reg R_S0)) }
      have hs6_s6 : s6.reg R_S6 = valBase + i := by
        simp [s6, wordOp, hs5_reg R_VAL_BASE (by decide), hval, hs5_s0,
          Nat.mod_eq_of_lt (by omega : valBase + i < M)]
      have hb7 := Eval.store (M := M) R_S6 R_S3 s6
      set s7 : State := { s6 with mem := Function.update s6.mem (s6.reg R_S6) (s6.reg R_S3) }
      have hb8 := Eval.binop (M := M) .add R_S7 R_MUL_BASE R_S0 s7
      set s8 : State := { s7 with reg := Function.update s7.reg R_S7 (wordOp M .add (s7.reg R_MUL_BASE) (s7.reg R_S0)) }
      have hs8_s7 : s8.reg R_S7 = mulBase + i := by
        simp [s8, s7, s6, wordOp, hs5_reg R_MUL_BASE (by decide), hmul, hs5_s0,
          R_MUL_BASE, R_S0, R_S6, Nat.mod_eq_of_lt (by omega : mulBase + i < M)]
      have hb9 := Eval.store (M := M) R_S7 R_S4 s8
      set s9 : State := { s8 with mem := Function.update s8.mem (s8.reg R_S7) (s8.reg R_S4) }
      have hbody := Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4
        (Eval.seq he5 (Eval.seq hb6 (Eval.seq hb7 (Eval.seq hb8 hb9)))))))
      have hgetD : S.getD i 2 = g := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      have hlen_dig : (digitsOfNat g).length ≤ (S.getD i 2).log2 + 1 := by
        rw [hgetD]; exact digitsOfNat_length_le_log2 (by omega)
      refine ⟨s9, 1 + (1 + (1 + (1 + (t5 + (1 + (1 + (1 + 1))))))), hbody, by omega, ?_, ?_, ?_, ?_⟩
      · simp [s9, s8, s7, s6, hs5_s0, R_S0, R_S6, R_S7]
      · simp [s9, s8, s7, s6, hs5_reg R_K (by decide), hreg R_K (by decide), R_K, R_S6, R_S7]
      · simp [s9, s8, s7, s6, hs5_reg R_ONE (by decide), hone, R_ONE, R_S6, R_S7]
      · refine ⟨?_, ?_, ?_⟩
        · intro r hr
          simp [s9, s8, s7, s6,
            Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega),
            Function.update_of_ne (show r ≠ R_S7 by unfold R_S7; omega),
            Function.update_of_ne (show r ≠ R_S6 by unfold R_S6; omega), hs5_reg r hr]
        · intro a ha
          have hne1 : a ≠ mulBase + i := by omega
          have hne2 : a ≠ valBase + i := by omega
          simp only [s9, hs8_s7, Function.update_of_ne hne1]
          simp only [s8, s7, hs6_s6, Function.update_of_ne hne2]
          simp only [s6, hm5, s4, s3, s2, s1]
          exact hframe a ha
        · intro t ht htk
          by_cases hti : t = i
          · subst hti
            constructor
            · have hne : valBase + t ≠ mulBase + t := by omega
              simp only [s9, hs8_s7, Function.update_of_ne hne]
              simp only [s8, s7, hs6_s6, Function.update_self]
              simp only [s6, Function.update_of_ne (by decide : R_S3 ≠ R_S6), hv5, encElem, g]
            · simp only [s9, hs8_s7, Function.update_self]
              simp only [s8, s7, s6, Function.update_of_ne (by decide : R_S4 ≠ R_S7),
                Function.update_of_ne (by decide : R_S4 ≠ R_S6), hmu5, encElem, g]
          · constructor
            · have hne1 : valBase + t ≠ mulBase + i := by omega
              have hne2 : valBase + t ≠ valBase + i := by omega
              simp only [s9, hs8_s7, Function.update_of_ne hne1]
              simp only [s8, s7, hs6_s6, Function.update_of_ne hne2]
              simp only [s6, hm5, s4, s3, s2, s1]
              exact (hdone t (by omega) htk).1
            · have hne1 : mulBase + t ≠ mulBase + i := by omega
              have hne2 : mulBase + t ≠ valBase + i := by omega
              simp only [s9, hs8_s7, Function.update_of_ne hne1]
              simp only [s8, s7, hs6_s6, Function.update_of_ne hne2]
              simp only [s6, hm5, s4, s3, s2, s1]
              exact (hdone t (by omega) htk).2)
    (lo := 0) (hi := k) (st := st0) (Nat.zero_le k) (by omega)
    (by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [st0, hk])
    (by simp [st0, hone])
    ⟨fun r hr => by simp [st0, Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega)],
     fun _ _ => rfl, fun _ ht _ => absurd ht (Nat.not_lt_zero _)⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hframe1, hdone1⟩ := hloop
  refine ⟨st1, 1 + t1, Eval.seq he0 he1, ?_, hreg1, hframe1, fun t ht => hdone1 t ht ht⟩
  have hsum : ∑ i ∈ Finset.Ico 0 k, (17 + 8 * ((S.getD i 2).log2 + 1) + 3) =
      ∑ i ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD i 2).log2 + 1)) :=
    Finset.sum_congr rfl (fun i _ => by omega)
  omega

/-! ### Subroutine 4: `computeMaskStmt` -/

lemma maskSublist_append_singleton (L : List ℕ) (x m : ℕ) :
    maskSublist (L ++ [x]) m =
      maskSublist L m ++ (if (m / 2 ^ L.length) % 2 = 1 then [x] else []) := by
  induction L generalizing m with
  | nil => simp [maskSublist]
  | cons a rest ih =>
      simp only [List.cons_append, maskSublist, List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul]
      by_cases h1 : m % 2 = 1 <;> by_cases h2 : (m / 2 / 2 ^ rest.length) % 2 = 1 <;>
        simp [h1, h2, ih (m / 2)]

lemma sublist_prod_dvd {L1 L2 : List ℕ} (h : L1.Sublist L2) : L1.prod ∣ L2.prod := by
  induction h with
  | slnil => exact dvd_refl 1
  | cons a _ ih => exact dvd_trans ih (dvd_mul_left _ a)
  | cons_cons a _ ih => exact mul_dvd_mul_left a ih

lemma log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le ha) h)

lemma encList_append_singleton (L : List ℕ) (x : ℕ) :
    encList (L ++ [x]) = encList L * (encElem x).2 + (encElem x).1 := by
  simp [encList, List.foldl_append]

def computeMaskStmt : Stmt :=
  stmts [
    sAdd R_S0 R_MASK R_ZERO,
    sConst R_CODE 0,
    sConst R_PAR 0,
    sConst R_S1 0,
    whileInc R_S1 R_K R_ONE (stmts [
      sRem R_S2 R_S0 R_TWO,
      sDiv R_S0 R_S0 R_TWO,
      .ifLT R_ZERO R_S2 (stmts [
        sAdd R_S3 R_MUL_BASE R_S1,
        sLoad R_S4 R_S3,
        sAdd R_S5 R_VAL_BASE R_S1,
        sLoad R_S6 R_S5,
        sMul R_CODE R_CODE R_S4,
        sAdd R_CODE R_CODE R_S6,
        sSub R_PAR R_ONE R_PAR
      ]) .nop
    ])
  ]

lemma computeMaskStmt_writesMem : computeMaskStmt.writesMem = false := rfl
lemma computeMaskStmt_writesRegLt : computeMaskStmt.writesRegLt 39 = false := rfl

lemma eval_computeMaskStmt {M valBase mulBase k mask : ℕ} {S : List ℕ} {st : State}
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1) (htwo : st.reg R_TWO = 2)
    (hk : st.reg R_K = k) (hmask : st.reg R_MASK = mask)
    (hval : st.reg R_VAL_BASE = valBase) (hmul : st.reg R_MUL_BASE = mulBase)
    (hlen : S.length = k) (h2 : ∀ g ∈ S, 2 ≤ g)
    (hvm : ∀ t (ht : t < k),
      st.mem (valBase + t) = (encElem (S[t]'(by omega))).1 ∧
      st.mem (mulBase + t) = (encElem (S[t]'(by omega))).2)
    (hmaskM : mask < M) (hM_val : valBase + k < M) (hM_mul : mulBase + k < M)
    (hM_prod : S.prod ^ 6 < M) (hM2 : 2 < M) :
    ∃ st' t, Eval M computeMaskStmt st st' t ∧
      t ≤ 16 * k + 10 ∧
      st'.mem = st.mem ∧
      (∀ r < 39, st'.reg r = st.reg r) ∧
      st'.reg R_CODE = encList (maskSublist S mask) ∧
      st'.reg R_PAR = (maskSublist S mask).length % 2 := by
  have he1 := Eval.binop (M := M) .add R_S0 R_MASK R_ZERO st
  set st1 : State := { st with reg := Function.update st.reg R_S0 (wordOp M .add (st.reg R_MASK) (st.reg R_ZERO)) }
  have he2 := Eval.const (M := M) R_CODE 0 st1
  set st2 : State := { st1 with reg := Function.update st1.reg R_CODE (0 % M) }
  have he3 := Eval.const (M := M) R_PAR 0 st2
  set st3 : State := { st2 with reg := Function.update st2.reg R_PAR (0 % M) }
  have he4 := Eval.const (M := M) R_S1 0 st3
  set st4 : State := { st3 with reg := Function.update st3.reg R_S1 (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R_S1) (stop := R_K) (rOne := R_ONE)
    (body := stmts [
      sRem R_S2 R_S0 R_TWO,
      sDiv R_S0 R_S0 R_TWO,
      .ifLT R_ZERO R_S2 (stmts [
        sAdd R_S3 R_MUL_BASE R_S1,
        sLoad R_S4 R_S3,
        sAdd R_S5 R_VAL_BASE R_S1,
        sLoad R_S6 R_S5,
        sMul R_CODE R_CODE R_S4,
        sAdd R_CODE R_CODE R_S6,
        sSub R_PAR R_ONE R_PAR
      ]) .nop
    ])
    (Inv := fun t s =>
      s.mem = st.mem ∧
      (∀ r < 39, s.reg r = st.reg r) ∧
      s.reg R_S0 = mask / 2 ^ t ∧
      s.reg R_CODE = encList (maskSublist (S.take t) mask) ∧
      s.reg R_PAR = (maskSublist (S.take t) mask).length % 2)
    (bound := fun _ => 11)
    (by decide) (by decide)
    (by
      intro t s ⟨hmem, hreg, hm, hcode, hpar⟩ ht0 hone' hlt _
      have htk : t < k := by rw [hreg R_K (by decide), hk] at hlt; exact hlt
      have hs_zero : s.reg R_ZERO = 0 := by rw [hreg R_ZERO (by decide), hzero]
      have hs_two : s.reg R_TWO = 2 := by rw [hreg R_TWO (by decide), htwo]
      have hs_val : s.reg R_VAL_BASE = valBase := by rw [hreg R_VAL_BASE (by decide), hval]
      have hs_mul : s.reg R_MUL_BASE = mulBase := by rw [hreg R_MUL_BASE (by decide), hmul]
      have htake : S.take (t + 1) = S.take t ++ [S[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have htake_len : (S.take t).length = t := by simp [Nat.min_eq_left (by omega : t ≤ S.length)]
      have hsub_step : maskSublist (S.take (t + 1)) mask =
          maskSublist (S.take t) mask ++ (if (mask / 2 ^ t) % 2 = 1 then [S[t]'(by omega)] else []) := by
        rw [htake, maskSublist_append_singleton, htake_len]
      have hb1 := Eval.binop (M := M) .rem R_S2 R_S0 R_TWO s
      set s1 : State := { s with reg := Function.update s.reg R_S2 (wordOp M .rem (s.reg R_S0) (s.reg R_TWO)) }
      have hs1_s2 : s1.reg R_S2 = (mask / 2 ^ t) % 2 := by simp [s1, wordOp, hm, hs_two]
      have hb2 := Eval.binop (M := M) .div R_S0 R_S0 R_TWO s1
      set s2 : State := { s1 with reg := Function.update s1.reg R_S0 (wordOp M .div (s1.reg R_S0) (s1.reg R_TWO)) }
      have hs2_s0 : s2.reg R_S0 = mask / 2 ^ (t + 1) := by
        simp [s2, s1, wordOp, hm, hs_two, R_S0, R_S2, R_TWO, Nat.div_div_eq_div_mul, pow_succ]
      have hs2_s2 : s2.reg R_S2 = (mask / 2 ^ t) % 2 := by
        simp [s2, Function.update_of_ne (by decide : R_S2 ≠ R_S0), hs1_s2]
      have hs2_reg : ∀ r < 39, s2.reg r = st.reg r := fun r hr => by
        simp [s2, s1, Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega),
          Function.update_of_ne (show r ≠ R_S2 by unfold R_S2; omega), hreg r hr]
      have hs2_code : s2.reg R_CODE = encList (maskSublist (S.take t) mask) := by
        simp [s2, s1, hcode, R_CODE, R_S0, R_S2]
      have hs2_par : s2.reg R_PAR = (maskSublist (S.take t) mask).length % 2 := by
        simp [s2, s1, hpar, R_PAR, R_S0, R_S2]
      have hs2_s1 : s2.reg R_S1 = t := by simp [s2, s1, ht0, R_S1, R_S0, R_S2]
      by_cases hbit : (mask / 2 ^ t) % 2 = 1
      · -- Bit is 1
        have hsub_prod : (maskSublist (S.take (t + 1)) mask).prod ≤ S.prod := by
          have hsbl : (maskSublist (S.take (t + 1)) mask).Sublist S :=
            (maskSublist_sublist _ _).trans (List.take_sublist _ _)
          exact Nat.le_of_dvd (List.prod_pos (fun x hx => by have := h2 x hx; omega)) (sublist_prod_dvd hsbl)
        have hsub_2 : ∀ g ∈ maskSublist (S.take (t + 1)) mask, 2 ≤ g := fun g hg =>
          h2 g ((List.take_sublist _ _).subset ((maskSublist_sublist _ _).subset hg))
        have hnew_lt : encList (maskSublist (S.take (t + 1)) mask) < M :=
          lt_of_lt_of_le (lt_of_lt_of_le (encList_lt hsub_2) (Nat.pow_le_pow_left hsub_prod 6)) (le_of_lt hM_prod)
        rw [hsub_step, if_pos hbit, encList_append_singleton] at hnew_lt
        have hc1 := Eval.binop (M := M) .add R_S3 R_MUL_BASE R_S1 s2
        set s3 : State := { s2 with reg := Function.update s2.reg R_S3 (wordOp M .add (s2.reg R_MUL_BASE) (s2.reg R_S1)) }
        have hs3_s3 : s3.reg R_S3 = mulBase + t := by
          simp [s3, wordOp, hs2_reg R_MUL_BASE (by decide), hmul, hs2_s1,
            Nat.mod_eq_of_lt (by omega : mulBase + t < M)]
        have hc2 := Eval.load (M := M) R_S4 R_S3 s3
        set s4 : State := { s3 with reg := Function.update s3.reg R_S4 (s3.mem (s3.reg R_S3)) }
        have hs4_s4 : s4.reg R_S4 = (encElem (S[t]'(by omega))).2 := by
          simp only [s4, Function.update_self, hs3_s3]
          simp [s3, s2, s1, hmem, (hvm t htk).2]
        have hc3 := Eval.binop (M := M) .add R_S5 R_VAL_BASE R_S1 s4
        set s5 : State := { s4 with reg := Function.update s4.reg R_S5 (wordOp M .add (s4.reg R_VAL_BASE) (s4.reg R_S1)) }
        have hs5_s5 : s5.reg R_S5 = valBase + t := by
          simp [s5, s4, s3, wordOp, hs2_reg R_VAL_BASE (by decide), hval, hs2_s1,
            Nat.mod_eq_of_lt (by omega : valBase + t < M)]
        have hc4 := Eval.load (M := M) R_S6 R_S5 s5
        set s6 : State := { s5 with reg := Function.update s5.reg R_S6 (s5.mem (s5.reg R_S5)) }
        have hs6_s6 : s6.reg R_S6 = (encElem (S[t]'(by omega))).1 := by
          simp only [s6, Function.update_self, hs5_s5]
          simp [s5, s4, s3, s2, s1, hmem, (hvm t htk).1]
        have hc5 := Eval.binop (M := M) .mul R_CODE R_CODE R_S4 s6
        set s7 : State := { s6 with reg := Function.update s6.reg R_CODE (wordOp M .mul (s6.reg R_CODE) (s6.reg R_S4)) }
        have hs7_code : s7.reg R_CODE = encList (maskSublist (S.take t) mask) * (encElem (S[t]'(by omega))).2 := by
          simp only [s7, Function.update_self, wordOp]
          have h6c : s6.reg R_CODE = encList (maskSublist (S.take t) mask) := by simp [s6, s5, s4, s3, hs2_code]
          have h64 : s6.reg R_S4 = (encElem (S[t]'(by omega))).2 := by simp [s6, s5, hs4_s4]
          rw [h6c, h64, Nat.mod_eq_of_lt (by omega)]
        have hc6 := Eval.binop (M := M) .add R_CODE R_CODE R_S6 s7
        set s8 : State := { s7 with reg := Function.update s7.reg R_CODE (wordOp M .add (s7.reg R_CODE) (s7.reg R_S6)) }
        have hs8_code : s8.reg R_CODE = encList (maskSublist (S.take (t + 1)) mask) := by
          rw [hsub_step, if_pos hbit, encList_append_singleton]
          simp only [s8, Function.update_self, wordOp, hs7_code]
          simp only [s7, Function.update_of_ne (by decide : R_S6 ≠ R_CODE), hs6_s6]
          exact Nat.mod_eq_of_lt hnew_lt
        have hc7 := Eval.binop (M := M) .sub R_PAR R_ONE R_PAR s8
        set s9 : State := { s8 with reg := Function.update s8.reg R_PAR (wordOp M .sub (s8.reg R_ONE) (s8.reg R_PAR)) }
        have hs9_par : s9.reg R_PAR = (maskSublist (S.take (t + 1)) mask).length % 2 := by
          rw [hsub_step, if_pos hbit, List.length_append, List.length_singleton]
          have h1 : s8.reg R_ONE = 1 := by
            simp [s8, s7, s6, s5, s4, s3, hs2_reg R_ONE (by decide), hone,
              R_ONE, R_CODE, R_S3, R_S4, R_S5, R_S6]
          have h2p : s8.reg R_PAR = (maskSublist (S.take t) mask).length % 2 := by
            simp [s8, s7, s6, s5, s4, s3, hs2_par, R_PAR, R_CODE, R_S3, R_S4, R_S5, R_S6]
          simp only [s9, Function.update_self, wordOp, h1, h2p]
          have hpar_le : (maskSublist (S.take t) mask).length % 2 ≤ 1 := by omega
          have heq : 1 + M - (maskSublist (S.take t) mask).length % 2 =
              (1 - (maskSublist (S.take t) mask).length % 2) + M := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        have hif := Eval.ifLT_true (M := M) (l := R_ZERO) (r := R_S2) (els := .nop)
          (by rw [hs2_reg R_ZERO (by decide), hzero, hs2_s2, hbit]; omega)
          (Eval.seq hc1 (Eval.seq hc2 (Eval.seq hc3 (Eval.seq hc4 (Eval.seq hc5 (Eval.seq hc6 hc7))))))
        refine ⟨s9, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))),
          Eval.seq hb1 (Eval.seq hb2 hif), by omega, ?_, ?_, ?_, ?_⟩
        · simp [s9, s8, s7, s6, s5, s4, s3, hs2_s1, R_S1, R_PAR, R_CODE, R_S3, R_S4, R_S5, R_S6]
        · simp [s9, s8, s7, s6, s5, s4, s3, hs2_reg R_K (by decide), hreg R_K (by decide),
            R_K, R_PAR, R_CODE, R_S3, R_S4, R_S5, R_S6]
        · simp [s9, s8, s7, s6, s5, s4, s3, hs2_reg R_ONE (by decide), hone,
            R_ONE, R_PAR, R_CODE, R_S3, R_S4, R_S5, R_S6]
        · refine ⟨hmem, ?_, ?_, ?_, ?_⟩
          · intro r hr
            simp [s9, s8, s7, s6, s5, s4, s3,
              Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
              Function.update_of_ne (show r ≠ R_PAR by unfold R_PAR; omega),
              Function.update_of_ne (show r ≠ R_CODE by unfold R_CODE; omega),
              Function.update_of_ne (show r ≠ R_S6 by unfold R_S6; omega),
              Function.update_of_ne (show r ≠ R_S5 by unfold R_S5; omega),
              Function.update_of_ne (show r ≠ R_S4 by unfold R_S4; omega),
              Function.update_of_ne (show r ≠ R_S3 by unfold R_S3; omega), hs2_reg r hr]
          · simp [s9, s8, s7, s6, s5, s4, s3, hs2_s0, R_S0, R_S1, R_PAR, R_CODE, R_S3, R_S4, R_S5, R_S6]
          · simp [s9, hs8_code, R_CODE, R_PAR, R_S1]
          · simp [hs9_par, R_PAR, R_S1]
      · -- Bit is 0
        have hbit0 : (mask / 2 ^ t) % 2 = 0 := by omega
        refine ⟨s2, 1 + (1 + (1 + 0 + 1)),
          Eval.seq hb1 (Eval.seq hb2
            (Eval.ifLT_false (by rw [hs2_reg R_ZERO (by decide), hzero, hs2_s2, hbit0]; omega) (Eval.nop s2))),
          by omega,
          hs2_s1, by rw [hs2_reg R_K (by decide), hreg R_K (by decide)],
          by rw [hs2_reg R_ONE (by decide), hone], ?_⟩
        refine ⟨hmem, ?_, ?_, ?_, ?_⟩
        · intro r hr; simp [Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hs2_reg r hr]
        · simp [Function.update_of_ne (by decide : R_S0 ≠ R_S1), hs2_s0]
        · rw [hsub_step, if_neg hbit, List.append_nil]
          simp [Function.update_of_ne (by decide : R_CODE ≠ R_S1), hs2_code]
        · rw [hsub_step, if_neg hbit, List.append_nil]
          simp [Function.update_of_ne (by decide : R_PAR ≠ R_S1), hs2_par])
    (lo := 0) (hi := k) (st := st4) (Nat.zero_le k) (by omega)
    (by simp [st4, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [st4, st3, st2, st1, hk, R_K, R_S1, R_PAR, R_CODE, R_S0])
    (by simp [st4, st3, st2, st1, hone, R_ONE, R_S1, R_PAR, R_CODE, R_S0])
    ⟨rfl,
     fun r hr => by simp [st4, st3, st2, st1,
       Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
       Function.update_of_ne (show r ≠ R_PAR by unfold R_PAR; omega),
       Function.update_of_ne (show r ≠ R_CODE by unfold R_CODE; omega),
       Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega)],
     by simp [st4, st3, st2, st1, wordOp, hmask, hzero, Nat.mod_eq_of_lt hmaskM, R_S0, R_S1, R_PAR, R_CODE],
     by simp [st4, st3, st2, Nat.mod_eq_of_lt (by omega : 0 < M), R_CODE, R_PAR, R_S1, maskSublist, encList],
     by simp [st4, st3, Nat.mod_eq_of_lt (by omega : 0 < M), R_PAR, R_S1, maskSublist]⟩
  obtain ⟨st5, t5, he5, ht5, _, _, _, hmem5, hreg5, _, hcode5, hpar5⟩ := hloop
  have htake_all : S.take k = S := List.take_of_length_le (by omega)
  rw [htake_all] at hcode5 hpar5
  refine ⟨st5, 1 + (1 + (1 + (1 + t5))), Eval.seq he1 (Eval.seq he2 (Eval.seq he3 (Eval.seq he4 he5))),
    ?_, hmem5, hreg5, hcode5, hpar5⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht5
  omega

/-! ### Subroutine 5: `bsearchStmt` -/

def bsearchStmt : Stmt :=
  stmts [
    sConst R_S0 0,
    sAdd R_S1 R_NUM_V R_ZERO,
    sAdd R_S2 R_S0 R_ONE,
    .whileLT R_S2 R_S1 (stmts [
      sAdd R_S3 R_S0 R_S1,
      sDiv R_S3 R_S3 R_TWO,
      sAdd R_S4 R_UNIQV_BASE R_S3,
      sLoad R_S5 R_S4,
      .ifLT R_UKEY R_S5
        (sAdd R_S1 R_S3 R_ZERO)
        (sAdd R_S0 R_S3 R_ZERO),
      sAdd R_S2 R_S0 R_ONE
    ]),
    sAdd R_TMP R_S0 R_ZERO
  ]

lemma bsearchStmt_writesMem : bsearchStmt.writesMem = false := rfl
lemma bsearchStmt_writesRegLt : bsearchStmt.writesRegLt 44 = false := rfl

lemma bsearch_log2_step {span : ℕ} (h : 1 ≤ span) :
    (span / 2).log2 + 1 ≤ span.log2 + 1 ∧ (2 ≤ span → (span / 2).log2 + 1 = span.log2) := by
  constructor
  · exact Nat.add_le_add_right (log2_mono (Nat.div_le_self _ _)) 1
  · intro h2
    have hlt1 : span / 2 < 2 ^ ((span / 2).log2 + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hle1 : 2 ^ (span / 2).log2 ≤ span / 2 := Nat.log2_self_le (by omega)
    have hlt2 : span < 2 ^ ((span / 2).log2 + 2) := by
      rw [pow_succ']
      omega
    have hle2 : 2 ^ ((span / 2).log2 + 1) ≤ span := by
      rw [pow_succ']
      omega
    have ha : (span / 2).log2 + 1 ≤ span.log2 := (Nat.le_log2 (by omega)).mpr hle2
    have hb : span.log2 < (span / 2).log2 + 2 := (Nat.log2_lt (by omega)).mpr hlt2
    omega

lemma eval_bsearchStmt {M uniqVBase numV key idx : ℕ} {U : List ℕ} {st : State}
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1) (htwo : st.reg R_TWO = 2)
    (hnumV : st.reg R_NUM_V = numV) (hubase : st.reg R_UNIQV_BASE = uniqVBase)
    (hkey : st.reg R_UKEY = key)
    (hlen : U.length = numV) (hp : U.Pairwise (· < ·))
    (hU : ∀ t (ht : t < numV), st.mem (uniqVBase + t) = U[t]'(by omega))
    (hidx : idx < numV) (hval : U[idx]'(by omega) = key)
    (hM_numV : 2 * numV < M) (hM_addr : uniqVBase + numV < M) :
    ∃ st' t, Eval M bsearchStmt st st' t ∧
      t ≤ 12 * (numV.log2 + 1) + 10 ∧
      st'.mem = st.mem ∧
      (∀ r < 44, st'.reg r = st.reg r) ∧
      st'.reg R_TMP = idx := by
  have hmono : ∀ a b (ha : a < numV) (hb : b < numV), a < b → U[a]'(by omega) < U[b]'(by omega) := by
    intro a b ha hb hab
    exact (List.pairwise_iff_getElem.mp hp) a b (by omega) (by omega) hab
  have he1 := Eval.const (M := M) R_S0 0 st
  set st1 : State := { st with reg := Function.update st.reg R_S0 (0 % M) }
  have he2 := Eval.binop (M := M) .add R_S1 R_NUM_V R_ZERO st1
  set st2 : State := { st1 with reg := Function.update st1.reg R_S1 (wordOp M .add (st1.reg R_NUM_V) (st1.reg R_ZERO)) }
  have he3 := Eval.binop (M := M) .add R_S2 R_S0 R_ONE st2
  set st3 : State := { st2 with reg := Function.update st2.reg R_S2 (wordOp M .add (st2.reg R_S0) (st2.reg R_ONE)) }
  have hloop_aux : ∀ span lo hi (s : State),
      hi - lo - 1 = span → lo ≤ idx → idx < hi → hi ≤ numV →
      s.mem = st.mem → (∀ r < 44, s.reg r = st.reg r) →
      s.reg R_S0 = lo → s.reg R_S1 = hi → s.reg R_S2 = lo + 1 →
      ∃ s' t, Eval M (.whileLT R_S2 R_S1 (stmts [
        sAdd R_S3 R_S0 R_S1,
        sDiv R_S3 R_S3 R_TWO,
        sAdd R_S4 R_UNIQV_BASE R_S3,
        sLoad R_S5 R_S4,
        .ifLT R_UKEY R_S5
          (sAdd R_S1 R_S3 R_ZERO)
          (sAdd R_S0 R_S3 R_ZERO),
        sAdd R_S2 R_S0 R_ONE
      ])) s s' t ∧
        t ≤ 12 * (if span = 0 then 0 else span.log2 + 1) + 2 ∧
        s'.mem = st.mem ∧ (∀ r < 44, s'.reg r = st.reg r) ∧ s'.reg R_S0 = idx := by
    intro span
    induction span using Nat.strong_induction_on with
    | h span ih =>
        intro lo hi s hspan hlo hhi hnum hm hr hs0 hs1 hs2
        by_cases hsp0 : span = 0
        · have hdone : ¬ (lo + 1 < hi) := by omega
          have heq : lo = idx := by omega
          refine ⟨s, 2, Eval.whileLT_false (by rw [hs2, hs1]; exact hdone),
            by simp [hsp0], hm, hr, by rw [hs0, heq]⟩
        · have hlt : lo + 1 < hi := by omega
          have hmid_lo : lo < (lo + hi) / 2 := by omega
          have hmid_hi : (lo + hi) / 2 < hi := by omega
          have hb1 := Eval.binop (M := M) .add R_S3 R_S0 R_S1 s
          set s1 : State := { s with reg := Function.update s.reg R_S3 (wordOp M .add (s.reg R_S0) (s.reg R_S1)) }
          have hs1_s3 : s1.reg R_S3 = lo + hi := by
            simp [s1, wordOp, hs0, hs1, Nat.mod_eq_of_lt (by omega : lo + hi < M)]
          have hb2 := Eval.binop (M := M) .div R_S3 R_S3 R_TWO s1
          set s2 : State := { s1 with reg := Function.update s1.reg R_S3 (wordOp M .div (s1.reg R_S3) (s1.reg R_TWO)) }
          have hs2_s3 : s2.reg R_S3 = (lo + hi) / 2 := by
            simp only [s2, Function.update_self, wordOp, hs1_s3]
            simp [s1, hr R_TWO (by decide), htwo]
          have hb3 := Eval.binop (M := M) .add R_S4 R_UNIQV_BASE R_S3 s2
          set s3 : State := { s2 with reg := Function.update s2.reg R_S4 (wordOp M .add (s2.reg R_UNIQV_BASE) (s2.reg R_S3)) }
          have hs3_s4 : s3.reg R_S4 = uniqVBase + (lo + hi) / 2 := by
            simp only [s3, Function.update_self, wordOp, hs2_s3]
            simp [s2, s1, hr R_UNIQV_BASE (by decide), hubase,
              Nat.mod_eq_of_lt (by omega : uniqVBase + (lo + hi) / 2 < M)]
          have hb4 := Eval.load (M := M) R_S5 R_S4 s3
          set s4 : State := { s3 with reg := Function.update s3.reg R_S5 (s3.mem (s3.reg R_S4)) }
          have hs4_s5 : s4.reg R_S5 = U[(lo + hi) / 2]'(by omega) := by
            simp only [s4, Function.update_self, hs3_s4]
            simp [s3, s2, s1, hm, hU ((lo + hi) / 2) (by omega)]
          have hs4_reg : ∀ r < 44, s4.reg r = st.reg r := fun r hr' => by
            simp [s4, s3, s2, s1,
              Function.update_of_ne (show r ≠ R_S5 by dsimp only [R_S5]; omega),
              Function.update_of_ne (show r ≠ R_S4 by dsimp only [R_S4]; omega),
              Function.update_of_ne (show r ≠ R_S3 by dsimp only [R_S3]; omega), hr r hr']
          have hs4_s0 : s4.reg R_S0 = lo := by simp [s4, s3, s2, s1, hs0]
          have hs4_s1 : s4.reg R_S1 = hi := by simp [s4, s3, s2, s1, hs1]
          have hs4_s3 : s4.reg R_S3 = (lo + hi) / 2 := by simp [s4, s3, hs2_s3]
          have hlog_step : (if span / 2 = 0 then 0 else (span / 2).log2 + 1) + 1 ≤ span.log2 + 1 := by
            by_cases hsp2 : span < 2
            · have h0 : span / 2 = 0 := by omega
              simp [h0]
            · have hne0 : span / 2 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]
              have := (bsearch_log2_step (by omega : 1 ≤ span)).2 (by omega)
              omega
          by_cases hcmp : key < U[(lo + hi) / 2]'(by omega)
          · -- key < U[mid] => idx < mid, hi := mid
            have hidx_lt : idx < (lo + hi) / 2 := by
              by_contra hge
              rcases eq_or_lt_of_le (show (lo + hi) / 2 ≤ idx by omega) with heq | hgt
              · have hval' : U[(lo + hi) / 2]'(by omega) = key := by simpa [heq] using hval
                rw [hval'] at hcmp
                exact lt_irrefl _ hcmp
              · have := hmono _ _ (by omega) hidx hgt; rw [hval] at this; omega
            have hc1 := Eval.binop (M := M) .add R_S1 R_S3 R_ZERO s4
            set s5 : State := { s4 with reg := Function.update s4.reg R_S1 (wordOp M .add (s4.reg R_S3) (s4.reg R_ZERO)) }
            have hs5_s1 : s5.reg R_S1 = (lo + hi) / 2 := by
              simp [s5, wordOp, hs4_s3, hs4_reg R_ZERO (by decide), hzero,
                Nat.mod_eq_of_lt (by omega : (lo + hi) / 2 < M)]
            have hb6 := Eval.binop (M := M) .add R_S2 R_S0 R_ONE s5
            set s6 : State := { s5 with reg := Function.update s5.reg R_S2 (wordOp M .add (s5.reg R_S0) (s5.reg R_ONE)) }
            have hs6_s2 : s6.reg R_S2 = lo + 1 := by
              simp [s6, s5, wordOp, hs4_s0, hs4_reg R_ONE (by decide), hone,
                Nat.mod_eq_of_lt (by omega : lo + 1 < M)]
            have hspan' : (lo + hi) / 2 - lo - 1 ≤ span / 2 := by omega
            set span' := (lo + hi) / 2 - lo - 1
            have hspan'_lt : span' < span := by omega
            obtain ⟨s7, t7, he7, ht7, hm7, hr7, hs7⟩ := ih span' hspan'_lt lo ((lo + hi) / 2) s6
              rfl hlo hidx_lt (by omega) hm
              (fun r hr' => by simp [s6, s5,
                Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega),
                Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega), hs4_reg r hr'])
              (by simp [s6, s5, hs4_s0])
              (by simp [s6, hs5_s1]) hs6_s2
            have hlog_mono : (if span' = 0 then 0 else span'.log2 + 1) ≤
                (if span / 2 = 0 then 0 else (span / 2).log2 + 1) := by
              split_ifs with h1 h2
              · exact le_rfl
              · exact Nat.zero_le _
              · omega
              · exact Nat.add_le_add_right (log2_mono hspan') 1
            refine ⟨s7, 1 + (1 + (1 + (1 + (1 + ((1 + 1) + 1))))) + 1 + t7,
              Eval.whileLT_true (by rw [hs2, hs1]; exact hlt)
                (Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4
                  (Eval.seq (Eval.ifLT_true
                    (by rw [hs4_reg R_UKEY (by decide), hkey, hs4_s5]; exact hcmp) hc1) hb6)))))
                he7, ?_, hm7, hr7, hs7⟩
            simp only [hsp0, ↓reduceIte]
            omega
          · -- U[mid] <= key => mid <= idx, lo := mid
            have hidx_ge : (lo + hi) / 2 ≤ idx := by
              by_contra hlt'
              have := hmono idx ((lo + hi) / 2) hidx (by omega) (by omega)
              rw [hval] at this
              exact hcmp this
            have hc1 := Eval.binop (M := M) .add R_S0 R_S3 R_ZERO s4
            set s5 : State := { s4 with reg := Function.update s4.reg R_S0 (wordOp M .add (s4.reg R_S3) (s4.reg R_ZERO)) }
            have hs5_s0 : s5.reg R_S0 = (lo + hi) / 2 := by
              simp [s5, wordOp, hs4_s3, hs4_reg R_ZERO (by decide), hzero,
                Nat.mod_eq_of_lt (by omega : (lo + hi) / 2 < M)]
            have hb6 := Eval.binop (M := M) .add R_S2 R_S0 R_ONE s5
            set s6 : State := { s5 with reg := Function.update s5.reg R_S2 (wordOp M .add (s5.reg R_S0) (s5.reg R_ONE)) }
            have hs6_s2 : s6.reg R_S2 = (lo + hi) / 2 + 1 := by
              simp only [s6, Function.update_self, wordOp, hs5_s0]
              simp [s5, hs4_reg R_ONE (by decide), hone,
                Nat.mod_eq_of_lt (by omega : (lo + hi) / 2 + 1 < M)]
            have hspan' : hi - (lo + hi) / 2 - 1 ≤ span / 2 := by omega
            set span' := hi - (lo + hi) / 2 - 1
            have hspan'_lt : span' < span := by omega
            obtain ⟨s7, t7, he7, ht7, hm7, hr7, hs7⟩ := ih span' hspan'_lt ((lo + hi) / 2) hi s6
              rfl hidx_ge hhi hnum hm
              (fun r hr' => by simp [s6, s5,
                Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega),
                Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega), hs4_reg r hr'])
              (by simp [s6, hs5_s0])
              (by simp [s6, s5, hs4_s1]) hs6_s2
            have hlog_mono : (if span' = 0 then 0 else span'.log2 + 1) ≤
                (if span / 2 = 0 then 0 else (span / 2).log2 + 1) := by
              split_ifs with h1 h2
              · exact le_rfl
              · exact Nat.zero_le _
              · omega
              · exact Nat.add_le_add_right (log2_mono hspan') 1
            refine ⟨s7, 1 + (1 + (1 + (1 + (1 + ((1 + 1 + 1) + 1))))) + 1 + t7,
              Eval.whileLT_true (by rw [hs2, hs1]; exact hlt)
                (Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4
                  (Eval.seq (Eval.ifLT_false
                    (by rw [hs4_reg R_UKEY (by decide), hkey, hs4_s5]; exact hcmp) hc1) hb6)))))
                he7, ?_, hm7, hr7, hs7⟩
            simp only [hsp0, ↓reduceIte]
            omega
  obtain ⟨st4, t4, he4, ht4, hm4, hr4, hs0_4⟩ :=
    hloop_aux (numV - 1) 0 numV st3 (by omega) (Nat.zero_le _) hidx le_rfl rfl
      (fun r hr => by simp [st3, st2, st1,
        Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega),
        Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega),
        Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega)])
      (by simp [st3, st2, st1, Nat.mod_eq_of_lt (by omega : 0 < M)])
      (by simp [st3, st2, st1, wordOp, hnumV, hzero, Nat.mod_eq_of_lt (by omega : numV < M)])
      (by simp [st3, st2, st1, wordOp, hone, Nat.mod_eq_of_lt (by omega : 0 < M),
            Nat.mod_eq_of_lt (by omega : 1 < M)])
  have he5 := Eval.binop (M := M) .add R_TMP R_S0 R_ZERO st4
  set st5 : State := { st4 with reg := Function.update st4.reg R_TMP (wordOp M .add (st4.reg R_S0) (st4.reg R_ZERO)) }
  have hlog_le : (if numV - 1 = 0 then 0 else (numV - 1).log2 + 1) ≤ numV.log2 + 1 := by
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (log2_mono (Nat.sub_le _ _)) 1
  refine ⟨st5, 1 + (1 + (1 + (t4 + 1))),
    Eval.seq he1 (Eval.seq he2 (Eval.seq he3 (Eval.seq he4 he5))), ?_, hm4,
    fun r hr => by simp [st5, Function.update_of_ne (show r ≠ R_TMP by unfold R_TMP; omega), hr4 r hr],
    by simp [st5, wordOp, hs0_4, hr4 R_ZERO (by decide), hzero,
          Nat.mod_eq_of_lt (by omega : idx < M)]⟩
  omega

/-! ### Subroutine 6: `mergeSortStmt` and `dedupStmt` -/

def mergeSortStmt (srcBaseReg tmpBaseReg lenReg : ℕ) : Stmt :=
  .ifLT R_ONE lenReg (stmts [
    sConst R_S0 1,
    .whileLT R_S0 lenReg (stmts [
      sConst R_S1 0,
      .whileLT R_S1 lenReg (stmts [
        sAdd R_S2 R_S1 R_S0,
        .ifLT lenReg R_S2 (sAdd R_S2 lenReg R_ZERO) .nop,
        sAdd R_S3 R_S2 R_S0,
        .ifLT lenReg R_S3 (sAdd R_S3 lenReg R_ZERO) .nop,
        sAdd R_S4 R_S1 R_ZERO,
        sAdd R_S5 R_S2 R_ZERO,
        sAdd R_S6 R_S1 R_ZERO,
        whileInc R_S6 R_S3 R_ONE (
          .ifLT R_S4 R_S2
            (.ifLT R_S5 R_S3
              (stmts [
                sAdd R_S7 srcBaseReg R_S4,
                sLoad R_S8 R_S7,
                sAdd R_S9 srcBaseReg R_S5,
                sLoad R_S10 R_S9,
                sAdd R_S11 tmpBaseReg R_S6,
                .ifLT R_S10 R_S8
                  (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
                  (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
              ])
              (stmts [
                sAdd R_S7 srcBaseReg R_S4,
                sLoad R_S8 R_S7,
                sAdd R_S11 tmpBaseReg R_S6,
                sStore R_S11 R_S8,
                sAdd R_S4 R_S4 R_ONE
              ]))
            (stmts [
              sAdd R_S9 srcBaseReg R_S5,
              sLoad R_S10 R_S9,
              sAdd R_S11 tmpBaseReg R_S6,
              sStore R_S11 R_S10,
              sAdd R_S5 R_S5 R_ONE
            ])
        ),
        sAdd R_S1 R_S3 R_ZERO
      ]),
      sConst R_S1 0,
      whileInc R_S1 lenReg R_ONE (stmts [
        sAdd R_S7 tmpBaseReg R_S1,
        sLoad R_S8 R_S7,
        sAdd R_S9 srcBaseReg R_S1,
        sStore R_S9 R_S8
      ]),
      sAdd R_S0 R_S0 R_S0
    ])
  ]) .nop

lemma eval_mergeBlock {M srcBaseReg tmpBaseReg srcBase tmpBase left mid right : ℕ} {st : State}
    (hsrc_lt : srcBaseReg < 50) (htmp_lt : tmpBaseReg < 50)
    (hone : st.reg R_ONE = 1)
    (hsrc : st.reg srcBaseReg = srcBase) (htmp : st.reg tmpBaseReg = tmpBase)
    (hmid_reg : st.reg R_S2 = mid) (hright_reg : st.reg R_S3 = right)
    (hp_reg : st.reg R_S4 = left) (hq_reg : st.reg R_S5 = mid) (hout_reg : st.reg R_S6 = left)
    (hord : left ≤ mid ∧ mid ≤ right)
    (hdisj : srcBase + right ≤ tmpBase ∨ tmpBase + right ≤ srcBase)
    (hM_src : srcBase + right < M) (hM_tmp : tmpBase + right < M) (hM_r : right < M)
    (hsortL : ∀ a b, left ≤ a → a ≤ b → b < mid → st.mem (srcBase + a) ≤ st.mem (srcBase + b))
    (hsortR : ∀ a b, mid ≤ a → a ≤ b → b < right → st.mem (srcBase + a) ≤ st.mem (srcBase + b)) :
    ∃ st' t, Eval M (whileInc R_S6 R_S3 R_ONE (
        .ifLT R_S4 R_S2
          (.ifLT R_S5 R_S3
            (stmts [
              sAdd R_S7 srcBaseReg R_S4,
              sLoad R_S8 R_S7,
              sAdd R_S9 srcBaseReg R_S5,
              sLoad R_S10 R_S9,
              sAdd R_S11 tmpBaseReg R_S6,
              .ifLT R_S10 R_S8
                (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
                (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
            ])
            (stmts [
              sAdd R_S7 srcBaseReg R_S4,
              sLoad R_S8 R_S7,
              sAdd R_S11 tmpBaseReg R_S6,
              sStore R_S11 R_S8,
              sAdd R_S4 R_S4 R_ONE
            ]))
          (stmts [
            sAdd R_S9 srcBaseReg R_S5,
            sLoad R_S10 R_S9,
            sAdd R_S11 tmpBaseReg R_S6,
            sStore R_S11 R_S10,
            sAdd R_S5 R_S5 R_ONE
          ])
      )) st st' t ∧
      t ≤ 15 * (right - left) + 2 ∧
      (∀ r < 54, st'.reg r = st.reg r) ∧
      (∀ a, a < tmpBase + left ∨ tmpBase + right ≤ a → st'.mem a = st.mem a) ∧
      (∀ a b, left ≤ a → a ≤ b → b < right → st'.mem (tmpBase + a) ≤ st'.mem (tmpBase + b)) ∧
      (∀ x, (∃ k, left ≤ k ∧ k < right ∧ st'.mem (tmpBase + k) = x) ↔
            (∃ k, left ≤ k ∧ k < right ∧ st.mem (srcBase + k) = x)) := by
  let Inv (out : ℕ) (s : State) : Prop :=
    (∀ r < 54, s.reg r = st.reg r) ∧
    (∀ a, a < tmpBase + left ∨ tmpBase + right ≤ a → s.mem a = st.mem a) ∧
    left ≤ out ∧
    left ≤ s.reg R_S4 ∧ s.reg R_S4 ≤ mid ∧
    mid ≤ s.reg R_S5 ∧ s.reg R_S5 ≤ right ∧
    (s.reg R_S4 - left) + (s.reg R_S5 - mid) = out - left ∧
    (∀ a b, left ≤ a → a ≤ b → b < out → s.mem (tmpBase + a) ≤ s.mem (tmpBase + b)) ∧
    (∀ a, left ≤ a → a < out → s.reg R_S4 < mid → s.mem (tmpBase + a) ≤ st.mem (srcBase + s.reg R_S4)) ∧
    (∀ a, left ≤ a → a < out → s.reg R_S5 < right → s.mem (tmpBase + a) ≤ st.mem (srcBase + s.reg R_S5)) ∧
    (∀ x, (∃ k, left ≤ k ∧ k < out ∧ s.mem (tmpBase + k) = x) ↔
          ((∃ i, left ≤ i ∧ i < s.reg R_S4 ∧ st.mem (srcBase + i) = x) ∨
           (∃ j, mid ≤ j ∧ j < s.reg R_S5 ∧ st.mem (srcBase + j) = x)))
  have hloop := eval_whileInc (M := M) (idx := R_S6) (stop := R_S3) (rOne := R_ONE)
    (body :=
      .ifLT R_S4 R_S2
        (.ifLT R_S5 R_S3
          (stmts [
            sAdd R_S7 srcBaseReg R_S4,
            sLoad R_S8 R_S7,
            sAdd R_S9 srcBaseReg R_S5,
            sLoad R_S10 R_S9,
            sAdd R_S11 tmpBaseReg R_S6,
            .ifLT R_S10 R_S8
              (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
              (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
          ])
          (stmts [
            sAdd R_S7 srcBaseReg R_S4,
            sLoad R_S8 R_S7,
            sAdd R_S11 tmpBaseReg R_S6,
            sStore R_S11 R_S8,
            sAdd R_S4 R_S4 R_ONE
          ]))
        (stmts [
          sAdd R_S9 srcBaseReg R_S5,
          sLoad R_S10 R_S9,
          sAdd R_S11 tmpBaseReg R_S6,
          sStore R_S11 R_S10,
          sAdd R_S5 R_S5 R_ONE
        ]))
    (Inv := Inv) (bound := fun _ => 12) (by decide) (by decide)
    (by
      intro out s ⟨hreg, hframe, hout_ge, hpL, hpM, hqM, hqR, hsum, hsort, hleP, hleQ, hset⟩ hout hone' hlt _
      have hout_lt : out < right := by rw [hreg R_S3 (by decide), hright_reg] at hlt; exact hlt
      have hs_src : s.reg srcBaseReg = srcBase := by rw [hreg srcBaseReg (by omega), hsrc]
      have hs_tmp : s.reg tmpBaseReg = tmpBase := by rw [hreg tmpBaseReg (by omega), htmp]
      have hs_mid : s.reg R_S2 = mid := by rw [hreg R_S2 (by decide), hmid_reg]
      have hs_right : s.reg R_S3 = right := by rw [hreg R_S3 (by decide), hright_reg]
      set p := s.reg R_S4 with hp_eq
      set q := s.reg R_S5 with hq_eq
      have hpL' : left ≤ p := hpL
      have hpM' : p ≤ mid := hpM
      have hqM' : mid ≤ q := hqM
      have hqR' : q ≤ right := hqR
      have hsum' : (p - left) + (q - mid) = out - left := hsum
      have hsrc_same : ∀ i, i < right → s.mem (srcBase + i) = st.mem (srcBase + i) := fun i hi =>
        hframe (srcBase + i) (by rcases hdisj with h | h <;> [left; right] <;> omega)
      by_cases hpm : p < mid
      · by_cases hqr : q < right
        · -- Both p < mid and q < right
          have ha1 := Eval.binop (M := M) .add R_S7 srcBaseReg R_S4 s
          set s1 : State := { s with reg := Function.update s.reg R_S7 (wordOp M .add (s.reg srcBaseReg) (s.reg R_S4)) }
          have hs1_s7 : s1.reg R_S7 = srcBase + p := by
            simp [s1, wordOp, hs_src, ← hp_eq, Nat.mod_eq_of_lt (by omega : srcBase + p < M)]
          have ha2 := Eval.load (M := M) R_S8 R_S7 s1
          set s2 : State := { s1 with reg := Function.update s1.reg R_S8 (s1.mem (s1.reg R_S7)) }
          have hs2_s8 : s2.reg R_S8 = st.mem (srcBase + p) := by
            simp only [s2, Function.update_self, hs1_s7]
            simp [s1, hsrc_same p (by omega)]
          have ha3 := Eval.binop (M := M) .add R_S9 srcBaseReg R_S5 s2
          set s3 : State := { s2 with reg := Function.update s2.reg R_S9 (wordOp M .add (s2.reg srcBaseReg) (s2.reg R_S5)) }
          have hs3_s9 : s3.reg R_S9 = srcBase + q := by
            simp [s3, s2, s1, wordOp, hs_src, ← hq_eq,
              Function.update_of_ne (show srcBaseReg ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show srcBaseReg ≠ R_S7 by dsimp only [R_S7]; omega),
              Nat.mod_eq_of_lt (by omega : srcBase + q < M)]
          have ha4 := Eval.load (M := M) R_S10 R_S9 s3
          set s4 : State := { s3 with reg := Function.update s3.reg R_S10 (s3.mem (s3.reg R_S9)) }
          have hs4_s10 : s4.reg R_S10 = st.mem (srcBase + q) := by
            simp only [s4, Function.update_self, hs3_s9]
            simp [s3, s2, s1, hsrc_same q hqr]
          have ha5 := Eval.binop (M := M) .add R_S11 tmpBaseReg R_S6 s4
          set s5 : State := { s4 with reg := Function.update s4.reg R_S11 (wordOp M .add (s4.reg tmpBaseReg) (s4.reg R_S6)) }
          have hs5_s11 : s5.reg R_S11 = tmpBase + out := by
            simp [s5, s4, s3, s2, s1, wordOp, hs_tmp, hout,
              Function.update_of_ne (show tmpBaseReg ≠ R_S10 by dsimp only [R_S10]; omega),
              Function.update_of_ne (show tmpBaseReg ≠ R_S9 by dsimp only [R_S9]; omega),
              Function.update_of_ne (show tmpBaseReg ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show tmpBaseReg ≠ R_S7 by dsimp only [R_S7]; omega),
              Nat.mod_eq_of_lt (by omega : tmpBase + out < M)]
          have hs5_s8 : s5.reg R_S8 = st.mem (srcBase + p) := by
            simp [s5, s4, s3, hs2_s8]
          have hs5_s10 : s5.reg R_S10 = st.mem (srcBase + q) := by
            simp [s5, hs4_s10]
          have hs5_reg : ∀ r < 57, s5.reg r = s.reg r := fun r hr => by
            simp [s5, s4, s3, s2, s1,
              Function.update_of_ne (show r ≠ R_S11 by dsimp only [R_S11]; omega),
              Function.update_of_ne (show r ≠ R_S10 by dsimp only [R_S10]; omega),
              Function.update_of_ne (show r ≠ R_S9 by dsimp only [R_S9]; omega),
              Function.update_of_ne (show r ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show r ≠ R_S7 by dsimp only [R_S7]; omega)]
          by_cases hcmp : st.mem (srcBase + q) < st.mem (srcBase + p)
          · -- Pick q
            have hb1 := Eval.store (M := M) R_S11 R_S10 s5
            set s6 : State := { s5 with mem := Function.update s5.mem (s5.reg R_S11) (s5.reg R_S10) }
            have hb2 := Eval.binop (M := M) .add R_S5 R_S5 R_ONE s6
            set s7 : State := { s6 with reg := Function.update s6.reg R_S5 (wordOp M .add (s6.reg R_S5) (s6.reg R_ONE)) }
            have hs7_s4 : s7.reg R_S4 = p := by simp [s7, s6, hs5_reg R_S4 (by decide), ← hp_eq]
            have hs7_s5 : s7.reg R_S5 = q + 1 := by
              simp [s7, s6, wordOp, hs5_reg R_S5 (by decide), ← hq_eq, hs5_reg R_ONE (by decide), hone',
                Nat.mod_eq_of_lt (by omega : q + 1 < M)]
            have hs7_mem : ∀ a, s7.mem a = if a = tmpBase + out then st.mem (srcBase + q) else s.mem a := by
              intro a
              simp only [s7, s6, hs5_s11, hs5_s10]
              simp only [s5, s4, s3, s2, s1]
              by_cases ha : a = tmpBase + out
              · simp [ha]
              · simp [ha, Function.update_of_ne ha]
            refine ⟨s7, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))),
              Eval.ifLT_true (by rw [hs_mid]; exact hpm)
                (Eval.ifLT_true (by rw [hs_right]; exact hqr)
                  (Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 (Eval.seq ha4 (Eval.seq ha5
                    (Eval.ifLT_true (by rw [hs5_s10, hs5_s8]; exact hcmp) (Eval.seq hb1 hb2)))))))),
              by omega,
              by simp [s7, s6, hs5_reg R_S6 (by decide), hout],
              by simp [s7, s6, hs5_reg R_S3 (by decide)],
              by simp [s7, s6, hs5_reg R_ONE (by decide), hone'], ?_⟩
            refine ⟨fun r hr => by simp [s7, s6,
                Function.update_of_ne (show r ≠ R_S6 by dsimp only [R_S6]; omega),
                Function.update_of_ne (show r ≠ R_S5 by dsimp only [R_S5]; omega),
                hs5_reg r (by omega), hreg r hr],
              fun a ha => by
                rw [hs7_mem a]; simp [show a ≠ tmpBase + out by omega, hframe a ha],
              by omega,
              by simp [hs7_s4, hpL'],
              by simp [hs7_s4, hpM'],
              by simp [hs7_s5]; omega,
              by simp [hs7_s5]; omega,
              by simp [hs7_s4, hs7_s5]; omega,
              ?_, ?_, ?_, ?_⟩
            · intro a b ha hab hbo
              rw [hs7_mem (tmpBase + a), hs7_mem (tmpBase + b)]
              by_cases hbo' : b = out
              · by_cases hao : a = out
                · simp [hao, hbo']
                · simp only [hbo', ↓reduceIte, show tmpBase + a ≠ tmpBase + out by omega]
                  exact hleQ a ha (by omega) hqr
              · simp only [show tmpBase + a ≠ tmpBase + out by omega,
                  show tmpBase + b ≠ tmpBase + out by omega, ↓reduceIte]
                exact hsort a b ha hab (by omega)
            · intro a ha hao hpm''
              simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6), hs7_s4] at hpm'' ⊢
              rw [hs7_mem (tmpBase + a)]
              by_cases ha' : a = out
              · simp [ha']; omega
              · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
                exact hleP a ha (by omega) hpm''
            · intro a ha hao hqr''
              simp only [Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs7_s5] at hqr'' ⊢
              rw [hs7_mem (tmpBase + a)]
              by_cases ha' : a = out
              · simp only [ha', ↓reduceIte]
                exact hsortR q (q + 1) hqM' (by omega) hqr''
              · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
                exact le_trans (hleQ a ha (by omega) hqr) (hsortR q (q + 1) hqM' (by omega) hqr'')
            · intro x
              simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6),
                Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs7_s4, hs7_s5]
              constructor
              · rintro ⟨k, hk1, hk2, rfl⟩
                rw [hs7_mem (tmpBase + k)]
                by_cases hko : k = out
                · simp only [hko, ↓reduceIte]
                  exact Or.inr ⟨q, hqM', by omega, rfl⟩
                · simp only [show tmpBase + k ≠ tmpBase + out by omega, ↓reduceIte]
                  rcases (hset _).mp ⟨k, hk1, by omega, rfl⟩ with ⟨i, hi1, hi2, hi3⟩ | ⟨j, hj1, hj2, hj3⟩
                  · exact Or.inl ⟨i, hi1, hi2, hi3⟩
                  · exact Or.inr ⟨j, hj1, by omega, hj3⟩
              · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩)
                · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inl ⟨i, hi1, hi2, rfl⟩)
                  refine ⟨k, hk1, by omega, ?_⟩
                  rw [hs7_mem]; simp [show k ≠ out by omega, hk3]
                · by_cases hjq : j = q
                  · refine ⟨out, by omega, by omega, ?_⟩
                    rw [hs7_mem]; simp [hjq]
                  · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inr ⟨j, hj1, by omega, rfl⟩)
                    refine ⟨k, hk1, by omega, ?_⟩
                    rw [hs7_mem]; simp [show k ≠ out by omega, hk3]
          · -- Pick p (st.mem (srcBase + p) <= st.mem (srcBase + q))
            have hb1 := Eval.store (M := M) R_S11 R_S8 s5
            set s6 : State := { s5 with mem := Function.update s5.mem (s5.reg R_S11) (s5.reg R_S8) }
            have hb2 := Eval.binop (M := M) .add R_S4 R_S4 R_ONE s6
            set s7 : State := { s6 with reg := Function.update s6.reg R_S4 (wordOp M .add (s6.reg R_S4) (s6.reg R_ONE)) }
            have hs7_s4 : s7.reg R_S4 = p + 1 := by
              simp [s7, s6, wordOp, hs5_reg R_S4 (by decide), ← hp_eq, hs5_reg R_ONE (by decide), hone',
                Nat.mod_eq_of_lt (by omega : p + 1 < M)]
            have hs7_s5 : s7.reg R_S5 = q := by simp [s7, s6, hs5_reg R_S5 (by decide), ← hq_eq]
            have hs7_mem : ∀ a, s7.mem a = if a = tmpBase + out then st.mem (srcBase + p) else s.mem a := by
              intro a
              simp only [s7, s6, hs5_s11, hs5_s8]
              simp only [s5, s4, s3, s2, s1]
              by_cases ha : a = tmpBase + out
              · simp [ha]
              · simp [ha, Function.update_of_ne ha]
            refine ⟨s7, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1) + 1))))))),
              Eval.ifLT_true (by rw [hs_mid]; exact hpm)
                (Eval.ifLT_true (by rw [hs_right]; exact hqr)
                  (Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 (Eval.seq ha4 (Eval.seq ha5
                    (Eval.ifLT_false (by rw [hs5_s10, hs5_s8]; exact hcmp) (Eval.seq hb1 hb2)))))))),
              by omega,
              by simp [s7, s6, hs5_reg R_S6 (by decide), hout],
              by simp [s7, s6, hs5_reg R_S3 (by decide)],
              by simp [s7, s6, hs5_reg R_ONE (by decide), hone'], ?_⟩
            refine ⟨fun r hr => by simp [s7, s6,
                Function.update_of_ne (show r ≠ R_S6 by dsimp only [R_S6]; omega),
                Function.update_of_ne (show r ≠ R_S4 by dsimp only [R_S4]; omega),
                hs5_reg r (by omega), hreg r hr],
              fun a ha => by
                rw [hs7_mem a]; simp [show a ≠ tmpBase + out by omega, hframe a ha],
              by omega,
              by simp [hs7_s4]; omega,
              by simp [hs7_s4]; omega,
              by simp [hs7_s5, hqM'],
              by simp [hs7_s5, hqR'],
              by simp [hs7_s4, hs7_s5]; omega,
              ?_, ?_, ?_, ?_⟩
            · intro a b ha hab hbo
              rw [hs7_mem (tmpBase + a), hs7_mem (tmpBase + b)]
              by_cases hbo' : b = out
              · by_cases hao : a = out
                · simp [hao, hbo']
                · simp only [hbo', ↓reduceIte, show tmpBase + a ≠ tmpBase + out by omega]
                  exact hleP a ha (by omega) hpm
              · simp only [show tmpBase + a ≠ tmpBase + out by omega,
                  show tmpBase + b ≠ tmpBase + out by omega, ↓reduceIte]
                exact hsort a b ha hab (by omega)
            · intro a ha hao hpm''
              simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6), hs7_s4] at hpm'' ⊢
              rw [hs7_mem (tmpBase + a)]
              by_cases ha' : a = out
              · simp only [ha', ↓reduceIte]
                exact hsortL p (p + 1) hpL' (by omega) hpm''
              · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
                exact le_trans (hleP a ha (by omega) hpm) (hsortL p (p + 1) hpL' (by omega) hpm'')
            · intro a ha hao hqr''
              simp only [Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs7_s5] at hqr'' ⊢
              rw [hs7_mem (tmpBase + a)]
              by_cases ha' : a = out
              · simp [ha']; omega
              · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
                exact hleQ a ha (by omega) hqr''
            · intro x
              simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6),
                Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs7_s4, hs7_s5]
              constructor
              · rintro ⟨k, hk1, hk2, rfl⟩
                rw [hs7_mem (tmpBase + k)]
                by_cases hko : k = out
                · simp only [hko, ↓reduceIte]
                  exact Or.inl ⟨p, hpL', by omega, rfl⟩
                · simp only [show tmpBase + k ≠ tmpBase + out by omega, ↓reduceIte]
                  rcases (hset _).mp ⟨k, hk1, by omega, rfl⟩ with ⟨i, hi1, hi2, hi3⟩ | ⟨j, hj1, hj2, hj3⟩
                  · exact Or.inl ⟨i, hi1, by omega, hi3⟩
                  · exact Or.inr ⟨j, hj1, hj2, hj3⟩
              · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩)
                · by_cases hip : i = p
                  · refine ⟨out, by omega, by omega, ?_⟩
                    rw [hs7_mem]; simp [hip]
                  · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inl ⟨i, hi1, by omega, rfl⟩)
                    refine ⟨k, hk1, by omega, ?_⟩
                    rw [hs7_mem]; simp [show k ≠ out by omega, hk3]
                · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inr ⟨j, hj1, hj2, rfl⟩)
                  refine ⟨k, hk1, by omega, ?_⟩
                  rw [hs7_mem]; simp [show k ≠ out by omega, hk3]
        · -- p < mid and q = right: pick p
          have ha1 := Eval.binop (M := M) .add R_S7 srcBaseReg R_S4 s
          set s1 : State := { s with reg := Function.update s.reg R_S7 (wordOp M .add (s.reg srcBaseReg) (s.reg R_S4)) }
          have hs1_s7 : s1.reg R_S7 = srcBase + p := by
            simp [s1, wordOp, hs_src, ← hp_eq, Nat.mod_eq_of_lt (by omega : srcBase + p < M)]
          have ha2 := Eval.load (M := M) R_S8 R_S7 s1
          set s2 : State := { s1 with reg := Function.update s1.reg R_S8 (s1.mem (s1.reg R_S7)) }
          have hs2_s8 : s2.reg R_S8 = st.mem (srcBase + p) := by
            simp only [s2, Function.update_self, hs1_s7]
            simp [s1, hsrc_same p (by omega)]
          have ha3 := Eval.binop (M := M) .add R_S11 tmpBaseReg R_S6 s2
          set s3 : State := { s2 with reg := Function.update s2.reg R_S11 (wordOp M .add (s2.reg tmpBaseReg) (s2.reg R_S6)) }
          have hs3_s11 : s3.reg R_S11 = tmpBase + out := by
            simp [s3, s2, s1, wordOp, hs_tmp, hout,
              Function.update_of_ne (show tmpBaseReg ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show tmpBaseReg ≠ R_S7 by dsimp only [R_S7]; omega),
              Nat.mod_eq_of_lt (by omega : tmpBase + out < M)]
          have ha4 := Eval.store (M := M) R_S11 R_S8 s3
          set s4 : State := { s3 with mem := Function.update s3.mem (s3.reg R_S11) (s3.reg R_S8) }
          have ha5 := Eval.binop (M := M) .add R_S4 R_S4 R_ONE s4
          set s5 : State := { s4 with reg := Function.update s4.reg R_S4 (wordOp M .add (s4.reg R_S4) (s4.reg R_ONE)) }
          have hs3_s8 : s3.reg R_S8 = st.mem (srcBase + p) := by simp [s3, hs2_s8]
          have hs3_reg : ∀ r < 57, s3.reg r = s.reg r := fun r hr => by
            simp [s3, s2, s1,
              Function.update_of_ne (show r ≠ R_S11 by dsimp only [R_S11]; omega),
              Function.update_of_ne (show r ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show r ≠ R_S7 by dsimp only [R_S7]; omega)]
          have hs5_s4 : s5.reg R_S4 = p + 1 := by
            simp [s5, s4, wordOp, hs3_reg R_S4 (by decide), ← hp_eq, hs3_reg R_ONE (by decide), hone',
              Nat.mod_eq_of_lt (by omega : p + 1 < M)]
          have hs5_s5 : s5.reg R_S5 = q := by simp [s5, s4, hs3_reg R_S5 (by decide), ← hq_eq]
          have hs5_mem : ∀ a, s5.mem a = if a = tmpBase + out then st.mem (srcBase + p) else s.mem a := by
            intro a
            simp only [s5, s4, hs3_s11, hs3_s8]
            simp only [s3, s2, s1]
            by_cases ha : a = tmpBase + out
            · simp [ha]
            · simp [ha, Function.update_of_ne ha]
          refine ⟨s5, 1 + (1 + (1 + (1 + (1 + (1 + 1)))) + 1),
            Eval.ifLT_true (by rw [hs_mid]; exact hpm)
              (Eval.ifLT_false (by rw [hs_right]; exact hqr)
                (Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 (Eval.seq ha4 ha5))))),
            by omega,
            by simp [s5, s4, hs3_reg R_S6 (by decide), hout],
            by simp [s5, s4, hs3_reg R_S3 (by decide)],
            by simp [s5, s4, hs3_reg R_ONE (by decide), hone'], ?_⟩
          refine ⟨fun r hr => by simp [s5, s4,
              Function.update_of_ne (show r ≠ R_S6 by dsimp only [R_S6]; omega),
              Function.update_of_ne (show r ≠ R_S4 by dsimp only [R_S4]; omega),
              hs3_reg r (by omega), hreg r hr],
            fun a ha => by
              rw [hs5_mem a]; simp [show a ≠ tmpBase + out by omega, hframe a ha],
            by omega,
            by simp [hs5_s4]; omega,
            by simp [hs5_s4]; omega,
            by simp [hs5_s5, hqM'],
            by simp [hs5_s5, hqR'],
            by simp [hs5_s4, hs5_s5]; omega,
            ?_, ?_, ?_, ?_⟩
          · intro a b ha hab hbo
            rw [hs5_mem (tmpBase + a), hs5_mem (tmpBase + b)]
            by_cases hbo' : b = out
            · by_cases hao : a = out
              · simp [hao, hbo']
              · simp only [hbo', ↓reduceIte, show tmpBase + a ≠ tmpBase + out by omega]
                exact hleP a ha (by omega) hpm
            · simp only [show tmpBase + a ≠ tmpBase + out by omega,
                show tmpBase + b ≠ tmpBase + out by omega, ↓reduceIte]
              exact hsort a b ha hab (by omega)
          · intro a ha hao hpm''
            simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6), hs5_s4] at hpm'' ⊢
            rw [hs5_mem (tmpBase + a)]
            by_cases ha' : a = out
            · simp only [ha', ↓reduceIte]
              exact hsortL p (p + 1) hpL' (by omega) hpm''
            · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
              exact le_trans (hleP a ha (by omega) hpm) (hsortL p (p + 1) hpL' (by omega) hpm'')
          · intro a _ _ hqr''
            simp only [Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs5_s5] at hqr''
            exact absurd hqr'' hqr
          · intro x
            simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6),
              Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs5_s4, hs5_s5]
            constructor
            · rintro ⟨k, hk1, hk2, rfl⟩
              rw [hs5_mem (tmpBase + k)]
              by_cases hko : k = out
              · simp only [hko, ↓reduceIte]
                exact Or.inl ⟨p, hpL', by omega, rfl⟩
              · simp only [show tmpBase + k ≠ tmpBase + out by omega, ↓reduceIte]
                rcases (hset _).mp ⟨k, hk1, by omega, rfl⟩ with ⟨i, hi1, hi2, hi3⟩ | ⟨j, hj1, hj2, hj3⟩
                · exact Or.inl ⟨i, hi1, by omega, hi3⟩
                · exact Or.inr ⟨j, hj1, hj2, hj3⟩
            · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩)
              · by_cases hip : i = p
                · refine ⟨out, by omega, by omega, ?_⟩
                  rw [hs5_mem]; simp [hip]
                · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inl ⟨i, hi1, by omega, rfl⟩)
                  refine ⟨k, hk1, by omega, ?_⟩
                  rw [hs5_mem]; simp [show k ≠ out by omega, hk3]
              · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inr ⟨j, hj1, hj2, rfl⟩)
                refine ⟨k, hk1, by omega, ?_⟩
                rw [hs5_mem]; simp [show k ≠ out by omega, hk3]
      · -- p = mid, so q < right automatically: pick q
        have hqr : q < right := by
          have := hord.1
          have := hord.2
          omega
        have ha1 := Eval.binop (M := M) .add R_S9 srcBaseReg R_S5 s
        set s1 : State := { s with reg := Function.update s.reg R_S9 (wordOp M .add (s.reg srcBaseReg) (s.reg R_S5)) }
        have hs1_s9 : s1.reg R_S9 = srcBase + q := by
          simp [s1, wordOp, hs_src, ← hq_eq, Nat.mod_eq_of_lt (by omega : srcBase + q < M)]
        have ha2 := Eval.load (M := M) R_S10 R_S9 s1
        set s2 : State := { s1 with reg := Function.update s1.reg R_S10 (s1.mem (s1.reg R_S9)) }
        have hs2_s10 : s2.reg R_S10 = st.mem (srcBase + q) := by
          simp only [s2, Function.update_self, hs1_s9]
          simp [s1, hsrc_same q hqr]
        have ha3 := Eval.binop (M := M) .add R_S11 tmpBaseReg R_S6 s2
        set s3 : State := { s2 with reg := Function.update s2.reg R_S11 (wordOp M .add (s2.reg tmpBaseReg) (s2.reg R_S6)) }
        have hs3_s11 : s3.reg R_S11 = tmpBase + out := by
          simp [s3, s2, s1, wordOp, hs_tmp, hout,
            Function.update_of_ne (show tmpBaseReg ≠ R_S10 by dsimp only [R_S10]; omega),
            Function.update_of_ne (show tmpBaseReg ≠ R_S9 by dsimp only [R_S9]; omega),
            Nat.mod_eq_of_lt (by omega : tmpBase + out < M)]
        have ha4 := Eval.store (M := M) R_S11 R_S10 s3
        set s4 : State := { s3 with mem := Function.update s3.mem (s3.reg R_S11) (s3.reg R_S10) }
        have ha5 := Eval.binop (M := M) .add R_S5 R_S5 R_ONE s4
        set s5 : State := { s4 with reg := Function.update s4.reg R_S5 (wordOp M .add (s4.reg R_S5) (s4.reg R_ONE)) }
        have hs3_s10 : s3.reg R_S10 = st.mem (srcBase + q) := by simp [s3, hs2_s10]
        have hs3_reg : ∀ r < 57, s3.reg r = s.reg r := fun r hr => by
          simp [s3, s2, s1,
            Function.update_of_ne (show r ≠ R_S11 by dsimp only [R_S11]; omega),
            Function.update_of_ne (show r ≠ R_S10 by dsimp only [R_S10]; omega),
            Function.update_of_ne (show r ≠ R_S9 by dsimp only [R_S9]; omega)]
        have hs5_s4 : s5.reg R_S4 = p := by simp [s5, s4, hs3_reg R_S4 (by decide), ← hp_eq]
        have hs5_s5 : s5.reg R_S5 = q + 1 := by
          simp [s5, s4, wordOp, hs3_reg R_S5 (by decide), ← hq_eq, hs3_reg R_ONE (by decide), hone',
            Nat.mod_eq_of_lt (by omega : q + 1 < M)]
        have hs5_mem : ∀ a, s5.mem a = if a = tmpBase + out then st.mem (srcBase + q) else s.mem a := by
          intro a
          simp only [s5, s4, hs3_s11, hs3_s10]
          simp only [s3, s2, s1]
          by_cases ha : a = tmpBase + out
          · simp [ha]
          · simp [ha, Function.update_of_ne ha]
        refine ⟨s5, 1 + (1 + (1 + (1 + (1 + 1)))) + 1,
          Eval.ifLT_false (by rw [hs_mid]; exact hpm)
            (Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 (Eval.seq ha4 ha5)))),
          by omega,
          by simp [s5, s4, hs3_reg R_S6 (by decide), hout],
          by simp [s5, s4, hs3_reg R_S3 (by decide)],
          by simp [s5, s4, hs3_reg R_ONE (by decide), hone'], ?_⟩
        refine ⟨fun r hr => by simp [s5, s4,
            Function.update_of_ne (show r ≠ R_S6 by dsimp only [R_S6]; omega),
            Function.update_of_ne (show r ≠ R_S5 by dsimp only [R_S5]; omega),
            hs3_reg r (by omega), hreg r hr],
          fun a ha => by
            rw [hs5_mem a]; simp [show a ≠ tmpBase + out by omega, hframe a ha],
          by omega,
          by simp [hs5_s4, hpL'],
          by simp [hs5_s4, hpM'],
          by simp [hs5_s5]; omega,
          by simp [hs5_s5]; omega,
          by simp [hs5_s4, hs5_s5]; omega,
          ?_, ?_, ?_, ?_⟩
        · intro a b ha hab hbo
          rw [hs5_mem (tmpBase + a), hs5_mem (tmpBase + b)]
          by_cases hbo' : b = out
          · by_cases hao : a = out
            · simp [hao, hbo']
            · simp only [hbo', ↓reduceIte, show tmpBase + a ≠ tmpBase + out by omega]
              exact hleQ a ha (by omega) hqr
          · simp only [show tmpBase + a ≠ tmpBase + out by omega,
              show tmpBase + b ≠ tmpBase + out by omega, ↓reduceIte]
            exact hsort a b ha hab (by omega)
        · intro a _ _ hpm''
          simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6), hs5_s4] at hpm''
          exact absurd hpm'' hpm
        · intro a ha hao hqr''
          simp only [Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs5_s5] at hqr'' ⊢
          rw [hs5_mem (tmpBase + a)]
          by_cases ha' : a = out
          · simp only [ha', ↓reduceIte]
            exact hsortR q (q + 1) hqM' (by omega) hqr''
          · simp only [show tmpBase + a ≠ tmpBase + out by omega, ↓reduceIte]
            exact le_trans (hleQ a ha (by omega) hqr) (hsortR q (q + 1) hqM' (by omega) hqr'')
        · intro x
          simp only [Function.update_of_ne (by decide : R_S4 ≠ R_S6),
            Function.update_of_ne (by decide : R_S5 ≠ R_S6), hs5_s4, hs5_s5]
          constructor
          · rintro ⟨k, hk1, hk2, rfl⟩
            rw [hs5_mem (tmpBase + k)]
            by_cases hko : k = out
            · simp only [hko, ↓reduceIte]
              exact Or.inr ⟨q, hqM', by omega, rfl⟩
            · simp only [show tmpBase + k ≠ tmpBase + out by omega, ↓reduceIte]
              rcases (hset _).mp ⟨k, hk1, by omega, rfl⟩ with ⟨i, hi1, hi2, hi3⟩ | ⟨j, hj1, hj2, hj3⟩
              · exact Or.inl ⟨i, hi1, hi2, hi3⟩
              · exact Or.inr ⟨j, hj1, by omega, hj3⟩
          · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩)
            · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inl ⟨i, hi1, hi2, rfl⟩)
              refine ⟨k, hk1, by omega, ?_⟩
              rw [hs5_mem]; simp [show k ≠ out by omega, hk3]
            · by_cases hjq : j = q
              · refine ⟨out, by omega, by omega, ?_⟩
                rw [hs5_mem]; simp [hjq]
              · obtain ⟨k, hk1, hk2, hk3⟩ := (hset _).mpr (Or.inr ⟨j, hj1, by omega, rfl⟩)
                refine ⟨k, hk1, by omega, ?_⟩
                rw [hs5_mem]; simp [show k ≠ out by omega, hk3])
    (lo := left) (hi := right) (st := st) (by omega) hM_r hout_reg hright_reg hone
    ⟨fun _ _ => rfl, fun _ _ => rfl, le_rfl, by rw [hp_reg], by rw [hp_reg]; omega,
     by rw [hq_reg], by rw [hq_reg]; omega, by rw [hp_reg, hq_reg]; omega,
     fun _ _ _ _ h => by omega, fun _ _ h _ => by omega, fun _ _ h _ => by omega,
     fun x => by
       rw [hp_reg, hq_reg]
       constructor
       · rintro ⟨k, h1, h2, _⟩; omega
       · rintro (⟨i, h1, h2, _⟩ | ⟨j, h1, h2, _⟩) <;> omega⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hframe1, _, hpL1, hpM1, hqM1, hqR1, hsum1, hsort1, _, _, hset1⟩ := hloop
  have hp_end : st1.reg R_S4 = mid := by omega
  have hq_end : st1.reg R_S5 = right := by omega
  refine ⟨st1, t1, he1, ?_, hreg1, hframe1, hsort1, ?_⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at ht1; omega
  · intro x
    rw [hset1 x, hp_end, hq_end]
    constructor
    · rintro (⟨i, hi1, hi2, hi3⟩ | ⟨j, hj1, hj2, hj3⟩)
      · exact ⟨i, hi1, by omega, hi3⟩
      · exact ⟨j, by omega, hj2, hj3⟩
    · rintro ⟨k, hk1, hk2, hk3⟩
      by_cases hkm : k < mid
      · exact Or.inl ⟨k, hk1, hkm, hk3⟩
      · exact Or.inr ⟨k, by omega, hk2, hk3⟩

lemma eval_mergeSortStmt {M srcBaseReg tmpBaseReg lenReg srcBase tmpBase len : ℕ} {st : State}
    (hsrc_lt : srcBaseReg < 50) (htmp_lt : tmpBaseReg < 50) (hlen_lt : lenReg < 50)
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1)
    (hsrc : st.reg srcBaseReg = srcBase) (htmp : st.reg tmpBaseReg = tmpBase)
    (hlen : st.reg lenReg = len)
    (hdisj : srcBase + len ≤ tmpBase ∨ tmpBase + len ≤ srcBase)
    (hM_src : srcBase + len < M) (hM_tmp : tmpBase + len < M) (hM_3len : 3 * len + 2 < M) :
    ∃ st' t, Eval M (mergeSortStmt srcBaseReg tmpBaseReg lenReg) st st' t ∧
      t ≤ (50 * len + 20) * (len.log2 + 1) + 20 ∧
      (∀ r < 50, st'.reg r = st.reg r) ∧
      (∀ a, (a < srcBase ∨ srcBase + len ≤ a) → (a < tmpBase ∨ tmpBase + len ≤ a) →
        st'.mem a = st.mem a) ∧
      (∀ a b, a ≤ b → b < len → st'.mem (srcBase + a) ≤ st'.mem (srcBase + b)) ∧
      (∀ x, (∃ i < len, st'.mem (srcBase + i) = x) ↔ (∃ i < len, st.mem (srcBase + i) = x)) := by
  by_cases hlen1 : 1 < len
  · have hc0 := Eval.const (M := M) R_S0 1 st
    set st0 : State := { st with reg := Function.update st.reg R_S0 (1 % M) }
    -- One outer pass at `width` (1 <= width < len) merges blocks of size `width` into blocks of size `2*width`
    have hpass : ∀ (width : ℕ) (s : State),
        1 ≤ width → width < len →
        (∀ r < 50, s.reg r = st.reg r) → s.reg R_S0 = width →
        (∀ a, (a < srcBase ∨ srcBase + len ≤ a) → (a < tmpBase ∨ tmpBase + len ≤ a) →
          s.mem a = st.mem a) →
        (∀ q a b, q * width ≤ a → a ≤ b → b < min ((q + 1) * width) len →
          s.mem (srcBase + a) ≤ s.mem (srcBase + b)) →
        (∀ x, (∃ i < len, s.mem (srcBase + i) = x) ↔ (∃ i < len, st.mem (srcBase + i) = x)) →
        ∃ s' t, Eval M (stmts [
          sConst R_S1 0,
          .whileLT R_S1 lenReg (stmts [
            sAdd R_S2 R_S1 R_S0,
            .ifLT lenReg R_S2 (sAdd R_S2 lenReg R_ZERO) .nop,
            sAdd R_S3 R_S2 R_S0,
            .ifLT lenReg R_S3 (sAdd R_S3 lenReg R_ZERO) .nop,
            sAdd R_S4 R_S1 R_ZERO,
            sAdd R_S5 R_S2 R_ZERO,
            sAdd R_S6 R_S1 R_ZERO,
            whileInc R_S6 R_S3 R_ONE (
              .ifLT R_S4 R_S2
                (.ifLT R_S5 R_S3
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S9 srcBaseReg R_S5,
                    sLoad R_S10 R_S9,
                    sAdd R_S11 tmpBaseReg R_S6,
                    .ifLT R_S10 R_S8
                      (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
                      (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
                  ])
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S11 tmpBaseReg R_S6,
                    sStore R_S11 R_S8,
                    sAdd R_S4 R_S4 R_ONE
                  ]))
                (stmts [
                  sAdd R_S9 srcBaseReg R_S5,
                  sLoad R_S10 R_S9,
                  sAdd R_S11 tmpBaseReg R_S6,
                  sStore R_S11 R_S10,
                  sAdd R_S5 R_S5 R_ONE
                ])
            ),
            sAdd R_S1 R_S3 R_ZERO
          ]),
          sConst R_S1 0,
          whileInc R_S1 lenReg R_ONE (stmts [
            sAdd R_S7 tmpBaseReg R_S1,
            sLoad R_S8 R_S7,
            sAdd R_S9 srcBaseReg R_S1,
            sStore R_S9 R_S8
          ]),
          sAdd R_S0 R_S0 R_S0
        ]) s s' t ∧
          t ≤ 45 * len + 15 ∧
          (∀ r < 50, s'.reg r = st.reg r) ∧ s'.reg R_S0 = 2 * width ∧
          (∀ a, (a < srcBase ∨ srcBase + len ≤ a) → (a < tmpBase ∨ tmpBase + len ≤ a) →
            s'.mem a = st.mem a) ∧
          (∀ q a b, q * (2 * width) ≤ a → a ≤ b → b < min ((q + 1) * (2 * width)) len →
            s'.mem (srcBase + a) ≤ s'.mem (srcBase + b)) ∧
          (∀ x, (∃ i < len, s'.mem (srcBase + i) = x) ↔ (∃ i < len, st.mem (srcBase + i) = x)) := by
      intro width s hw1 hwlt hreg hs0 hframe hblocks hset
      have he_l0 := Eval.const (M := M) R_S1 0 s
      set s_l0 : State := { s with reg := Function.update s.reg R_S1 (0 % M) }
      -- Inner while loop over blocks `left = 2 * q * width`
      have hmerge_blocks : ∀ rem q (u : State),
          len - q * (2 * width) = rem → q * (2 * width) ≤ len →
          (∀ r < 50, u.reg r = st.reg r) → u.reg R_S0 = width → u.reg R_S1 = q * (2 * width) →
          (∀ a, a < tmpBase ∨ tmpBase + q * (2 * width) ≤ a → u.mem a = s.mem a) →
          (∀ q' a b, q' < q → q' * (2 * width) ≤ a → a ≤ b → b < min ((q' + 1) * (2 * width)) len →
            u.mem (tmpBase + a) ≤ u.mem (tmpBase + b)) →
          (∀ x, (∃ k < q * (2 * width), u.mem (tmpBase + k) = x) ↔ (∃ k < q * (2 * width), s.mem (srcBase + k) = x)) →
          ∃ u' t, Eval M (.whileLT R_S1 lenReg (stmts [
            sAdd R_S2 R_S1 R_S0,
            .ifLT lenReg R_S2 (sAdd R_S2 lenReg R_ZERO) .nop,
            sAdd R_S3 R_S2 R_S0,
            .ifLT lenReg R_S3 (sAdd R_S3 lenReg R_ZERO) .nop,
            sAdd R_S4 R_S1 R_ZERO,
            sAdd R_S5 R_S2 R_ZERO,
            sAdd R_S6 R_S1 R_ZERO,
            whileInc R_S6 R_S3 R_ONE (
              .ifLT R_S4 R_S2
                (.ifLT R_S5 R_S3
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S9 srcBaseReg R_S5,
                    sLoad R_S10 R_S9,
                    sAdd R_S11 tmpBaseReg R_S6,
                    .ifLT R_S10 R_S8
                      (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
                      (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
                  ])
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S11 tmpBaseReg R_S6,
                    sStore R_S11 R_S8,
                    sAdd R_S4 R_S4 R_ONE
                  ]))
                (stmts [
                  sAdd R_S9 srcBaseReg R_S5,
                  sLoad R_S10 R_S9,
                  sAdd R_S11 tmpBaseReg R_S6,
                  sStore R_S11 R_S10,
                  sAdd R_S5 R_S5 R_ONE
                ])
            ),
            sAdd R_S1 R_S3 R_ZERO
          ])) u u' t ∧
            t ≤ 32 * rem + 2 ∧
            (∀ r < 50, u'.reg r = st.reg r) ∧ u'.reg R_S0 = width ∧
            (∀ a, a < tmpBase ∨ tmpBase + len ≤ a → u'.mem a = s.mem a) ∧
            (∀ q' a b, q' * (2 * width) ≤ a → a ≤ b → b < min ((q' + 1) * (2 * width)) len →
              u'.mem (tmpBase + a) ≤ u'.mem (tmpBase + b)) ∧
            (∀ x, (∃ k < len, u'.mem (tmpBase + k) = x) ↔ (∃ k < len, s.mem (srcBase + k) = x)) := by
        intro rem
        induction rem using Nat.strong_induction_on with
        | h rem ih =>
            intro q u hrem hle ureg us0 us1 uframe ub udone
            set left := q * (2 * width)
            by_cases hrem0 : rem = 0
            · have hleq : left = len := by omega
              refine ⟨u, 2, Eval.whileLT_false (by rw [us1, ureg lenReg hlen_lt, hlen]; omega),
                by omega, ureg, us0,
                fun a ha => uframe a (by rw [hleq]; exact ha),
                fun q' a b h1 h2 h3 => by
                  have hqq : q' < q := by
                    by_contra hge
                    have : left ≤ q' * (2 * width) := Nat.mul_le_mul_right _ (by omega)
                    omega
                  exact ub q' a b hqq h1 h2 h3,
                by rw [← hleq]; exact udone⟩
            · have hlt : left < len := by omega
              set mid := min (left + width) len
              set right := min (mid + width) len
              have hright_eq : right = min ((q + 1) * (2 * width)) len := by
                have : (q + 1) * (2 * width) = left + width + width := by dsimp [left]; ring
                omega
              have hstep_pos : 1 ≤ right - left := by omega
              have hsrc_u : ∀ i < len, u.mem (srcBase + i) = s.mem (srcBase + i) := fun i hi =>
                uframe (srcBase + i) (by rcases hdisj with h | h <;> [left; right] <;> omega)
              have hm1 := Eval.binop (M := M) .add R_S2 R_S1 R_S0 u
              set u1 : State := { u with reg := Function.update u.reg R_S2 (wordOp M .add (u.reg R_S1) (u.reg R_S0)) }
              have hu1_s2 : u1.reg R_S2 = left + width := by
                simp [u1, wordOp, us1, us0, Nat.mod_eq_of_lt (by omega : left + width < M)]
              have hm2 : ∃ u2 t2, Eval M (.ifLT lenReg R_S2 (sAdd R_S2 lenReg R_ZERO) .nop) u1 u2 t2 ∧
                  t2 ≤ 2 ∧ u2.mem = u.mem ∧ (∀ r, r ≠ R_S2 → u2.reg r = u1.reg r) ∧ u2.reg R_S2 = mid := by
                have hu1_len : u1.reg lenReg = len := by
                  simp [u1, Function.update_of_ne (show lenReg ≠ R_S2 by unfold R_S2; omega), ureg lenReg hlen_lt, hlen]
                by_cases h1 : len < left + width
                · have ha := Eval.binop (M := M) .add R_S2 lenReg R_ZERO u1
                  refine ⟨_, 1 + 1, Eval.ifLT_true (l := lenReg) (r := R_S2) (by rw [hu1_len, hu1_s2]; exact h1) ha, le_rfl,
                    rfl, fun r hr => by simp [Function.update_of_ne hr], ?_⟩
                  have hu1_zero : u1.reg R_ZERO = 0 := by simp [u1, ureg R_ZERO (by decide), hzero]
                  simp only [Function.update_self, wordOp, hu1_len, hu1_zero, Nat.add_zero,
                    Nat.mod_eq_of_lt (by omega : len < M)]
                  omega
                · refine ⟨u1, 1 + 0 + 1, Eval.ifLT_false (l := lenReg) (r := R_S2) (by rw [hu1_len, hu1_s2]; exact h1) (Eval.nop u1),
                    le_rfl, rfl, fun _ _ => rfl, by rw [hu1_s2]; omega⟩
              obtain ⟨u2, t2, he2, ht2, hm2_mem, hr2, hu2_s2⟩ := hm2
              have hm3 := Eval.binop (M := M) .add R_S3 R_S2 R_S0 u2
              set u3 : State := { u2 with reg := Function.update u2.reg R_S3 (wordOp M .add (u2.reg R_S2) (u2.reg R_S0)) }
              have hu3_s3 : u3.reg R_S3 = mid + width := by
                simp only [u3, Function.update_self, wordOp, hu2_s2]
                simp [hr2 R_S0 (by decide), u1, us0, Nat.mod_eq_of_lt (by omega : mid + width < M)]
              have hm4 : ∃ u4 t4, Eval M (.ifLT lenReg R_S3 (sAdd R_S3 lenReg R_ZERO) .nop) u3 u4 t4 ∧
                  t4 ≤ 2 ∧ u4.mem = u.mem ∧ (∀ r, r ≠ R_S3 → u4.reg r = u3.reg r) ∧ u4.reg R_S3 = right := by
                have hu3_len : u3.reg lenReg = len := by
                  simp [u3, Function.update_of_ne (show lenReg ≠ R_S3 by dsimp only [R_S3]; omega),
                    hr2 lenReg (show lenReg ≠ R_S2 by dsimp only [R_S2]; omega), u1,
                    Function.update_of_ne (show lenReg ≠ R_S2 by dsimp only [R_S2]; omega), ureg lenReg hlen_lt, hlen]
                by_cases h1 : len < mid + width
                · have ha := Eval.binop (M := M) .add R_S3 lenReg R_ZERO u3
                  refine ⟨_, 1 + 1, Eval.ifLT_true (l := lenReg) (r := R_S3) (by rw [hu3_len, hu3_s3]; exact h1) ha, le_rfl,
                    hm2_mem, fun r hr => by simp [Function.update_of_ne hr], ?_⟩
                  have hu3_zero : u3.reg R_ZERO = 0 := by
                    simp [u3, hr2 R_ZERO (by decide), u1, ureg R_ZERO (by decide), hzero]
                  simp only [Function.update_self, wordOp, hu3_len, hu3_zero, Nat.add_zero,
                    Nat.mod_eq_of_lt (by omega : len < M)]
                  omega
                · refine ⟨u3, 1 + 0 + 1, Eval.ifLT_false (l := lenReg) (r := R_S3) (by rw [hu3_len, hu3_s3]; exact h1) (Eval.nop u3),
                    le_rfl, hm2_mem, fun _ _ => rfl, by rw [hu3_s3]; omega⟩
              obtain ⟨u4, t4, he4, ht4, hm4_mem, hr4, hu4_s3⟩ := hm4
              have hu4_reg : ∀ r < 52, u4.reg r = u.reg r := fun r hr => by
                rw [hr4 r (show r ≠ R_S3 by dsimp only [R_S3]; omega)]
                simp only [u3, Function.update_of_ne (show r ≠ R_S3 by dsimp only [R_S3]; omega)]
                rw [hr2 r (show r ≠ R_S2 by dsimp only [R_S2]; omega)]
                simp [u1, Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega)]
              have hu4_s2 : u4.reg R_S2 = mid := by
                rw [hr4 R_S2 (by decide)]; simp [u3, hu2_s2]
              have hm5 := Eval.binop (M := M) .add R_S4 R_S1 R_ZERO u4
              set u5 : State := { u4 with reg := Function.update u4.reg R_S4 (wordOp M .add (u4.reg R_S1) (u4.reg R_ZERO)) }
              have hm6 := Eval.binop (M := M) .add R_S5 R_S2 R_ZERO u5
              set u6 : State := { u5 with reg := Function.update u5.reg R_S5 (wordOp M .add (u5.reg R_S2) (u5.reg R_ZERO)) }
              have hm7 := Eval.binop (M := M) .add R_S6 R_S1 R_ZERO u6
              set u7 : State := { u6 with reg := Function.update u6.reg R_S6 (wordOp M .add (u6.reg R_S1) (u6.reg R_ZERO)) }
              have hu7_reg54 : ∀ r < 54, u7.reg r = u4.reg r := fun r hr => by
                simp [u7, u6, u5,
                  Function.update_of_ne (show r ≠ R_S6 by dsimp only [R_S6]; omega),
                  Function.update_of_ne (show r ≠ R_S5 by dsimp only [R_S5]; omega),
                  Function.update_of_ne (show r ≠ R_S4 by dsimp only [R_S4]; omega)]
              have hsortL_u : ∀ a b, left ≤ a → a ≤ b → b < mid →
                  u7.mem (srcBase + a) ≤ u7.mem (srcBase + b) := by
                intro a b ha hab hb
                simp only [u7, u6, u5, hm4_mem, hsrc_u a (by omega), hsrc_u b (by omega)]
                have heq1 : 2 * q * width = left := by dsimp only [left]; ring
                have heq2 : (2 * q + 1) * width = left + width := by dsimp only [left]; ring
                exact hblocks (2 * q) a b (by omega) hab (by omega)
              have hsortR_u : ∀ a b, mid ≤ a → a ≤ b → b < right →
                  u7.mem (srcBase + a) ≤ u7.mem (srcBase + b) := by
                intro a b ha hab hb
                simp only [u7, u6, u5, hm4_mem, hsrc_u a (by omega), hsrc_u b (by omega)]
                have heq1 : (2 * q + 1) * width = left + width := by dsimp only [left]; ring
                have heq2 : (2 * q + 1 + 1) * width = left + width + width := by dsimp only [left]; ring
                exact hblocks (2 * q + 1) a b (by omega) hab (by omega)
              obtain ⟨u8, t8, he8, ht8, hr8, hframe8, hsort8, hset8⟩ :=
                eval_mergeBlock (M := M) (srcBaseReg := srcBaseReg) (tmpBaseReg := tmpBaseReg)
                  (srcBase := srcBase) (tmpBase := tmpBase) (left := left) (mid := mid) (right := right)
                  (st := u7) hsrc_lt htmp_lt
                  (by rw [hu7_reg54 R_ONE (by decide), hu4_reg R_ONE (by decide), ureg R_ONE (by decide), hone])
                  (by rw [hu7_reg54 srcBaseReg (by omega), hu4_reg srcBaseReg (by omega), ureg srcBaseReg hsrc_lt, hsrc])
                  (by rw [hu7_reg54 tmpBaseReg (by omega), hu4_reg tmpBaseReg (by omega), ureg tmpBaseReg htmp_lt, htmp])
                  (by rw [hu7_reg54 R_S2 (by decide), hu4_s2])
                  (by rw [hu7_reg54 R_S3 (by decide), hu4_s3])
                  (by simp [u7, u6, u5, wordOp, hu4_reg R_S1 (by decide), us1,
                        hu4_reg R_ZERO (by decide), ureg R_ZERO (by decide), hzero,
                        R_S4, R_S5, R_S6, Nat.mod_eq_of_lt (by omega : left < M)])
                  (by simp [u7, u6, u5, wordOp, hu4_s2, hu4_reg R_ZERO (by decide),
                        ureg R_ZERO (by decide), hzero, R_S4, R_S5, R_S6, R_S2, R_ZERO,
                        Nat.mod_eq_of_lt (by omega : mid < M)])
                  (by simp [u7, u6, u5, wordOp, hu4_reg R_S1 (by decide), us1,
                        hu4_reg R_ZERO (by decide), ureg R_ZERO (by decide), hzero,
                        R_S4, R_S5, R_S6, R_S1, R_ZERO, Nat.mod_eq_of_lt (by omega : left < M)])
                  ⟨by omega, by omega⟩
                  (by rcases hdisj with h | h <;> [left; right] <;> omega)
                  (by omega) (by omega) (by omega) hsortL_u hsortR_u
              have hm9 := Eval.binop (M := M) .add R_S1 R_S3 R_ZERO u8
              set u9 : State := { u8 with reg := Function.update u8.reg R_S1 (wordOp M .add (u8.reg R_S3) (u8.reg R_ZERO)) }
              have hu9_s1 : u9.reg R_S1 = right := by
                simp [u9, wordOp, hr8 R_S3 (by decide), hu7_reg54 R_S3 (by decide), hu4_s3,
                  hr8 R_ZERO (by decide), hu7_reg54 R_ZERO (by decide), hu4_reg R_ZERO (by decide),
                  ureg R_ZERO (by decide), hzero, Nat.mod_eq_of_lt (by omega : right < M)]
              have hbody := Eval.seq hm1 (Eval.seq he2 (Eval.seq hm3 (Eval.seq he4
                (Eval.seq hm5 (Eval.seq hm6 (Eval.seq hm7 (Eval.seq he8 hm9)))))))
              by_cases hdone_r : right = len
              · -- This was the last block! Loop terminates immediately on next check.
                refine ⟨u9, 1 + (1 + (t2 + (1 + (t4 + (1 + (1 + (1 + (t8 + 1)))))))) + 1 + 2,
                  Eval.whileLT_true (by rw [us1, ureg lenReg hlen_lt, hlen]; exact hlt) hbody
                    (Eval.whileLT_false (by rw [hu9_s1, hdone_r]; simp [u9,
                      Function.update_of_ne (show lenReg ≠ R_S1 by unfold R_S1; omega),
                      hr8 lenReg (by omega), hu7_reg54 lenReg (by omega), hu4_reg lenReg (by omega),
                      ureg lenReg hlen_lt, hlen])),
                  by omega,
                  fun r hr => by simp [u9, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
                    hr8 r (by omega), hu7_reg54 r (by omega), hu4_reg r (by omega), ureg r hr],
                  by simp [u9, hr8 R_S0 (by decide), hu7_reg54 R_S0 (by decide), hu4_reg R_S0 (by decide), us0, R_S0, R_S1],
                  fun a ha => by
                    simp only [u9]
                    rw [hframe8 a (by rcases ha with h | h <;> [left; right] <;> omega), hm4_mem]
                    exact uframe a (by rcases ha with h | h <;> [left; right] <;> omega),
                  ?_, ?_⟩
                · intro q' a b h1 h2 h3
                  simp only [u9]
                  by_cases hqq : q' < q
                  · have hb_lt : b < left := by
                      have : (q' + 1) * (2 * width) ≤ left := Nat.mul_le_mul_right _ (by omega)
                      omega
                    rw [hframe8 (tmpBase + a) (by left; omega), hframe8 (tmpBase + b) (by left; omega), hm4_mem]
                    exact ub q' a b hqq h1 h2 h3
                  · have hqeq : q' = q := by
                      by_contra hne
                      have : (q + 1) * (2 * width) ≤ q' * (2 * width) := Nat.mul_le_mul_right _ (by omega)
                      omega
                    subst hqeq
                    exact hsort8 a b h1 h2 (by rw [hright_eq]; exact h3)
                · intro x
                  simp only [u9]
                  constructor
                  · rintro ⟨k, hkl, rfl⟩
                    by_cases hkle : k < left
                    · rw [hframe8 (tmpBase + k) (by left; omega), hm4_mem]
                      obtain ⟨k', hk'1, hk'2⟩ := (udone _).mp ⟨k, hkle, rfl⟩
                      exact ⟨k', by omega, hk'2⟩
                    · obtain ⟨k', hk'1, hk'2, hk'3⟩ := (hset8 _).mp ⟨k, by omega, by omega, rfl⟩
                      refine ⟨k', by omega, ?_⟩
                      rw [← hk'3]; simp [u7, u6, u5, hm4_mem, hsrc_u k' (by omega)]
                  · rintro ⟨k, hkl, rfl⟩
                    by_cases hkle : k < left
                    · obtain ⟨k', hk'1, hk'2⟩ := (udone _).mpr ⟨k, hkle, rfl⟩
                      refine ⟨k', by omega, ?_⟩
                      rw [hframe8 (tmpBase + k') (by left; omega), hm4_mem, hk'2]
                    · have hsrc_eq : u7.mem (srcBase + k) = s.mem (srcBase + k) := by
                        simp [u7, u6, u5, hm4_mem, hsrc_u k hkl]
                      obtain ⟨k', hk'1, hk'2, hk'3⟩ := (hset8 _).mpr ⟨k, by omega, by omega, hsrc_eq⟩
                      exact ⟨k', by omega, hk'3⟩
              · -- right < len, so right = (q + 1) * (2 * width)! Recurse!
                have hright_full : right = (q + 1) * (2 * width) := by omega
                have hrem' : len - right < rem := by omega
                obtain ⟨u10, t10, he10, ht10, hr10, hs0_10, hframe10, hblocks10, hdone10⟩ :=
                  ih (len - right) hrem' (q + 1) u9 (by rw [← hright_full]) (by omega)
                    (fun r hr => by simp [u9, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
                      hr8 r (by omega), hu7_reg54 r (by omega), hu4_reg r (by omega), ureg r hr])
                    (by simp [u9, hr8 R_S0 (by decide), hu7_reg54 R_S0 (by decide), hu4_reg R_S0 (by decide), us0, R_S0, R_S1])
                    (by rw [hu9_s1, hright_full])
                    (fun a ha => by
                      simp only [u9]
                      rw [hframe8 a (by rcases ha with h | h <;> [left; right] <;> omega), hm4_mem]
                      exact uframe a (by rcases ha with h | h <;> [left; right] <;> omega))
                    (fun q' a b hqq h1 h2 h3 => by
                      simp only [u9]
                      by_cases hqq' : q' < q
                      · have hb_lt : b < left := by
                          have : (q' + 1) * (2 * width) ≤ left := Nat.mul_le_mul_right _ (by omega)
                          omega
                        rw [hframe8 (tmpBase + a) (by left; omega), hframe8 (tmpBase + b) (by left; omega), hm4_mem]
                        exact ub q' a b hqq' h1 h2 h3
                      · have hqeq : q' = q := by omega
                        subst hqeq
                        exact hsort8 a b h1 h2 (by rw [hright_eq]; exact h3))
                    (fun x => by
                      simp only [u9, ← hright_full]
                      constructor
                      · rintro ⟨k, hkr, rfl⟩
                        by_cases hkle : k < left
                        · rw [hframe8 (tmpBase + k) (by left; omega), hm4_mem]
                          obtain ⟨k', hk'1, hk'2⟩ := (udone _).mp ⟨k, hkle, rfl⟩
                          exact ⟨k', by omega, hk'2⟩
                        · obtain ⟨k', hk'1, hk'2, hk'3⟩ := (hset8 _).mp ⟨k, by omega, hkr, rfl⟩
                          refine ⟨k', hk'2, ?_⟩
                          rw [← hk'3]; simp [u7, u6, u5, hm4_mem, hsrc_u k' (by omega)]
                      · rintro ⟨k, hkr, rfl⟩
                        by_cases hkle : k < left
                        · obtain ⟨k', hk'1, hk'2⟩ := (udone _).mpr ⟨k, hkle, rfl⟩
                          refine ⟨k', by omega, ?_⟩
                          rw [hframe8 (tmpBase + k') (by left; omega), hm4_mem, hk'2]
                        · have hsrc_eq : u7.mem (srcBase + k) = s.mem (srcBase + k) := by
                            simp [u7, u6, u5, hm4_mem, hsrc_u k (by omega)]
                          obtain ⟨k', hk'1, hk'2, hk'3⟩ := (hset8 _).mpr ⟨k, by omega, hkr, hsrc_eq⟩
                          exact ⟨k', hk'2, hk'3⟩)
                refine ⟨u10, 1 + (1 + (t2 + (1 + (t4 + (1 + (1 + (1 + (t8 + 1)))))))) + 1 + t10,
                  Eval.whileLT_true (by rw [us1, ureg lenReg hlen_lt, hlen]; exact hlt) hbody he10,
                  ?_, hr10, hs0_10, hframe10, hblocks10, hdone10⟩
                omega
      obtain ⟨s_m, t_m, he_m, ht_m, hreg_m, hs0_m, hframe_m, hblocks_m, hdone_m⟩ :=
        hmerge_blocks len 0 s_l0 (by simp) (by simp)
          (fun r hr => by simp [s_l0, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hreg r hr])
          (by simp [s_l0, Function.update_of_ne (by decide : R_S0 ≠ R_S1), hs0])
          (by simp [s_l0, Nat.mod_eq_of_lt (by omega : 0 < M)])
          (fun _ _ => rfl) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
          (fun _ => by simp)
      -- Copy tmp[0..len-1] back to src[0..len-1]
      have he_c0 := Eval.const (M := M) R_S1 0 s_m
      set s_c0 : State := { s_m with reg := Function.update s_m.reg R_S1 (0 % M) }
      have hcopy := eval_whileInc (M := M) (idx := R_S1) (stop := lenReg) (rOne := R_ONE)
        (body := stmts [
          sAdd R_S7 tmpBaseReg R_S1,
          sLoad R_S8 R_S7,
          sAdd R_S9 srcBaseReg R_S1,
          sStore R_S9 R_S8
        ])
        (Inv := fun i u =>
          (∀ r < 50, u.reg r = st.reg r) ∧ u.reg R_S0 = width ∧
          (∀ a, a < srcBase ∨ srcBase + len ≤ a → u.mem a = s_m.mem a) ∧
          (∀ k < i, u.mem (srcBase + k) = s_m.mem (tmpBase + k)))
        (bound := fun _ => 4)
        (show R_S1 ≠ lenReg by unfold R_S1; omega) (by decide)
        (by
          intro i u ⟨ureg, us0, uframe, udone⟩ hi0 hone' hlt _
          have hilen : i < len := by rw [ureg lenReg hlen_lt, hlen] at hlt; exact hlt
          have hb1 := Eval.binop (M := M) .add R_S7 tmpBaseReg R_S1 u
          set u1 : State := { u with reg := Function.update u.reg R_S7 (wordOp M .add (u.reg tmpBaseReg) (u.reg R_S1)) }
          have hu1_s7 : u1.reg R_S7 = tmpBase + i := by
            simp [u1, wordOp, ureg tmpBaseReg htmp_lt, htmp, hi0, Nat.mod_eq_of_lt (by omega : tmpBase + i < M)]
          have hb2 := Eval.load (M := M) R_S8 R_S7 u1
          set u2 : State := { u1 with reg := Function.update u1.reg R_S8 (u1.mem (u1.reg R_S7)) }
          have hu2_s8 : u2.reg R_S8 = s_m.mem (tmpBase + i) := by
            simp only [u2, Function.update_self, hu1_s7]
            simp only [u1]
            exact uframe (tmpBase + i) (by rcases hdisj with h | h <;> [right; left] <;> omega)
          have hb3 := Eval.binop (M := M) .add R_S9 srcBaseReg R_S1 u2
          set u3 : State := { u2 with reg := Function.update u2.reg R_S9 (wordOp M .add (u2.reg srcBaseReg) (u2.reg R_S1)) }
          have hu3_s9 : u3.reg R_S9 = srcBase + i := by
            simp [u3, u2, u1, wordOp, ureg srcBaseReg hsrc_lt, hsrc, hi0,
              Function.update_of_ne (show srcBaseReg ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show srcBaseReg ≠ R_S7 by dsimp only [R_S7]; omega),
              Nat.mod_eq_of_lt (by omega : srcBase + i < M)]
          have hb4 := Eval.store (M := M) R_S9 R_S8 u3
          set u4 : State := { u3 with mem := Function.update u3.mem (u3.reg R_S9) (u3.reg R_S8) }
          refine ⟨u4, 1 + (1 + (1 + 1)), Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 hb4)), le_rfl,
            by simp [u4, u3, u2, u1, hi0],
            by simp [u4, u3, u2, u1,
              Function.update_of_ne (show lenReg ≠ R_S9 by dsimp only [R_S9]; omega),
              Function.update_of_ne (show lenReg ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show lenReg ≠ R_S7 by dsimp only [R_S7]; omega)],
            by simp [u4, u3, u2, u1, hone'], ?_⟩
          refine ⟨fun r hr => by simp [u4, u3, u2, u1,
              Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega),
              Function.update_of_ne (show r ≠ R_S9 by dsimp only [R_S9]; omega),
              Function.update_of_ne (show r ≠ R_S8 by dsimp only [R_S8]; omega),
              Function.update_of_ne (show r ≠ R_S7 by dsimp only [R_S7]; omega), ureg r hr],
            by simp [u4, u3, u2, u1, us0],
            fun a ha => by
              have hne : a ≠ srcBase + i := by omega
              simp only [u4, hu3_s9, Function.update_of_ne hne]
              simp only [u3, u2, u1]
              exact uframe a ha,
            fun k hk => by
              by_cases hki : k = i
              · subst hki
                simp only [u4, hu3_s9, Function.update_self]
                simp only [u3, Function.update_of_ne (by decide : R_S8 ≠ R_S9), hu2_s8]
              · have hne : srcBase + k ≠ srcBase + i := by omega
                simp only [u4, hu3_s9, Function.update_of_ne hne]
                simp only [u3, u2, u1]
                exact udone k (by omega)⟩)
        (lo := 0) (hi := len) (st := s_c0) (Nat.zero_le _) (by omega)
        (by simp [s_c0, Nat.mod_eq_of_lt (by omega : 0 < M)])
        (by simp [s_c0, Function.update_of_ne (show lenReg ≠ R_S1 by unfold R_S1; omega), hreg_m lenReg hlen_lt, hlen])
        (by simp [s_c0, Function.update_of_ne (by decide : R_ONE ≠ R_S1), hreg_m R_ONE (by decide), hone])
        ⟨fun r hr => by simp [s_c0, Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega), hreg_m r hr],
         by simp [s_c0, Function.update_of_ne (by decide : R_S0 ≠ R_S1), hs0_m],
         fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      obtain ⟨s_c1, t_c1, he_c1, ht_c1, _, _, _, hreg_c1, hs0_c1, hframe_c1, hdone_c1⟩ := hcopy
      have he_dbl := Eval.binop (M := M) .add R_S0 R_S0 R_S0 s_c1
      set s_end : State := { s_c1 with reg := Function.update s_c1.reg R_S0 (wordOp M .add (s_c1.reg R_S0) (s_c1.reg R_S0)) }
      refine ⟨s_end, 1 + (t_m + (1 + (t_c1 + 1))),
        Eval.seq he_l0 (Eval.seq he_m (Eval.seq he_c0 (Eval.seq he_c1 he_dbl))), ?_,
        fun r hr => by simp [s_end, Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega), hreg_c1 r hr],
        by simp [s_end, wordOp, hs0_c1, Nat.mod_eq_of_lt (by omega : width + width < M)]; omega,
        fun a ha1 ha2 => by
          simp only [s_end]; rw [hframe_c1 a ha1, hframe_m a ha2, hframe a ha1 ha2],
        fun q a b h1 h2 h3 => by
          simp only [s_end]
          rw [hdone_c1 a (by omega), hdone_c1 b (by omega)]
          exact hblocks_m q a b h1 h2 h3,
        fun x => by
          simp only [s_end]
          rw [← hset x, ← hdone_m x]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hdone_c1 i hi).symm⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hdone_c1 i hi⟩⟩
      simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht_c1
      omega
    -- Outer loop over `width = 2^e` for `e = 0, 1, ..., len.log2 + 1`
    have houter : ∀ k e (s : State),
        e + k = len.log2 + 1 →
        (∀ r < 50, s.reg r = st.reg r) → s.reg R_S0 = 2 ^ e →
        (∀ a, (a < srcBase ∨ srcBase + len ≤ a) → (a < tmpBase ∨ tmpBase + len ≤ a) →
          s.mem a = st.mem a) →
        (∀ q a b, q * 2 ^ e ≤ a → a ≤ b → b < min ((q + 1) * 2 ^ e) len →
          s.mem (srcBase + a) ≤ s.mem (srcBase + b)) →
        (∀ x, (∃ i < len, s.mem (srcBase + i) = x) ↔ (∃ i < len, st.mem (srcBase + i) = x)) →
        ∃ s' t, Eval M (.whileLT R_S0 lenReg (stmts [
          sConst R_S1 0,
          .whileLT R_S1 lenReg (stmts [
            sAdd R_S2 R_S1 R_S0,
            .ifLT lenReg R_S2 (sAdd R_S2 lenReg R_ZERO) .nop,
            sAdd R_S3 R_S2 R_S0,
            .ifLT lenReg R_S3 (sAdd R_S3 lenReg R_ZERO) .nop,
            sAdd R_S4 R_S1 R_ZERO,
            sAdd R_S5 R_S2 R_ZERO,
            sAdd R_S6 R_S1 R_ZERO,
            whileInc R_S6 R_S3 R_ONE (
              .ifLT R_S4 R_S2
                (.ifLT R_S5 R_S3
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S9 srcBaseReg R_S5,
                    sLoad R_S10 R_S9,
                    sAdd R_S11 tmpBaseReg R_S6,
                    .ifLT R_S10 R_S8
                      (stmts [sStore R_S11 R_S10, sAdd R_S5 R_S5 R_ONE])
                      (stmts [sStore R_S11 R_S8, sAdd R_S4 R_S4 R_ONE])
                  ])
                  (stmts [
                    sAdd R_S7 srcBaseReg R_S4,
                    sLoad R_S8 R_S7,
                    sAdd R_S11 tmpBaseReg R_S6,
                    sStore R_S11 R_S8,
                    sAdd R_S4 R_S4 R_ONE
                  ]))
                (stmts [
                  sAdd R_S9 srcBaseReg R_S5,
                  sLoad R_S10 R_S9,
                  sAdd R_S11 tmpBaseReg R_S6,
                  sStore R_S11 R_S10,
                  sAdd R_S5 R_S5 R_ONE
                ])
            ),
            sAdd R_S1 R_S3 R_ZERO
          ]),
          sConst R_S1 0,
          whileInc R_S1 lenReg R_ONE (stmts [
            sAdd R_S7 tmpBaseReg R_S1,
            sLoad R_S8 R_S7,
            sAdd R_S9 srcBaseReg R_S1,
            sStore R_S9 R_S8
          ]),
          sAdd R_S0 R_S0 R_S0
        ])) s s' t ∧
          t ≤ k * (45 * len + 17) + 2 ∧
          (∀ r < 50, s'.reg r = st.reg r) ∧
          (∀ a, (a < srcBase ∨ srcBase + len ≤ a) → (a < tmpBase ∨ tmpBase + len ≤ a) →
            s'.mem a = st.mem a) ∧
          (∀ a b, a ≤ b → b < len → s'.mem (srcBase + a) ≤ s'.mem (srcBase + b)) ∧
          (∀ x, (∃ i < len, s'.mem (srcBase + i) = x) ↔ (∃ i < len, st.mem (srcBase + i) = x)) := by
      intro k
      induction k with
      | zero =>
          intro e s heq hreg hs0 hframe hblocks hset
          have hge : len ≤ 2 ^ e := by
            have hlt : len < 2 ^ (len.log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
            have : e = len.log2 + 1 := by omega
            rw [this]; omega
          refine ⟨s, 2, Eval.whileLT_false (by rw [hs0, hreg lenReg hlen_lt, hlen]; omega),
            by omega, hreg, hframe,
            fun a b hab hbl => hblocks 0 a b (by simp) hab (by simp; omega), hset⟩
      | succ k ih =>
          intro e s heq hreg hs0 hframe hblocks hset
          by_cases hlt : 2 ^ e < len
          · obtain ⟨s1, t1, he1, ht1, hreg1, hs0_1, hframe1, hblocks1, hset1⟩ :=
              hpass (2 ^ e) s (Nat.one_le_pow _ _ (by omega)) hlt hreg hs0 hframe hblocks hset
            have hpow : 2 * 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ']
            rw [hpow] at hs0_1 hblocks1
            obtain ⟨s2, t2, he2, ht2, hreg2, hframe2, hsort2, hset2⟩ :=
              ih (e + 1) s1 (by omega) hreg1 hs0_1 hframe1 hblocks1 hset1
            refine ⟨s2, 1 + t1 + 1 + t2,
              Eval.whileLT_true (by rw [hs0, hreg lenReg hlen_lt, hlen]; exact hlt) he1 he2,
              ?_, hreg2, hframe2, hsort2, hset2⟩
            have hmul : (k + 1) * (45 * len + 17) = k * (45 * len + 17) + (45 * len + 17) := by ring
            omega
          · refine ⟨s, 2, Eval.whileLT_false (by rw [hs0, hreg lenReg hlen_lt, hlen]; exact hlt),
              by omega, hreg, hframe,
              fun a b hab hbl => hblocks 0 a b (by simp) hab (by simp; omega), hset⟩
    obtain ⟨st1, t1, he1, ht1, hreg1, hframe1, hsort1, hset1⟩ :=
      houter (len.log2 + 1) 0 st0 (by omega)
        (fun r hr => by simp [st0, Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega)])
        (by simp [st0, Nat.mod_eq_of_lt (by omega : 1 < M)])
        (fun _ _ _ => rfl)
        (fun q a b h1 h2 h3 => by
          have hab : a = b := by simp at h1 h3; omega
          subst hab; exact le_rfl)
        (fun _ => Iff.rfl)
    refine ⟨st1, 1 + (1 + t1),
      Eval.ifLT_true (by rw [hone, hlen]; exact hlen1) (Eval.seq hc0 he1), ?_,
      hreg1, hframe1, hsort1, hset1⟩
    have : (len.log2 + 1) * (45 * len + 17) ≤ (50 * len + 20) * (len.log2 + 1) := by nlinarith
    omega
  · -- len <= 1: already sorted
    refine ⟨st, 1 + 0 + 1, Eval.ifLT_false (l := R_ONE) (r := lenReg) (by rw [hone, hlen]; exact hlen1) (Eval.nop st),
      by omega, fun _ _ => rfl, fun _ _ _ => rfl,
      fun a b hab hbl => by
        have h : a = b := by omega
        rw [h],
      fun _ => Iff.rfl⟩

def dedupStmt (srcBaseReg dstBaseReg lenReg outLenReg : ℕ) : Stmt :=
  stmts [
    sConst outLenReg 0,
    .ifLT R_ZERO lenReg (stmts [
      sLoad R_S0 srcBaseReg,
      sStore dstBaseReg R_S0,
      sConst outLenReg 1,
      sConst R_S1 1,
      whileInc R_S1 lenReg R_ONE (stmts [
        sAdd R_S2 srcBaseReg R_S1,
        sLoad R_S3 R_S2,
        .ifLT R_S0 R_S3 (stmts [
          sAdd R_S4 dstBaseReg outLenReg,
          sStore R_S4 R_S3,
          sAdd outLenReg outLenReg R_ONE,
          sAdd R_S0 R_S3 R_ZERO
        ]) .nop
      ])
    ]) .nop
  ]

lemma eval_dedupStmt {M srcBaseReg dstBaseReg lenReg outLenReg srcBase dstBase len : ℕ} {st : State}
    (hsrc_lt : srcBaseReg < 50) (hdst_lt : dstBaseReg < 50)
    (hlen_lt : lenReg < 50) (hout_lt : outLenReg < 50)
    (hne_src : outLenReg ≠ srcBaseReg) (hne_dst : outLenReg ≠ dstBaseReg)
    (hne_len : outLenReg ≠ lenReg) (hne_zero : outLenReg ≠ R_ZERO) (hne_one : outLenReg ≠ R_ONE)
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1)
    (hsrc : st.reg srcBaseReg = srcBase) (hdst : st.reg dstBaseReg = dstBase)
    (hlen : st.reg lenReg = len)
    (hdisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase)
    (hM_src : srcBase + len < M) (hM_dst : dstBase + len < M) (hM_len : len + 2 < M)
    (hvalM : ∀ i < len, st.mem (srcBase + i) < M)
    (hsort : ∀ a b, a ≤ b → b < len → st.mem (srcBase + a) ≤ st.mem (srcBase + b)) :
    ∃ st' t, Eval M (dedupStmt srcBaseReg dstBaseReg lenReg outLenReg) st st' t ∧
      t ≤ 15 * len + 20 ∧
      (∀ r < 50, r ≠ outLenReg → st'.reg r = st.reg r) ∧
      (∀ a, a < dstBase ∨ dstBase + len ≤ a → st'.mem a = st.mem a) ∧
      st'.reg outLenReg ≤ len ∧
      (∀ a b, a < b → b < st'.reg outLenReg → st'.mem (dstBase + a) < st'.mem (dstBase + b)) ∧
      (∀ x, (∃ a < st'.reg outLenReg, st'.mem (dstBase + a) = x) ↔
            (∃ i < len, st.mem (srcBase + i) = x)) := by
  have he0 := Eval.const (M := M) outLenReg 0 st
  set st0 : State := { st with reg := Function.update st.reg outLenReg (0 % M) }
  by_cases hlen0 : 0 < len
  · have hb1 := Eval.load (M := M) R_S0 srcBaseReg st0
    set st1 : State := { st0 with reg := Function.update st0.reg R_S0 (st0.mem (st0.reg srcBaseReg)) }
    have hst1_s0 : st1.reg R_S0 = st.mem srcBase := by
      simp [st1, st0, Function.update_of_ne (Ne.symm hne_src), hsrc]
    have hb2 := Eval.store (M := M) dstBaseReg R_S0 st1
    set st2 : State := { st1 with mem := Function.update st1.mem (st1.reg dstBaseReg) (st1.reg R_S0) }
    have hst2_dst : st1.reg dstBaseReg = dstBase := by
      simp [st1, st0, Function.update_of_ne (show dstBaseReg ≠ R_S0 by unfold R_S0; omega),
        Function.update_of_ne (Ne.symm hne_dst), hdst]
    have hb3 := Eval.const (M := M) outLenReg 1 st2
    set st3 : State := { st2 with reg := Function.update st2.reg outLenReg (1 % M) }
    have hb4 := Eval.const (M := M) R_S1 1 st3
    set st4 : State := { st3 with reg := Function.update st3.reg R_S1 (1 % M) }
    let Inv (i : ℕ) (s : State) : Prop :=
      (∀ r < 50, r ≠ outLenReg → s.reg r = st.reg r) ∧
      (∀ a, a < dstBase ∨ dstBase + len ≤ a → s.mem a = st.mem a) ∧
      1 ≤ s.reg outLenReg ∧ s.reg outLenReg ≤ i ∧
      s.reg R_S0 = st.mem (srcBase + (i - 1)) ∧
      s.mem (dstBase + (s.reg outLenReg - 1)) = s.reg R_S0 ∧
      (∀ a b, a < b → b < s.reg outLenReg → s.mem (dstBase + a) < s.mem (dstBase + b)) ∧
      (∀ x, (∃ a < s.reg outLenReg, s.mem (dstBase + a) = x) ↔
            (∃ j < i, st.mem (srcBase + j) = x))
    have hloop := eval_whileInc (M := M) (idx := R_S1) (stop := lenReg) (rOne := R_ONE)
      (body := stmts [
        sAdd R_S2 srcBaseReg R_S1,
        sLoad R_S3 R_S2,
        .ifLT R_S0 R_S3 (stmts [
          sAdd R_S4 dstBaseReg outLenReg,
          sStore R_S4 R_S3,
          sAdd outLenReg outLenReg R_ONE,
          sAdd R_S0 R_S3 R_ZERO
        ]) .nop
      ])
      (Inv := Inv) (bound := fun _ => 8)
      (show R_S1 ≠ lenReg by dsimp only [R_S1]; omega) (by decide)
      (by
        intro i s ⟨hreg, hframe, hge1, hle_i, hlast, hlast_mem, hstrict, hset⟩ hi0 hone' hlt _
        have hilen : i < len := by rw [hreg lenReg hlen_lt (Ne.symm hne_len), hlen] at hlt; exact hlt
        set m := s.reg outLenReg with hm_eq
        have ha1 := Eval.binop (M := M) .add R_S2 srcBaseReg R_S1 s
        set s1 : State := { s with reg := Function.update s.reg R_S2 (wordOp M .add (s.reg srcBaseReg) (s.reg R_S1)) }
        have hs1_s2 : s1.reg R_S2 = srcBase + i := by
          simp [s1, wordOp, hreg srcBaseReg hsrc_lt (Ne.symm hne_src), hsrc, hi0,
            Nat.mod_eq_of_lt (by omega : srcBase + i < M)]
        have ha2 := Eval.load (M := M) R_S3 R_S2 s1
        set s2 : State := { s1 with reg := Function.update s1.reg R_S3 (s1.mem (s1.reg R_S2)) }
        have hs2_s3 : s2.reg R_S3 = st.mem (srcBase + i) := by
          simp only [s2, Function.update_self, hs1_s2]
          simp only [s1]
          exact hframe (srcBase + i) (by rcases hdisj with h | h <;> [left; right] <;> omega)
        have hs2_s0 : s2.reg R_S0 = s.reg R_S0 := by simp [s2, s1]
        have hs2_reg : ∀ r < 52, s2.reg r = s.reg r := fun r hr => by
          simp [s2, s1, Function.update_of_ne (show r ≠ R_S3 by dsimp only [R_S3]; omega),
            Function.update_of_ne (show r ≠ R_S2 by dsimp only [R_S2]; omega)]
        by_cases hgt : s.reg R_S0 < st.mem (srcBase + i)
        · have hb1 := Eval.binop (M := M) .add R_S4 dstBaseReg outLenReg s2
          set s3 : State := { s2 with reg := Function.update s2.reg R_S4 (wordOp M .add (s2.reg dstBaseReg) (s2.reg outLenReg)) }
          have hs3_s4 : s3.reg R_S4 = dstBase + m := by
            simp [s3, wordOp, hs2_reg dstBaseReg (by omega), hreg dstBaseReg hdst_lt (Ne.symm hne_dst), hdst,
              hs2_reg outLenReg (by omega), ← hm_eq, Nat.mod_eq_of_lt (by omega : dstBase + m < M)]
          have hb2 := Eval.store (M := M) R_S4 R_S3 s3
          set s4 : State := { s3 with mem := Function.update s3.mem (s3.reg R_S4) (s3.reg R_S3) }
          have hb3 := Eval.binop (M := M) .add outLenReg outLenReg R_ONE s4
          set s5 : State := { s4 with reg := Function.update s4.reg outLenReg (wordOp M .add (s4.reg outLenReg) (s4.reg R_ONE)) }
          have hs5_out : s5.reg outLenReg = m + 1 := by
            simp [s5, s4, s3, wordOp, hs2_reg outLenReg (by omega), ← hm_eq, hs2_reg R_ONE (by decide), hone',
              Function.update_of_ne (show outLenReg ≠ R_S4 by dsimp only [R_S4]; omega),
              Nat.mod_eq_of_lt (by omega : m + 1 < M)]
          have hb4 := Eval.binop (M := M) .add R_S0 R_S3 R_ZERO s5
          set s6 : State := { s5 with reg := Function.update s5.reg R_S0 (wordOp M .add (s5.reg R_S3) (s5.reg R_ZERO)) }
          have hs6_s0 : s6.reg R_S0 = st.mem (srcBase + i) := by
            simp only [s6, Function.update_self, wordOp]
            have h53 : s5.reg R_S3 = st.mem (srcBase + i) := by
              simp [s5, s4, s3, Function.update_of_ne (show R_S3 ≠ outLenReg by dsimp only [R_S3]; omega), hs2_s3]
            have h5z : s5.reg R_ZERO = 0 := by
              simp [s5, s4, s3, Function.update_of_ne (Ne.symm hne_zero), hs2_reg R_ZERO (by decide),
                hreg R_ZERO (by decide) (Ne.symm hne_zero), hzero]
            rw [h53, h5z, Nat.add_zero, Nat.mod_eq_of_lt (hvalM i hilen)]
          have hs6_mem : ∀ a, s6.mem a = if a = dstBase + m then st.mem (srcBase + i) else s.mem a := by
            intro a
            simp only [s6, s5, s4, hs3_s4]
            have h33 : s3.reg R_S3 = st.mem (srcBase + i) := by simp [s3, hs2_s3]
            rw [h33]
            simp only [s3, s2, s1]
            by_cases ha : a = dstBase + m
            · simp [ha]
            · simp [ha, Function.update_of_ne ha]
          refine ⟨s6, 1 + (1 + (1 + (1 + (1 + (1 + 1))))),
            Eval.seq ha1 (Eval.seq ha2
              (Eval.ifLT_true (by rw [hs2_s0, hs2_s3]; exact hgt)
                (Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 hb4))))),
            by omega,
            by simp [s6, s5, s4, s3, hs2_reg R_S1 (by decide), hi0,
              Function.update_of_ne (show R_S1 ≠ outLenReg by dsimp only [R_S1]; omega)],
            by simp [s6, s5, s4, s3, hs2_reg lenReg (by omega),
              Function.update_of_ne (Ne.symm hne_len),
              Function.update_of_ne (show lenReg ≠ R_S0 by dsimp only [R_S0]; omega),
              Function.update_of_ne (show lenReg ≠ R_S4 by dsimp only [R_S4]; omega)],
            by simp [s6, s5, s4, s3, hs2_reg R_ONE (by decide), hone',
              Function.update_of_ne (Ne.symm hne_one)], ?_⟩
          refine ⟨fun r hr hrne => by simp [s6, s5, s4, s3,
              Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega),
              Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega),
              Function.update_of_ne hrne,
              Function.update_of_ne (show r ≠ R_S4 by dsimp only [R_S4]; omega),
              hs2_reg r (by omega), hreg r hr hrne],
            fun a ha => by
              rw [hs6_mem a]; simp [show a ≠ dstBase + m by omega, hframe a ha],
            by simp [s6, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
              Function.update_of_ne (show outLenReg ≠ R_S0 by dsimp only [R_S0]; omega), hs5_out],
            by simp [s6, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
              Function.update_of_ne (show outLenReg ≠ R_S0 by dsimp only [R_S0]; omega), hs5_out]; omega,
            by simp [hs6_s0],
            by
              simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
                Function.update_of_ne (by decide : R_S0 ≠ R_S1)]
              have hs6_out : s6.reg outLenReg = m + 1 := by
                simp [s6, Function.update_of_ne (show outLenReg ≠ R_S0 by dsimp only [R_S0]; omega), hs5_out]
              rw [hs6_out, hs6_s0, Nat.add_sub_cancel, hs6_mem]
              simp,
            ?_, ?_⟩
          · intro a b hab hb
            simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
              s6, Function.update_of_ne (show outLenReg ≠ R_S0 by dsimp only [R_S0]; omega), hs5_out] at hb
            rw [hs6_mem (dstBase + a), hs6_mem (dstBase + b)]
            by_cases hbm : b = m
            · simp only [hbm, ↓reduceIte, show dstBase + a ≠ dstBase + m by omega]
              by_cases ham : a = m - 1
              · rw [ham, hlast_mem]; exact hgt
              · exact lt_trans (hstrict a (m - 1) (by omega) (by omega)) (by rw [hlast_mem]; exact hgt)
            · simp only [show dstBase + a ≠ dstBase + m by omega,
                show dstBase + b ≠ dstBase + m by omega, ↓reduceIte]
              exact hstrict a b hab (by omega)
          · intro x
            simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
              s6, Function.update_of_ne (show outLenReg ≠ R_S0 by dsimp only [R_S0]; omega), hs5_out]
            constructor
            · rintro ⟨a, ham, rfl⟩
              rw [hs6_mem (dstBase + a)]
              by_cases ha' : a = m
              · simp only [ha', ↓reduceIte]; exact ⟨i, by omega, rfl⟩
              · simp only [show dstBase + a ≠ dstBase + m by omega, ↓reduceIte]
                obtain ⟨j, hj, hjeq⟩ := (hset _).mp ⟨a, by omega, rfl⟩
                exact ⟨j, by omega, hjeq⟩
            · rintro ⟨j, hji, rfl⟩
              by_cases hje : j = i
              · refine ⟨m, by omega, ?_⟩
                rw [hs6_mem]; simp [hje]
              · obtain ⟨a, ham, haeq⟩ := (hset _).mpr ⟨j, by omega, rfl⟩
                refine ⟨a, by omega, ?_⟩
                rw [hs6_mem]; simp [show a ≠ m by omega, haeq]
        · -- s.reg R_S0 >= st.mem (srcBase + i), and by sortedness they are EQUAL!
          have heq_val : st.mem (srcBase + i) = s.reg R_S0 := by
            have := hsort (i - 1) i (by omega) hilen
            omega
          refine ⟨s2, 1 + (1 + (1 + 0 + 1)),
            Eval.seq ha1 (Eval.seq ha2
              (Eval.ifLT_false (by rw [hs2_s0, hs2_s3]; exact hgt) (Eval.nop s2))),
            by omega,
            by rw [hs2_reg R_S1 (by decide), hi0],
            by rw [hs2_reg lenReg (by omega)],
            by rw [hs2_reg R_ONE (by decide), hone'], ?_⟩
          refine ⟨fun r hr hrne => by simp [Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
              hs2_reg r (by omega), hreg r hr hrne],
            hframe,
            by
              simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by unfold R_S1; omega),
                hs2_reg outLenReg (by omega)]
              exact hge1,
            by simp [Function.update_of_ne (show outLenReg ≠ R_S1 by unfold R_S1; omega),
              hs2_reg outLenReg (by omega)]; omega,
            by simp [hs2_s0, heq_val],
            by
              simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by unfold R_S1; omega),
                Function.update_of_ne (by decide : R_S0 ≠ R_S1), hs2_reg outLenReg (by omega),
                hs2_s0]
              simp only [s2, s1]
              exact hlast_mem,
            by simpa [Function.update_of_ne (show outLenReg ≠ R_S1 by unfold R_S1; omega),
              hs2_reg outLenReg (by omega)] using hstrict,
            ?_⟩
          intro x
          simp only [Function.update_of_ne (show outLenReg ≠ R_S1 by unfold R_S1; omega),
            hs2_reg outLenReg (by omega)]
          rw [hset x]
          constructor
          · rintro ⟨j, hji, rfl⟩; exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hji, rfl⟩
            by_cases hje : j = i
            · rw [hje]; exact ⟨i - 1, by omega, by omega⟩
            · exact ⟨j, by omega, rfl⟩)
      (lo := 1) (hi := len) (st := st4) hlen0 (by omega)
      (by simp [st4, Nat.mod_eq_of_lt (by omega : 1 < M)])
      (by simp [st4, st3, st2, st1, st0,
            Function.update_of_ne (show lenReg ≠ R_S1 by unfold R_S1; omega),
            Function.update_of_ne (Ne.symm hne_len),
            Function.update_of_ne (show lenReg ≠ R_S0 by unfold R_S0; omega), hlen])
      (by simp [st4, st3, st2, st1, st0,
            Function.update_of_ne (by decide : R_ONE ≠ R_S1),
            Function.update_of_ne (Ne.symm hne_one),
            Function.update_of_ne (by decide : R_ONE ≠ R_S0), hone])
      ⟨fun r hr hrne => by simp [st4, st3, st2, st1, st0,
            Function.update_of_ne (show r ≠ R_S1 by unfold R_S1; omega),
            Function.update_of_ne hrne,
            Function.update_of_ne (show r ≠ R_S0 by unfold R_S0; omega)],
       fun a ha => by
         have hne : a ≠ dstBase := by omega
         simp only [st4, st3, st2, hst2_dst, Function.update_of_ne hne]
         simp only [st1, st0],
       by simp [st4, st3, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
            Nat.mod_eq_of_lt (by omega : 1 < M)],
       by simp [st4, st3, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
            Nat.mod_eq_of_lt (by omega : 1 < M)],
       by simp [st4, st3, st2, Function.update_of_ne (show R_S0 ≠ outLenReg by dsimp only [R_S0]; omega), hst1_s0],
       by simp [st4, st3, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
            Nat.mod_eq_of_lt (by omega : 1 < M), st2, hst2_dst,
            Function.update_of_ne (show R_S0 ≠ outLenReg by dsimp only [R_S0]; omega)],
       by intro a b hab hb
          simp [st4, st3, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
            Nat.mod_eq_of_lt (by omega : 1 < M)] at hb
          omega,
       by intro x
          simp only [st4, st3, Function.update_of_ne (show outLenReg ≠ R_S1 by dsimp only [R_S1]; omega),
            Function.update_self, Nat.mod_eq_of_lt (by omega : 1 < M)]
          constructor
          · rintro ⟨a, ha1, rfl⟩
            have ha0 : a = 0 := by omega
            subst ha0
            refine ⟨0, by omega, ?_⟩
            simp [st2, hst2_dst, hst1_s0]
          · rintro ⟨j, hj1, rfl⟩
            have hj0 : j = 0 := by omega
            subst hj0
            refine ⟨0, by omega, ?_⟩
            simp [st2, hst2_dst, hst1_s0]⟩
    obtain ⟨st5, t5, he5, ht5, _, _, _, hreg5, hframe5, _, hle5, _, _, hstrict5, hset5⟩ := hloop
    refine ⟨st5, 1 + (1 + (1 + (1 + (1 + (1 + t5))))),
      Eval.seq he0 (Eval.ifLT_true (by
        simp [st0, Function.update_of_ne (Ne.symm hne_zero), Function.update_of_ne (Ne.symm hne_len),
          hzero, hlen]; exact hlen0) (Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4 he5))))),
      ?_, hreg5, hframe5, hle5, hstrict5, hset5⟩
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at ht5
    omega
  · have hlenz : len = 0 := by omega
    refine ⟨st0, 1 + (1 + 0 + 1),
      Eval.seq he0 (Eval.ifLT_false (by
        simp [st0, Function.update_of_ne (Ne.symm hne_zero), Function.update_of_ne (Ne.symm hne_len),
          hzero, hlen, hlenz]) (Eval.nop st0)),
      by omega,
      fun r _ hrne => by simp [st0, Function.update_of_ne hrne],
      fun _ _ => rfl,
      by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)],
      fun a b _ hb => by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)] at hb,
      fun x => by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M), hlenz]⟩

/-! ## Section 4: Memory Layout and Verified Phases 0–3 -/

/-! ### Section 4.1: Pure Layout and Word-Size Bounds -/

def cellK (o : Option (List ℕ)) : ℕ :=
  match o with | none => 0 | some L => L.length

def cellRawV (o : Option (List ℕ)) : ℕ :=
  match o with | none => 0 | some L => 2 ^ L.length

def cellRawE (o : Option (List ℕ)) : ℕ :=
  match o with | none => 0 | some L => 2 ^ L.length * 2 ^ L.length

def foldSum {α : Type*} (f : α → ℕ) (L : List α) : ℕ := (L.map f).sum

def foldMax {α : Type*} (f : α → ℕ) (L : List α) : ℕ :=
  L.foldl (fun acc x => max acc (f x)) 0

lemma foldSum_nil {α : Type*} (f : α → ℕ) : foldSum f [] = 0 := rfl

lemma foldSum_append_singleton {α : Type*} (f : α → ℕ) (L : List α) (x : α) :
    foldSum f (L ++ [x]) = foldSum f L + f x := by
  simp [foldSum]

lemma foldSum_le {α : Type*} {f : α → ℕ} {L : List α} {B : ℕ}
    (h : ∀ x ∈ L, f x ≤ B) : foldSum f L ≤ L.length * B := by
  induction L with
  | nil => simp [foldSum]
  | cons a t ih =>
    simp only [foldSum, List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ B := h a (by simp)
    have ht : foldSum f t ≤ t.length * B := ih (fun x hx => h x (by simp [hx]))
    unfold foldSum at ht
    nlinarith

lemma foldMax_nil {α : Type*} (f : α → ℕ) : foldMax f [] = 0 := rfl

lemma foldMax_append_singleton {α : Type*} (f : α → ℕ) (L : List α) (x : α) :
    foldMax f (L ++ [x]) = max (foldMax f L) (f x) := by
  simp [foldMax]

lemma foldMax_foldl_eq {α : Type*} (f : α → ℕ) (L : List α) (a : ℕ) :
    L.foldl (fun acc x => max acc (f x)) a = max a (foldMax f L) := by
  induction L generalizing a with
  | nil => simp [foldMax]
  | cons x t ih =>
    simp only [List.foldl_cons, foldMax] at ih ⊢
    rw [ih (max a (f x)), ih (max 0 (f x)), Nat.zero_max, max_assoc]

lemma le_foldMax {α : Type*} {f : α → ℕ} {L : List α} {x : α} (hx : x ∈ L) :
    f x ≤ foldMax f L := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [foldMax, List.foldl_cons, Nat.zero_max]
    rw [foldMax_foldl_eq]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma foldMax_le {α : Type*} {f : α → ℕ} {L : List α} {B : ℕ}
    (h : ∀ x ∈ L, f x ≤ B) : foldMax f L ≤ B := by
  induction L with
  | nil => simp [foldMax]
  | cons a t ih =>
    simp only [foldMax, List.foldl_cons, Nat.zero_max]
    rw [foldMax_foldl_eq]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma exists_mem_of_foldMax_pos {α : Type*} {f : α → ℕ} {L : List α}
    (hpos : 0 < foldMax f L) : ∃ x ∈ L, f x = foldMax f L := by
  induction L with
  | nil => simp [foldMax] at hpos
  | cons a t ih =>
    simp only [foldMax, List.foldl_cons, Nat.zero_max] at hpos ⊢
    rw [foldMax_foldl_eq] at hpos ⊢
    by_cases hcmp : f a ≤ foldMax f t
    · rw [max_eq_right hcmp] at hpos ⊢
      obtain ⟨x, hx, hfx⟩ := ih hpos
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    · rw [max_eq_left (by omega)]
      exact ⟨a, List.mem_cons_self, rfl⟩

def rowRawV (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  foldSum (fun j' => cellRawV (F i j')) ((List.finRange n).take j)

def matRawV (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : ℕ) : ℕ :=
  foldSum (fun i' => rowRawV n F i' n) ((List.finRange n).take i)

def rowRawE (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  foldSum (fun j' => cellRawE (F i j')) ((List.finRange n).take j)

def matRawE (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : ℕ) : ℕ :=
  foldSum (fun i' => rowRawE n F i' n) ((List.finRange n).take i)

def rowMaxK (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  foldMax (fun j' => cellK (F i j')) ((List.finRange n).take j)

def matMaxK (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : ℕ) : ℕ :=
  foldMax (fun i' => rowMaxK n F i' n) ((List.finRange n).take i)

def rowMax2K (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) : ℕ :=
  foldMax (fun j' => cellRawV (F i j')) ((List.finRange n).take j)

def matMax2K (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : ℕ) : ℕ :=
  foldMax (fun i' => rowMax2K n F i' n) ((List.finRange n).take i)

lemma rowRawV_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowRawV n F i 0 = 0 := rfl

lemma rowRawV_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j < n) :
    rowRawV n F i (j + 1) = rowRawV n F i j + cellRawV (F i ⟨j, hj⟩) := by
  simp [rowRawV, list_take_succ_finRange hj, foldSum_append_singleton]

lemma matRawV_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matRawV n F 0 = 0 := rfl

lemma matRawV_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) {i : ℕ} (hi : i < n) :
    matRawV n F (i + 1) = matRawV n F i + rowRawV n F ⟨i, hi⟩ n := by
  simp [matRawV, list_take_succ_finRange hi, foldSum_append_singleton]

lemma rowRawE_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowRawE n F i 0 = 0 := rfl

lemma rowRawE_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j < n) :
    rowRawE n F i (j + 1) = rowRawE n F i j + cellRawE (F i ⟨j, hj⟩) := by
  simp [rowRawE, list_take_succ_finRange hj, foldSum_append_singleton]

lemma matRawE_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matRawE n F 0 = 0 := rfl

lemma matRawE_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) {i : ℕ} (hi : i < n) :
    matRawE n F (i + 1) = matRawE n F i + rowRawE n F ⟨i, hi⟩ n := by
  simp [matRawE, list_take_succ_finRange hi, foldSum_append_singleton]

lemma rowMaxK_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowMaxK n F i 0 = 0 := rfl

lemma rowMaxK_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j < n) :
    rowMaxK n F i (j + 1) = max (rowMaxK n F i j) (cellK (F i ⟨j, hj⟩)) := by
  simp [rowMaxK, list_take_succ_finRange hj, foldMax_append_singleton]

lemma matMaxK_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matMaxK n F 0 = 0 := rfl

lemma matMaxK_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) {i : ℕ} (hi : i < n) :
    matMaxK n F (i + 1) = max (matMaxK n F i) (rowMaxK n F ⟨i, hi⟩ n) := by
  simp [matMaxK, list_take_succ_finRange hi, foldMax_append_singleton]

lemma rowMax2K_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) :
    rowMax2K n F i 0 = 0 := rfl

lemma rowMax2K_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j < n) :
    rowMax2K n F i (j + 1) = max (rowMax2K n F i j) (cellRawV (F i ⟨j, hj⟩)) := by
  simp [rowMax2K, list_take_succ_finRange hj, foldMax_append_singleton]

lemma matMax2K_zero (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) :
    matMax2K n F 0 = 0 := rfl

lemma matMax2K_succ {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) {i : ℕ} (hi : i < n) :
    matMax2K n F (i + 1) = max (matMax2K n F i) (rowMax2K n F ⟨i, hi⟩ n) := by
  simp [matMax2K, list_take_succ_finRange hi, foldMax_append_singleton]

lemma cellK_le_matMaxK {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i j : Fin n) :
    cellK (F i j) ≤ matMaxK n F n := by
  have hi : i ∈ (List.finRange n).take n := by
    rw [List.take_of_length_le (by simp)]; exact List.mem_finRange i
  have hj : j ∈ (List.finRange n).take n := by
    rw [List.take_of_length_le (by simp)]; exact List.mem_finRange j
  exact le_trans (le_foldMax (f := fun j' => cellK (F i j')) hj)
    (le_foldMax (f := fun i' => rowMaxK n F i' n) hi)

lemma cellRawV_le_matMax2K {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i j : Fin n) :
    cellRawV (F i j) ≤ matMax2K n F n := by
  have hi : i ∈ (List.finRange n).take n := by
    rw [List.take_of_length_le (by simp)]; exact List.mem_finRange i
  have hj : j ∈ (List.finRange n).take n := by
    rw [List.take_of_length_le (by simp)]; exact List.mem_finRange j
  exact le_trans (le_foldMax (f := fun j' => cellRawV (F i j')) hj)
    (le_foldMax (f := fun i' => rowMax2K n F i' n) hi)

lemma matMaxK_exists {n : ℕ} (F : Fin n → Fin n → Option (List ℕ))
    (hpos : 0 < matMaxK n F n) :
    ∃ i j L, F i j = some L ∧ L.length = matMaxK n F n := by
  obtain ⟨i, _, hi⟩ := exists_mem_of_foldMax_pos (f := fun i' => rowMaxK n F i' n)
    (L := (List.finRange n).take n) hpos
  have hpos' : 0 < rowMaxK n F i n := by
    change rowMaxK n F i n = matMaxK n F n at hi
    omega
  obtain ⟨j, _, hj⟩ := exists_mem_of_foldMax_pos (f := fun j' => cellK (F i j'))
    (L := (List.finRange n).take n) hpos'
  change cellK (F i j) = rowMaxK n F i n at hj
  change rowMaxK n F i n = matMaxK n F n at hi
  cases hF : F i j with
  | none =>
    rw [hF] at hj
    simp only [cellK] at hj
    omega
  | some L =>
    rw [hF] at hj
    simp only [cellK] at hj
    exact ⟨i, j, L, hF, hj.trans hi⟩

structure Layout where
  encEnd : ℕ
  maxK : ℕ
  max2K : ℕ
  totRawV : ℕ
  totRawE : ℕ
  bufBase : ℕ
  valBase : ℕ
  mulBase : ℕ
  lblIBase : ℕ
  lblJBase : ℕ
  rawVBase : ℕ
  tmpVBase : ℕ
  uniqVBase : ℕ
  rawEBase : ℕ
  tmpEBase : ℕ
  uniqEBase : ℕ
  outBase : ℕ

def mkLayout (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)) : Layout :=
  let encEnd := (matEnc n F).length
  let maxK := matMaxK n F n
  let max2K := matMax2K n F n
  let totRawV := matRawV n F n
  let totRawE := matRawE n F n
  let bufBase := encEnd
  let valBase := bufBase + maxK
  let mulBase := valBase + maxK
  let lblIBase := mulBase + maxK
  let lblJBase := lblIBase + max2K
  let rawVBase := lblJBase + max2K
  let tmpVBase := rawVBase + totRawV
  let uniqVBase := tmpVBase + totRawV
  let rawEBase := uniqVBase + totRawV
  let tmpEBase := rawEBase + totRawE
  let uniqEBase := tmpEBase + totRawE
  let outBase := uniqEBase + totRawE
  ⟨encEnd, maxK, max2K, totRawV, totRawE,
   bufBase, valBase, mulBase, lblIBase, lblJBase,
   rawVBase, tmpVBase, uniqVBase, rawEBase, tmpEBase, uniqEBase, outBase⟩

lemma pow_lt_modulus (C n : ℕ) :
    (n + 2) ^ (6 * C + 10) < 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1)) := by
  have h1 : n + 2 < 2 ^ ((n + 2).log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  rw [mul_comm (6 * C + 10), pow_mul]
  exact Nat.pow_lt_pow_left h1 (by omega)

lemma layout_bounds {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ly.maxK ≤ (n + 2) ^ C ∧
    ly.max2K ≤ 2 ^ ly.maxK ∧
    2 ^ ly.maxK ≤ (n + 2) ^ C ∧
    ly.totRawV ≤ n * n * 2 ^ ly.maxK ∧
    ly.totRawE ≤ n * n * 4 ^ ly.maxK ∧
    ly.encEnd ≤ (n + 2) ^ (C + 4) ∧
    ly.totRawV ≤ (n + 2) ^ (C + 2) ∧
    ly.totRawE ≤ (n + 2) ^ (2 * C + 2) ∧
    ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M ∧
    (∀ i j L, F i j = some L → L.prod ^ 6 < M) ∧
    (∀ v ∈ liftV n F, vKey n v < M) ∧
    (edgeBase n F) * (edgeBase n F) < M ∧
    (ly.maxK + 1).factorial ≤ (n + 2) ^ C := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have hMpow : (n + 2) ^ (6 * C + 10) < M := pow_lt_modulus C n
  have hfact_maxK : (ly.maxK + 1).factorial ≤ (n + 2) ^ C := by
    by_cases hpos : 0 < ly.maxK
    · obtain ⟨i, j, L, hFij, hlen⟩ := matMaxK_exists F hpos
      obtain ⟨hnd, h2, hprod⟩ := hF i j L hFij
      have hly_mk : ly.maxK = L.length := hlen.symm
      calc (ly.maxK + 1).factorial
          = (L.length + 1).factorial := by rw [hly_mk]
        _ ≤ L.prod := OMA.R_mo_104415_R1_H2_R1.factorial_le_list_prod L hnd h2
        _ ≤ n ^ C := hprod
        _ ≤ (n + 2) ^ C := Nat.pow_le_pow_left (by omega) C
    · have h0 : ly.maxK = 0 := by omega
      rw [h0]
      exact Nat.one_le_pow C (n + 2) (by omega)
  have h2pow : 2 ^ ly.maxK ≤ (n + 2) ^ C :=
    le_trans (OMA.R_mo_104415_R1_H2_R1.two_pow_le_factorial ly.maxK) hfact_maxK
  have hmaxK : ly.maxK ≤ (n + 2) ^ C := le_trans (le_of_lt Nat.lt_two_pow_self) h2pow
  have hmax2K : ly.max2K ≤ 2 ^ ly.maxK := by
    apply foldMax_le
    intro i _
    apply foldMax_le
    intro j _
    cases h : F i j with
    | none => simp [cellRawV]
    | some L =>
      simp only [cellRawV]
      have hle : L.length ≤ ly.maxK := by
        simpa [ly, mkLayout, cellK, h] using cellK_le_matMaxK F i j
      exact Nat.pow_le_pow_right (by omega) hle
  have htotV_raw : ly.totRawV ≤ n * n * 2 ^ ly.maxK := by
    have h1 : ly.totRawV ≤ ((List.finRange n).take n).length * (n * 2 ^ ly.maxK) := by
      apply foldSum_le
      intro i _
      have h2 : rowRawV n F i n ≤ ((List.finRange n).take n).length * 2 ^ ly.maxK := by
        apply foldSum_le
        intro j _
        exact le_trans (cellRawV_le_matMax2K F i j) hmax2K
      simpa using h2
    simp only [List.length_take, List.length_finRange, min_self] at h1
    linarith
  have h4pow_eq : 2 ^ ly.maxK * 2 ^ ly.maxK = 4 ^ ly.maxK := by
    rw [← mul_pow]; norm_num
  have htotE_raw : ly.totRawE ≤ n * n * 4 ^ ly.maxK := by
    have h1 : ly.totRawE ≤ ((List.finRange n).take n).length * (n * 4 ^ ly.maxK) := by
      apply foldSum_le
      intro i _
      have h2 : rowRawE n F i n ≤ ((List.finRange n).take n).length * 4 ^ ly.maxK := by
        apply foldSum_le
        intro j _
        cases h : F i j with
        | none => simp [cellRawE]
        | some L =>
          simp only [cellRawE]
          have hle : 2 ^ L.length ≤ 2 ^ ly.maxK := by
            have := cellK_le_matMaxK F i j
            simp [cellK, h] at this
            exact Nat.pow_le_pow_right (by omega) this
          calc 2 ^ L.length * 2 ^ L.length ≤ 2 ^ ly.maxK * 2 ^ ly.maxK := Nat.mul_le_mul hle hle
            _ = 4 ^ ly.maxK := h4pow_eq
      simpa using h2
    simp only [List.length_take, List.length_finRange, min_self] at h1
    linarith
  have hn2 : n * n ≤ (n + 2) ^ 2 := by nlinarith
  have htotV : ly.totRawV ≤ (n + 2) ^ (C + 2) := by
    calc ly.totRawV ≤ n * n * 2 ^ ly.maxK := htotV_raw
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ C := Nat.mul_le_mul hn2 h2pow
      _ = (n + 2) ^ (C + 2) := by rw [← pow_add, add_comm 2 C]
  have htotE : ly.totRawE ≤ (n + 2) ^ (2 * C + 2) := by
    have h4C : 4 ^ ly.maxK ≤ (n + 2) ^ (2 * C) := by
      calc 4 ^ ly.maxK = 2 ^ ly.maxK * 2 ^ ly.maxK := h4pow_eq.symm
        _ ≤ (n + 2) ^ C * (n + 2) ^ C := Nat.mul_le_mul h2pow h2pow
        _ = (n + 2) ^ (2 * C) := by rw [← pow_add, two_mul]
    calc ly.totRawE ≤ n * n * 4 ^ ly.maxK := htotE_raw
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * C) := Nat.mul_le_mul hn2 h4C
      _ = (n + 2) ^ (2 * C + 2) := by rw [← pow_add, add_comm 2 (2 * C)]
  have hencEnd : ly.encEnd ≤ (n + 2) ^ (C + 4) := by
    have hrow : ∀ i : Fin n, (rowEnc n F i).length ≤ n * (ly.maxK + 1) := by
      intro i
      unfold rowEnc
      rw [List.length_flatMap]
      have := foldSum_le (f := fun j => (cellEnc (F i j)).length) (L := List.finRange n)
        (B := ly.maxK + 1) (by
          intro j _
          cases h : F i j with
          | none => simp [cellEnc]
          | some L =>
            have hle : L.length ≤ ly.maxK := by
              simpa [ly, mkLayout, cellK, h] using cellK_le_matMaxK F i j
            simp [cellEnc]; omega)
      simpa [foldSum] using this
    have hmat : ((List.finRange n).flatMap (rowEnc n F)).length ≤ n * (n * (ly.maxK + 1)) := by
      rw [List.length_flatMap]
      have := foldSum_le (f := fun i => (rowEnc n F i).length) (L := List.finRange n)
        (B := n * (ly.maxK + 1)) (fun i _ => hrow i)
      simpa [foldSum] using this
    have hlen_eq : ly.encEnd = 1 + ((List.finRange n).flatMap (rowEnc n F)).length := by
      simp [ly, mkLayout, matEnc]; omega
    have h1 : 1 + n * (n * (ly.maxK + 1)) ≤ (n + 2) ^ (C + 4) := by
      have hK1 : ly.maxK + 1 ≤ 2 * (n + 2) ^ C := by
        have : 1 ≤ (n + 2) ^ C := Nat.one_le_pow C (n + 2) (by omega)
        omega
      have hnnK : n * (n * (ly.maxK + 1)) ≤ (n + 2) ^ 2 * (2 * (n + 2) ^ C) := by
        calc n * (n * (ly.maxK + 1)) = (n * n) * (ly.maxK + 1) := by ring
          _ ≤ (n + 2) ^ 2 * (2 * (n + 2) ^ C) := Nat.mul_le_mul hn2 hK1
      have hpow_ge : 1 ≤ (n + 2) ^ (C + 2) := Nat.one_le_pow _ _ (by omega)
      have hmul2 : (n + 2) ^ 2 * (2 * (n + 2) ^ C) = 2 * (n + 2) ^ (C + 2) := by
        rw [mul_left_comm, ← pow_add, add_comm 2 C]
      have h4 : 3 ≤ (n + 2) ^ 2 := by nlinarith
      have hstep : 3 * (n + 2) ^ (C + 2) ≤ (n + 2) ^ (C + 4) := by
        calc 3 * (n + 2) ^ (C + 2) ≤ (n + 2) ^ 2 * (n + 2) ^ (C + 2) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (C + 4) := by rw [← pow_add]; ring_nf
      omega
    omega
  have hencEnd3 : ly.encEnd ≤ 3 * (n + 2) ^ (C + 2) := by
    have hrow : ∀ i : Fin n, (rowEnc n F i).length ≤ n * (ly.maxK + 1) := by
      intro i
      unfold rowEnc
      rw [List.length_flatMap]
      have := foldSum_le (f := fun j => (cellEnc (F i j)).length) (L := List.finRange n)
        (B := ly.maxK + 1) (by
          intro j _
          cases h : F i j with
          | none => simp [cellEnc]
          | some L =>
            have hle : L.length ≤ ly.maxK := by
              simpa [ly, mkLayout, cellK, h] using cellK_le_matMaxK F i j
            simp [cellEnc]; omega)
      simpa [foldSum] using this
    have hmat : ((List.finRange n).flatMap (rowEnc n F)).length ≤ n * (n * (ly.maxK + 1)) := by
      rw [List.length_flatMap]
      have := foldSum_le (f := fun i => (rowEnc n F i).length) (L := List.finRange n)
        (B := n * (ly.maxK + 1)) (fun i _ => hrow i)
      simpa [foldSum] using this
    have hlen_eq : ly.encEnd = 1 + ((List.finRange n).flatMap (rowEnc n F)).length := by
      simp [ly, mkLayout, matEnc]; omega
    have hK1 : ly.maxK + 1 ≤ 2 * (n + 2) ^ C := by
      have : 1 ≤ (n + 2) ^ C := Nat.one_le_pow C (n + 2) (by omega)
      omega
    have hnnK : n * (n * (ly.maxK + 1)) ≤ 2 * (n + 2) ^ (C + 2) := by
      calc n * (n * (ly.maxK + 1)) = (n * n) * (ly.maxK + 1) := by ring
        _ ≤ (n + 2) ^ 2 * (2 * (n + 2) ^ C) := Nat.mul_le_mul hn2 hK1
        _ = 2 * (n + 2) ^ (C + 2) := by rw [mul_left_comm, ← pow_add, add_comm 2 C]
    have hpow_ge : 1 ≤ (n + 2) ^ (C + 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow_mono : ∀ a b, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun a b hab =>
    Nat.pow_le_pow_right (by omega) hab
  have houtM : ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M := by
    have h1 : ly.encEnd ≤ 3 * (n + 2) ^ (2 * C + 2) :=
      le_trans hencEnd3 (Nat.mul_le_mul_left 3 (hpow_mono _ _ (by omega)))
    have h2 : ly.maxK ≤ (n + 2) ^ (2 * C + 2) := le_trans hmaxK (hpow_mono _ _ (by omega))
    have h3 : ly.max2K ≤ (n + 2) ^ (2 * C + 2) := le_trans (le_trans hmax2K h2pow) (hpow_mono _ _ (by omega))
    have h4 : ly.totRawV ≤ (n + 2) ^ (2 * C + 2) := le_trans htotV (hpow_mono _ _ (by omega))
    have h5 : ly.totRawE ≤ (n + 2) ^ (2 * C + 2) := htotE
    have h102 : 102 ≤ 102 * (n + 2) ^ (2 * C + 2) :=
      Nat.le_mul_of_pos_right 102 (Nat.pos_of_ne_zero (by positivity))
    have hout_eq : ly.outBase = ly.encEnd + 3 * ly.maxK + 2 * ly.max2K + 3 * ly.totRawV + 3 * ly.totRawE := by
      simp [ly, mkLayout]; omega
    have hsum : ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 ≤ 125 * (n + 2) ^ (2 * C + 2) := by
      omega
    have h125 : 125 ≤ (n + 2) ^ 7 := by
      calc 125 ≤ 2 ^ 7 := by norm_num
        _ ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have htot : 125 * (n + 2) ^ (2 * C + 2) ≤ (n + 2) ^ (6 * C + 10) := by
      calc 125 * (n + 2) ^ (2 * C + 2)
          ≤ (n + 2) ^ 7 * (n + 2) ^ (2 * C + 2) := Nat.mul_le_mul_right _ h125
        _ = (n + 2) ^ (2 * C + 9) := by rw [← pow_add]; ring_nf
        _ ≤ (n + 2) ^ (6 * C + 10) := hpow_mono _ _ (by omega)
    omega
  have hprod6 : ∀ i j L, F i j = some L → L.prod ^ 6 < M := by
    intro i j L hFij
    obtain ⟨_, _, hprod⟩ := hF i j L hFij
    have h1 : L.prod ^ 6 ≤ (n + 2) ^ (6 * C) := by
      calc L.prod ^ 6 ≤ (n ^ C) ^ 6 := Nat.pow_le_pow_left hprod 6
        _ = n ^ (6 * C) := by rw [← pow_mul, mul_comm]
        _ ≤ (n + 2) ^ (6 * C) := Nat.pow_le_pow_left (by omega) (6 * C)
    exact lt_of_le_of_lt (le_trans h1 (hpow_mono _ _ (by omega))) hMpow
  have hvKeyM : ∀ v ∈ liftV n F, vKey n v < M := by
    rintro ⟨i, A⟩ hv
    obtain ⟨j, L, hFij, hA⟩ := mem_liftV.mp hv
    obtain ⟨hnd, h2, hprod⟩ := hF i j L hFij
    have h2A : ∀ g ∈ A.sort (· ≤ ·), 2 ≤ g := fun g hg =>
      h2 g (List.mem_toFinset.mp (hA ((Finset.mem_sort (· ≤ ·)).mp hg)))
    have hprodA : (A.sort (· ≤ ·)).prod ≤ L.prod := by
      have h1 : (A.sort (· ≤ ·)).prod = ∏ g ∈ A, g := by
        have hndA : (A.sort (· ≤ ·)).Nodup := Finset.sort_nodup A (· ≤ ·)
        have htfA : (A.sort (· ≤ ·)).toFinset = A := by
          ext x; simp [Finset.mem_sort]
        have := List.prod_toFinset (f := id) hndA
        rw [htfA] at this
        simpa using this.symm
      have h2' : L.prod = ∏ g ∈ L.toFinset, g := by
        simpa using (List.prod_toFinset (f := id) hnd).symm
      rw [h1, h2']
      exact Finset.prod_le_prod_of_subset_of_one_le' hA (fun g hg _ => by
        have := h2 g (List.mem_toFinset.mp hg); omega)
    have henc : encList (A.sort (· ≤ ·)) < (n + 2) ^ (6 * C) := by
      calc encList (A.sort (· ≤ ·)) < (A.sort (· ≤ ·)).prod ^ 6 := encList_lt h2A
        _ ≤ L.prod ^ 6 := Nat.pow_le_pow_left hprodA 6
        _ ≤ (n ^ C) ^ 6 := Nat.pow_le_pow_left hprod 6
        _ = n ^ (6 * C) := by rw [← pow_mul, mul_comm]
        _ ≤ (n + 2) ^ (6 * C) := Nat.pow_le_pow_left (by omega) _
    have hbound : vKey n (i, A) ≤ 2 * ((n + 2) ^ (6 * C) * (n + 2) + (n + 2)) + 1 := by
      dsimp only [vKey]
      have hi : i.val < n + 2 := by omega
      have hpar : A.card % 2 ≤ 1 := by omega
      have henc' : encList (A.sort (· ≤ ·)) * n ≤ (n + 2) ^ (6 * C) * (n + 2) :=
        Nat.mul_le_mul (le_of_lt henc) (by omega)
      omega
    have hstep : 2 * ((n + 2) ^ (6 * C) * (n + 2) + (n + 2)) + 1 ≤ (n + 2) ^ (6 * C + 10) := by
      have hp1 : 1 ≤ (n + 2) ^ (6 * C) := Nat.one_le_pow _ _ (by omega)
      have hp2 : n + 2 ≤ (n + 2) ^ (6 * C) * (n + 2) := Nat.le_mul_of_pos_left _ hp1
      have h1 : 2 * ((n + 2) ^ (6 * C) * (n + 2) + (n + 2)) + 1 ≤ 5 * (n + 2) ^ (6 * C + 1) := by
        rw [pow_succ]; omega
      have h5 : 5 ≤ (n + 2) ^ 9 := by
        calc 5 ≤ 2 ^ 9 := by norm_num
          _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      calc 2 * ((n + 2) ^ (6 * C) * (n + 2) + (n + 2)) + 1
          ≤ 5 * (n + 2) ^ (6 * C + 1) := h1
        _ ≤ (n + 2) ^ 9 * (n + 2) ^ (6 * C + 1) := Nat.mul_le_mul_right _ h5
        _ = (n + 2) ^ (6 * C + 10) := by rw [← pow_add]; ring_nf
    omega
  have hedgeB : edgeBase n F * edgeBase n F < M := by
    have hcardV : (liftV n F).card ≤ ly.totRawV := by
      have h1 : (liftV n F).card ≤ ∑ i : Fin n, ∑ j : Fin n,
          (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card := by
        unfold liftV
        refine le_trans Finset.card_biUnion_le ?_
        exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
      have h2 : ∀ i : Fin n, (∑ j : Fin n,
          (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card) ≤
          rowRawV n F i n := by
        intro i
        have hsum_eq : rowRawV n F i n = ∑ j : Fin n, cellRawV (F i j) := by
          unfold rowRawV foldSum
          rw [List.take_of_length_le (by simp)]
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp)
          intro t ht1 ht2
          simp
        rw [hsum_eq]
        apply Finset.sum_le_sum
        intro j _
        cases h : F i j with
        | none => simp [cellRawV]
        | some L =>
          simp only [cellRawV]
          calc (L.toFinset.powerset.image (fun A => (i, A))).card
              ≤ L.toFinset.powerset.card := Finset.card_image_le
            _ = 2 ^ L.toFinset.card := Finset.card_powerset _
            _ ≤ 2 ^ L.length := Nat.pow_le_pow_right (by omega) (List.toFinset_card_le L)
      have h3 : (∑ i : Fin n, rowRawV n F i n) = ly.totRawV := by
        unfold ly mkLayout matRawV foldSum
        rw [List.take_of_length_le (by simp)]
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp
      calc (liftV n F).card
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card := h1
        _ ≤ ∑ i : Fin n, rowRawV n F i n := Finset.sum_le_sum (fun i _ => h2 i)
        _ = ly.totRawV := h3
    have hB : edgeBase n F ≤ (n + 2) ^ (C + 3) := by
      unfold edgeBase
      have h1 : 2 * (liftV n F).card ≤ 2 * (n + 2) ^ (C + 2) :=
        Nat.mul_le_mul_left 2 (le_trans hcardV htotV)
      have h2 : 2 * (n + 2) ^ (C + 2) ≤ (n + 2) ^ (C + 3) := by
        calc 2 * (n + 2) ^ (C + 2)
            ≤ (n + 2) * (n + 2) ^ (C + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = (n + 2) ^ (C + 3) := by rw [← pow_succ']
      omega
    have hBB : edgeBase n F * edgeBase n F ≤ (n + 2) ^ (2 * C + 6) := by
      calc edgeBase n F * edgeBase n F
          ≤ (n + 2) ^ (C + 3) * (n + 2) ^ (C + 3) := Nat.mul_le_mul hB hB
        _ = (n + 2) ^ (2 * C + 6) := by rw [← pow_add]; ring_nf
    exact lt_of_le_of_lt (le_trans hBB (hpow_mono _ _ (by omega))) hMpow
  exact ⟨hmaxK, hmax2K, h2pow, htotV_raw, htotE_raw, hencEnd, htotV, htotE,
    houtM, hprod6, hvKeyM, hedgeB, hfact_maxK⟩

/-! ### Section 4.2: Phase 0 (`phase0Stmt`) -/

def phase0CellStmt : Stmt :=
  stmts [
    sLoad R_LEN1 R_PTR,
    sAdd R_PTR R_PTR R_ONE,
    .ifLT R_ZERO R_LEN1 (stmts [
      sSub R_K R_LEN1 R_ONE,
      sAdd R_PTR R_PTR R_K,
      .ifLT R_MAX_K R_K (sAdd R_MAX_K R_K R_ZERO) .nop,
      pow2Stmt R_K R_TWOK,
      .ifLT R_MAX_2K R_TWOK (sAdd R_MAX_2K R_TWOK R_ZERO) .nop,
      sAdd R_TOT_RAWV R_TOT_RAWV R_TWOK,
      sMul R_S1 R_TWOK R_TWOK,
      sAdd R_TOT_RAWE R_TOT_RAWE R_S1
    ]) .nop
  ]

def phase0InitStmt : Stmt :=
  stmts [
    sConst R_ZERO 0,
    sConst R_ONE 1,
    sConst R_TWO 2,
    sConst R_THREE 3,
    sConst R_FOUR 4,
    sLoad R_N R_ZERO,
    sConst R_PTR 1,
    sConst R_MAX_K 0,
    sConst R_MAX_2K 0,
    sConst R_TOT_RAWV 0,
    sConst R_TOT_RAWE 0,
    sConst R_I 0
  ]

def phase0BasesStmt : Stmt :=
  stmts [
    sAdd R_ENC_END R_PTR R_ZERO,
    sAdd R_BUF_BASE R_ENC_END R_ZERO,
    sAdd R_VAL_BASE R_BUF_BASE R_MAX_K,
    sAdd R_MUL_BASE R_VAL_BASE R_MAX_K,
    sAdd R_LBLI_BASE R_MUL_BASE R_MAX_K,
    sAdd R_LBLJ_BASE R_LBLI_BASE R_MAX_2K,
    sAdd R_RAWV_BASE R_LBLJ_BASE R_MAX_2K,
    sAdd R_TMPV_BASE R_RAWV_BASE R_TOT_RAWV,
    sAdd R_UNIQV_BASE R_TMPV_BASE R_TOT_RAWV,
    sAdd R_RAWE_BASE R_UNIQV_BASE R_TOT_RAWV,
    sAdd R_TMPE_BASE R_RAWE_BASE R_TOT_RAWE,
    sAdd R_UNIQE_BASE R_TMPE_BASE R_TOT_RAWE,
    sAdd R_OUT_BASE R_UNIQE_BASE R_TOT_RAWE
  ]

def phase0Stmt : Stmt :=
  stmts [
    phase0InitStmt,
    whileInc R_I R_N R_ONE (stmts [
      sConst R_J 0,
      whileInc R_J R_N R_ONE phase0CellStmt
    ]),
    phase0BasesStmt
  ]

lemma phase0InitStmt_writesMem : phase0InitStmt.writesMem = false := rfl
lemma phase0CellStmt_writesMem : phase0CellStmt.writesMem = false := rfl
lemma phase0BasesStmt_writesMem : phase0BasesStmt.writesMem = false := rfl
lemma phase0Stmt_writesMem : phase0Stmt.writesMem = false := rfl

lemma eval_phase0InitStmt {M n : ℕ} {F : Fin n → Fin n → Option (List ℕ)} {st0 : State}
    (hmem0 : ∀ a, st0.mem a = (matEnc n F).getD a 0) (hM : 10 < M) :
    ∃ st1 t, Eval M phase0InitStmt st0 st1 t ∧
      t = 12 ∧ st1.mem = st0.mem ∧
      st1.reg R_ZERO = 0 ∧ st1.reg R_ONE = 1 ∧ st1.reg R_TWO = 2 ∧
      st1.reg R_THREE = 3 ∧ st1.reg R_FOUR = 4 ∧ st1.reg R_N = n ∧
      st1.reg R_PTR = 1 ∧ st1.reg R_MAX_K = 0 ∧ st1.reg R_MAX_2K = 0 ∧
      st1.reg R_TOT_RAWV = 0 ∧ st1.reg R_TOT_RAWE = 0 ∧ st1.reg R_I = 0 := by
  have he1 := Eval.const (M := M) R_ZERO 0 st0
  set s1 : State := { st0 with reg := Function.update st0.reg R_ZERO (0 % M) }
  have he2 := Eval.const (M := M) R_ONE 1 s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_ONE (1 % M) }
  have he3 := Eval.const (M := M) R_TWO 2 s2
  set s3 : State := { s2 with reg := Function.update s2.reg R_TWO (2 % M) }
  have he4 := Eval.const (M := M) R_THREE 3 s3
  set s4 : State := { s3 with reg := Function.update s3.reg R_THREE (3 % M) }
  have he5 := Eval.const (M := M) R_FOUR 4 s4
  set s5 : State := { s4 with reg := Function.update s4.reg R_FOUR (4 % M) }
  have he6 := Eval.load (M := M) R_N R_ZERO s5
  set s6 : State := { s5 with reg := Function.update s5.reg R_N (s5.mem (s5.reg R_ZERO)) }
  have he7 := Eval.const (M := M) R_PTR 1 s6
  set s7 : State := { s6 with reg := Function.update s6.reg R_PTR (1 % M) }
  have he8 := Eval.const (M := M) R_MAX_K 0 s7
  set s8 : State := { s7 with reg := Function.update s7.reg R_MAX_K (0 % M) }
  have he9 := Eval.const (M := M) R_MAX_2K 0 s8
  set s9 : State := { s8 with reg := Function.update s8.reg R_MAX_2K (0 % M) }
  have he10 := Eval.const (M := M) R_TOT_RAWV 0 s9
  set s10 : State := { s9 with reg := Function.update s9.reg R_TOT_RAWV (0 % M) }
  have he11 := Eval.const (M := M) R_TOT_RAWE 0 s10
  set s11 : State := { s10 with reg := Function.update s10.reg R_TOT_RAWE (0 % M) }
  have he12 := Eval.const (M := M) R_I 0 s11
  set s12 : State := { s11 with reg := Function.update s11.reg R_I (0 % M) }
  have hs6_n : s6.reg R_N = n := by
    have hz : s5.reg R_ZERO = 0 := by simp [s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 0 < M)]
    simp only [s6, Function.update_self, hz]
    simp only [s5, s4, s3, s2, s1, hmem0]
    exact matEnc_getD_zero n F
  refine ⟨s12, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))),
    Eval.seq he1 (Eval.seq he2 (Eval.seq he3 (Eval.seq he4 (Eval.seq he5 (Eval.seq he6
      (Eval.seq he7 (Eval.seq he8 (Eval.seq he9 (Eval.seq he10 (Eval.seq he11 he12)))))))))),
    rfl, rfl,
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 0 < M)],
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 1 < M)],
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 2 < M)],
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 3 < M)],
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Nat.mod_eq_of_lt (by omega : 4 < M)],
    by simp [s12, s11, s10, s9, s8, s7, hs6_n],
    by simp [s12, s11, s10, s9, s8, s7, Nat.mod_eq_of_lt (by omega : 1 < M)],
    by simp [s12, s11, s10, s9, s8, Nat.mod_eq_of_lt (by omega : 0 < M)],
    by simp [s12, s11, s10, s9, Nat.mod_eq_of_lt (by omega : 0 < M)],
    by simp [s12, s11, s10, Nat.mod_eq_of_lt (by omega : 0 < M)],
    by simp [s12, s11, Nat.mod_eq_of_lt (by omega : 0 < M)],
    by simp [s12, Nat.mod_eq_of_lt (by omega : 0 < M)]⟩

lemma finRange_take_split (n k : ℕ) :
    (List.finRange n).take n = (List.finRange n).take k ++ (List.finRange n).drop k := by
  rw [List.take_of_length_le (by simp)]
  exact (List.take_append_drop k (List.finRange n)).symm

lemma cellPtr_le_encEnd {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j ≤ n) :
    cellPtr n F i j ≤ (mkLayout n F).encEnd := by
  have h1 : rowPrefLen n F i j ≤ rowPrefLen n F i n := by
    unfold rowPrefLen
    rw [finRange_take_split n j, List.flatMap_append, List.length_append]; omega
  have h2 : matPrefLen n F i.val + rowPrefLen n F i n = matPrefLen n F (i.val + 1) := by
    rw [matPrefLen_succ F i.isLt, rowPrefLen_end]
  have h3 : matPrefLen n F (i.val + 1) ≤ matPrefLen n F n := by
    unfold matPrefLen
    rw [finRange_take_split n (i.val + 1), List.flatMap_append, List.length_append]; omega
  have h4 : matPrefLen n F n = (mkLayout n F).encEnd := matPrefLen_end n F
  unfold cellPtr; omega

lemma matRawV_add_rowRawV_le {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j ≤ n) :
    matRawV n F i.val + rowRawV n F i j ≤ (mkLayout n F).totRawV := by
  have h1 : rowRawV n F i j ≤ rowRawV n F i n := by
    unfold rowRawV foldSum
    rw [finRange_take_split n j, List.map_append, List.sum_append]; omega
  have h2 : matRawV n F i.val + rowRawV n F i n = matRawV n F (i.val + 1) := (matRawV_succ F i.isLt).symm
  have h3 : matRawV n F (i.val + 1) ≤ matRawV n F n := by
    unfold matRawV foldSum
    rw [finRange_take_split n (i.val + 1), List.map_append, List.sum_append]; omega
  change matRawV n F i.val + rowRawV n F i j ≤ matRawV n F n; omega

lemma matRawE_add_rowRawE_le {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) {j : ℕ} (hj : j ≤ n) :
    matRawE n F i.val + rowRawE n F i j ≤ (mkLayout n F).totRawE := by
  have h1 : rowRawE n F i j ≤ rowRawE n F i n := by
    unfold rowRawE foldSum
    rw [finRange_take_split n j, List.map_append, List.sum_append]; omega
  have h2 : matRawE n F i.val + rowRawE n F i n = matRawE n F (i.val + 1) := (matRawE_succ F i.isLt).symm
  have h3 : matRawE n F (i.val + 1) ≤ matRawE n F n := by
    unfold matRawE foldSum
    rw [finRange_take_split n (i.val + 1), List.map_append, List.sum_append]; omega
  change matRawE n F i.val + rowRawE n F i j ≤ matRawE n F n; omega

lemma max_matMaxK_rowMaxK_le {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) :
    max (matMaxK n F i.val) (rowMaxK n F i j) ≤ (mkLayout n F).maxK := by
  refine max_le ?_ ?_
  · apply foldMax_le; intro i' _
    apply foldMax_le; intro j' _
    exact cellK_le_matMaxK F i' j'
  · apply foldMax_le; intro j' _
    exact cellK_le_matMaxK F i j'

lemma max_matMax2K_rowMax2K_le {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) (i : Fin n) (j : ℕ) :
    max (matMax2K n F i.val) (rowMax2K n F i j) ≤ (mkLayout n F).max2K := by
  refine max_le ?_ ?_
  · apply foldMax_le; intro i' _
    apply foldMax_le; intro j' _
    exact cellRawV_le_matMax2K F i' j'
  · apply foldMax_le; intro j' _
    exact cellRawV_le_matMax2K F i j'

lemma eval_phase0BasesStmt {M n : ℕ} {F : Fin n → Fin n → Option (List ℕ)} {st : State}
    (hzero : st.reg R_ZERO = 0)
    (hptr : st.reg R_PTR = (mkLayout n F).encEnd)
    (hmk : st.reg R_MAX_K = (mkLayout n F).maxK)
    (hm2k : st.reg R_MAX_2K = (mkLayout n F).max2K)
    (htv : st.reg R_TOT_RAWV = (mkLayout n F).totRawV)
    (hte : st.reg R_TOT_RAWE = (mkLayout n F).totRawE)
    (hM : (mkLayout n F).outBase < M) :
    let ly := mkLayout n F
    ∃ st' t, Eval M phase0BasesStmt st st' t ∧
      t = 13 ∧ st'.mem = st.mem ∧
      (∀ r < 12, r ≠ R_ENC_END → st'.reg r = st.reg r) ∧
      st'.reg R_ENC_END = ly.encEnd ∧ st'.reg R_BUF_BASE = ly.bufBase ∧
      st'.reg R_VAL_BASE = ly.valBase ∧ st'.reg R_MUL_BASE = ly.mulBase ∧
      st'.reg R_LBLI_BASE = ly.lblIBase ∧ st'.reg R_LBLJ_BASE = ly.lblJBase ∧
      st'.reg R_RAWV_BASE = ly.rawVBase ∧ st'.reg R_TMPV_BASE = ly.tmpVBase ∧
      st'.reg R_UNIQV_BASE = ly.uniqVBase ∧ st'.reg R_RAWE_BASE = ly.rawEBase ∧
      st'.reg R_TMPE_BASE = ly.tmpEBase ∧ st'.reg R_UNIQE_BASE = ly.uniqEBase ∧
      st'.reg R_OUT_BASE = ly.outBase := by
  dsimp only
  set ly := mkLayout n F
  have h14 := Eval.binop (M := M) .add R_ENC_END R_PTR R_ZERO st
  set s14 : State := { st with reg := Function.update st.reg R_ENC_END (wordOp M .add (st.reg R_PTR) (st.reg R_ZERO)) }
  have hr14 : s14.reg R_ENC_END = ly.encEnd := by
    have hlt : ly.encEnd < M := by simp [ly, mkLayout] at hM ⊢; omega
    simp only [s14, Function.update_self, wordOp, hptr, hzero, Nat.add_zero]
    exact Nat.mod_eq_of_lt hlt
  have h15 := Eval.binop (M := M) .add R_BUF_BASE R_ENC_END R_ZERO s14
  set s15 : State := { s14 with reg := Function.update s14.reg R_BUF_BASE (wordOp M .add (s14.reg R_ENC_END) (s14.reg R_ZERO)) }
  have hr15 : s15.reg R_BUF_BASE = ly.bufBase := by
    have hlt : ly.bufBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hz14 : s14.reg R_ZERO = 0 := by simp [s14, hzero]
    simp only [s15, Function.update_self, wordOp, hr14, hz14, Nat.add_zero]
    exact Nat.mod_eq_of_lt hlt
  have h16 := Eval.binop (M := M) .add R_VAL_BASE R_BUF_BASE R_MAX_K s15
  set s16 : State := { s15 with reg := Function.update s15.reg R_VAL_BASE (wordOp M .add (s15.reg R_BUF_BASE) (s15.reg R_MAX_K)) }
  have hr16 : s16.reg R_VAL_BASE = ly.valBase := by
    have hlt : ly.valBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hmk15 : s15.reg R_MAX_K = ly.maxK := by simp [s15, s14, hmk]
    simp only [s16, Function.update_self, wordOp, hr15, hmk15]
    exact Nat.mod_eq_of_lt hlt
  have h17 := Eval.binop (M := M) .add R_MUL_BASE R_VAL_BASE R_MAX_K s16
  set s17 : State := { s16 with reg := Function.update s16.reg R_MUL_BASE (wordOp M .add (s16.reg R_VAL_BASE) (s16.reg R_MAX_K)) }
  have hr17 : s17.reg R_MUL_BASE = ly.mulBase := by
    have hlt : ly.mulBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hmk16 : s16.reg R_MAX_K = ly.maxK := by simp [s16, s15, s14, hmk]
    simp only [s17, Function.update_self, wordOp, hr16, hmk16]
    exact Nat.mod_eq_of_lt hlt
  have h18 := Eval.binop (M := M) .add R_LBLI_BASE R_MUL_BASE R_MAX_K s17
  set s18 : State := { s17 with reg := Function.update s17.reg R_LBLI_BASE (wordOp M .add (s17.reg R_MUL_BASE) (s17.reg R_MAX_K)) }
  have hr18 : s18.reg R_LBLI_BASE = ly.lblIBase := by
    have hlt : ly.lblIBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hmk17 : s17.reg R_MAX_K = ly.maxK := by simp [s17, s16, s15, s14, hmk]
    simp only [s18, Function.update_self, wordOp, hr17, hmk17]
    exact Nat.mod_eq_of_lt hlt
  have h19 := Eval.binop (M := M) .add R_LBLJ_BASE R_LBLI_BASE R_MAX_2K s18
  set s19 : State := { s18 with reg := Function.update s18.reg R_LBLJ_BASE (wordOp M .add (s18.reg R_LBLI_BASE) (s18.reg R_MAX_2K)) }
  have hr19 : s19.reg R_LBLJ_BASE = ly.lblJBase := by
    have hlt : ly.lblJBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hm2k18 : s18.reg R_MAX_2K = ly.max2K := by simp [s18, s17, s16, s15, s14, hm2k]
    simp only [s19, Function.update_self, wordOp, hr18, hm2k18]
    exact Nat.mod_eq_of_lt hlt
  have h20 := Eval.binop (M := M) .add R_RAWV_BASE R_LBLJ_BASE R_MAX_2K s19
  set s20 : State := { s19 with reg := Function.update s19.reg R_RAWV_BASE (wordOp M .add (s19.reg R_LBLJ_BASE) (s19.reg R_MAX_2K)) }
  have hr20 : s20.reg R_RAWV_BASE = ly.rawVBase := by
    have hlt : ly.rawVBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hm2k19 : s19.reg R_MAX_2K = ly.max2K := by simp [s19, s18, s17, s16, s15, s14, hm2k]
    simp only [s20, Function.update_self, wordOp, hr19, hm2k19]
    exact Nat.mod_eq_of_lt hlt
  have h21 := Eval.binop (M := M) .add R_TMPV_BASE R_RAWV_BASE R_TOT_RAWV s20
  set s21 : State := { s20 with reg := Function.update s20.reg R_TMPV_BASE (wordOp M .add (s20.reg R_RAWV_BASE) (s20.reg R_TOT_RAWV)) }
  have hr21 : s21.reg R_TMPV_BASE = ly.tmpVBase := by
    have hlt : ly.tmpVBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have htv20 : s20.reg R_TOT_RAWV = ly.totRawV := by simp [s20, s19, s18, s17, s16, s15, s14, htv]
    simp only [s21, Function.update_self, wordOp, hr20, htv20]
    exact Nat.mod_eq_of_lt hlt
  have h22 := Eval.binop (M := M) .add R_UNIQV_BASE R_TMPV_BASE R_TOT_RAWV s21
  set s22 : State := { s21 with reg := Function.update s21.reg R_UNIQV_BASE (wordOp M .add (s21.reg R_TMPV_BASE) (s21.reg R_TOT_RAWV)) }
  have hr22 : s22.reg R_UNIQV_BASE = ly.uniqVBase := by
    have hlt : ly.uniqVBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have htv21 : s21.reg R_TOT_RAWV = ly.totRawV := by simp [s21, s20, s19, s18, s17, s16, s15, s14, htv]
    simp only [s22, Function.update_self, wordOp, hr21, htv21]
    exact Nat.mod_eq_of_lt hlt
  have h23 := Eval.binop (M := M) .add R_RAWE_BASE R_UNIQV_BASE R_TOT_RAWV s22
  set s23 : State := { s22 with reg := Function.update s22.reg R_RAWE_BASE (wordOp M .add (s22.reg R_UNIQV_BASE) (s22.reg R_TOT_RAWV)) }
  have hr23 : s23.reg R_RAWE_BASE = ly.rawEBase := by
    have hlt : ly.rawEBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have htv22 : s22.reg R_TOT_RAWV = ly.totRawV := by simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, htv]
    simp only [s23, Function.update_self, wordOp, hr22, htv22]
    exact Nat.mod_eq_of_lt hlt
  have h24 := Eval.binop (M := M) .add R_TMPE_BASE R_RAWE_BASE R_TOT_RAWE s23
  set s24 : State := { s23 with reg := Function.update s23.reg R_TMPE_BASE (wordOp M .add (s23.reg R_RAWE_BASE) (s23.reg R_TOT_RAWE)) }
  have hr24 : s24.reg R_TMPE_BASE = ly.tmpEBase := by
    have hlt : ly.tmpEBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hte23 : s23.reg R_TOT_RAWE = ly.totRawE := by simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, hte]
    simp only [s24, Function.update_self, wordOp, hr23, hte23]
    exact Nat.mod_eq_of_lt hlt
  have h25 := Eval.binop (M := M) .add R_UNIQE_BASE R_TMPE_BASE R_TOT_RAWE s24
  set s25 : State := { s24 with reg := Function.update s24.reg R_UNIQE_BASE (wordOp M .add (s24.reg R_TMPE_BASE) (s24.reg R_TOT_RAWE)) }
  have hr25 : s25.reg R_UNIQE_BASE = ly.uniqEBase := by
    have hlt : ly.uniqEBase < M := by simp [ly, mkLayout] at hM ⊢; omega
    have hte24 : s24.reg R_TOT_RAWE = ly.totRawE := by simp [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, hte]
    simp only [s25, Function.update_self, wordOp, hr24, hte24]
    exact Nat.mod_eq_of_lt hlt
  have h26 := Eval.binop (M := M) .add R_OUT_BASE R_UNIQE_BASE R_TOT_RAWE s25
  set s26 : State := { s25 with reg := Function.update s25.reg R_OUT_BASE (wordOp M .add (s25.reg R_UNIQE_BASE) (s25.reg R_TOT_RAWE)) }
  have hr26 : s26.reg R_OUT_BASE = ly.outBase := by
    have hte25 : s25.reg R_TOT_RAWE = ly.totRawE := by simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, hte]
    simp only [s26, Function.update_self, wordOp, hr25, hte25]
    exact Nat.mod_eq_of_lt hM
  refine ⟨s26, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))),
    Eval.seq h14 (Eval.seq h15 (Eval.seq h16 (Eval.seq h17 (Eval.seq h18 (Eval.seq h19
      (Eval.seq h20 (Eval.seq h21 (Eval.seq h22 (Eval.seq h23 (Eval.seq h24 (Eval.seq h25 h26))))))))))),
    rfl, rfl,
    fun r hr hne => by
      simp [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14,
        Function.update_of_ne (show r ≠ R_OUT_BASE by dsimp only [R_OUT_BASE]; omega),
        Function.update_of_ne (show r ≠ R_UNIQE_BASE by dsimp only [R_UNIQE_BASE]; omega),
        Function.update_of_ne (show r ≠ R_TMPE_BASE by dsimp only [R_TMPE_BASE]; omega),
        Function.update_of_ne (show r ≠ R_RAWE_BASE by dsimp only [R_RAWE_BASE]; omega),
        Function.update_of_ne (show r ≠ R_UNIQV_BASE by dsimp only [R_UNIQV_BASE]; omega),
        Function.update_of_ne (show r ≠ R_TMPV_BASE by dsimp only [R_TMPV_BASE]; omega),
        Function.update_of_ne (show r ≠ R_RAWV_BASE by dsimp only [R_RAWV_BASE]; omega),
        Function.update_of_ne (show r ≠ R_LBLJ_BASE by dsimp only [R_LBLJ_BASE]; omega),
        Function.update_of_ne (show r ≠ R_LBLI_BASE by dsimp only [R_LBLI_BASE]; omega),
        Function.update_of_ne (show r ≠ R_MUL_BASE by dsimp only [R_MUL_BASE]; omega),
        Function.update_of_ne (show r ≠ R_VAL_BASE by dsimp only [R_VAL_BASE]; omega),
        Function.update_of_ne (show r ≠ R_BUF_BASE by dsimp only [R_BUF_BASE]; omega),
        Function.update_of_ne hne],
    by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15,
      Function.update_of_ne (by decide : R_ENC_END ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_RAWV_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_LBLJ_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_LBLI_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_MUL_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_VAL_BASE),
      Function.update_of_ne (by decide : R_ENC_END ≠ R_BUF_BASE), hr14],
    by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16,
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_RAWV_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_LBLJ_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_LBLI_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_MUL_BASE),
      Function.update_of_ne (by decide : R_BUF_BASE ≠ R_VAL_BASE), hr15],
    by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17,
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_RAWV_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_LBLJ_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_LBLI_BASE),
      Function.update_of_ne (by decide : R_VAL_BASE ≠ R_MUL_BASE), hr16],
    by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18,
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_RAWV_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_LBLJ_BASE),
      Function.update_of_ne (by decide : R_MUL_BASE ≠ R_LBLI_BASE), hr17],
    by simp only [s26, s25, s24, s23, s22, s21, s20, s19,
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_RAWV_BASE),
      Function.update_of_ne (by decide : R_LBLI_BASE ≠ R_LBLJ_BASE), hr18],
    by simp only [s26, s25, s24, s23, s22, s21, s20,
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_TMPV_BASE),
      Function.update_of_ne (by decide : R_LBLJ_BASE ≠ R_RAWV_BASE), hr19],
    by simp only [s26, s25, s24, s23, s22, s21,
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_UNIQV_BASE),
      Function.update_of_ne (by decide : R_RAWV_BASE ≠ R_TMPV_BASE), hr20],
    by simp only [s26, s25, s24, s23, s22,
      Function.update_of_ne (by decide : R_TMPV_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_TMPV_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_TMPV_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_TMPV_BASE ≠ R_RAWE_BASE),
      Function.update_of_ne (by decide : R_TMPV_BASE ≠ R_UNIQV_BASE), hr21],
    by simp only [s26, s25, s24, s23,
      Function.update_of_ne (by decide : R_UNIQV_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_UNIQV_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_UNIQV_BASE ≠ R_TMPE_BASE),
      Function.update_of_ne (by decide : R_UNIQV_BASE ≠ R_RAWE_BASE), hr22],
    by simp only [s26, s25, s24,
      Function.update_of_ne (by decide : R_RAWE_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_RAWE_BASE ≠ R_UNIQE_BASE),
      Function.update_of_ne (by decide : R_RAWE_BASE ≠ R_TMPE_BASE), hr23],
    by simp only [s26, s25,
      Function.update_of_ne (by decide : R_TMPE_BASE ≠ R_OUT_BASE),
      Function.update_of_ne (by decide : R_TMPE_BASE ≠ R_UNIQE_BASE), hr24],
    by simp only [s26, Function.update_of_ne (by decide : R_UNIQE_BASE ≠ R_OUT_BASE), hr25],
    hr26⟩

lemma eval_phase0CellStmt {M n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {i j : Fin n} {st : State} {maxK_cur max2K_cur totV_cur totE_cur : ℕ}
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1)
    (hptr : st.reg R_PTR = cellPtr n F i j.val)
    (hmk : st.reg R_MAX_K = maxK_cur) (hm2k : st.reg R_MAX_2K = max2K_cur)
    (htv : st.reg R_TOT_RAWV = totV_cur) (hte : st.reg R_TOT_RAWE = totE_cur)
    (hmem : ∀ a, st.mem a = (matEnc n F).getD a 0)
    (hM_ptr : cellPtr n F i (j.val + 1) < M)
    (hM_mk : max maxK_cur (cellK (F i j)) < M)
    (hM_m2k : max max2K_cur (cellRawV (F i j)) < M)
    (hM_tv : totV_cur + cellRawV (F i j) < M)
    (hM_te : totE_cur + cellRawE (F i j) < M) :
    ∃ st' t, Eval M phase0CellStmt st st' t ∧
      t ≤ 4 * cellK (F i j) + 25 ∧
      st'.mem = st.mem ∧
      (∀ r, r < 7 ∨ r = R_I ∨ r = R_J → st'.reg r = st.reg r) ∧
      st'.reg R_PTR = cellPtr n F i (j.val + 1) ∧
      st'.reg R_MAX_K = max maxK_cur (cellK (F i j)) ∧
      st'.reg R_MAX_2K = max max2K_cur (cellRawV (F i j)) ∧
      st'.reg R_TOT_RAWV = totV_cur + cellRawV (F i j) ∧
      st'.reg R_TOT_RAWE = totE_cur + cellRawE (F i j) := by
  have h1 := Eval.load (M := M) R_LEN1 R_PTR st
  set s1 : State := { st with reg := Function.update st.reg R_LEN1 (st.mem (st.reg R_PTR)) }
  have h2 := Eval.binop (M := M) .add R_PTR R_PTR R_ONE s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_PTR (wordOp M .add (s1.reg R_PTR) (s1.reg R_ONE)) }
  have hptr_step : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + (cellEnc (F i j)).length := by
    simp [cellPtr, rowPrefLen_succ F i j.isLt]; omega
  have hs2_ptr : s2.reg R_PTR = cellPtr n F i j.val + 1 := by
    have hce_pos : 1 ≤ (cellEnc (F i j)).length := by cases F i j <;> simp [cellEnc]
    simp [s2, s1, wordOp, hptr, hone, Nat.mod_eq_of_lt (by omega : cellPtr n F i j.val + 1 < M)]
  cases hFij : F i j with
  | none =>
    have hs2_len1 : s2.reg R_LEN1 = 0 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr, hmem]
      exact matEnc_getD_none F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hzero]
    refine ⟨s2, 1 + (1 + (1 + 0 + 1)),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_false (by rw [hs2_zero, hs2_len1]; omega) (Eval.nop s2))),
      by simp [cellK], rfl,
      fun r hr => by
        rcases hr with hr | rfl | rfl
        · simp [s2, s1, Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
            Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)]
        · simp [s2, s1]
        · simp [s2, s1],
      by rw [hs2_ptr, hptr_step]; simp [cellEnc, hFij],
      by simp [s2, s1, hmk, cellK],
      by simp [s2, s1, hm2k, cellRawV],
      by simp [s2, s1, htv, cellRawV],
      by simp [s2, s1, hte, cellRawE]⟩
  | some L =>
    let k := L.length
    have hptr_eq : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + 1 + k := by
      rw [hptr_step]; simp [cellEnc, hFij, k]; omega
    have hs2_len1 : s2.reg R_LEN1 = k + 1 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr, hmem]
      exact matEnc_getD_some_head F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hzero]
    have hs2_one : s2.reg R_ONE = 1 := by simp [s2, s1, hone]
    have hk_lt_M : k + 1 < M := by omega
    have h2k_lt_M : 2 ^ k < M := by
      simp only [cellRawV, hFij] at hM_m2k
      change max max2K_cur (2 ^ k) < M at hM_m2k
      omega
    have h4k_lt_M : 2 ^ k * 2 ^ k < M := by
      simp only [cellRawE, hFij] at hM_te
      change totE_cur + 2 ^ k * 2 ^ k < M at hM_te
      omega
    have h3 := Eval.binop (M := M) .sub R_K R_LEN1 R_ONE s2
    set s3 : State := { s2 with reg := Function.update s2.reg R_K (wordOp M .sub (s2.reg R_LEN1) (s2.reg R_ONE)) }
    have hs3_k : s3.reg R_K = k := by
      simp only [s3, Function.update_self, wordOp, hs2_len1, hs2_one]
      have : k + 1 + M - 1 = k + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < M)]
    have h4 := Eval.binop (M := M) .add R_PTR R_PTR R_K s3
    set s4 : State := { s3 with reg := Function.update s3.reg R_PTR (wordOp M .add (s3.reg R_PTR) (s3.reg R_K)) }
    have hs4_ptr : s4.reg R_PTR = cellPtr n F i (j.val + 1) := by
      have hs3_ptr : s3.reg R_PTR = cellPtr n F i j.val + 1 := by simp [s3, hs2_ptr]
      simp only [s4, Function.update_self, wordOp, hs3_ptr, hs3_k, hptr_eq]
      exact Nat.mod_eq_of_lt (by omega : cellPtr n F i j.val + 1 + k < M)
    have hs4_mk : s4.reg R_MAX_K = maxK_cur := by simp [s4, s3, s2, s1, hmk]
    have hs4_k : s4.reg R_K = k := by simp [s4, hs3_k]
    have hs4_zero : s4.reg R_ZERO = 0 := by simp [s4, s3, hs2_zero]
    have h5_ex : ∃ s5 t5, Eval M (.ifLT R_MAX_K R_K (sAdd R_MAX_K R_K R_ZERO) .nop) s4 s5 t5 ∧
        t5 ≤ 3 ∧ s5.mem = st.mem ∧
        s5.reg R_MAX_K = max maxK_cur k ∧
        (∀ r, r ≠ R_MAX_K → s5.reg r = s4.reg r) := by
      by_cases hcmp : maxK_cur < k
      · have hb := Eval.binop (M := M) .add R_MAX_K R_K R_ZERO s4
        refine ⟨_, 1 + 1, Eval.ifLT_true (by rw [hs4_mk, hs4_k]; exact hcmp) hb, by omega, rfl,
          by simp [wordOp, hs4_k, hs4_zero, Nat.mod_eq_of_lt (by omega : k < M), max_eq_right (by omega : maxK_cur ≤ k)],
          fun r hr => by simp [Function.update_of_ne hr]⟩
      · refine ⟨s4, 1 + 0 + 1, Eval.ifLT_false (by rw [hs4_mk, hs4_k]; exact hcmp) (Eval.nop s4), by omega, rfl,
          by rw [hs4_mk, max_eq_left (by omega : k ≤ maxK_cur)], fun _ _ => rfl⟩
    obtain ⟨s5, t5, h5, ht5, hs5_mem, hs5_mk, hs5_reg⟩ := h5_ex
    obtain ⟨s6, t6, h6, ht6, hs6_mem, hs6_reg, hs6_twok⟩ :=
      eval_pow2Stmt (M := M) (kReg := R_K) (outReg := R_TWOK) (k := k) (st := s5)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hs5_reg R_ONE (by decide)]; simp [s4, s3, hs2_one])
        (by rw [hs5_reg R_K (by decide), hs4_k]) h2k_lt_M
    have hs6_m2k : s6.reg R_MAX_2K = max2K_cur := by
      rw [hs6_reg R_MAX_2K (by decide) (by decide), hs5_reg R_MAX_2K (by decide)]
      simp [s4, s3, s2, s1, hm2k]
    have hs6_zero : s6.reg R_ZERO = 0 := by
      rw [hs6_reg R_ZERO (by decide) (by decide), hs5_reg R_ZERO (by decide), hs4_zero]
    have h7_ex : ∃ s7 t7, Eval M (.ifLT R_MAX_2K R_TWOK (sAdd R_MAX_2K R_TWOK R_ZERO) .nop) s6 s7 t7 ∧
        t7 ≤ 3 ∧ s7.mem = st.mem ∧
        s7.reg R_MAX_2K = max max2K_cur (2 ^ k) ∧
        (∀ r, r ≠ R_MAX_2K → s7.reg r = s6.reg r) := by
      by_cases hcmp : max2K_cur < 2 ^ k
      · have hb := Eval.binop (M := M) .add R_MAX_2K R_TWOK R_ZERO s6
        refine ⟨_, 1 + 1, Eval.ifLT_true (by rw [hs6_m2k, hs6_twok]; exact hcmp) hb, by omega,
          by simpa [hs6_mem] using hs5_mem,
          by simp [wordOp, hs6_twok, hs6_zero, Nat.mod_eq_of_lt h2k_lt_M, max_eq_right (by omega : max2K_cur ≤ 2 ^ k)],
          fun r hr => by simp [Function.update_of_ne hr]⟩
      · refine ⟨s6, 1 + 0 + 1, Eval.ifLT_false (by rw [hs6_m2k, hs6_twok]; exact hcmp) (Eval.nop s6), by omega,
          by simpa [hs6_mem] using hs5_mem,
          by rw [hs6_m2k, max_eq_left (by omega : 2 ^ k ≤ max2K_cur)], fun _ _ => rfl⟩
    obtain ⟨s7, t7, h7, ht7, hs7_mem, hs7_m2k, hs7_reg⟩ := h7_ex
    have hs7_twok : s7.reg R_TWOK = 2 ^ k := by rw [hs7_reg R_TWOK (by decide), hs6_twok]
    have hs7_tv : s7.reg R_TOT_RAWV = totV_cur := by
      rw [hs7_reg R_TOT_RAWV (by decide), hs6_reg R_TOT_RAWV (by decide) (by decide),
        hs5_reg R_TOT_RAWV (by decide)]
      simp [s4, s3, s2, s1, htv]
    have hs7_te : s7.reg R_TOT_RAWE = totE_cur := by
      rw [hs7_reg R_TOT_RAWE (by decide), hs6_reg R_TOT_RAWE (by decide) (by decide),
        hs5_reg R_TOT_RAWE (by decide)]
      simp [s4, s3, s2, s1, hte]
    have h8 := Eval.binop (M := M) .add R_TOT_RAWV R_TOT_RAWV R_TWOK s7
    set s8 : State := { s7 with reg := Function.update s7.reg R_TOT_RAWV (wordOp M .add (s7.reg R_TOT_RAWV) (s7.reg R_TWOK)) }
    have h9 := Eval.binop (M := M) .mul R_S1 R_TWOK R_TWOK s8
    set s9 : State := { s8 with reg := Function.update s8.reg R_S1 (wordOp M .mul (s8.reg R_TWOK) (s8.reg R_TWOK)) }
    have h10 := Eval.binop (M := M) .add R_TOT_RAWE R_TOT_RAWE R_S1 s9
    set s10 : State := { s9 with reg := Function.update s9.reg R_TOT_RAWE (wordOp M .add (s9.reg R_TOT_RAWE) (s9.reg R_S1)) }
    have hs8_tv : s8.reg R_TOT_RAWV = totV_cur + 2 ^ k := by
      simp [cellRawV, hFij] at hM_tv
      simp [s8, wordOp, hs7_tv, hs7_twok, Nat.mod_eq_of_lt (by omega : totV_cur + 2 ^ k < M)]
    have hs9_s1 : s9.reg R_S1 = 2 ^ k * 2 ^ k := by
      simp [s9, s8, wordOp, hs7_twok, Nat.mod_eq_of_lt h4k_lt_M]
    have hs10_te : s10.reg R_TOT_RAWE = totE_cur + 2 ^ k * 2 ^ k := by
      simp only [cellRawE, hFij] at hM_te
      change totE_cur + 2 ^ k * 2 ^ k < M at hM_te
      have hs9_te : s9.reg R_TOT_RAWE = totE_cur := by simp [s9, s8, hs7_te]
      simp only [s10, Function.update_self, wordOp, hs9_te, hs9_s1]
      exact Nat.mod_eq_of_lt hM_te
    refine ⟨s10, 1 + (1 + (1 + (1 + (1 + (t5 + (t6 + (t7 + (1 + (1 + 1))))))))),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_true (by rw [hs2_zero, hs2_len1]; omega)
        (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 (Eval.seq h7
          (Eval.seq h8 (Eval.seq h9 h10))))))))),
      by simp [cellK, k]; omega,
      by simpa [s10, s9, s8] using hs7_mem,
      fun r hr => by
        rcases hr with hr | rfl | rfl
        · simp only [s10, s9, s8,
            Function.update_of_ne (show r ≠ R_TOT_RAWE by dsimp only [R_TOT_RAWE]; omega),
            Function.update_of_ne (show r ≠ R_S1 by dsimp only [R_S1]; omega),
            Function.update_of_ne (show r ≠ R_TOT_RAWV by dsimp only [R_TOT_RAWV]; omega)]
          rw [hs7_reg r (by dsimp only [R_MAX_2K]; omega),
            hs6_reg r (by dsimp only [R_TWOK]; omega) (by dsimp only [R_S0]; omega),
            hs5_reg r (by dsimp only [R_MAX_K]; omega)]
          simp [s4, s3, s2, s1,
            Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
            Function.update_of_ne (show r ≠ R_K by dsimp only [R_K]; omega),
            Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)]
        · simp only [s10, s9, s8, Function.update_of_ne (by decide : R_I ≠ R_TOT_RAWE),
            Function.update_of_ne (by decide : R_I ≠ R_S1),
            Function.update_of_ne (by decide : R_I ≠ R_TOT_RAWV)]
          rw [hs7_reg R_I (by decide), hs6_reg R_I (by decide) (by decide), hs5_reg R_I (by decide)]
          simp [s4, s3, s2, s1]
        · simp only [s10, s9, s8, Function.update_of_ne (by decide : R_J ≠ R_TOT_RAWE),
            Function.update_of_ne (by decide : R_J ≠ R_S1),
            Function.update_of_ne (by decide : R_J ≠ R_TOT_RAWV)]
          rw [hs7_reg R_J (by decide), hs6_reg R_J (by decide) (by decide), hs5_reg R_J (by decide)]
          simp [s4, s3, s2, s1],
      by
        simp only [s10, s9, s8, Function.update_of_ne (by decide : R_PTR ≠ R_TOT_RAWE),
          Function.update_of_ne (by decide : R_PTR ≠ R_S1),
          Function.update_of_ne (by decide : R_PTR ≠ R_TOT_RAWV)]
        rw [hs7_reg R_PTR (by decide), hs6_reg R_PTR (by decide) (by decide), hs5_reg R_PTR (by decide), hs4_ptr],
      by
        simp only [s10, s9, s8, Function.update_of_ne (by decide : R_MAX_K ≠ R_TOT_RAWE),
          Function.update_of_ne (by decide : R_MAX_K ≠ R_S1),
          Function.update_of_ne (by decide : R_MAX_K ≠ R_TOT_RAWV)]
        rw [hs7_reg R_MAX_K (by decide), hs6_reg R_MAX_K (by decide) (by decide), hs5_mk]
        simp [cellK, k],
      by
        simp only [s10, s9, s8, Function.update_of_ne (by decide : R_MAX_2K ≠ R_TOT_RAWE),
          Function.update_of_ne (by decide : R_MAX_2K ≠ R_S1),
          Function.update_of_ne (by decide : R_MAX_2K ≠ R_TOT_RAWV), hs7_m2k]
        simp [cellRawV, k],
      by
        simp only [s10, s9, Function.update_of_ne (by decide : R_TOT_RAWV ≠ R_TOT_RAWE),
          Function.update_of_ne (by decide : R_TOT_RAWV ≠ R_S1), hs8_tv]
        simp [cellRawV, k],
      by rw [hs10_te]; simp [cellRawE, k]⟩

lemma eval_phase0Stmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {st0 : State} (hmem0 : ∀ a, st0.mem a = (matEnc n F).getD a 0) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st1 t, Eval M phase0Stmt st0 st1 t ∧
      t ≤ 40 * (n + 2) ^ 2 * (ly.maxK + 1) + 50 ∧
      st1.mem = st0.mem ∧
      st1.reg R_ZERO = 0 ∧ st1.reg R_ONE = 1 ∧ st1.reg R_TWO = 2 ∧
      st1.reg R_THREE = 3 ∧ st1.reg R_FOUR = 4 ∧ st1.reg R_N = n ∧
      st1.reg R_ENC_END = ly.encEnd ∧ st1.reg R_MAX_K = ly.maxK ∧
      st1.reg R_MAX_2K = ly.max2K ∧ st1.reg R_TOT_RAWV = ly.totRawV ∧
      st1.reg R_TOT_RAWE = ly.totRawE ∧ st1.reg R_BUF_BASE = ly.bufBase ∧
      st1.reg R_VAL_BASE = ly.valBase ∧ st1.reg R_MUL_BASE = ly.mulBase ∧
      st1.reg R_LBLI_BASE = ly.lblIBase ∧ st1.reg R_LBLJ_BASE = ly.lblJBase ∧
      st1.reg R_RAWV_BASE = ly.rawVBase ∧ st1.reg R_TMPV_BASE = ly.tmpVBase ∧
      st1.reg R_UNIQV_BASE = ly.uniqVBase ∧ st1.reg R_RAWE_BASE = ly.rawEBase ∧
      st1.reg R_TMPE_BASE = ly.tmpEBase ∧ st1.reg R_UNIQE_BASE = ly.uniqEBase ∧
      st1.reg R_OUT_BASE = ly.outBase := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, _, _, _, _, _, houtM, _, _, _, _⟩ := layout_bounds hF
  have hout_lt_M : ly.outBase < M := by
    change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
    omega
  have hly_le : ly.encEnd ≤ ly.outBase ∧ ly.maxK ≤ ly.outBase ∧ ly.max2K ≤ ly.outBase ∧
      ly.totRawV ≤ ly.outBase ∧ ly.totRawE ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hM_big : 100 < M := by omega
  have hn_lt_M : n < M := by
    have : n < (n + 2) ^ (6 * C + 10) := lt_of_lt_of_le (by omega)
      (Nat.le_self_pow (by omega) (n + 2))
    exact lt_trans this (pow_lt_modulus C n)
  obtain ⟨s12, t12, h12, ht12, hs12_mem, hz12, h1_12, h2_12, h3_12, h4_12, hn12,
      hptr12, hmk12, hm2k12, htv12, hte12, hi12⟩ :=
    eval_phase0InitStmt (M := M) (F := F) hmem0 (by omega)
  have houter := eval_whileInc (M := M) (idx := R_I) (stop := R_N) (rOne := R_ONE)
    (body := stmts [sConst R_J 0, whileInc R_J R_N R_ONE phase0CellStmt])
    (Inv := fun i s =>
      s.mem = st0.mem ∧
      (∀ r < 7, s.reg r = s12.reg r) ∧
      s.reg R_PTR = matPrefLen n F i ∧
      s.reg R_MAX_K = matMaxK n F i ∧
      s.reg R_MAX_2K = matMax2K n F i ∧
      s.reg R_TOT_RAWV = matRawV n F i ∧
      s.reg R_TOT_RAWE = matRawE n F i)
    (bound := fun _ => 1 + (2 + n * (4 * ly.maxK + 25 + 3)))
    (by decide) (by decide)
    (by
      intro i s ⟨hmem_s, hreg_s, hptr_s, hmk_s, hm2k_s, htv_s, hte_s⟩ hi_reg hone_s hlt _
      have hi : i < n := by rw [hreg_s R_N (by decide), hn12] at hlt; exact hlt
      let fi : Fin n := ⟨i, hi⟩
      have hj0 := Eval.const (M := M) R_J 0 s
      set sa : State := { s with reg := Function.update s.reg R_J (0 % M) }
      have hinner := eval_whileInc (M := M) (idx := R_J) (stop := R_N) (rOne := R_ONE)
        (body := phase0CellStmt)
        (Inv := fun j s' =>
          s'.mem = st0.mem ∧
          (∀ r < 7, s'.reg r = s12.reg r) ∧
          s'.reg R_I = i ∧
          s'.reg R_PTR = cellPtr n F fi j ∧
          s'.reg R_MAX_K = max (matMaxK n F i) (rowMaxK n F fi j) ∧
          s'.reg R_MAX_2K = max (matMax2K n F i) (rowMax2K n F fi j) ∧
          s'.reg R_TOT_RAWV = matRawV n F i + rowRawV n F fi j ∧
          s'.reg R_TOT_RAWE = matRawE n F i + rowRawE n F fi j)
        (bound := fun _ => 4 * ly.maxK + 25)
        (by decide) (by decide)
        (by
          intro j s' ⟨hmem', hreg', hi', hptr', hmk', hm2k', htv', hte'⟩ hj_reg hone' hlt' _
          have hj : j < n := by rw [hreg' R_N (by decide), hn12] at hlt'; exact hlt'
          let fj : Fin n := ⟨j, hj⟩
          have hM1 : cellPtr n F fi (j + 1) < M := by
            have := cellPtr_le_encEnd F fi (by omega : j + 1 ≤ n)
            change cellPtr n F fi (j + 1) ≤ ly.encEnd at this; omega
          have hM2 : max (max (matMaxK n F i) (rowMaxK n F fi j)) (cellK (F fi fj)) < M := by
            rw [max_assoc, ← rowMaxK_succ F fi hj]
            have := max_matMaxK_rowMaxK_le F fi (j + 1)
            change max (matMaxK n F i) (rowMaxK n F fi (j + 1)) ≤ ly.maxK at this; omega
          have hM3 : max (max (matMax2K n F i) (rowMax2K n F fi j)) (cellRawV (F fi fj)) < M := by
            rw [max_assoc, ← rowMax2K_succ F fi hj]
            have := max_matMax2K_rowMax2K_le F fi (j + 1)
            change max (matMax2K n F i) (rowMax2K n F fi (j + 1)) ≤ ly.max2K at this; omega
          have hM4 : matRawV n F i + rowRawV n F fi j + cellRawV (F fi fj) < M := by
            rw [add_assoc, ← rowRawV_succ F fi hj]
            have := matRawV_add_rowRawV_le F fi (by omega : j + 1 ≤ n)
            change matRawV n F i + rowRawV n F fi (j + 1) ≤ ly.totRawV at this; omega
          have hM5 : matRawE n F i + rowRawE n F fi j + cellRawE (F fi fj) < M := by
            rw [add_assoc, ← rowRawE_succ F fi hj]
            have := matRawE_add_rowRawE_le F fi (by omega : j + 1 ≤ n)
            change matRawE n F i + rowRawE n F fi (j + 1) ≤ ly.totRawE at this; omega
          obtain ⟨s'', t'', he'', ht'', hmem'', hreg'', hptr'', hmk'', hm2k'', htv'', hte''⟩ :=
            eval_phase0CellStmt (M := M) (F := F) (i := fi) (j := fj) (st := s')
              (by rw [hreg' R_ZERO (by decide), hz12]) hone' hptr' hmk' hm2k' htv' hte'
              (fun a => by rw [hmem', hmem0 a]) hM1 hM2 hM3 hM4 hM5
          have hcellK_le : cellK (F fi fj) ≤ ly.maxK := cellK_le_matMaxK F fi fj
          refine ⟨s'', t'', he'', by omega,
            by rw [hreg'' R_J (Or.inr (Or.inr rfl)), hj_reg],
            by rw [hreg'' R_N (Or.inl (by decide))],
            by rw [hreg'' R_ONE (Or.inl (by decide)), hone'],
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hmem'', hmem']
          · intro r hr
            simp only [Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega)]
            rw [hreg'' r (Or.inl hr), hreg' r hr]
          · simp only [Function.update_of_ne (by decide : R_I ≠ R_J)]
            rw [hreg'' R_I (Or.inr (Or.inl rfl)), hi']
          · simp only [Function.update_of_ne (by decide : R_PTR ≠ R_J)]; exact hptr''
          · simp only [Function.update_of_ne (by decide : R_MAX_K ≠ R_J)]
            rw [hmk'', max_assoc, ← rowMaxK_succ F fi hj]
          · simp only [Function.update_of_ne (by decide : R_MAX_2K ≠ R_J)]
            rw [hm2k'', max_assoc, ← rowMax2K_succ F fi hj]
          · simp only [Function.update_of_ne (by decide : R_TOT_RAWV ≠ R_J)]
            rw [htv'', add_assoc, ← rowRawV_succ F fi hj]
          · simp only [Function.update_of_ne (by decide : R_TOT_RAWE ≠ R_J)]
            rw [hte'', add_assoc, ← rowRawE_succ F fi hj])
        (lo := 0) (hi := n) (st := sa) (Nat.zero_le n) hn_lt_M
        (by simp [sa, Nat.mod_eq_of_lt (by omega : 0 < M)])
        (by simp [sa, hreg_s R_N (by decide), hn12])
        (by simp [sa, hone_s])
        ⟨hmem_s, fun r hr => by simp [sa, Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega), hreg_s r hr],
         by simp [sa, hi_reg],
         by simp [sa, hptr_s, cellPtr, rowPrefLen_zero, fi],
         by simp [sa, hmk_s, rowMaxK_zero],
         by simp [sa, hm2k_s, rowMax2K_zero],
         by simp [sa, htv_s, rowRawV_zero],
         by simp [sa, hte_s, rowRawE_zero]⟩
      obtain ⟨sb, tb, heb, htb, _, hnb, honeb, hmemb, hregb, hib, hptrb, hmkb, hm2kb, htvb, hteb⟩ := hinner
      refine ⟨sb, 1 + tb, Eval.seq hj0 heb, ?_, hib,
        by rw [hnb, hreg_s R_N (by decide), hn12], honeb,
        hmemb,
        fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega)]
          exact hregb r hr,
        by
          simp only [Function.update_of_ne (by decide : R_PTR ≠ R_I)]
          rw [hptrb]; simp [cellPtr, fi, matPrefLen_succ F hi, rowPrefLen_end],
        by simp only [Function.update_of_ne (by decide : R_MAX_K ≠ R_I)]; rw [hmkb, ← matMaxK_succ F hi],
        by simp only [Function.update_of_ne (by decide : R_MAX_2K ≠ R_I)]; rw [hm2kb, ← matMax2K_succ F hi],
        by simp only [Function.update_of_ne (by decide : R_TOT_RAWV ≠ R_I)]; rw [htvb, ← matRawV_succ F hi],
        by simp only [Function.update_of_ne (by decide : R_TOT_RAWE ≠ R_I)]; rw [hteb, ← matRawE_succ F hi]⟩
      simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at htb
      omega)
    (lo := 0) (hi := n) (st := s12) (Nat.zero_le n) hn_lt_M
    hi12 hn12 h1_12
    ⟨hs12_mem, fun _ _ => rfl,
     by rw [hptr12, matPrefLen_zero],
     by rw [hmk12, matMaxK_zero],
     by rw [hm2k12, matMax2K_zero],
     by rw [htv12, matRawV_zero],
     by rw [hte12, matRawE_zero]⟩
  obtain ⟨s13, t13, h13, ht13, _, _, _, hs13_mem, hs13_reg, hs13_ptr, hs13_mk, hs13_m2k, hs13_tv, hs13_te⟩ := houter
  have hs13_enc : s13.reg R_PTR = ly.encEnd := by
    rw [hs13_ptr, matPrefLen_end]; rfl
  obtain ⟨s26, t26, h26, ht26, hs26_mem, hs26_reg, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21,
      hr22, hr23, hr24, hr25, hr26⟩ :=
    eval_phase0BasesStmt (M := M) (F := F) (st := s13)
      (by rw [hs13_reg R_ZERO (by decide), hz12])
      hs13_enc hs13_mk hs13_m2k hs13_tv hs13_te (by omega)
  refine ⟨s26, t12 + (t13 + t26),
    Eval.seq h12 (Eval.seq h13 h26),
    ?_,
    by rw [hs26_mem, hs13_mem],
    by rw [hs26_reg R_ZERO (by decide) (by decide), hs13_reg R_ZERO (by decide), hz12],
    by rw [hs26_reg R_ONE (by decide) (by decide), hs13_reg R_ONE (by decide), h1_12],
    by rw [hs26_reg R_TWO (by decide) (by decide), hs13_reg R_TWO (by decide), h2_12],
    by rw [hs26_reg R_THREE (by decide) (by decide), hs13_reg R_THREE (by decide), h3_12],
    by rw [hs26_reg R_FOUR (by decide) (by decide), hs13_reg R_FOUR (by decide), h4_12],
    by rw [hs26_reg R_N (by decide) (by decide), hs13_reg R_N (by decide), hn12],
    hr14,
    by rw [hs26_reg R_MAX_K (by decide) (by decide), hs13_mk]; rfl,
    by rw [hs26_reg R_MAX_2K (by decide) (by decide), hs13_m2k]; rfl,
    by rw [hs26_reg R_TOT_RAWV (by decide) (by decide), hs13_tv]; rfl,
    by rw [hs26_reg R_TOT_RAWE (by decide) (by decide), hs13_te]; rfl,
    hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht13
  have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hn1 : n ≤ (n + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega : 2 ≠ 0) (n + 2))
  have h1 : n * (1 + (2 + n * (4 * ly.maxK + 25 + 3)) + 3) =
      (n * n) * (4 * ly.maxK + 28) + 6 * n := by ring
  have h2 : (n * n) * (4 * ly.maxK + 28) ≤ (n + 2) ^ 2 * (28 * (ly.maxK + 1)) :=
    Nat.mul_le_mul hn2 (by omega)
  have h3 : 6 * n ≤ 6 * (n + 2) ^ 2 * (ly.maxK + 1) := by
    have : 6 * n ≤ 6 * (n + 2) ^ 2 := by omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : (n + 2) ^ 2 * (28 * (ly.maxK + 1)) = 28 * (n + 2) ^ 2 * (ly.maxK + 1) := by ring
  have h5 : 40 * (n + 2) ^ 2 * (ly.maxK + 1) = 28 * (n + 2) ^ 2 * (ly.maxK + 1) +
      6 * (n + 2) ^ 2 * (ly.maxK + 1) + 6 * (n + 2) ^ 2 * (ly.maxK + 1) := by ring
  omega

/-! ### Section 4.3: Phase 1 (`phase1Stmt`) -/

def HasLayoutRegs (ly : Layout) (n : ℕ) (st : State) : Prop :=
  st.reg R_ZERO = 0 ∧ st.reg R_ONE = 1 ∧ st.reg R_TWO = 2 ∧
  st.reg R_THREE = 3 ∧ st.reg R_FOUR = 4 ∧ st.reg R_N = n ∧
  st.reg R_ENC_END = ly.encEnd ∧ st.reg R_MAX_K = ly.maxK ∧
  st.reg R_MAX_2K = ly.max2K ∧ st.reg R_TOT_RAWV = ly.totRawV ∧
  st.reg R_TOT_RAWE = ly.totRawE ∧ st.reg R_BUF_BASE = ly.bufBase ∧
  st.reg R_VAL_BASE = ly.valBase ∧ st.reg R_MUL_BASE = ly.mulBase ∧
  st.reg R_LBLI_BASE = ly.lblIBase ∧ st.reg R_LBLJ_BASE = ly.lblJBase ∧
  st.reg R_RAWV_BASE = ly.rawVBase ∧ st.reg R_TMPV_BASE = ly.tmpVBase ∧
  st.reg R_UNIQV_BASE = ly.uniqVBase ∧ st.reg R_RAWE_BASE = ly.rawEBase ∧
  st.reg R_TMPE_BASE = ly.tmpEBase ∧ st.reg R_UNIQE_BASE = ly.uniqEBase ∧
  st.reg R_OUT_BASE = ly.outBase

lemma HasLayoutRegs.of_reg_eq {ly : Layout} {n : ℕ} {s1 s2 : State}
    (h : HasLayoutRegs ly n s1) (heq : ∀ r < 24, s2.reg r = s1.reg r) :
    HasLayoutRegs ly n s2 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23⟩
  exact ⟨by rw [heq R_ZERO (by decide), h1], by rw [heq R_ONE (by decide), h2],
    by rw [heq R_TWO (by decide), h3], by rw [heq R_THREE (by decide), h4],
    by rw [heq R_FOUR (by decide), h5], by rw [heq R_N (by decide), h6],
    by rw [heq R_ENC_END (by decide), h7], by rw [heq R_MAX_K (by decide), h8],
    by rw [heq R_MAX_2K (by decide), h9], by rw [heq R_TOT_RAWV (by decide), h10],
    by rw [heq R_TOT_RAWE (by decide), h11], by rw [heq R_BUF_BASE (by decide), h12],
    by rw [heq R_VAL_BASE (by decide), h13], by rw [heq R_MUL_BASE (by decide), h14],
    by rw [heq R_LBLI_BASE (by decide), h15], by rw [heq R_LBLJ_BASE (by decide), h16],
    by rw [heq R_RAWV_BASE (by decide), h17], by rw [heq R_TMPV_BASE (by decide), h18],
    by rw [heq R_UNIQV_BASE (by decide), h19], by rw [heq R_RAWE_BASE (by decide), h20],
    by rw [heq R_TMPE_BASE (by decide), h21], by rw [heq R_UNIQE_BASE (by decide), h22],
    by rw [heq R_OUT_BASE (by decide), h23]⟩

lemma sq_le_four_pow (k : ℕ) : k * k ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have h1 : (m + 2) * (m + 2) ≤ 4 * ((m + 1) * (m + 1)) := by nlinarith
      calc (m + 2) * (m + 2) ≤ 4 * ((m + 1) * (m + 1)) := h1
        _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 2) := by rw [← pow_succ']

lemma mul_two_pow_le_four_pow (k : ℕ) : k * 2 ^ k ≤ 4 ^ k := by
  have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  calc k * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
    _ = 4 ^ k := by rw [← mul_pow]; norm_num

lemma two_pow_le_four_pow (k : ℕ) : 2 ^ k ≤ 4 ^ k :=
  Nat.pow_le_pow_left (by omega) k

lemma log2_le_of_le_pow_add2 {x n e : ℕ} (hx : x ≤ (n + 2) ^ e) :
    x.log2 + 1 ≤ (e + 1) * ((n + 2).log2 + 1) := by
  have h1 : n + 2 < 2 ^ ((n + 2).log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have h2 : (n + 2) ^ e < 2 ^ ((e + 1) * ((n + 2).log2 + 1)) := by
    have hlt1 : (n + 2) ^ e ≤ (2 ^ ((n + 2).log2 + 1)) ^ e := Nat.pow_le_pow_left (le_of_lt h1) e
    have hlt2 : (2 ^ ((n + 2).log2 + 1)) ^ e < (2 ^ ((n + 2).log2 + 1)) ^ (e + 1) :=
      Nat.pow_lt_pow_right (by have := Nat.one_le_pow ((n + 2).log2) 2 (by omega); rw [pow_succ]; omega) (by omega)
    have hlt2' : (2 ^ ((n + 2).log2 + 1)) ^ e < 2 ^ ((e + 1) * ((n + 2).log2 + 1)) := by
      rw [mul_comm, pow_mul]; exact hlt2
    exact lt_of_le_of_lt hlt1 hlt2'
  have hxlt : x < 2 ^ ((e + 1) * ((n + 2).log2 + 1)) := lt_of_le_of_lt hx h2
  by_cases hx0 : x = 0
  · subst hx0; simp; exact Nat.mul_pos (by omega) (by omega)
  · have := (Nat.log2_lt hx0).mpr hxlt; omega

def phase1MaskLoopStmt : Stmt :=
  stmts [
    sConst R_MASK 0,
    whileInc R_MASK R_TWOK R_ONE (stmts [
      computeMaskStmt,
      sMul R_UKEY R_CODE R_N,
      sAdd R_UKEY R_UKEY R_I,
      sMul R_UKEY R_UKEY R_TWO,
      sAdd R_UKEY R_UKEY R_PAR,
      sAdd R_S0 R_RAWV_BASE R_WPOS,
      sStore R_S0 R_UKEY,
      sAdd R_WPOS R_WPOS R_ONE
    ])
  ]

def phase1CellStmt : Stmt :=
  stmts [
    sLoad R_LEN1 R_PTR,
    sAdd R_PTR R_PTR R_ONE,
    .ifLT R_ZERO R_LEN1 (stmts [
      sSub R_K R_LEN1 R_ONE,
      sortBufStmt,
      sAdd R_PTR R_PTR R_K,
      precompValMulStmt,
      pow2Stmt R_K R_TWOK,
      phase1MaskLoopStmt
    ]) .nop
  ]

def phase1ScanStmt : Stmt :=
  stmts [
    sConst R_PTR 1,
    sConst R_WPOS 0,
    sConst R_I 0,
    whileInc R_I R_N R_ONE (stmts [
      sConst R_J 0,
      whileInc R_J R_N R_ONE phase1CellStmt
    ])
  ]

def phase1Stmt : Stmt :=
  stmts [
    phase1ScanStmt,
    mergeSortStmt R_RAWV_BASE R_TMPV_BASE R_TOT_RAWV,
    dedupStmt R_RAWV_BASE R_UNIQV_BASE R_TOT_RAWV R_NUM_V,
    sAdd R_EDGE_B R_NUM_V R_NUM_V
  ]

lemma eval_phase1MaskLoopStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {i j : Fin n} {L : List ℕ} (hFij : F i j = some L)
    {wpos : ℕ} {st : State}
    (hly : HasLayoutRegs (mkLayout n F) n st)
    (hi : st.reg R_I = i.val) (hk : st.reg R_K = L.length)
    (htwok : st.reg R_TWOK = 2 ^ L.length) (hwpos : st.reg R_WPOS = wpos)
    (hwpos_le : wpos + 2 ^ L.length ≤ (mkLayout n F).totRawV)
    (hvm : ∀ t (ht : t < L.length),
      st.mem ((mkLayout n F).valBase + t) =
        (encElem ((L.toFinset.sort (· ≤ ·))[t]'(by
          rw [Finset.length_sort, List.toFinset_card_of_nodup (hF i j L hFij).1]; exact ht))).1 ∧
      st.mem ((mkLayout n F).mulBase + t) =
        (encElem ((L.toFinset.sort (· ≤ ·))[t]'(by
          rw [Finset.length_sort, List.toFinset_card_of_nodup (hF i j L hFij).1]; exact ht))).2) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase1MaskLoopStmt st st' t ∧
      t ≤ 45 * 4 ^ L.length + 5 ∧
      (∀ r < 36, st'.reg r = st.reg r) ∧
      st'.reg R_WPOS = wpos + 2 ^ L.length ∧
      (∀ a, a < ly.rawVBase + wpos ∨ ly.rawVBase + wpos + 2 ^ L.length ≤ a → st'.mem a = st.mem a) ∧
      (∀ mask < 2 ^ L.length,
        st'.mem (ly.rawVBase + (wpos + mask)) =
          vKey n (i, (maskSublist (L.toFinset.sort (· ≤ ·)) mask).toFinset)) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  obtain ⟨hnd, h2, hprod⟩ := hF i j L hFij
  set S := L.toFinset.sort (· ≤ ·)
  have hSlen : S.length = L.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
  have hSpw : S.Pairwise (· < ·) := finset_sort_pairwise_lt L.toFinset
  have hS2 : ∀ g ∈ S, 2 ≤ g := fun g hg => h2 g (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hg))
  have hSprod : S.prod = L.prod := by
    have hndS : S.Nodup := Finset.sort_nodup L.toFinset (· ≤ ·)
    have htfS : S.toFinset = L.toFinset := by ext x; simp [S]
    have h1 := List.prod_toFinset (f := id) hndS
    have h2' := List.prod_toFinset (f := id) hnd
    rw [htfS] at h1
    simpa using h1.symm.trans h2'
  have ⟨_, _, _, _, _, _, _, _, houtM, hprod6, hvKeyM, _, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hSprod6 : S.prod ^ 6 < M := by rw [hSprod]; exact hprod6 i j L hFij
  have hk_le : L.length ≤ ly.maxK := by
    have := cellK_le_matMaxK F i j; simp [cellK, hFij] at this; exact this
  have hly_ord : ly.valBase + ly.maxK ≤ ly.mulBase ∧ ly.mulBase + ly.maxK ≤ ly.rawVBase ∧
      ly.rawVBase + ly.totRawV ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hM_big : 100 < M := by omega
  have he0 := Eval.const (M := M) R_MASK 0 st
  set st0 : State := { st with reg := Function.update st.reg R_MASK (0 % M) }
  have hloop := eval_whileInc (M := M) (idx := R_MASK) (stop := R_TWOK) (rOne := R_ONE)
    (body := stmts [
      computeMaskStmt,
      sMul R_UKEY R_CODE R_N,
      sAdd R_UKEY R_UKEY R_I,
      sMul R_UKEY R_UKEY R_TWO,
      sAdd R_UKEY R_UKEY R_PAR,
      sAdd R_S0 R_RAWV_BASE R_WPOS,
      sStore R_S0 R_UKEY,
      sAdd R_WPOS R_WPOS R_ONE
    ])
    (Inv := fun m s =>
      (∀ r < 36, s.reg r = st.reg r) ∧
      s.reg R_WPOS = wpos + m ∧
      (∀ a, a < ly.rawVBase + wpos ∨ ly.rawVBase + wpos + 2 ^ L.length ≤ a → s.mem a = st.mem a) ∧
      (∀ t < m, s.mem (ly.rawVBase + (wpos + t)) = vKey n (i, (maskSublist S t).toFinset)))
    (bound := fun _ => 16 * L.length + 17)
    (by decide) (by decide)
    (by
      intro m s ⟨hreg, hw, hframe, hdone⟩ hm_reg hone_s hlt _
      have hm_lt : m < 2 ^ L.length := by rw [hreg R_TWOK (by decide), htwok] at hlt; exact hlt
      have hvm_s : ∀ t (ht : t < L.length),
          s.mem (ly.valBase + t) = (encElem (S[t]'(by omega))).1 ∧
          s.mem (ly.mulBase + t) = (encElem (S[t]'(by omega))).2 := by
        intro t ht
        rw [hframe (ly.valBase + t) (by left; omega), hframe (ly.mulBase + t) (by left; omega)]
        exact hvm t ht
      obtain ⟨s1, t1, he1, ht1, hs1_mem, hs1_reg, hs1_code, hs1_par⟩ :=
        eval_computeMaskStmt (M := M) (valBase := ly.valBase) (mulBase := ly.mulBase)
          (k := L.length) (mask := m) (S := S) (st := s)
          (by rw [hreg R_ZERO (by decide), hly.1]) hone_s
          (by rw [hreg R_TWO (by decide), hly.2.2.1])
          (by rw [hreg R_K (by decide), hk]) hm_reg
          (by rw [hreg R_VAL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hreg R_MUL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          hSlen hS2 hvm_s (by omega) (by omega) (by omega) hSprod6 (by omega)
      set A := (maskSublist S m).toFinset
      have hA_sub : A ⊆ L.toFinset := by
        intro x hx
        have := maskSublist_toFinset_subset S m hx
        exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp this)
      have hAv : (i, A) ∈ liftV n F := mem_liftV.mpr ⟨j, L, hFij, hA_sub⟩
      have hvK_lt : vKey n (i, A) < M := hvKeyM (i, A) hAv
      have hcode_eq : s1.reg R_CODE = encList (A.sort (· ≤ ·)) := by
        rw [hs1_code, maskSublist_eq_sort hSpw m]
      have hpar_eq : s1.reg R_PAR = A.card % 2 := by
        rw [hs1_par, maskSublist_length_eq_card hSpw m]
      have hmul_lt : encList (A.sort (· ≤ ·)) * n + i.val < M := by
        dsimp only [vKey] at hvK_lt; omega
      have ha1 := Eval.binop (M := M) .mul R_UKEY R_CODE R_N s1
      set s2 : State := { s1 with reg := Function.update s1.reg R_UKEY (wordOp M .mul (s1.reg R_CODE) (s1.reg R_N)) }
      have hs2_uk : s2.reg R_UKEY = encList (A.sort (· ≤ ·)) * n := by
        have hn1 : s1.reg R_N = n := by rw [hs1_reg R_N (by decide), hreg R_N (by decide), hly.2.2.2.2.2.1]
        simp only [s2, Function.update_self, wordOp, hcode_eq, hn1]
        exact Nat.mod_eq_of_lt (by omega)
      have ha2 := Eval.binop (M := M) .add R_UKEY R_UKEY R_I s2
      set s3 : State := { s2 with reg := Function.update s2.reg R_UKEY (wordOp M .add (s2.reg R_UKEY) (s2.reg R_I)) }
      have hs3_uk : s3.reg R_UKEY = encList (A.sort (· ≤ ·)) * n + i.val := by
        have hi2 : s2.reg R_I = i.val := by simp [s2, hs1_reg R_I (by decide), hreg R_I (by decide), hi]
        simp only [s3, Function.update_self, wordOp, hs2_uk, hi2]
        exact Nat.mod_eq_of_lt hmul_lt
      have ha3 := Eval.binop (M := M) .mul R_UKEY R_UKEY R_TWO s3
      set s4 : State := { s3 with reg := Function.update s3.reg R_UKEY (wordOp M .mul (s3.reg R_UKEY) (s3.reg R_TWO)) }
      have hs4_uk : s4.reg R_UKEY = (encList (A.sort (· ≤ ·)) * n + i.val) * 2 := by
        have h23 : s3.reg R_TWO = 2 := by simp [s3, s2, hs1_reg R_TWO (by decide), hreg R_TWO (by decide), hly.2.2.1]
        simp only [s4, Function.update_self, wordOp, hs3_uk, h23]
        exact Nat.mod_eq_of_lt (by dsimp only [vKey] at hvK_lt; omega)
      have ha4 := Eval.binop (M := M) .add R_UKEY R_UKEY R_PAR s4
      set s5 : State := { s4 with reg := Function.update s4.reg R_UKEY (wordOp M .add (s4.reg R_UKEY) (s4.reg R_PAR)) }
      have hs5_uk : s5.reg R_UKEY = vKey n (i, A) := by
        have hp4 : s4.reg R_PAR = A.card % 2 := by simp [s4, s3, s2, hpar_eq]
        simp only [s5, Function.update_self, wordOp, hs4_uk, hp4]
        exact Nat.mod_eq_of_lt hvK_lt
      have ha5 := Eval.binop (M := M) .add R_S0 R_RAWV_BASE R_WPOS s5
      set s6 : State := { s5 with reg := Function.update s5.reg R_S0 (wordOp M .add (s5.reg R_RAWV_BASE) (s5.reg R_WPOS)) }
      have hs6_s0 : s6.reg R_S0 = ly.rawVBase + (wpos + m) := by
        have hrb : s5.reg R_RAWV_BASE = ly.rawVBase := by
          simp [s5, s4, s3, s2, hs1_reg R_RAWV_BASE (by decide), hreg R_RAWV_BASE (by decide),
            hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hwp : s5.reg R_WPOS = wpos + m := by simp [s5, s4, s3, s2, hs1_reg R_WPOS (by decide), hw]
        simp only [s6, Function.update_self, wordOp, hrb, hwp]
        exact Nat.mod_eq_of_lt (by omega)
      have ha6 := Eval.store (M := M) R_S0 R_UKEY s6
      set s7 : State := { s6 with mem := Function.update s6.mem (s6.reg R_S0) (s6.reg R_UKEY) }
      have ha7 := Eval.binop (M := M) .add R_WPOS R_WPOS R_ONE s7
      set s8 : State := { s7 with reg := Function.update s7.reg R_WPOS (wordOp M .add (s7.reg R_WPOS) (s7.reg R_ONE)) }
      have hs8_mem : ∀ a, s8.mem a = if a = ly.rawVBase + (wpos + m) then vKey n (i, A) else s.mem a := by
        intro a
        have h6uk : s6.reg R_UKEY = vKey n (i, A) := by simp [s6, hs5_uk]
        simp only [s8, s7, hs6_s0, h6uk]
        simp only [s6, s5, s4, s3, s2, hs1_mem]
        by_cases ha : a = ly.rawVBase + (wpos + m)
        · simp [ha]
        · simp [ha, Function.update_of_ne ha]
      have hs8_reg : ∀ r < 38, s8.reg r = s.reg r := fun r hr => by
        simp [s8, s7, s6, s5, s4, s3, s2,
          Function.update_of_ne (show r ≠ R_WPOS by dsimp only [R_WPOS]; omega),
          Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega),
          Function.update_of_ne (show r ≠ R_UKEY by dsimp only [R_UKEY]; omega),
          hs1_reg r (by omega)]
      have hs8_wp : s8.reg R_WPOS = wpos + (m + 1) := by
        have h7wp : s7.reg R_WPOS = wpos + m := by simp [s7, s6, s5, s4, s3, s2, hs1_reg R_WPOS (by decide), hw]
        have h7one : s7.reg R_ONE = 1 := by simp [s7, s6, s5, s4, s3, s2, hs1_reg R_ONE (by decide), hone_s]
        simp only [s8, Function.update_self, wordOp, h7wp, h7one]
        rw [Nat.mod_eq_of_lt (by omega : wpos + m + 1 < M)]; omega
      refine ⟨s8, t1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))),
        Eval.seq he1 (Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 (Eval.seq ha4 (Eval.seq ha5 (Eval.seq ha6 ha7)))))),
        by omega,
        by rw [hs8_reg R_MASK (by decide), hm_reg],
        by rw [hs8_reg R_TWOK (by decide)],
        by rw [hs8_reg R_ONE (by decide), hone_s],
        fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_MASK by dsimp only [R_MASK]; omega)]
          rw [hs8_reg r (by omega), hreg r hr],
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASK)]; exact hs8_wp,
        fun a ha => by
          rw [hs8_mem a]; simp [show a ≠ ly.rawVBase + (wpos + m) by omega, hframe a ha],
        fun t ht => by
          rw [hs8_mem]
          by_cases htm : t = m
          · subst htm; simp [A]
          · simp [show t ≠ m by omega, hdone t (by omega)]⟩)
    (lo := 0) (hi := 2 ^ L.length) (st := st0) (Nat.zero_le _) (by omega)
    (by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [st0, htwok]) (by simp [st0, hly.2.1])
    ⟨fun r hr => by simp [st0, Function.update_of_ne (show r ≠ R_MASK by dsimp only [R_MASK]; omega)],
     by simp [st0, hwpos], fun _ _ => rfl, fun _ ht => by omega⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hwp1, hframe1, hdone1⟩ := hloop
  refine ⟨st1, 1 + t1, Eval.seq he0 he1, ?_, hreg1, hwp1, hframe1, hdone1⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1
  have h1 : 2 ^ L.length * (16 * L.length + 17 + 3) = 16 * (L.length * 2 ^ L.length) + 20 * 2 ^ L.length := by ring
  have h2 := mul_two_pow_le_four_pow L.length
  have h3 := two_pow_le_four_pow L.length
  omega

lemma eval_phase1CellStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {i j : Fin n} {wpos : ℕ} {st : State}
    (hly : HasLayoutRegs (mkLayout n F) n st)
    (hi : st.reg R_I = i.val) (hj : st.reg R_J = j.val)
    (hptr : st.reg R_PTR = cellPtr n F i j.val) (hwpos : st.reg R_WPOS = wpos)
    (hwpos_le : wpos + cellRawV (F i j) ≤ (mkLayout n F).totRawV)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase1CellStmt st st' t ∧
      t ≤ 160 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 100 ∧
      (∀ r < 32, st'.reg r = st.reg r) ∧
      st'.reg R_PTR = cellPtr n F i (j.val + 1) ∧
      st'.reg R_WPOS = wpos + cellRawV (F i j) ∧
      (∀ a, a < ly.bufBase ∨
        (ly.mulBase + ly.maxK ≤ a ∧ a < ly.rawVBase + wpos) ∨
        ly.rawVBase + wpos + cellRawV (F i j) ≤ a → st'.mem a = st.mem a) ∧
      (∀ x, (∃ t, wpos ≤ t ∧ t < wpos + cellRawV (F i j) ∧ st'.mem (ly.rawVBase + t) = x) ↔
        (∃ L, F i j = some L ∧ ∃ A ⊆ L.toFinset, vKey n (i, A) = x)) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, _, _, _, _, _, houtM, hprod6, _, _, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hly_ord : ly.encEnd = ly.bufBase ∧ ly.bufBase + ly.maxK = ly.valBase ∧
      ly.valBase + ly.maxK = ly.mulBase ∧ ly.mulBase + ly.maxK ≤ ly.rawVBase ∧
      ly.rawVBase + ly.totRawV ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hptr_end : cellPtr n F i (j.val + 1) ≤ ly.encEnd := cellPtr_le_encEnd F i j.isLt
  have hptr_step : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + (cellEnc (F i j)).length := by
    simp [cellPtr, rowPrefLen_succ F i j.isLt]; omega
  have hce_pos : 1 ≤ (cellEnc (F i j)).length := by cases F i j <;> simp [cellEnc]
  have h1 := Eval.load (M := M) R_LEN1 R_PTR st
  set s1 : State := { st with reg := Function.update st.reg R_LEN1 (st.mem (st.reg R_PTR)) }
  have h2 := Eval.binop (M := M) .add R_PTR R_PTR R_ONE s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_PTR (wordOp M .add (s1.reg R_PTR) (s1.reg R_ONE)) }
  have hs2_ptr : s2.reg R_PTR = cellPtr n F i j.val + 1 := by
    simp [s2, s1, wordOp, hptr, hly.2.1, Nat.mod_eq_of_lt (by omega : cellPtr n F i j.val + 1 < M)]
  cases hFij : F i j with
  | none =>
    have hs2_len1 : s2.reg R_LEN1 = 0 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr]
      rw [henc (cellPtr n F i j.val) (by omega)]
      exact matEnc_getD_none F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hly.1]
    refine ⟨s2, 1 + (1 + (1 + 0 + 1)),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_false (by rw [hs2_zero, hs2_len1]; omega) (Eval.nop s2))),
      by omega,
      fun r hr => by
        simp [s2, s1, Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
          Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)],
      by rw [hs2_ptr, hptr_step]; simp [cellEnc, hFij],
      by simp [s2, s1, hwpos, cellRawV],
      fun _ _ => rfl,
      fun x => by simp [cellRawV]; omega⟩
  | some L =>
    obtain ⟨hnd, h2L, hprod⟩ := hF i j L hFij
    set k := L.length
    have hk_le : k ≤ ly.maxK := by
      have := cellK_le_matMaxK F i j; simp [cellK, hFij] at this; exact this
    have hptr_eq : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + 1 + k := by
      rw [hptr_step]; simp [cellEnc, hFij, k]; omega
    have hs2_len1 : s2.reg R_LEN1 = k + 1 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr]
      rw [henc (cellPtr n F i j.val) (by omega)]
      exact matEnc_getD_some_head F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hly.1]
    have hs2_one : s2.reg R_ONE = 1 := by simp [s2, s1, hly.2.1]
    have h3 := Eval.binop (M := M) .sub R_K R_LEN1 R_ONE s2
    set s3 : State := { s2 with reg := Function.update s2.reg R_K (wordOp M .sub (s2.reg R_LEN1) (s2.reg R_ONE)) }
    have hs3_k : s3.reg R_K = k := by
      simp only [s3, Function.update_self, wordOp, hs2_len1, hs2_one]
      have : k + 1 + M - 1 = k + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < M)]
    have hs3_reg32 : ∀ r < 32, s3.reg r = st.reg r := fun r hr => by
      simp [s3, s2, s1, Function.update_of_ne (show r ≠ R_K by dsimp only [R_K]; omega),
        Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
        Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)]
    have hs3_ptr : s3.reg R_PTR = cellPtr n F i j.val + 1 := by simp [s3, hs2_ptr]
    have hs3_src : ∀ t (ht : t < k), s3.mem (cellPtr n F i j.val + 1 + t) = L[t]'(by omega) := by
      intro t ht
      simp only [s3, s2, s1]
      rw [henc (cellPtr n F i j.val + 1 + t) (by omega)]
      exact matEnc_getD_some_elem F i j hFij ht
    obtain ⟨s4, t4, h4, ht4, hs4_reg, hs4_frame, hs4_sort⟩ :=
      eval_sortBufStmt (M := M) (ptr := cellPtr n F i j.val + 1) (bufBase := ly.bufBase)
        (k := k) (L := L) (st := s3)
        (by rw [hs3_reg32 R_ONE (by decide), hly.2.1]) hs3_ptr hs3_k
        (by rw [hs3_reg32 R_BUF_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.1])
        rfl hnd hs3_src (by omega) (by omega) (by omega)
    have h5 := Eval.binop (M := M) .add R_PTR R_PTR R_K s4
    set s5 : State := { s4 with reg := Function.update s4.reg R_PTR (wordOp M .add (s4.reg R_PTR) (s4.reg R_K)) }
    have hs5_ptr : s5.reg R_PTR = cellPtr n F i (j.val + 1) := by
      have h4p : s4.reg R_PTR = cellPtr n F i j.val + 1 := by rw [hs4_reg R_PTR (by decide), hs3_ptr]
      have h4k : s4.reg R_K = k := by rw [hs4_reg R_K (by decide), hs3_k]
      simp only [s5, Function.update_self, wordOp, h4p, h4k, hptr_eq]
      exact Nat.mod_eq_of_lt (by omega)
    set S := L.toFinset.sort (· ≤ ·)
    have hSlen : S.length = k := by rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
    have hS2 : ∀ g ∈ S, 2 ≤ g := fun g hg => h2L g (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hg))
    have hSprod : S.prod = L.prod := by
      have hndS : S.Nodup := Finset.sort_nodup L.toFinset (· ≤ ·)
      have htfS : S.toFinset = L.toFinset := by ext x; simp [S]
      have h1 := List.prod_toFinset (f := id) hndS
      have h2' := List.prod_toFinset (f := id) hnd
      rw [htfS] at h1
      simpa using h1.symm.trans h2'
    have hs5_reg50 : ∀ r < 50, r ≠ R_PTR → s5.reg r = s3.reg r := fun r hr hne => by
      simp [s5, Function.update_of_ne hne, hs4_reg r hr]
    obtain ⟨s6, t6, h6, ht6, hs6_reg, hs6_frame, hs6_vm⟩ :=
      eval_precompValMulStmt (M := M) (bufBase := ly.bufBase) (valBase := ly.valBase)
        (mulBase := ly.mulBase) (k := k) (S := S) (st := s5)
        (by rw [hs5_reg50 R_ZERO (by decide) (by decide), hs3_reg32 R_ZERO (by decide), hly.1])
        (by rw [hs5_reg50 R_ONE (by decide) (by decide), hs3_reg32 R_ONE (by decide), hly.2.1])
        (by rw [hs5_reg50 R_TWO (by decide) (by decide), hs3_reg32 R_TWO (by decide), hly.2.2.1])
        (by rw [hs5_reg50 R_FOUR (by decide) (by decide), hs3_reg32 R_FOUR (by decide), hly.2.2.2.2.1])
        (by rw [hs5_reg50 R_K (by decide) (by decide), hs3_k])
        (by rw [hs5_reg50 R_BUF_BASE (by decide) (by decide), hs3_reg32 R_BUF_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.1])
        (by rw [hs5_reg50 R_VAL_BASE (by decide) (by decide), hs3_reg32 R_VAL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (by rw [hs5_reg50 R_MUL_BASE (by decide) (by decide), hs3_reg32 R_MUL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        hSlen hS2 (fun t ht => by simpa [s5] using hs4_sort t (by omega))
        (by omega) (by omega) (by omega) (by rw [hSprod]; exact hprod6 i j L hFij) (by omega)
    have h2k_le_totV : 2 ^ k ≤ ly.totRawV := by
      simp only [cellRawV, hFij] at hwpos_le
      change wpos + 2 ^ k ≤ ly.totRawV at hwpos_le
      omega
    obtain ⟨s7, t7, h7, ht7, hs7_mem, hs7_reg, hs7_twok⟩ :=
      eval_pow2Stmt (M := M) (kReg := R_K) (outReg := R_TWOK) (k := k) (st := s6)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hs6_reg R_ONE (by decide), hs5_reg50 R_ONE (by decide) (by decide), hs3_reg32 R_ONE (by decide), hly.2.1])
        (by rw [hs6_reg R_K (by decide), hs5_reg50 R_K (by decide) (by decide), hs3_k]) (by omega)
    have hs7_ly : HasLayoutRegs ly n s7 :=
      hly.of_reg_eq (fun r hr => by
        rw [hs7_reg r (by dsimp only [R_TWOK]; omega) (by dsimp only [R_S0]; omega),
          hs6_reg r (by omega), hs5_reg50 r (by omega) (by dsimp only [R_PTR]; omega),
          hs3_reg32 r (by omega)])
    obtain ⟨s8, t8, h8, ht8, hs8_reg, hs8_wp, hs8_frame, hs8_done⟩ :=
      eval_phase1MaskLoopStmt (wpos := wpos) hF hFij hs7_ly
        (by rw [hs7_reg R_I (by decide) (by decide), hs6_reg R_I (by decide),
          hs5_reg50 R_I (by decide) (by decide), hs3_reg32 R_I (by decide), hi])
        (by rw [hs7_reg R_K (by decide) (by decide), hs6_reg R_K (by decide),
          hs5_reg50 R_K (by decide) (by decide), hs3_k])
        hs7_twok
        (by rw [hs7_reg R_WPOS (by decide) (by decide), hs6_reg R_WPOS (by decide),
          hs5_reg50 R_WPOS (by decide) (by decide)]; simp [s3, s2, s1, hwpos])
        (by simp only [cellRawV, hFij] at hwpos_le; exact hwpos_le)
        (fun t ht => by rw [hs7_mem]; exact hs6_vm t ht)
    change t8 ≤ 45 * 4 ^ k + 5 at ht8
    change ∀ a, a < ly.rawVBase + wpos ∨ ly.rawVBase + wpos + 2 ^ k ≤ a → s8.mem a = s7.mem a at hs8_frame
    change ∀ mask < 2 ^ k, s8.mem (ly.rawVBase + (wpos + mask)) = vKey n (i, (maskSublist S mask).toFinset) at hs8_done
    refine ⟨s8, 1 + (1 + (1 + (1 + (t4 + (1 + (t6 + (t7 + t8))))))),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_true (by rw [hs2_zero, hs2_len1]; omega)
        (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 (Eval.seq h7 h8))))))),
      ?_,
      fun r hr => by
        rw [hs8_reg r (by omega), hs7_reg r (by dsimp only [R_TWOK]; omega) (by dsimp only [R_S0]; omega),
          hs6_reg r (by omega), hs5_reg50 r (by omega) (by dsimp only [R_PTR]; omega),
          hs3_reg32 r hr],
      by rw [hs8_reg R_PTR (by decide), hs7_reg R_PTR (by decide) (by decide),
          hs6_reg R_PTR (by decide), hs5_ptr],
      by simpa [cellRawV, hFij] using hs8_wp,
      fun a ha => by
        simp only [cellRawV] at ha
        rw [hs8_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; left; right] <;> omega),
          hs7_mem,
          hs6_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; right; right] <;> omega)]
        simp only [s5]
        rw [hs4_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; right; right] <;> omega)],
      ?_⟩
    · -- Time bound
      have h4k_mono : 4 ^ k ≤ 4 ^ ly.maxK := Nat.pow_le_pow_right (by omega) hk_le
      have hkk : k * k ≤ 4 ^ k := sq_le_four_pow k
      have hsum_le : ∑ t ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD t 2).log2 + 1)) ≤
          k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by
        calc ∑ t ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD t 2).log2 + 1))
            ≤ ∑ _ ∈ Finset.Ico 0 k, (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by
              apply Finset.sum_le_sum
              intro t ht
              have htk : t < k := (Finset.mem_Ico.mp ht).2
              have hget : S.getD t 2 = S[t]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have hg_le : S.getD t 2 ≤ (n + 2) ^ C := by
                rw [hget]
                have hmemS : S[t]'(by omega) ∈ S := List.getElem_mem (by omega)
                have hdvd : S[t]'(by omega) ∣ S.prod := List.dvd_prod hmemS
                have hpos : 0 < S.prod := by
                  rw [hSprod]
                  exact List.prod_pos (fun g hg => by have := h2L g hg; omega)
                have hleS : S[t]'(by omega) ≤ S.prod := Nat.le_of_dvd hpos hdvd
                rw [hSprod] at hleS
                exact le_trans hleS (le_trans hprod (Nat.pow_le_pow_left (by omega) C))
              have hlog := log2_le_of_le_pow_add2 hg_le
              omega
          _ = k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by
              simp [Finset.sum_const, Nat.card_Ico]
      have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
      have hk_le_4k : k ≤ 4 ^ k := le_trans (le_of_lt Nat.lt_two_pow_self) (two_pow_le_four_pow k)
      have hpart1 : 20 * k * k + 4 * k + 45 * 4 ^ k ≤ 69 * 4 ^ k := by
        have : 20 * k * k = 20 * (k * k) := by ring
        omega
      have hpart2 : k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) ≤
          28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by
        calc k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1)))
            ≤ k * (28 * ((C + 1) * ((n + 2).log2 + 1))) := Nat.mul_le_mul_left k (by omega)
          _ ≤ 4 ^ k * (28 * ((C + 1) * ((n + 2).log2 + 1))) := Nat.mul_le_mul_right _ hk_le_4k
          _ = 28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      have hpart3 : 69 * 4 ^ k ≤ 69 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by
        calc 69 * 4 ^ k = 69 * 1 * 4 ^ k := by ring
          _ ≤ 69 * ((C + 1) * ((n + 2).log2 + 1)) * 4 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 69 hC1L)
          _ = 69 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      have hpart4 : (28 + 69) * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k ≤
          160 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
        exact Nat.mul_le_mul (by
          have : 97 * (C + 1) ≤ 160 * (C + 1) := Nat.mul_le_mul_right _ (by omega)
          exact Nat.mul_le_mul_right _ this) h4k_mono
      have hcomb : 28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k + 69 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k =
          (28 + 69) * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      omega
    · -- Exact vertex key set written by this cell
      intro x
      simp only [cellRawV, hFij]
      constructor
      · rintro ⟨t, htw, hthi, rfl⟩
        set m := t - wpos
        have hm : m < 2 ^ L.length := by omega
        have ht_eq : wpos + m = t := by omega
        rw [← ht_eq, hs8_done m hm]
        refine ⟨L, rfl, (maskSublist S m).toFinset, ?_, rfl⟩
        intro g hg
        exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (maskSublist_toFinset_subset S m hg))
      · rintro ⟨L', hEq, A, hA, rfl⟩
        injection hEq with hL'
        subst hL'
        have hAS : A ⊆ S.toFinset := by
          intro g hg; exact List.mem_toFinset.mpr ((Finset.mem_sort (· ≤ ·)).mpr (hA hg))
        obtain ⟨m, hm, hmA⟩ := exists_mask_of_subset (finset_sort_pairwise_lt L.toFinset) hAS
        rw [hSlen] at hm
        change m < 2 ^ L.length at hm
        refine ⟨wpos + m, by omega, by omega, ?_⟩
        rw [hs8_done m hm, hmA]

lemma eval_phase1ScanStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {st : State} (hly : HasLayoutRegs (mkLayout n F) n st)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase1ScanStmt st st' t ∧
      t ≤ 300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 100 ∧
      HasLayoutRegs ly n st' ∧
      (∀ a, a < ly.bufBase ∨ ly.rawVBase + ly.totRawV ≤ a → st'.mem a = st.mem a) ∧
      (∀ x, (∃ t < ly.totRawV, st'.mem (ly.rawVBase + t) = x) ↔
            x ∈ (liftV n F).image (vKey n)) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, _, _, _, _, _, houtM, _, _, _, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hly_ord : ly.encEnd = ly.bufBase ∧ ly.mulBase + ly.maxK ≤ ly.rawVBase ∧
      ly.rawVBase + ly.totRawV ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hM_big : 100 < M := by omega
  have hn_lt_M : n < M := by
    have : n < (n + 2) ^ (6 * C + 10) := lt_of_lt_of_le (by omega)
      (Nat.le_self_pow (by omega) (n + 2))
    exact lt_trans this (pow_lt_modulus C n)
  have he1 := Eval.const (M := M) R_PTR 1 st
  set s1 : State := { st with reg := Function.update st.reg R_PTR (1 % M) }
  have he2 := Eval.const (M := M) R_WPOS 0 s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_WPOS (0 % M) }
  have he3 := Eval.const (M := M) R_I 0 s2
  set s3 : State := { s2 with reg := Function.update s2.reg R_I (0 % M) }
  have hs3_ly : HasLayoutRegs ly n s3 := hly.of_reg_eq (fun r hr => by
    simp [s3, s2, s1,
      Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega),
      Function.update_of_ne (show r ≠ R_WPOS by dsimp only [R_WPOS]; omega),
      Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega)])
  let cellB := 160 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 100
  have houter := eval_whileInc (M := M) (idx := R_I) (stop := R_N) (rOne := R_ONE)
    (body := stmts [sConst R_J 0, whileInc R_J R_N R_ONE phase1CellStmt])
    (Inv := fun i s =>
      HasLayoutRegs ly n s ∧
      s.reg R_PTR = matPrefLen n F i ∧
      s.reg R_WPOS = matRawV n F i ∧
      (∀ a, a < ly.bufBase ∨ ly.rawVBase + ly.totRawV ≤ a → s.mem a = st.mem a) ∧
      (∀ x, (∃ t < matRawV n F i, s.mem (ly.rawVBase + t) = x) ↔
            ∃ i' : Fin n, ∃ j' : Fin n, ∃ L A, i'.val < i ∧ F i' j' = some L ∧ A ⊆ L.toFinset ∧ vKey n (i', A) = x))
    (bound := fun _ => 1 + (2 + n * (cellB + 3)))
    (by decide) (by decide)
    (by
      intro i s ⟨hly_s, hptr_s, hwp_s, hframe_s, hset_s⟩ hi_reg hone_s hlt _
      have hi : i < n := by rw [hly_s.2.2.2.2.2.1] at hlt; exact hlt
      let fi : Fin n := ⟨i, hi⟩
      have hj0 := Eval.const (M := M) R_J 0 s
      set sa : State := { s with reg := Function.update s.reg R_J (0 % M) }
      have hinner := eval_whileInc (M := M) (idx := R_J) (stop := R_N) (rOne := R_ONE)
        (body := phase1CellStmt)
        (Inv := fun j s' =>
          HasLayoutRegs ly n s' ∧
          s'.reg R_I = i ∧
          s'.reg R_PTR = cellPtr n F fi j ∧
          s'.reg R_WPOS = matRawV n F i + rowRawV n F fi j ∧
          (∀ a, a < ly.bufBase ∨ ly.rawVBase + ly.totRawV ≤ a → s'.mem a = st.mem a) ∧
          (∀ x, (∃ t < matRawV n F i + rowRawV n F fi j, s'.mem (ly.rawVBase + t) = x) ↔
            ((∃ i' : Fin n, ∃ j' : Fin n, ∃ L A, i'.val < i ∧ F i' j' = some L ∧ A ⊆ L.toFinset ∧ vKey n (i', A) = x) ∨
             (∃ j' : Fin n, ∃ L A, j'.val < j ∧ F fi j' = some L ∧ A ⊆ L.toFinset ∧ vKey n (fi, A) = x))))
        (bound := fun _ => cellB)
        (by decide) (by decide)
        (by
          intro j s' ⟨hly', hi', hptr', hwp', hframe', hset'⟩ hj_reg hone' hlt' _
          have hj : j < n := by rw [hly'.2.2.2.2.2.1] at hlt'; exact hlt'
          let fj : Fin n := ⟨j, hj⟩
          have hwle : matRawV n F i + rowRawV n F fi j + cellRawV (F fi fj) ≤ ly.totRawV := by
            rw [add_assoc, ← rowRawV_succ F fi hj]
            have := matRawV_add_rowRawV_le F fi (by omega : j + 1 ≤ n)
            exact this
          have henc' : ∀ a < ly.encEnd, s'.mem a = (matEnc n F).getD a 0 := fun a ha => by
            rw [hframe' a (by left; omega), henc a ha]
          obtain ⟨s'', t'', he'', ht'', hreg'', hptr'', hwp'', hframe'', hcell''⟩ :=
            eval_phase1CellStmt hF hly' hi' hj_reg hptr' hwp' hwle henc'
          change ∀ a, a < ly.bufBase ∨
            (ly.mulBase + ly.maxK ≤ a ∧ a < ly.rawVBase + (matRawV n F i + rowRawV n F fi j)) ∨
            ly.rawVBase + (matRawV n F i + rowRawV n F fi j) + cellRawV (F fi fj) ≤ a →
            s''.mem a = s'.mem a at hframe''
          change ∀ x, (∃ t, matRawV n F i + rowRawV n F fi j ≤ t ∧
            t < matRawV n F i + rowRawV n F fi j + cellRawV (F fi fj) ∧
            s''.mem (ly.rawVBase + t) = x) ↔
            (∃ L, F fi fj = some L ∧ ∃ A ⊆ L.toFinset, vKey n (fi, A) = x) at hcell''
          refine ⟨s'', t'', he'', ht'',
            by rw [hreg'' R_J (by decide), hj_reg],
            by rw [hreg'' R_N (by decide)],
            by rw [hreg'' R_ONE (by decide), hone'],
            hly'.of_reg_eq (fun r hr => by
              simp only [Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega)]
              exact hreg'' r (by omega)),
            by simp only [Function.update_of_ne (by decide : R_I ≠ R_J)]; rw [hreg'' R_I (by decide), hi'],
            by simp only [Function.update_of_ne (by decide : R_PTR ≠ R_J)]; exact hptr'',
            by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_J)]; rw [hwp'', add_assoc, ← rowRawV_succ F fi hj],
            fun a ha => by
              have ha' : a < ly.bufBase ∨
                  (ly.mulBase + ly.maxK ≤ a ∧
                    a < ly.rawVBase + (matRawV n F i + rowRawV n F fi j)) ∨
                  ly.rawVBase + (matRawV n F i + rowRawV n F fi j) + cellRawV (F fi fj) ≤ a := by
                rcases ha with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr (by omega))
              rw [hframe'' a ha', hframe' a ha],
            ?_⟩
          intro x
          rw [rowRawV_succ F fi hj, ← add_assoc]
          change (∃ t < matRawV n F i + rowRawV n F fi j + cellRawV (F fi fj),
              s''.mem (ly.rawVBase + t) = x) ↔ _
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases hlt_w : t < matRawV n F i + rowRawV n F fi j
            · have hsame : s''.mem (ly.rawVBase + t) = s'.mem (ly.rawVBase + t) :=
                hframe'' (ly.rawVBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩))
              rw [hsame]
              rcases (hset' _).mp ⟨t, hlt_w, rfl⟩ with hprev | ⟨j', L, A, hj', hF', hA, hveq⟩
              · exact Or.inl hprev
              · exact Or.inr ⟨j', L, A, by omega, hF', hA, hveq⟩
            · have htw : matRawV n F i + rowRawV n F fi j ≤ t := by omega
              obtain ⟨L, hFij, A, hA, hvx⟩ := (hcell'' _).mp ⟨t, htw, ht, rfl⟩
              exact Or.inr ⟨fj, L, A, by dsimp only [fj]; omega, hFij, hA, hvx⟩
          · rintro (hprev | ⟨j', L, A, hj', hF', hA, rfl⟩)
            · obtain ⟨t, ht, hteq⟩ := (hset' _).mpr (Or.inl hprev)
              refine ⟨t, by omega, ?_⟩
              rw [hframe'' (ly.rawVBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hteq]
            · by_cases hjeq : j'.val = j
              · have hfj : j' = fj := Fin.ext hjeq
                subst hfj
                obtain ⟨t, htw, hthi, hteq⟩ := (hcell'' _).mpr ⟨L, hF', A, hA, rfl⟩
                exact ⟨t, hthi, hteq⟩
              · obtain ⟨t, ht, hteq⟩ := (hset' _).mpr (Or.inr ⟨j', L, A, by omega, hF', hA, rfl⟩)
                refine ⟨t, by omega, ?_⟩
                rw [hframe'' (ly.rawVBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hteq])
        (lo := 0) (hi := n) (st := sa) (Nat.zero_le n) hn_lt_M
        (by simp [sa, Nat.mod_eq_of_lt (by omega : 0 < M)])
        (by simp [sa, hly_s.2.2.2.2.2.1]) (by simp [sa, hone_s])
        ⟨hly_s.of_reg_eq (fun r hr => by simp [sa, Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega)]),
         by simp [sa, hi_reg],
         by simp [sa, hptr_s, cellPtr, rowPrefLen_zero, fi],
         by simp [sa, hwp_s, rowRawV_zero],
         hframe_s,
         fun x => by
           simp only [rowRawV_zero, Nat.add_zero]
           rw [hset_s x]
           constructor
           · exact Or.inl
           · rintro (h | ⟨j', _, _, hj', _⟩)
             · exact h
             · omega⟩
      obtain ⟨sb, tb, heb, htb, _, hnb, honeb, hlyb, hib, hptrb, hwpb, hframeb, hsetb⟩ := hinner
      refine ⟨sb, 1 + tb, Eval.seq hj0 heb, ?_, hib,
        by rw [hnb, hly_s.2.2.2.2.2.1], honeb,
        hlyb.of_reg_eq (fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega)]),
        by simp only [Function.update_of_ne (by decide : R_PTR ≠ R_I)]
           rw [hptrb]; simp [cellPtr, fi, matPrefLen_succ F hi, rowPrefLen_end],
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_I)]
           rw [hwpb, ← matRawV_succ F hi],
        hframeb,
        fun x => by
          rw [matRawV_succ F hi, hsetb x]
          constructor
          · rintro (⟨i', j', L, A, hi', hF', hA, rfl⟩ | ⟨j', L, A, _, hF', hA, rfl⟩)
            · exact ⟨i', j', L, A, by omega, hF', hA, rfl⟩
            · exact ⟨fi, j', L, A, by dsimp only [fi]; omega, hF', hA, rfl⟩
          · rintro ⟨i', j', L, A, hi', hF', hA, rfl⟩
            by_cases hieq : i'.val = i
            · have hfi : i' = fi := Fin.ext hieq
              subst hfi
              exact Or.inr ⟨j', L, A, j'.isLt, hF', hA, rfl⟩
            · exact Or.inl ⟨i', j', L, A, by omega, hF', hA, rfl⟩⟩
      simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at htb
      omega)
    (lo := 0) (hi := n) (st := s3) (Nat.zero_le n) hn_lt_M
    (by simp [s3, Nat.mod_eq_of_lt (by omega : 0 < M)])
    hs3_ly.2.2.2.2.2.1 hs3_ly.2.1
    ⟨hs3_ly,
     by simp [s3, s2, s1, matPrefLen_zero, Nat.mod_eq_of_lt (by omega : 1 < M)],
     by simp [s3, s2, matRawV_zero, Nat.mod_eq_of_lt (by omega : 0 < M)],
     fun _ _ => rfl,
     fun x => by
       simp only [matRawV_zero]
       constructor
       · rintro ⟨t, ht, _⟩; omega
       · rintro ⟨i', _, _, _, hi', _⟩; omega⟩
  obtain ⟨s4, t4, h4, ht4, _, _, _, hly4, _, _, hframe4, hset4⟩ := houter
  refine ⟨s4, 1 + (1 + (1 + t4)), Eval.seq he1 (Eval.seq he2 (Eval.seq he3 h4)), ?_, hly4, hframe4, ?_⟩
  · simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht4
    have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hn1 : n ≤ (n + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega : 2 ≠ 0) (n + 2))
    have h1 : n * (1 + (2 + n * (cellB + 3)) + 3) = (n * n) * (cellB + 3) + 6 * n := by ring
    have h4k_pos : 1 ≤ (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pos_of_ne_zero (by positivity))
    have hcb : cellB + 3 ≤ 270 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by
      dsimp only [cellB]
      have : 160 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          160 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      omega
    have hmul : (n * n) * (cellB + 3) ≤ 270 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      calc (n * n) * (cellB + 3)
          ≤ (n + 2) ^ 2 * (270 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK)) := Nat.mul_le_mul hn2 hcb
        _ = 270 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
    have h6n : 6 * n ≤ 6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      calc 6 * n ≤ 6 * (n + 2) ^ 2 := by omega
        _ ≤ 6 * (n + 2) ^ 2 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) :=
          Nat.le_mul_of_pos_right _ h4k_pos
        _ = 6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
    have h300 : 270 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK ≤
        300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      have : 270 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
          6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          276 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      have : 300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          300 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      omega
    omega
  · intro x
    change (∃ t < matRawV n F n, s4.mem (ly.rawVBase + t) = x) ↔ x ∈ (liftV n F).image (vKey n)
    rw [hset4 x, Finset.mem_image]
    constructor
    · rintro ⟨i', j', L, A, _, hF', hA, rfl⟩
      exact ⟨(i', A), mem_liftV.mpr ⟨j', L, hF', hA⟩, rfl⟩
    · rintro ⟨⟨i', A⟩, hv, rfl⟩
      obtain ⟨j', L, hF', hA⟩ := mem_liftV.mp hv
      exact ⟨i', j', L, A, i'.isLt, hF', hA, rfl⟩

lemma eval_phase1Stmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {st : State} (hly : HasLayoutRegs (mkLayout n F) n st)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase1Stmt st st' t ∧
      t ≤ 800 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 300 ∧
      HasLayoutRegs ly n st' ∧
      st'.reg R_NUM_V = (liftV n F).card ∧
      st'.reg R_EDGE_B = edgeBase n F ∧
      (∀ a, a < ly.bufBase ∨ ly.rawEBase ≤ a → st'.mem a = st.mem a) ∧
      (∀ t (ht : t < (uniqVList n F).length), st'.mem (ly.uniqVBase + t) = (uniqVList n F)[t]) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, htotV_raw, _, _, htotV_C, _, houtM, _, hvKeyM, hedgeB, _⟩ := layout_bounds hF
  change ly.totRawV ≤ n * n * 2 ^ ly.maxK at htotV_raw
  change ly.totRawV ≤ (n + 2) ^ (C + 2) at htotV_C
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hly_ord : ly.bufBase ≤ ly.rawVBase ∧ ly.rawVBase + ly.totRawV = ly.tmpVBase ∧
      ly.tmpVBase + ly.totRawV = ly.uniqVBase ∧ ly.uniqVBase + ly.totRawV = ly.rawEBase ∧
      ly.rawEBase ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  obtain ⟨s1, t1, h1, ht1, hly1, hframe1, hset1⟩ := eval_phase1ScanStmt hF hly henc
  change t1 ≤ 300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 100 at ht1
  change ∀ a, a < ly.bufBase ∨ ly.rawVBase + ly.totRawV ≤ a → s1.mem a = st.mem a at hframe1
  change ∀ x, (∃ t < ly.totRawV, s1.mem (ly.rawVBase + t) = x) ↔ x ∈ (liftV n F).image (vKey n) at hset1
  obtain ⟨s2, t2, h2, ht2, hs2_reg, hs2_frame, hs2_sort, hs2_set⟩ :=
    eval_mergeSortStmt (M := M) (srcBaseReg := R_RAWV_BASE) (tmpBaseReg := R_TMPV_BASE)
      (lenReg := R_TOT_RAWV) (srcBase := ly.rawVBase) (tmpBase := ly.tmpVBase)
      (len := ly.totRawV) (st := s1)
      (by decide) (by decide) (by decide)
      hly1.1 hly1.2.1 hly1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hly1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hly1.2.2.2.2.2.2.2.2.2.1
      (Or.inl (by omega)) (by omega) (by omega) (by omega)
  have hs2_valM : ∀ i < ly.totRawV, s2.mem (ly.rawVBase + i) < M := by
    intro i hi
    have hmem_im : s2.mem (ly.rawVBase + i) ∈ (liftV n F).image (vKey n) := by
      rw [← hset1, ← hs2_set]
      exact ⟨i, hi, rfl⟩
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hmem_im
    rw [← hveq]
    exact hvKeyM v hv
  obtain ⟨s3, t3, h3, ht3, hs3_reg, hs3_frame, _, hs3_strict, hs3_set⟩ :=
    eval_dedupStmt (M := M) (srcBaseReg := R_RAWV_BASE) (dstBaseReg := R_UNIQV_BASE)
      (lenReg := R_TOT_RAWV) (outLenReg := R_NUM_V) (srcBase := ly.rawVBase)
      (dstBase := ly.uniqVBase) (len := ly.totRawV) (st := s2)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs2_reg R_ZERO (by decide), hly1.1])
      (by rw [hs2_reg R_ONE (by decide), hly1.2.1])
      (by rw [hs2_reg R_RAWV_BASE (by decide), hly1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (by rw [hs2_reg R_UNIQV_BASE (by decide), hly1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (by rw [hs2_reg R_TOT_RAWV (by decide), hly1.2.2.2.2.2.2.2.2.2.1])
      (Or.inl (by omega)) (by omega) (by omega) (by omega) hs2_valM hs2_sort
  have hs3_mem_set : ∀ x, (∃ a < s3.reg R_NUM_V, s3.mem (ly.uniqVBase + a) = x) ↔
      x ∈ (liftV n F).image (vKey n) := by
    intro x
    rw [hs3_set x, hs2_set x, hset1 x]
  have ⟨hnumV_card, huniqV_arr⟩ := sorted_strict_array_eq_finset_sort hs3_strict hs3_mem_set
  have hnumV_eq : s3.reg R_NUM_V = (liftV n F).card := by
    rw [hnumV_card, Finset.card_image_of_injective _ (fun _ _ h => vKey_inj n h)]
  have h4 := Eval.binop (M := M) .add R_EDGE_B R_NUM_V R_NUM_V s3
  set s4 : State := { s3 with reg := Function.update s3.reg R_EDGE_B (wordOp M .add (s3.reg R_NUM_V) (s3.reg R_NUM_V)) }
  have hs4_edgeB : s4.reg R_EDGE_B = edgeBase n F := by
    have hBlt : edgeBase n F < M := by
      have : edgeBase n F ≤ edgeBase n F * edgeBase n F := Nat.le_mul_self _
      omega
    simp only [s4, Function.update_self, wordOp, hnumV_eq]
    have : (liftV n F).card + (liftV n F).card = edgeBase n F := by unfold edgeBase; omega
    rw [this, Nat.mod_eq_of_lt hBlt]
  refine ⟨s4, t1 + (t2 + (t3 + 1)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)), ?_,
    hly1.of_reg_eq (fun r hr => by
      simp only [s4, Function.update_of_ne (show r ≠ R_EDGE_B by dsimp only [R_EDGE_B]; omega)]
      rw [hs3_reg r (by omega) (by dsimp only [R_NUM_V]; omega), hs2_reg r (by omega)]),
    by simp [s4, hnumV_eq],
    hs4_edgeB,
    fun a ha => by
      simp only [s4]
      rw [hs3_frame a (by rcases ha with h | h <;> [left; right] <;> omega),
        hs2_frame a (by rcases ha with h | h <;> [left; right] <;> omega)
          (by rcases ha with h | h <;> [left; right] <;> omega),
        hframe1 a (by rcases ha with h | h <;> [left; right] <;> omega)],
    fun t ht => huniqV_arr t ht⟩
  -- Step bound for Phase 1
  have hlogV : ly.totRawV.log2 + 1 ≤ (C + 3) * ((n + 2).log2 + 1) := log2_le_of_le_pow_add2 htotV_C
  have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have htotV_le : ly.totRawV ≤ (n + 2) ^ 2 * 4 ^ ly.maxK := by
    calc ly.totRawV ≤ n * n * 2 ^ ly.maxK := htotV_raw
      _ ≤ (n + 2) ^ 2 * 4 ^ ly.maxK := Nat.mul_le_mul hn2 (two_pow_le_four_pow ly.maxK)
  have hlogV3 : ly.totRawV.log2 + 1 ≤ 3 * (C + 1) * ((n + 2).log2 + 1) := by
    have : C + 3 ≤ 3 * (C + 1) := by omega
    calc ly.totRawV.log2 + 1 ≤ (C + 3) * ((n + 2).log2 + 1) := hlogV
      _ ≤ 3 * (C + 1) * ((n + 2).log2 + 1) := Nat.mul_le_mul_right _ this
  have h4k_pos : 1 ≤ (n + 2) ^ 2 * 4 ^ ly.maxK :=
    Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (by positivity))
  have ht2_le : (50 * ly.totRawV + 20) * (ly.totRawV.log2 + 1) ≤
      210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    have h50 : 50 * ly.totRawV + 20 ≤ 70 * ((n + 2) ^ 2 * 4 ^ ly.maxK) := by omega
    calc (50 * ly.totRawV + 20) * (ly.totRawV.log2 + 1)
        ≤ (70 * ((n + 2) ^ 2 * 4 ^ ly.maxK)) * (3 * (C + 1) * ((n + 2).log2 + 1)) :=
          Nat.mul_le_mul h50 hlogV3
      _ = 210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
  have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
  have ht3_le : 15 * ly.totRawV ≤ 15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    calc 15 * ly.totRawV ≤ 15 * ((n + 2) ^ 2 * 4 ^ ly.maxK) := Nat.mul_le_mul_left 15 htotV_le
      _ ≤ 15 * ((C + 1) * ((n + 2).log2 + 1)) * ((n + 2) ^ 2 * 4 ^ ly.maxK) := by
          have : 15 ≤ 15 * ((C + 1) * ((n + 2).log2 + 1)) := Nat.le_mul_of_pos_right 15 hC1L
          exact Nat.mul_le_mul_right _ this
      _ = 15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
  have hsum_coeff : 300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
      210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
      15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK ≤
      800 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    have : 300 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
        525 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
    have : 800 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
        800 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
    omega
  omega

/-! ### Section 4.4: Phase 2 (`phase2Stmt`) -/

lemma liftV_card_le_totRawV {n : ℕ} (F : Fin n → Fin n → Option (List ℕ)) :
    (liftV n F).card ≤ (mkLayout n F).totRawV := by
  have h1 : (liftV n F).card ≤ ∑ i : Fin n, ∑ j : Fin n,
      (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card := by
    unfold liftV
    refine le_trans Finset.card_biUnion_le ?_
    exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
  have h2 : ∀ i : Fin n, (∑ j : Fin n,
      (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card) ≤
      rowRawV n F i n := by
    intro i
    have hsum_eq : rowRawV n F i n = ∑ j : Fin n, cellRawV (F i j) := by
      unfold rowRawV foldSum
      rw [List.take_of_length_le (by simp), ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro t ht1 ht2; simp
    rw [hsum_eq]
    apply Finset.sum_le_sum
    intro j _
    cases h : F i j with
    | none => simp [cellRawV]
    | some L =>
      simp only [cellRawV]
      calc (L.toFinset.powerset.image (fun A => (i, A))).card
          ≤ L.toFinset.powerset.card := Finset.card_image_le
        _ = 2 ^ L.toFinset.card := Finset.card_powerset _
        _ ≤ 2 ^ L.length := Nat.pow_le_pow_right (by omega) (List.toFinset_card_le L)
  have h3 : (∑ i : Fin n, rowRawV n F i n) = (mkLayout n F).totRawV := by
    unfold mkLayout matRawV foldSum
    rw [List.take_of_length_le (by simp), ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro t ht1 ht2; simp
  calc (liftV n F).card
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          (match F i j with | none => ∅ | some L => L.toFinset.powerset.image (fun A => (i, A))).card := h1
    _ ≤ ∑ i : Fin n, rowRawV n F i n := Finset.sum_le_sum (fun i _ => h2 i)
    _ = (mkLayout n F).totRawV := h3

def phase2OneLblStmt (vReg dstBaseReg : ℕ) : Stmt :=
  stmts [
    sMul R_UKEY R_CODE R_N,
    sAdd R_UKEY R_UKEY vReg,
    sMul R_UKEY R_UKEY R_TWO,
    sAdd R_UKEY R_UKEY R_PAR,
    bsearchStmt,
    sAdd R_TMP R_TMP R_TMP,
    sAdd R_TMP R_TMP R_PAR,
    sAdd R_S0 dstBaseReg R_MASK,
    sStore R_S0 R_TMP
  ]

def phase2LblsStmt : Stmt :=
  stmts [
    sConst R_MASK 0,
    whileInc R_MASK R_TWOK R_ONE (stmts [
      computeMaskStmt,
      phase2OneLblStmt R_I R_LBLI_BASE,
      phase2OneLblStmt R_J R_LBLJ_BASE
    ])
  ]

def phase2EmitStmt : Stmt :=
  stmts [
    sConst R_MASK 0,
    whileInc R_MASK R_TWOK R_ONE (stmts [
      sAdd R_S0 R_LBLI_BASE R_MASK,
      sLoad R_U R_S0,
      sConst R_MASKB 0,
      whileInc R_MASKB R_TWOK R_ONE (stmts [
        sAdd R_S0 R_LBLJ_BASE R_MASKB,
        sLoad R_V R_S0,
        .ifLT R_U R_V (stmts [
          sMul R_TMP R_U R_EDGE_B,
          sAdd R_TMP R_TMP R_V,
          sAdd R_S0 R_RAWE_BASE R_WPOS,
          sStore R_S0 R_TMP,
          sAdd R_WPOS R_WPOS R_ONE
        ]) .nop
      ])
    ])
  ]

def phase2CellStmt : Stmt :=
  stmts [
    sLoad R_LEN1 R_PTR,
    sAdd R_PTR R_PTR R_ONE,
    .ifLT R_ZERO R_LEN1 (stmts [
      sSub R_K R_LEN1 R_ONE,
      sortBufStmt,
      sAdd R_PTR R_PTR R_K,
      precompValMulStmt,
      pow2Stmt R_K R_TWOK,
      phase2LblsStmt,
      phase2EmitStmt
    ]) .nop
  ]

def phase2ScanStmt : Stmt :=
  stmts [
    sConst R_PTR 1,
    sConst R_WPOS 0,
    sConst R_I 0,
    whileInc R_I R_N R_ONE (stmts [
      sConst R_J 0,
      whileInc R_J R_N R_ONE phase2CellStmt
    ])
  ]

def phase2Stmt : Stmt :=
  stmts [
    phase2ScanStmt,
    sAdd R_NUM_RAWE R_WPOS R_ZERO,
    mergeSortStmt R_RAWE_BASE R_TMPE_BASE R_NUM_RAWE,
    dedupStmt R_RAWE_BASE R_UNIQE_BASE R_NUM_RAWE R_NUM_E
  ]

lemma eval_phase2OneLblStmt {M n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {vReg dstBaseReg dstBase uniqVBase m : ℕ} {v : Fin n} {A : Finset ℕ} {st : State}
    (hvReg : vReg < 41) (hdstReg : dstBaseReg < 41)
    (hzero : st.reg R_ZERO = 0) (hone : st.reg R_ONE = 1) (htwo : st.reg R_TWO = 2)
    (hn : st.reg R_N = n) (hnumV : st.reg R_NUM_V = (liftV n F).card)
    (huniqB : st.reg R_UNIQV_BASE = uniqVBase)
    (hv : st.reg vReg = v.val) (hdst : st.reg dstBaseReg = dstBase)
    (hmask : st.reg R_MASK = m)
    (hcode : st.reg R_CODE = encList (A.sort (· ≤ ·)))
    (hpar : st.reg R_PAR = A.card % 2)
    (hAv : (v, A) ∈ liftV n F)
    (huniqV : ∀ t (ht : t < (liftV n F).card),
      st.mem (uniqVBase + t) = (uniqVList n F)[t]'(by rw [uniqVList_length]; exact ht))
    (hvK_lt : vKey n (v, A) < M)
    (h2numV_M : 2 * (liftV n F).card < M)
    (huniqM : uniqVBase + (liftV n F).card < M)
    (hdstM : dstBase + m < M) :
    ∃ st' t, Eval M (phase2OneLblStmt vReg dstBaseReg) st st' t ∧
      t ≤ 12 * ((liftV n F).card.log2 + 1) + 20 ∧
      (∀ r < 41, st'.reg r = st.reg r) ∧
      (∀ a, st'.mem a = if a = dstBase + m then liftLbl n F (v, A) else st.mem a) := by
  have hmem_u : vKey n (v, A) ∈ uniqVList n F := by
    unfold uniqVList; rw [Finset.mem_sort]; exact Finset.mem_image.mpr ⟨(v, A), hAv, rfl⟩
  set idx := (uniqVList n F).idxOf (vKey n (v, A))
  have hidx_lt : idx < (liftV n F).card := by
    rw [← uniqVList_length]; exact List.idxOf_lt_length_iff.mpr hmem_u
  have hidx_val : (uniqVList n F)[idx]'(by rw [uniqVList_length]; exact hidx_lt) = vKey n (v, A) :=
    List.getElem_idxOf (by rw [uniqVList_length]; exact hidx_lt)
  have h1 := Eval.binop (M := M) .mul R_UKEY R_CODE R_N st
  set s1 : State := { st with reg := Function.update st.reg R_UKEY (wordOp M .mul (st.reg R_CODE) (st.reg R_N)) }
  have hs1_uk : s1.reg R_UKEY = encList (A.sort (· ≤ ·)) * n := by
    simp only [s1, Function.update_self, wordOp, hcode, hn]
    exact Nat.mod_eq_of_lt (by dsimp only [vKey] at hvK_lt; omega)
  have h2 := Eval.binop (M := M) .add R_UKEY R_UKEY vReg s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_UKEY (wordOp M .add (s1.reg R_UKEY) (s1.reg vReg)) }
  have hs2_uk : s2.reg R_UKEY = encList (A.sort (· ≤ ·)) * n + v.val := by
    have hv1 : s1.reg vReg = v.val := by
      simp [s1, Function.update_of_ne (show vReg ≠ R_UKEY by dsimp only [R_UKEY]; omega), hv]
    simp only [s2, Function.update_self, wordOp, hs1_uk, hv1]
    exact Nat.mod_eq_of_lt (by dsimp only [vKey] at hvK_lt; omega)
  have h3 := Eval.binop (M := M) .mul R_UKEY R_UKEY R_TWO s2
  set s3 : State := { s2 with reg := Function.update s2.reg R_UKEY (wordOp M .mul (s2.reg R_UKEY) (s2.reg R_TWO)) }
  have hs3_uk : s3.reg R_UKEY = (encList (A.sort (· ≤ ·)) * n + v.val) * 2 := by
    have h22 : s2.reg R_TWO = 2 := by simp [s2, s1, htwo]
    simp only [s3, Function.update_self, wordOp, hs2_uk, h22]
    exact Nat.mod_eq_of_lt (by dsimp only [vKey] at hvK_lt; omega)
  have h4 := Eval.binop (M := M) .add R_UKEY R_UKEY R_PAR s3
  set s4 : State := { s3 with reg := Function.update s3.reg R_UKEY (wordOp M .add (s3.reg R_UKEY) (s3.reg R_PAR)) }
  have hs4_uk : s4.reg R_UKEY = vKey n (v, A) := by
    have hp3 : s3.reg R_PAR = A.card % 2 := by simp [s3, s2, s1, hpar]
    simp only [s4, Function.update_self, wordOp, hs3_uk, hp3]
    exact Nat.mod_eq_of_lt hvK_lt
  have hs4_reg41 : ∀ r < 41, s4.reg r = st.reg r := fun r hr => by
    simp [s4, s3, s2, s1, Function.update_of_ne (show r ≠ R_UKEY by dsimp only [R_UKEY]; omega)]
  obtain ⟨s5, t5, h5, ht5, hs5_mem, hs5_reg, hs5_tmp⟩ :=
    eval_bsearchStmt (M := M) (uniqVBase := uniqVBase) (numV := (liftV n F).card)
      (key := vKey n (v, A)) (idx := idx) (U := uniqVList n F) (st := s4)
      (by rw [hs4_reg41 R_ZERO (by decide), hzero])
      (by rw [hs4_reg41 R_ONE (by decide), hone])
      (by rw [hs4_reg41 R_TWO (by decide), htwo])
      (by rw [hs4_reg41 R_NUM_V (by decide), hnumV])
      (by rw [hs4_reg41 R_UNIQV_BASE (by decide), huniqB])
      hs4_uk (uniqVList_length n F) (finset_sort_pairwise_lt _)
      (fun t ht => by simp only [s4, s3, s2, s1]; exact huniqV t ht)
      hidx_lt hidx_val h2numV_M huniqM
  have h6 := Eval.binop (M := M) .add R_TMP R_TMP R_TMP s5
  set s6 : State := { s5 with reg := Function.update s5.reg R_TMP (wordOp M .add (s5.reg R_TMP) (s5.reg R_TMP)) }
  have hs6_tmp : s6.reg R_TMP = 2 * idx := by
    simp only [s6, Function.update_self, wordOp, hs5_tmp]
    rw [show idx + idx = 2 * idx by omega, Nat.mod_eq_of_lt (by omega)]
  have h7 := Eval.binop (M := M) .add R_TMP R_TMP R_PAR s6
  set s7 : State := { s6 with reg := Function.update s6.reg R_TMP (wordOp M .add (s6.reg R_TMP) (s6.reg R_PAR)) }
  have hs7_tmp : s7.reg R_TMP = liftLbl n F (v, A) := by
    have hp6 : s6.reg R_PAR = A.card % 2 := by
      simp [s6, hs5_reg R_PAR (by decide), hs4_reg41 R_PAR (by decide), hpar]
    simp only [s7, Function.update_self, wordOp, hs6_tmp, hp6]
    exact Nat.mod_eq_of_lt (by omega)
  have h8 := Eval.binop (M := M) .add R_S0 dstBaseReg R_MASK s7
  set s8 : State := { s7 with reg := Function.update s7.reg R_S0 (wordOp M .add (s7.reg dstBaseReg) (s7.reg R_MASK)) }
  have hs8_s0 : s8.reg R_S0 = dstBase + m := by
    have hdb : s7.reg dstBaseReg = dstBase := by
      simp [s7, s6, Function.update_of_ne (show dstBaseReg ≠ R_TMP by dsimp only [R_TMP]; omega),
        hs5_reg dstBaseReg (by omega), hs4_reg41 dstBaseReg hdstReg, hdst]
    have hmk : s7.reg R_MASK = m := by
      simp [s7, s6, hs5_reg R_MASK (by decide), hs4_reg41 R_MASK (by decide), hmask]
    simp only [s8, Function.update_self, wordOp, hdb, hmk]
    exact Nat.mod_eq_of_lt hdstM
  have h9 := Eval.store (M := M) R_S0 R_TMP s8
  set s9 : State := { s8 with mem := Function.update s8.mem (s8.reg R_S0) (s8.reg R_TMP) }
  refine ⟨s9, 1 + (1 + (1 + (1 + (t5 + (1 + (1 + (1 + 1))))))),
    Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5
      (Eval.seq h6 (Eval.seq h7 (Eval.seq h8 h9))))))),
    by omega,
    fun r hr => by
      simp [s9, s8, s7, s6,
        Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega),
        Function.update_of_ne (show r ≠ R_TMP by dsimp only [R_TMP]; omega),
        hs5_reg r (by omega), hs4_reg41 r hr],
    fun a => by
      have h8tmp : s8.reg R_TMP = liftLbl n F (v, A) := by simp [s8, hs7_tmp]
      simp only [s9, hs8_s0, h8tmp]
      by_cases ha : a = dstBase + m
      · simp [ha]
      · simp [ha, Function.update_of_ne ha, s8, s7, s6, hs5_mem, s4, s3, s2, s1]⟩

lemma eval_phase2LblsStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {i j : Fin n} {L : List ℕ} (hFij : F i j = some L) {st : State}
    (hly : HasLayoutRegs (mkLayout n F) n st)
    (hnumV : st.reg R_NUM_V = (liftV n F).card)
    (hi : st.reg R_I = i.val) (hj : st.reg R_J = j.val)
    (hk : st.reg R_K = L.length) (htwok : st.reg R_TWOK = 2 ^ L.length)
    (hvm : ∀ t (ht : t < L.length),
      st.mem ((mkLayout n F).valBase + t) =
        (encElem ((L.toFinset.sort (· ≤ ·))[t]'(by
          rw [Finset.length_sort, List.toFinset_card_of_nodup (hF i j L hFij).1]; exact ht))).1 ∧
      st.mem ((mkLayout n F).mulBase + t) =
        (encElem ((L.toFinset.sort (· ≤ ·))[t]'(by
          rw [Finset.length_sort, List.toFinset_card_of_nodup (hF i j L hFij).1]; exact ht))).2)
    (huniqV : ∀ t (ht : t < (uniqVList n F).length),
      st.mem ((mkLayout n F).uniqVBase + t) = (uniqVList n F)[t]) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase2LblsStmt st st' t ∧
      t ≤ 150 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length + 10 ∧
      (∀ r < 39, r ≠ R_MASK → st'.reg r = st.reg r) ∧
      (∀ a, a < ly.lblIBase ∨ ly.lblJBase + ly.max2K ≤ a → st'.mem a = st.mem a) ∧
      (∀ m < 2 ^ L.length,
        st'.mem (ly.lblIBase + m) = liftLbl n F (i, (maskSublist (L.toFinset.sort (· ≤ ·)) m).toFinset) ∧
        st'.mem (ly.lblJBase + m) = liftLbl n F (j, (maskSublist (L.toFinset.sort (· ≤ ·)) m).toFinset)) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  obtain ⟨hnd, h2, hprod⟩ := hF i j L hFij
  set S := L.toFinset.sort (· ≤ ·)
  have hSlen : S.length = L.length := by rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
  have hSpw : S.Pairwise (· < ·) := finset_sort_pairwise_lt L.toFinset
  have hS2 : ∀ g ∈ S, 2 ≤ g := fun g hg => h2 g (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hg))
  have hSprod : S.prod = L.prod := by
    have hndS : S.Nodup := Finset.sort_nodup L.toFinset (· ≤ ·)
    have htfS : S.toFinset = L.toFinset := by ext x; simp [S]
    have h1 := List.prod_toFinset (f := id) hndS
    have h2' := List.prod_toFinset (f := id) hnd
    rw [htfS] at h1; simpa using h1.symm.trans h2'
  have ⟨_, _, _, _, _, _, htotV_C, _, houtM, hprod6, hvKeyM, hedgeB, _⟩ := layout_bounds hF
  change ly.totRawV ≤ (n + 2) ^ (C + 2) at htotV_C
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hcardV_le : (liftV n F).card ≤ ly.totRawV := liftV_card_le_totRawV F
  have hSprod6 : S.prod ^ 6 < M := by rw [hSprod]; exact hprod6 i j L hFij
  have hk_le : L.length ≤ ly.maxK := by
    have := cellK_le_matMaxK F i j; simp [cellK, hFij] at this; exact this
  have h2k_le : 2 ^ L.length ≤ ly.max2K := by
    have := cellRawV_le_matMax2K F i j; simp [cellRawV, hFij] at this; exact this
  have hly_ord : ly.valBase + ly.maxK = ly.mulBase ∧ ly.mulBase + ly.maxK = ly.lblIBase ∧
      ly.lblIBase + ly.max2K = ly.lblJBase ∧ ly.lblJBase + ly.max2K = ly.rawVBase ∧
      ly.rawVBase ≤ ly.uniqVBase ∧ ly.uniqVBase + ly.totRawV ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hM_big : 100 < M := by omega
  have h2numV_M : 2 * (liftV n F).card < M := by
    have : 2 * (liftV n F).card = edgeBase n F := rfl
    have : edgeBase n F ≤ edgeBase n F * edgeBase n F := Nat.le_mul_self _
    omega
  have hlogV : (liftV n F).card.log2 + 1 ≤ 3 * (C + 1) * ((n + 2).log2 + 1) := by
    have h1 := log2_le_of_le_pow_add2 (le_trans hcardV_le htotV_C)
    have h2 : C + 3 ≤ 3 * (C + 1) := by omega
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have he0 := Eval.const (M := M) R_MASK 0 st
  set st0 : State := { st with reg := Function.update st.reg R_MASK (0 % M) }
  let iterB := 16 * L.length + 24 * ((liftV n F).card.log2 + 1) + 50
  have hloop := eval_whileInc (M := M) (idx := R_MASK) (stop := R_TWOK) (rOne := R_ONE)
    (body := stmts [
      computeMaskStmt,
      phase2OneLblStmt R_I R_LBLI_BASE,
      phase2OneLblStmt R_J R_LBLJ_BASE
    ])
    (Inv := fun m s =>
      (∀ r < 39, r ≠ R_MASK → s.reg r = st.reg r) ∧
      (∀ a, a < ly.lblIBase ∨ ly.lblJBase + ly.max2K ≤ a → s.mem a = st.mem a) ∧
      (∀ t < m,
        s.mem (ly.lblIBase + t) = liftLbl n F (i, (maskSublist S t).toFinset) ∧
        s.mem (ly.lblJBase + t) = liftLbl n F (j, (maskSublist S t).toFinset)))
    (bound := fun _ => iterB)
    (by decide) (by decide)
    (by
      intro m s ⟨hreg, hframe, hdone⟩ hm_reg hone_s hlt _
      have hm_lt : m < 2 ^ L.length := by rw [hreg R_TWOK (by decide) (by decide), htwok] at hlt; exact hlt
      have hvm_s : ∀ t (ht : t < L.length),
          s.mem (ly.valBase + t) = (encElem (S[t]'(by omega))).1 ∧
          s.mem (ly.mulBase + t) = (encElem (S[t]'(by omega))).2 := by
        intro t ht
        rw [hframe (ly.valBase + t) (by left; omega), hframe (ly.mulBase + t) (by left; omega)]
        exact hvm t ht
      have huniq_s : ∀ t (ht : t < (liftV n F).card),
          s.mem (ly.uniqVBase + t) = (uniqVList n F)[t]'(by rw [uniqVList_length]; exact ht) := by
        intro t ht
        rw [hframe (ly.uniqVBase + t) (by right; omega)]
        exact huniqV t (by rw [uniqVList_length]; exact ht)
      obtain ⟨s1, t1, he1, ht1, hs1_mem, hs1_reg, hs1_code, hs1_par⟩ :=
        eval_computeMaskStmt (M := M) (valBase := ly.valBase) (mulBase := ly.mulBase)
          (k := L.length) (mask := m) (S := S) (st := s)
          (by rw [hreg R_ZERO (by decide) (by decide), hly.1]) hone_s
          (by rw [hreg R_TWO (by decide) (by decide), hly.2.2.1])
          (by rw [hreg R_K (by decide) (by decide), hk]) hm_reg
          (by rw [hreg R_VAL_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hreg R_MUL_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          hSlen hS2 hvm_s (by omega) (by omega) (by omega) hSprod6 (by omega)
      set A := (maskSublist S m).toFinset
      have hA_sub : A ⊆ L.toFinset := fun x hx =>
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (maskSublist_toFinset_subset S m hx))
      have hcode_eq : s1.reg R_CODE = encList (A.sort (· ≤ ·)) := by
        rw [hs1_code, maskSublist_eq_sort hSpw m]
      have hpar_eq : s1.reg R_PAR = A.card % 2 := by
        rw [hs1_par, maskSublist_length_eq_card hSpw m]
      have hAvi : (i, A) ∈ liftV n F := mem_liftV.mpr ⟨j, L, hFij, hA_sub⟩
      have hAvj : (j, A) ∈ liftV n F := mem_liftV.mpr ⟨i, L, by rw [hsym]; exact hFij, hA_sub⟩
      obtain ⟨s2, t2, he2, ht2, hs2_reg, hs2_mem⟩ :=
        eval_phase2OneLblStmt (M := M) (F := F) (vReg := R_I) (dstBaseReg := R_LBLI_BASE)
          (dstBase := ly.lblIBase) (uniqVBase := ly.uniqVBase) (m := m) (v := i) (A := A) (st := s1)
          (by decide) (by decide)
          (by rw [hs1_reg R_ZERO (by decide), hreg R_ZERO (by decide) (by decide), hly.1])
          (by rw [hs1_reg R_ONE (by decide), hone_s])
          (by rw [hs1_reg R_TWO (by decide), hreg R_TWO (by decide) (by decide), hly.2.2.1])
          (by rw [hs1_reg R_N (by decide), hreg R_N (by decide) (by decide), hly.2.2.2.2.2.1])
          (by rw [hs1_reg R_NUM_V (by decide), hreg R_NUM_V (by decide) (by decide), hnumV])
          (by rw [hs1_reg R_UNIQV_BASE (by decide), hreg R_UNIQV_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hs1_reg R_I (by decide), hreg R_I (by decide) (by decide), hi])
          (by rw [hs1_reg R_LBLI_BASE (by decide), hreg R_LBLI_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hs1_reg R_MASK (by decide), hm_reg])
          hcode_eq hpar_eq hAvi
          (fun t ht => by rw [hs1_mem]; exact huniq_s t ht)
          (hvKeyM (i, A) hAvi) h2numV_M (by omega) (by omega)
      obtain ⟨s3, t3, he3, ht3, hs3_reg, hs3_mem⟩ :=
        eval_phase2OneLblStmt (M := M) (F := F) (vReg := R_J) (dstBaseReg := R_LBLJ_BASE)
          (dstBase := ly.lblJBase) (uniqVBase := ly.uniqVBase) (m := m) (v := j) (A := A) (st := s2)
          (by decide) (by decide)
          (by rw [hs2_reg R_ZERO (by decide), hs1_reg R_ZERO (by decide), hreg R_ZERO (by decide) (by decide), hly.1])
          (by rw [hs2_reg R_ONE (by decide), hs1_reg R_ONE (by decide), hone_s])
          (by rw [hs2_reg R_TWO (by decide), hs1_reg R_TWO (by decide), hreg R_TWO (by decide) (by decide), hly.2.2.1])
          (by rw [hs2_reg R_N (by decide), hs1_reg R_N (by decide), hreg R_N (by decide) (by decide), hly.2.2.2.2.2.1])
          (by rw [hs2_reg R_NUM_V (by decide), hs1_reg R_NUM_V (by decide), hreg R_NUM_V (by decide) (by decide), hnumV])
          (by rw [hs2_reg R_UNIQV_BASE (by decide), hs1_reg R_UNIQV_BASE (by decide), hreg R_UNIQV_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hs2_reg R_J (by decide), hs1_reg R_J (by decide), hreg R_J (by decide) (by decide), hj])
          (by rw [hs2_reg R_LBLJ_BASE (by decide), hs1_reg R_LBLJ_BASE (by decide), hreg R_LBLJ_BASE (by decide) (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          (by rw [hs2_reg R_MASK (by decide), hs1_reg R_MASK (by decide), hm_reg])
          (by rw [hs2_reg R_CODE (by decide), hcode_eq])
          (by rw [hs2_reg R_PAR (by decide), hpar_eq])
          hAvj
          (fun t ht => by
            rw [hs2_mem (ly.uniqVBase + t)]
            simp [show ly.uniqVBase + t ≠ ly.lblIBase + m by omega, hs1_mem, huniq_s t ht])
          (hvKeyM (j, A) hAvj) h2numV_M (by omega) (by omega)
      refine ⟨s3, t1 + (t2 + t3), Eval.seq he1 (Eval.seq he2 he3),
        by dsimp only [iterB]; omega,
        by rw [hs3_reg R_MASK (by decide), hs2_reg R_MASK (by decide), hs1_reg R_MASK (by decide), hm_reg],
        by rw [hs3_reg R_TWOK (by decide), hs2_reg R_TWOK (by decide), hs1_reg R_TWOK (by decide)],
        by rw [hs3_reg R_ONE (by decide), hs2_reg R_ONE (by decide), hs1_reg R_ONE (by decide), hone_s],
        fun r hr hne => by
          simp only [Function.update_of_ne hne]
          rw [hs3_reg r (by omega), hs2_reg r (by omega), hs1_reg r hr, hreg r hr hne],
        fun a ha => by
          rw [hs3_mem a, hs2_mem a, hs1_mem]
          simp [show a ≠ ly.lblJBase + m by omega, show a ≠ ly.lblIBase + m by omega, hframe a ha],
        fun t ht => by
          rw [hs3_mem (ly.lblIBase + t), hs2_mem (ly.lblIBase + t), hs3_mem (ly.lblJBase + t), hs2_mem (ly.lblJBase + t), hs1_mem]
          by_cases htm : t = m
          · subst htm
            simp [show ly.lblIBase ≠ ly.lblJBase by omega, A]
          · simp [show ly.lblIBase + t ≠ ly.lblJBase + m by omega,
              show ly.lblJBase + t ≠ ly.lblIBase + m by omega,
              htm, hdone t (by omega)]⟩)
    (lo := 0) (hi := 2 ^ L.length) (st := st0) (Nat.zero_le _) (by omega)
    (by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [st0, htwok]) (by simp [st0, hly.2.1])
    ⟨fun r hr hne => by simp [st0, Function.update_of_ne hne],
     fun _ _ => rfl, fun _ ht => by omega⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hframe1, hdone1⟩ := hloop
  refine ⟨st1, 1 + t1, Eval.seq he0 he1, ?_, hreg1, hframe1, hdone1⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1
  have h1 : 2 ^ L.length * (iterB + 3) =
      16 * (L.length * 2 ^ L.length) + 2 ^ L.length * (24 * ((liftV n F).card.log2 + 1) + 53) := by
    dsimp only [iterB]; ring
  have h2 := mul_two_pow_le_four_pow L.length
  have h3 := two_pow_le_four_pow L.length
  have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
  have h4 : 24 * ((liftV n F).card.log2 + 1) + 53 ≤ 125 * ((C + 1) * ((n + 2).log2 + 1)) := by
    have : 24 * (3 * (C + 1) * ((n + 2).log2 + 1)) = 72 * ((C + 1) * ((n + 2).log2 + 1)) := by ring
    omega
  have h5 : 2 ^ L.length * (24 * ((liftV n F).card.log2 + 1) + 53) ≤
      125 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length := by
    calc 2 ^ L.length * (24 * ((liftV n F).card.log2 + 1) + 53)
        ≤ 4 ^ L.length * (125 * ((C + 1) * ((n + 2).log2 + 1))) := Nat.mul_le_mul h3 h4
      _ = 125 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length := by ring
  have h6 : 16 * (L.length * 2 ^ L.length) ≤ 16 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length := by
    calc 16 * (L.length * 2 ^ L.length) ≤ 16 * 4 ^ L.length := Nat.mul_le_mul_left 16 h2
      _ = 16 * 1 * 4 ^ L.length := by ring
      _ ≤ 16 * ((C + 1) * ((n + 2).log2 + 1)) * 4 ^ L.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hC1L)
      _ = 16 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length := by ring
  have h7 : 16 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length +
      125 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length ≤
      150 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length := by
    have : 16 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length +
        125 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length =
        141 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length) := by ring
    have : 150 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length =
        150 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ L.length) := by ring
    omega
  omega

lemma eval_phase2EmitStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {i j : Fin n} {L : List ℕ} (hFij : F i j = some L)
    {wpos : ℕ} {st : State}
    (hly : HasLayoutRegs (mkLayout n F) n st)
    (hedgeB_reg : st.reg R_EDGE_B = edgeBase n F)
    (htwok : st.reg R_TWOK = 2 ^ L.length) (hwpos : st.reg R_WPOS = wpos)
    (hwpos_le : wpos + 2 ^ L.length * 2 ^ L.length ≤ (mkLayout n F).totRawE)
    (hlbls : ∀ m < 2 ^ L.length,
      st.mem ((mkLayout n F).lblIBase + m) = liftLbl n F (i, (maskSublist (L.toFinset.sort (· ≤ ·)) m).toFinset) ∧
      st.mem ((mkLayout n F).lblJBase + m) = liftLbl n F (j, (maskSublist (L.toFinset.sort (· ≤ ·)) m).toFinset)) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase2EmitStmt st st' t ∧
      t ≤ 25 * 4 ^ L.length + 10 ∧
      (∀ r < 36, st'.reg r = st.reg r) ∧
      wpos ≤ st'.reg R_WPOS ∧ st'.reg R_WPOS ≤ wpos + 2 ^ L.length * 2 ^ L.length ∧
      (∀ a, a < ly.rawEBase + wpos ∨ ly.rawEBase + st'.reg R_WPOS ≤ a → st'.mem a = st.mem a) ∧
      (∀ x, (∃ t, wpos ≤ t ∧ t < st'.reg R_WPOS ∧ st'.mem (ly.rawEBase + t) = x) ↔
        ∃ mA < 2 ^ L.length, ∃ mB < 2 ^ L.length,
          liftLbl n F (i, (maskSublist (L.toFinset.sort (· ≤ ·)) mA).toFinset) <
            liftLbl n F (j, (maskSublist (L.toFinset.sort (· ≤ ·)) mB).toFinset) ∧
          liftLbl n F (i, (maskSublist (L.toFinset.sort (· ≤ ·)) mA).toFinset) * edgeBase n F +
            liftLbl n F (j, (maskSublist (L.toFinset.sort (· ≤ ·)) mB).toFinset) = x) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  set S := L.toFinset.sort (· ≤ ·)
  set twok := 2 ^ L.length
  have ⟨_, _, _, _, _, _, _, _, houtM, _, _, hedgeB_M, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have h2k_le : twok ≤ ly.max2K := by
    have := cellRawV_le_matMax2K F i j; simp [cellRawV, hFij] at this; exact this
  have hly_ord : ly.lblIBase + ly.max2K = ly.lblJBase ∧ ly.lblJBase + ly.max2K ≤ ly.rawEBase ∧
      ly.rawEBase + ly.totRawE ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hM_big : 100 < M := by omega
  have hlbl_lt_B : ∀ m < twok,
      liftLbl n F (i, (maskSublist S m).toFinset) < edgeBase n F ∧
      liftLbl n F (j, (maskSublist S m).toFinset) < edgeBase n F := by
    intro m hm
    have hsub : (maskSublist S m).toFinset ⊆ L.toFinset := fun x hx =>
      (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (maskSublist_toFinset_subset S m hx))
    have hvi : (i, (maskSublist S m).toFinset) ∈ liftV n F := mem_liftV.mpr ⟨j, L, hFij, hsub⟩
    have hvj : (j, (maskSublist S m).toFinset) ∈ liftV n F := mem_liftV.mpr ⟨i, L, by rw [hsym]; exact hFij, hsub⟩
    exact ⟨((liftLbl_spec n F).2 _ hvi).2, ((liftLbl_spec n F).2 _ hvj).2⟩
  have he0 := Eval.const (M := M) R_MASK 0 st
  set st0 : State := { st with reg := Function.update st.reg R_MASK (0 % M) }
  have houter := eval_whileInc (M := M) (idx := R_MASK) (stop := R_TWOK) (rOne := R_ONE)
    (body := stmts [
      sAdd R_S0 R_LBLI_BASE R_MASK,
      sLoad R_U R_S0,
      sConst R_MASKB 0,
      whileInc R_MASKB R_TWOK R_ONE (stmts [
        sAdd R_S0 R_LBLJ_BASE R_MASKB,
        sLoad R_V R_S0,
        .ifLT R_U R_V (stmts [
          sMul R_TMP R_U R_EDGE_B,
          sAdd R_TMP R_TMP R_V,
          sAdd R_S0 R_RAWE_BASE R_WPOS,
          sStore R_S0 R_TMP,
          sAdd R_WPOS R_WPOS R_ONE
        ]) .nop
      ])
    ])
    (Inv := fun mA s =>
      (∀ r < 36, s.reg r = st.reg r) ∧
      wpos ≤ s.reg R_WPOS ∧ s.reg R_WPOS ≤ wpos + mA * twok ∧
      (∀ a, a < ly.rawEBase + wpos ∨ ly.rawEBase + s.reg R_WPOS ≤ a → s.mem a = st.mem a) ∧
      (∀ x, (∃ t, wpos ≤ t ∧ t < s.reg R_WPOS ∧ s.mem (ly.rawEBase + t) = x) ↔
        ∃ a < mA, ∃ b < twok,
          liftLbl n F (i, (maskSublist S a).toFinset) < liftLbl n F (j, (maskSublist S b).toFinset) ∧
          liftLbl n F (i, (maskSublist S a).toFinset) * edgeBase n F +
            liftLbl n F (j, (maskSublist S b).toFinset) = x))
    (bound := fun _ => 1 + (1 + (1 + (2 + twok * (9 + 3)))))
    (by decide) (by decide)
    (by
      intro mA s ⟨hreg, hwlo, hwhi, hframe, hset⟩ hmA hone_s hlt _
      have hmA_lt : mA < twok := by rw [hreg R_TWOK (by decide), htwok] at hlt; exact hlt
      have ha1 := Eval.binop (M := M) .add R_S0 R_LBLI_BASE R_MASK s
      set s1 : State := { s with reg := Function.update s.reg R_S0 (wordOp M .add (s.reg R_LBLI_BASE) (s.reg R_MASK)) }
      have hs1_s0 : s1.reg R_S0 = ly.lblIBase + mA := by
        have hlb : s.reg R_LBLI_BASE = ly.lblIBase := by rw [hreg R_LBLI_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp only [s1, Function.update_self, wordOp, hlb, hmA]
        exact Nat.mod_eq_of_lt (by omega)
      have ha2 := Eval.load (M := M) R_U R_S0 s1
      set s2 : State := { s1 with reg := Function.update s1.reg R_U (s1.mem (s1.reg R_S0)) }
      set uVal := liftLbl n F (i, (maskSublist S mA).toFinset)
      have hs2_u : s2.reg R_U = uVal := by
        simp only [s2, Function.update_self, hs1_s0]
        change s.mem (ly.lblIBase + mA) = uVal
        rw [hframe (ly.lblIBase + mA) (by left; omega)]
        exact (hlbls mA hmA_lt).1
      have ha3 := Eval.const (M := M) R_MASKB 0 s2
      set s3 : State := { s2 with reg := Function.update s2.reg R_MASKB (0 % M) }
      have hinner := eval_whileInc (M := M) (idx := R_MASKB) (stop := R_TWOK) (rOne := R_ONE)
        (body := stmts [
          sAdd R_S0 R_LBLJ_BASE R_MASKB,
          sLoad R_V R_S0,
          .ifLT R_U R_V (stmts [
            sMul R_TMP R_U R_EDGE_B,
            sAdd R_TMP R_TMP R_V,
            sAdd R_S0 R_RAWE_BASE R_WPOS,
            sStore R_S0 R_TMP,
            sAdd R_WPOS R_WPOS R_ONE
          ]) .nop
        ])
        (Inv := fun mB s' =>
          (∀ r < 36, s'.reg r = st.reg r) ∧
          s'.reg R_MASK = mA ∧ s'.reg R_U = uVal ∧
          wpos ≤ s'.reg R_WPOS ∧ s'.reg R_WPOS ≤ wpos + mA * twok + mB ∧
          (∀ a, a < ly.rawEBase + wpos ∨ ly.rawEBase + s'.reg R_WPOS ≤ a → s'.mem a = st.mem a) ∧
          (∀ x, (∃ t, wpos ≤ t ∧ t < s'.reg R_WPOS ∧ s'.mem (ly.rawEBase + t) = x) ↔
            ((∃ a < mA, ∃ b < twok,
                liftLbl n F (i, (maskSublist S a).toFinset) < liftLbl n F (j, (maskSublist S b).toFinset) ∧
                liftLbl n F (i, (maskSublist S a).toFinset) * edgeBase n F +
                  liftLbl n F (j, (maskSublist S b).toFinset) = x) ∨
             (∃ b < mB,
                uVal < liftLbl n F (j, (maskSublist S b).toFinset) ∧
                uVal * edgeBase n F + liftLbl n F (j, (maskSublist S b).toFinset) = x))))
        (bound := fun _ => 9)
        (by decide) (by decide)
        (by
          intro mB s' ⟨hreg', hmA', hu', hwlo', hwhi', hframe', hset'⟩ hmB hone' hlt' _
          have hmB_lt : mB < twok := by rw [hreg' R_TWOK (by decide), htwok] at hlt'; exact hlt'
          have hwhi_tot : s'.reg R_WPOS + 1 ≤ wpos + twok * twok := by
            have h1 : mA * twok + mB + 1 ≤ (mA + 1) * twok := by rw [add_mul, one_mul]; omega
            have h2 : (mA + 1) * twok ≤ twok * twok := Nat.mul_le_mul_right twok (by omega)
            omega
          have hb1 := Eval.binop (M := M) .add R_S0 R_LBLJ_BASE R_MASKB s'
          set t1 : State := { s' with reg := Function.update s'.reg R_S0 (wordOp M .add (s'.reg R_LBLJ_BASE) (s'.reg R_MASKB)) }
          have ht1_s0 : t1.reg R_S0 = ly.lblJBase + mB := by
            have hlb : s'.reg R_LBLJ_BASE = ly.lblJBase := by rw [hreg' R_LBLJ_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            simp only [t1, Function.update_self, wordOp, hlb, hmB]
            exact Nat.mod_eq_of_lt (by omega)
          have hb2 := Eval.load (M := M) R_V R_S0 t1
          set t2 : State := { t1 with reg := Function.update t1.reg R_V (t1.mem (t1.reg R_S0)) }
          set vVal := liftLbl n F (j, (maskSublist S mB).toFinset)
          have ht2_v : t2.reg R_V = vVal := by
            simp only [t2, Function.update_self, ht1_s0]
            change s'.mem (ly.lblJBase + mB) = vVal
            rw [hframe' (ly.lblJBase + mB) (by left; omega)]
            exact (hlbls mB hmB_lt).2
          have ht2_u : t2.reg R_U = uVal := by simp [t2, t1, hu']
          have ht2_reg43 : ∀ r < 43, t2.reg r = s'.reg r := fun r hr => by
            simp [t2, t1,
              Function.update_of_ne (show r ≠ R_V by dsimp only [R_V]; omega),
              Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega)]
          by_cases hcmp : uVal < vVal
          · set wp := s'.reg R_WPOS with hwp_eq
            have hu_lt_B : uVal < edgeBase n F := (hlbl_lt_B mA hmA_lt).1
            have hv_lt_B : vVal < edgeBase n F := (hlbl_lt_B mB hmB_lt).2
            have hcode_lt : uVal * edgeBase n F + vVal < M := by
              have h1 : uVal * edgeBase n F + vVal < (uVal + 1) * edgeBase n F := by rw [add_mul, one_mul]; omega
              have h2 : (uVal + 1) * edgeBase n F ≤ edgeBase n F * edgeBase n F := Nat.mul_le_mul_right _ (by omega)
              omega
            have hc1 := Eval.binop (M := M) .mul R_TMP R_U R_EDGE_B t2
            set t3 : State := { t2 with reg := Function.update t2.reg R_TMP (wordOp M .mul (t2.reg R_U) (t2.reg R_EDGE_B)) }
            have ht3_tmp : t3.reg R_TMP = uVal * edgeBase n F := by
              have hB : t2.reg R_EDGE_B = edgeBase n F := by rw [ht2_reg43 R_EDGE_B (by decide), hreg' R_EDGE_B (by decide), hedgeB_reg]
              simp only [t3, Function.update_self, wordOp, ht2_u, hB]
              exact Nat.mod_eq_of_lt (by omega)
            have hc2 := Eval.binop (M := M) .add R_TMP R_TMP R_V t3
            set t4 : State := { t3 with reg := Function.update t3.reg R_TMP (wordOp M .add (t3.reg R_TMP) (t3.reg R_V)) }
            have ht4_tmp : t4.reg R_TMP = uVal * edgeBase n F + vVal := by
              have hv3 : t3.reg R_V = vVal := by simp [t3, ht2_v]
              simp only [t4, Function.update_self, wordOp, ht3_tmp, hv3]
              exact Nat.mod_eq_of_lt hcode_lt
            have hc3 := Eval.binop (M := M) .add R_S0 R_RAWE_BASE R_WPOS t4
            set t5 : State := { t4 with reg := Function.update t4.reg R_S0 (wordOp M .add (t4.reg R_RAWE_BASE) (t4.reg R_WPOS)) }
            have ht5_s0 : t5.reg R_S0 = ly.rawEBase + wp := by
              have hre : t4.reg R_RAWE_BASE = ly.rawEBase := by
                simp [t4, t3, ht2_reg43 R_RAWE_BASE (by decide), hreg' R_RAWE_BASE (by decide),
                  hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              have hwp4 : t4.reg R_WPOS = wp := by simp [t4, t3, ht2_reg43 R_WPOS (by decide), ← hwp_eq]
              simp only [t5, Function.update_self, wordOp, hre, hwp4]
              exact Nat.mod_eq_of_lt (by omega)
            have hc4 := Eval.store (M := M) R_S0 R_TMP t5
            set t6 : State := { t5 with mem := Function.update t5.mem (t5.reg R_S0) (t5.reg R_TMP) }
            have hc5 := Eval.binop (M := M) .add R_WPOS R_WPOS R_ONE t6
            set t7 : State := { t6 with reg := Function.update t6.reg R_WPOS (wordOp M .add (t6.reg R_WPOS) (t6.reg R_ONE)) }
            have ht7_wp : t7.reg R_WPOS = wp + 1 := by
              have h6wp : t6.reg R_WPOS = wp := by simp [t6, t5, t4, t3, ht2_reg43 R_WPOS (by decide), ← hwp_eq]
              have h6one : t6.reg R_ONE = 1 := by simp [t6, t5, t4, t3, ht2_reg43 R_ONE (by decide), hone']
              simp only [t7, Function.update_self, wordOp, h6wp, h6one]
              exact Nat.mod_eq_of_lt (by omega)
            have ht7_reg43 : ∀ r < 43, r ≠ R_WPOS → t7.reg r = s'.reg r := fun r hr hne => by
              simp [t7, t6, t5, t4, t3,
                Function.update_of_ne hne,
                Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega),
                Function.update_of_ne (show r ≠ R_TMP by dsimp only [R_TMP]; omega),
                ht2_reg43 r hr]
            have ht7_mem : ∀ a, t7.mem a = if a = ly.rawEBase + wp then uVal * edgeBase n F + vVal else s'.mem a := by
              intro a
              have h5tmp : t5.reg R_TMP = uVal * edgeBase n F + vVal := by simp [t5, ht4_tmp]
              simp only [t7, t6, ht5_s0, h5tmp]
              simp only [t5, t4, t3, t2, t1]
              by_cases ha : a = ly.rawEBase + wp
              · simp [ha]
              · simp [ha, Function.update_of_ne ha]
            refine ⟨t7, 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))),
              Eval.seq hb1 (Eval.seq hb2 (Eval.ifLT_true (by rw [ht2_u, ht2_v]; exact hcmp)
                (Eval.seq hc1 (Eval.seq hc2 (Eval.seq hc3 (Eval.seq hc4 hc5)))))),
              by omega,
              by rw [ht7_reg43 R_MASKB (by decide) (by decide), hmB],
              by rw [ht7_reg43 R_TWOK (by decide) (by decide)],
              by rw [ht7_reg43 R_ONE (by decide) (by decide), hone'],
              fun r hr => by
                simp only [Function.update_of_ne (show r ≠ R_MASKB by dsimp only [R_MASKB]; omega)]
                rw [ht7_reg43 r (by omega) (by dsimp only [R_WPOS]; omega), hreg' r hr],
              by simp only [Function.update_of_ne (by decide : R_MASK ≠ R_MASKB)]
                 rw [ht7_reg43 R_MASK (by decide) (by decide), hmA'],
              by simp only [Function.update_of_ne (by decide : R_U ≠ R_MASKB)]
                 rw [ht7_reg43 R_U (by decide) (by decide), hu'],
              by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht7_wp]; omega,
              by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht7_wp]; omega,
              fun a ha => by
                simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht7_wp] at ha
                rw [ht7_mem a]; simp [show a ≠ ly.rawEBase + wp by omega, hframe' a (by omega)],
              ?_⟩
            intro x
            simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht7_wp]
            constructor
            · rintro ⟨t, htw, hthi, rfl⟩
              rw [ht7_mem (ly.rawEBase + t)]
              by_cases hteq : t = wp
              · simp only [hteq, ↓reduceIte]
                exact Or.inr ⟨mB, by omega, hcmp, rfl⟩
              · simp only [show ly.rawEBase + t ≠ ly.rawEBase + wp by omega, ↓reduceIte]
                rcases (hset' _).mp ⟨t, htw, by omega, rfl⟩ with hprev | ⟨b, hb, hltb, heqb⟩
                · exact Or.inl hprev
                · exact Or.inr ⟨b, by omega, hltb, heqb⟩
            · rintro (hprev | ⟨b, hb, hltb, rfl⟩)
              · obtain ⟨t, htw, hthi, hteq⟩ := (hset' _).mpr (Or.inl hprev)
                refine ⟨t, htw, by omega, ?_⟩
                rw [ht7_mem]; simp [show t ≠ wp by omega, hteq]
              · by_cases hbeq : b = mB
                · subst hbeq
                  refine ⟨wp, by omega, by omega, ?_⟩
                  rw [ht7_mem]; simp [vVal]
                · obtain ⟨t, htw, hthi, hteq⟩ := (hset' _).mpr (Or.inr ⟨b, by omega, hltb, rfl⟩)
                  refine ⟨t, htw, by omega, ?_⟩
                  rw [ht7_mem]; simp [show t ≠ wp by omega, hteq]
          · refine ⟨t2, 1 + (1 + (1 + 0 + 1)),
              Eval.seq hb1 (Eval.seq hb2 (Eval.ifLT_false (by rw [ht2_u, ht2_v]; exact hcmp) (Eval.nop t2))),
              by omega,
              by rw [ht2_reg43 R_MASKB (by decide), hmB],
              by rw [ht2_reg43 R_TWOK (by decide)],
              by rw [ht2_reg43 R_ONE (by decide), hone'],
              fun r hr => by
                simp only [Function.update_of_ne (show r ≠ R_MASKB by dsimp only [R_MASKB]; omega)]
                rw [ht2_reg43 r (by omega), hreg' r hr],
              by simp only [Function.update_of_ne (by decide : R_MASK ≠ R_MASKB)]
                 rw [ht2_reg43 R_MASK (by decide), hmA'],
              by simp only [Function.update_of_ne (by decide : R_U ≠ R_MASKB), ht2_u],
              by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht2_reg43 R_WPOS (by decide)]; exact hwlo',
              by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht2_reg43 R_WPOS (by decide)]; omega,
              fun a ha => by
                simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht2_reg43 R_WPOS (by decide)] at ha
                exact hframe' a ha,
              ?_⟩
            intro x
            simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB), ht2_reg43 R_WPOS (by decide)]
            change (∃ t, wpos ≤ t ∧ t < s'.reg R_WPOS ∧ s'.mem (ly.rawEBase + t) = x) ↔ _
            rw [hset' x]
            constructor
            · rintro (hprev | ⟨b, hb, hltb, rfl⟩)
              · exact Or.inl hprev
              · exact Or.inr ⟨b, by omega, hltb, rfl⟩
            · rintro (hprev | ⟨b, hb, hltb, rfl⟩)
              · exact Or.inl hprev
              · by_cases hbeq : b = mB
                · subst hbeq; exact absurd hltb hcmp
                · exact Or.inr ⟨b, by omega, hltb, rfl⟩)
        (lo := 0) (hi := twok) (st := s3) (Nat.zero_le _) (by omega)
        (by simp [s3, Nat.mod_eq_of_lt (by omega : 0 < M)])
        (by simp [s3, s2, s1, hreg R_TWOK (by decide), htwok])
        (by simp [s3, s2, s1, hone_s])
        ⟨fun r hr => by
           simp [s3, s2, s1, Function.update_of_ne (show r ≠ R_MASKB by dsimp only [R_MASKB]; omega),
             Function.update_of_ne (show r ≠ R_U by dsimp only [R_U]; omega),
             Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega), hreg r hr],
         by simp [s3, s2, s1, hmA],
         by simp [s3, hs2_u],
         by simp [s3, s2, s1]; exact hwlo,
         by simp [s3, s2, s1]; omega,
         hframe,
         fun x => by
           simp only [s3, s2, s1,
             Function.update_of_ne (by decide : R_WPOS ≠ R_MASKB),
             Function.update_of_ne (by decide : R_WPOS ≠ R_U),
             Function.update_of_ne (by decide : R_WPOS ≠ R_S0)]
           rw [hset x]
           constructor
           · exact Or.inl
           · rintro (h | ⟨b, hb, _⟩)
             · exact h
             · omega⟩
      obtain ⟨sb, tb, heb, htb, _, htwokb, honeb, hregb, hmAb, _, hwlob, hwhib, hframeb, hsetb⟩ := hinner
      refine ⟨sb, 1 + (1 + (1 + tb)), Eval.seq ha1 (Eval.seq ha2 (Eval.seq ha3 heb)), ?_,
        hmAb, by rw [htwokb, hreg R_TWOK (by decide), htwok], honeb,
        fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_MASK by dsimp only [R_MASK]; omega)]
          exact hregb r hr,
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASK)]; exact hwlob,
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASK)]
           have : (mA + 1) * twok = mA * twok + twok := by ring
           omega,
        fun a ha => by
          simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASK)] at ha
          exact hframeb a ha,
        fun x => by
          simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_MASK)]
          change (∃ t, wpos ≤ t ∧ t < sb.reg R_WPOS ∧ sb.mem (ly.rawEBase + t) = x) ↔ _
          rw [hsetb x]
          constructor
          · rintro (⟨a, ha, b, hb, hltab, rfl⟩ | ⟨b, hb, hltb, rfl⟩)
            · exact ⟨a, by omega, b, hb, hltab, rfl⟩
            · exact ⟨mA, by omega, b, hb, hltb, rfl⟩
          · rintro ⟨a, ha, b, hb, hltab, rfl⟩
            by_cases haeq : a = mA
            · subst haeq; exact Or.inr ⟨b, hb, hltab, rfl⟩
            · exact Or.inl ⟨a, by omega, b, hb, hltab, rfl⟩⟩
      simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at htb
      omega)
    (lo := 0) (hi := twok) (st := st0) (Nat.zero_le _) (by omega)
    (by simp [st0, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by simp [st0, htwok]) (by simp [st0, hly.2.1])
    ⟨fun r hr => by simp [st0, Function.update_of_ne (show r ≠ R_MASK by dsimp only [R_MASK]; omega)],
     by simp [st0, hwpos], by simp [st0, hwpos], fun _ _ => rfl,
     fun x => by
       simp only [st0, Function.update_of_ne (by decide : R_WPOS ≠ R_MASK), hwpos]
       constructor
       · rintro ⟨t, h1, h2, _⟩; omega
       · rintro ⟨a, ha, _⟩; omega⟩
  obtain ⟨st1, t1, he1, ht1, _, _, _, hreg1, hwlo1, hwhi1, hframe1, hset1⟩ := houter
  refine ⟨st1, 1 + t1, Eval.seq he0 he1, ?_, hreg1, hwlo1, hwhi1, hframe1, hset1⟩
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht1
  have h4k : twok * twok = 4 ^ L.length := by rw [← mul_pow]; norm_num
  have h1 : twok * (1 + (1 + (1 + (2 + twok * (9 + 3)))) + 3) = 12 * (twok * twok) + 8 * twok := by ring
  have h2 : twok ≤ 4 ^ L.length := two_pow_le_four_pow L.length
  omega

lemma eval_phase2CellStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {i j : Fin n} {wpos : ℕ} {st : State}
    (hly : HasLayoutRegs (mkLayout n F) n st)
    (hnumV : st.reg R_NUM_V = (liftV n F).card)
    (hedgeB_reg : st.reg R_EDGE_B = edgeBase n F)
    (hi : st.reg R_I = i.val) (hj : st.reg R_J = j.val)
    (hptr : st.reg R_PTR = cellPtr n F i j.val) (hwpos : st.reg R_WPOS = wpos)
    (hwpos_le : wpos + cellRawE (F i j) ≤ (mkLayout n F).totRawE)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0)
    (huniqV : ∀ t (ht : t < (uniqVList n F).length),
      st.mem ((mkLayout n F).uniqVBase + t) = (uniqVList n F)[t]) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase2CellStmt st st' t ∧
      t ≤ 320 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 120 ∧
      (∀ r < 32, st'.reg r = st.reg r) ∧
      st'.reg R_PTR = cellPtr n F i (j.val + 1) ∧
      wpos ≤ st'.reg R_WPOS ∧ st'.reg R_WPOS ≤ wpos + cellRawE (F i j) ∧
      (∀ a, a < ly.bufBase ∨
        (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase + wpos) ∨
        ly.rawEBase + st'.reg R_WPOS ≤ a → st'.mem a = st.mem a) ∧
      (∀ x, (∃ t, wpos ≤ t ∧ t < st'.reg R_WPOS ∧ st'.mem (ly.rawEBase + t) = x) ↔
        ∃ L, F i j = some L ∧ ∃ A ⊆ L.toFinset, ∃ B ⊆ L.toFinset,
          liftLbl n F (i, A) < liftLbl n F (j, B) ∧
          liftLbl n F (i, A) * edgeBase n F + liftLbl n F (j, B) = x) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, _, _, _, _, _, houtM, hprod6, _, _, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hly_ord : ly.encEnd = ly.bufBase ∧ ly.bufBase + ly.maxK = ly.valBase ∧
      ly.valBase + ly.maxK = ly.mulBase ∧ ly.mulBase + ly.maxK = ly.lblIBase ∧
      ly.lblIBase + ly.max2K = ly.lblJBase ∧ ly.lblJBase + ly.max2K ≤ ly.uniqVBase ∧
      ly.uniqVBase + ly.totRawV = ly.rawEBase ∧ ly.rawEBase + ly.totRawE ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hptr_end : cellPtr n F i (j.val + 1) ≤ ly.encEnd := cellPtr_le_encEnd F i j.isLt
  have hptr_step : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + (cellEnc (F i j)).length := by
    simp [cellPtr, rowPrefLen_succ F i j.isLt]; omega
  have hce_pos : 1 ≤ (cellEnc (F i j)).length := by cases F i j <;> simp [cellEnc]
  have h1 := Eval.load (M := M) R_LEN1 R_PTR st
  set s1 : State := { st with reg := Function.update st.reg R_LEN1 (st.mem (st.reg R_PTR)) }
  have h2 := Eval.binop (M := M) .add R_PTR R_PTR R_ONE s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_PTR (wordOp M .add (s1.reg R_PTR) (s1.reg R_ONE)) }
  have hs2_ptr : s2.reg R_PTR = cellPtr n F i j.val + 1 := by
    simp [s2, s1, wordOp, hptr, hly.2.1, Nat.mod_eq_of_lt (by omega : cellPtr n F i j.val + 1 < M)]
  cases hFij : F i j with
  | none =>
    have hs2_len1 : s2.reg R_LEN1 = 0 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr]
      rw [henc (cellPtr n F i j.val) (by omega)]
      exact matEnc_getD_none F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hly.1]
    refine ⟨s2, 1 + (1 + (1 + 0 + 1)),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_false (by rw [hs2_zero, hs2_len1]; omega) (Eval.nop s2))),
      by omega,
      fun r hr => by
        simp [s2, s1, Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
          Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)],
      by rw [hs2_ptr, hptr_step]; simp [cellEnc, hFij],
      by simp [s2, s1, hwpos],
      by simp [s2, s1, hwpos, cellRawE],
      fun _ _ => rfl,
      fun x => by simp [s2, s1, hwpos]; omega⟩
  | some L =>
    obtain ⟨hnd, h2L, hprod⟩ := hF i j L hFij
    set k := L.length
    have hk_le : k ≤ ly.maxK := by
      have := cellK_le_matMaxK F i j; simp [cellK, hFij] at this; exact this
    have h2k_le : 2 ^ k ≤ ly.max2K := by
      have := cellRawV_le_matMax2K F i j; simp [cellRawV, hFij] at this; exact this
    have hptr_eq : cellPtr n F i (j.val + 1) = cellPtr n F i j.val + 1 + k := by
      rw [hptr_step]; simp [cellEnc, hFij, k]; omega
    have hs2_len1 : s2.reg R_LEN1 = k + 1 := by
      simp only [s2, s1, Function.update_of_ne (by decide : R_LEN1 ≠ R_PTR), Function.update_self, hptr]
      rw [henc (cellPtr n F i j.val) (by omega)]
      exact matEnc_getD_some_head F i j hFij
    have hs2_zero : s2.reg R_ZERO = 0 := by simp [s2, s1, hly.1]
    have hs2_one : s2.reg R_ONE = 1 := by simp [s2, s1, hly.2.1]
    have h3 := Eval.binop (M := M) .sub R_K R_LEN1 R_ONE s2
    set s3 : State := { s2 with reg := Function.update s2.reg R_K (wordOp M .sub (s2.reg R_LEN1) (s2.reg R_ONE)) }
    have hs3_k : s3.reg R_K = k := by
      simp only [s3, Function.update_self, wordOp, hs2_len1, hs2_one]
      have : k + 1 + M - 1 = k + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < M)]
    have hs3_reg32 : ∀ r < 32, s3.reg r = st.reg r := fun r hr => by
      simp [s3, s2, s1, Function.update_of_ne (show r ≠ R_K by dsimp only [R_K]; omega),
        Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega),
        Function.update_of_ne (show r ≠ R_LEN1 by dsimp only [R_LEN1]; omega)]
    have hs3_ptr : s3.reg R_PTR = cellPtr n F i j.val + 1 := by simp [s3, hs2_ptr]
    have hs3_src : ∀ t (ht : t < k), s3.mem (cellPtr n F i j.val + 1 + t) = L[t]'(by omega) := by
      intro t ht
      simp only [s3, s2, s1]
      rw [henc (cellPtr n F i j.val + 1 + t) (by omega)]
      exact matEnc_getD_some_elem F i j hFij ht
    obtain ⟨s4, t4, h4, ht4, hs4_reg, hs4_frame, hs4_sort⟩ :=
      eval_sortBufStmt (M := M) (ptr := cellPtr n F i j.val + 1) (bufBase := ly.bufBase)
        (k := k) (L := L) (st := s3)
        (by rw [hs3_reg32 R_ONE (by decide), hly.2.1]) hs3_ptr hs3_k
        (by rw [hs3_reg32 R_BUF_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.1])
        rfl hnd hs3_src (by omega) (by omega) (by omega)
    have h5 := Eval.binop (M := M) .add R_PTR R_PTR R_K s4
    set s5 : State := { s4 with reg := Function.update s4.reg R_PTR (wordOp M .add (s4.reg R_PTR) (s4.reg R_K)) }
    have hs5_ptr : s5.reg R_PTR = cellPtr n F i (j.val + 1) := by
      have h4p : s4.reg R_PTR = cellPtr n F i j.val + 1 := by rw [hs4_reg R_PTR (by decide), hs3_ptr]
      have h4k : s4.reg R_K = k := by rw [hs4_reg R_K (by decide), hs3_k]
      simp only [s5, Function.update_self, wordOp, h4p, h4k, hptr_eq]
      exact Nat.mod_eq_of_lt (by omega)
    set S := L.toFinset.sort (· ≤ ·)
    have hSlen : S.length = k := by rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
    have hS2 : ∀ g ∈ S, 2 ≤ g := fun g hg => h2L g (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hg))
    have hSprod : S.prod = L.prod := by
      have hndS : S.Nodup := Finset.sort_nodup L.toFinset (· ≤ ·)
      have htfS : S.toFinset = L.toFinset := by ext x; simp [S]
      have h1 := List.prod_toFinset (f := id) hndS
      have h2' := List.prod_toFinset (f := id) hnd
      rw [htfS] at h1; simpa using h1.symm.trans h2'
    have hs5_reg50 : ∀ r < 50, r ≠ R_PTR → s5.reg r = s3.reg r := fun r hr hne => by
      simp [s5, Function.update_of_ne hne, hs4_reg r hr]
    obtain ⟨s6, t6, h6, ht6, hs6_reg, hs6_frame, hs6_vm⟩ :=
      eval_precompValMulStmt (M := M) (bufBase := ly.bufBase) (valBase := ly.valBase)
        (mulBase := ly.mulBase) (k := k) (S := S) (st := s5)
        (by rw [hs5_reg50 R_ZERO (by decide) (by decide), hs3_reg32 R_ZERO (by decide), hly.1])
        (by rw [hs5_reg50 R_ONE (by decide) (by decide), hs3_reg32 R_ONE (by decide), hly.2.1])
        (by rw [hs5_reg50 R_TWO (by decide) (by decide), hs3_reg32 R_TWO (by decide), hly.2.2.1])
        (by rw [hs5_reg50 R_FOUR (by decide) (by decide), hs3_reg32 R_FOUR (by decide), hly.2.2.2.2.1])
        (by rw [hs5_reg50 R_K (by decide) (by decide), hs3_k])
        (by rw [hs5_reg50 R_BUF_BASE (by decide) (by decide), hs3_reg32 R_BUF_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.1])
        (by rw [hs5_reg50 R_VAL_BASE (by decide) (by decide), hs3_reg32 R_VAL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (by rw [hs5_reg50 R_MUL_BASE (by decide) (by decide), hs3_reg32 R_MUL_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        hSlen hS2 (fun t ht => by simpa [s5] using hs4_sort t (by omega))
        (by omega) (by omega) (by omega) (by rw [hSprod]; exact hprod6 i j L hFij) (by omega)
    obtain ⟨s7, t7, h7, ht7, hs7_mem, hs7_reg, hs7_twok⟩ :=
      eval_pow2Stmt (M := M) (kReg := R_K) (outReg := R_TWOK) (k := k) (st := s6)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hs6_reg R_ONE (by decide), hs5_reg50 R_ONE (by decide) (by decide), hs3_reg32 R_ONE (by decide), hly.2.1])
        (by rw [hs6_reg R_K (by decide), hs5_reg50 R_K (by decide) (by decide), hs3_k]) (by omega)
    have hs7_ly : HasLayoutRegs ly n s7 :=
      hly.of_reg_eq (fun r hr => by
        rw [hs7_reg r (by dsimp only [R_TWOK]; omega) (by dsimp only [R_S0]; omega),
          hs6_reg r (by omega), hs5_reg50 r (by omega) (by dsimp only [R_PTR]; omega),
          hs3_reg32 r (by omega)])
    have hs7_uniqV : ∀ t (ht : t < (uniqVList n F).length), s7.mem (ly.uniqVBase + t) = (uniqVList n F)[t] := by
      intro t ht
      rw [hs7_mem, hs6_frame (ly.uniqVBase + t) (by right; omega)]
      simp only [s5]
      rw [hs4_frame (ly.uniqVBase + t) (by right; omega)]
      exact huniqV t ht
    obtain ⟨s8, t8, h8, ht8, hs8_reg, hs8_frame, hs8_lbls⟩ :=
      eval_phase2LblsStmt hsym hF hFij hs7_ly
        (by rw [hs7_reg R_NUM_V (by decide) (by decide), hs6_reg R_NUM_V (by decide),
          hs5_reg50 R_NUM_V (by decide) (by decide), hs3_reg32 R_NUM_V (by decide), hnumV])
        (by rw [hs7_reg R_I (by decide) (by decide), hs6_reg R_I (by decide),
          hs5_reg50 R_I (by decide) (by decide), hs3_reg32 R_I (by decide), hi])
        (by rw [hs7_reg R_J (by decide) (by decide), hs6_reg R_J (by decide),
          hs5_reg50 R_J (by decide) (by decide), hs3_reg32 R_J (by decide), hj])
        (by rw [hs7_reg R_K (by decide) (by decide), hs6_reg R_K (by decide),
          hs5_reg50 R_K (by decide) (by decide), hs3_k])
        hs7_twok (fun t ht => by rw [hs7_mem]; exact hs6_vm t ht) hs7_uniqV
    change t8 ≤ 150 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k + 10 at ht8
    change ∀ a, a < ly.lblIBase ∨ ly.lblJBase + ly.max2K ≤ a → s8.mem a = s7.mem a at hs8_frame
    have hs8_ly : HasLayoutRegs ly n s8 :=
      hs7_ly.of_reg_eq (fun r hr => hs8_reg r (by omega) (by dsimp only [R_MASK]; omega))
    obtain ⟨s9, t9, h9, ht9, hs9_reg, hs9_wlo, hs9_whi, hs9_frame, hs9_set⟩ :=
      eval_phase2EmitStmt (wpos := wpos) hsym hF hFij hs8_ly
        (by rw [hs8_reg R_EDGE_B (by decide) (by decide), hs7_reg R_EDGE_B (by decide) (by decide),
          hs6_reg R_EDGE_B (by decide), hs5_reg50 R_EDGE_B (by decide) (by decide),
          hs3_reg32 R_EDGE_B (by decide), hedgeB_reg])
        (by rw [hs8_reg R_TWOK (by decide) (by decide), hs7_twok])
        (by rw [hs8_reg R_WPOS (by decide) (by decide), hs7_reg R_WPOS (by decide) (by decide),
          hs6_reg R_WPOS (by decide), hs5_reg50 R_WPOS (by decide) (by decide)]; simp [s3, s2, s1, hwpos])
        (by simp only [cellRawE, hFij] at hwpos_le; exact hwpos_le)
        hs8_lbls
    change t9 ≤ 25 * 4 ^ k + 10 at ht9
    change ∀ a, a < ly.rawEBase + wpos ∨ ly.rawEBase + s9.reg R_WPOS ≤ a → s9.mem a = s8.mem a at hs9_frame
    change ∀ x, (∃ t, wpos ≤ t ∧ t < s9.reg R_WPOS ∧ s9.mem (ly.rawEBase + t) = x) ↔ _ at hs9_set
    refine ⟨s9, 1 + (1 + (1 + (1 + (t4 + (1 + (t6 + (t7 + (t8 + t9)))))))),
      Eval.seq h1 (Eval.seq h2 (Eval.ifLT_true (by rw [hs2_zero, hs2_len1]; omega)
        (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 (Eval.seq h7 (Eval.seq h8 h9)))))))),
      ?_,
      fun r hr => by
        rw [hs9_reg r (by omega), hs8_reg r (by omega) (by dsimp only [R_MASK]; omega),
          hs7_reg r (by dsimp only [R_TWOK]; omega) (by dsimp only [R_S0]; omega),
          hs6_reg r (by omega), hs5_reg50 r (by omega) (by dsimp only [R_PTR]; omega),
          hs3_reg32 r hr],
      by rw [hs9_reg R_PTR (by decide), hs8_reg R_PTR (by decide) (by decide),
          hs7_reg R_PTR (by decide) (by decide), hs6_reg R_PTR (by decide), hs5_ptr],
      hs9_wlo,
      by simpa [cellRawE, hFij] using hs9_whi,
      fun a ha => by
        rw [hs9_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; left; right] <;> omega),
          hs8_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; right; right] <;> omega),
          hs7_mem,
          hs6_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; right; right] <;> omega)]
        simp only [s5]
        rw [hs4_frame a (by rcases ha with h | ⟨h1, h2⟩ | h <;> [left; right; right] <;> omega)],
      ?_⟩
    · -- Time bound
      have h4k_mono : 4 ^ k ≤ 4 ^ ly.maxK := Nat.pow_le_pow_right (by omega) hk_le
      have hkk : k * k ≤ 4 ^ k := sq_le_four_pow k
      have hsum_le : ∑ t ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD t 2).log2 + 1)) ≤
          k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by
        calc ∑ t ∈ Finset.Ico 0 k, (20 + 8 * ((S.getD t 2).log2 + 1))
            ≤ ∑ _ ∈ Finset.Ico 0 k, (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by
              apply Finset.sum_le_sum
              intro t ht
              have htk : t < k := (Finset.mem_Ico.mp ht).2
              have hget : S.getD t 2 = S[t]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have hg_le : S.getD t 2 ≤ (n + 2) ^ C := by
                rw [hget]
                have hmemS : S[t]'(by omega) ∈ S := List.getElem_mem (by omega)
                have hdvd : S[t]'(by omega) ∣ S.prod := List.dvd_prod hmemS
                have hpos : 0 < S.prod := by
                  rw [hSprod]; exact List.prod_pos (fun g hg => by have := h2L g hg; omega)
                have hleS : S[t]'(by omega) ≤ S.prod := Nat.le_of_dvd hpos hdvd
                rw [hSprod] at hleS
                exact le_trans hleS (le_trans hprod (Nat.pow_le_pow_left (by omega) C))
              have hlog := log2_le_of_le_pow_add2 hg_le
              omega
          _ = k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) := by simp [Finset.sum_const]
      have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
      have hk_le_4k : k ≤ 4 ^ k := le_trans (le_of_lt Nat.lt_two_pow_self) (two_pow_le_four_pow k)
      have hpart1 : 20 * k * k + 4 * k + 25 * 4 ^ k ≤ 49 * 4 ^ k := by
        have : 20 * k * k = 20 * (k * k) := by ring
        omega
      have hpart2 : k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1))) ≤
          28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by
        calc k * (20 + 8 * ((C + 1) * ((n + 2).log2 + 1)))
            ≤ k * (28 * ((C + 1) * ((n + 2).log2 + 1))) := Nat.mul_le_mul_left k (by omega)
          _ ≤ 4 ^ k * (28 * ((C + 1) * ((n + 2).log2 + 1))) := Nat.mul_le_mul_right _ hk_le_4k
          _ = 28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      have hpart3 : 49 * 4 ^ k ≤ 49 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by
        calc 49 * 4 ^ k = 49 * 1 * 4 ^ k := by ring
          _ ≤ 49 * ((C + 1) * ((n + 2).log2 + 1)) * 4 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 49 hC1L)
          _ = 49 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      have hcomb : 28 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k +
          49 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k +
          150 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k =
          227 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k := by ring
      have hpart4 : 227 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ k ≤
          320 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) h4k_mono
      omega
    · -- Exact edge code set emitted by this cell
      intro x
      rw [hs9_set x]
      constructor
      · rintro ⟨mA, _, mB, _, hlt, rfl⟩
        refine ⟨L, rfl, (maskSublist S mA).toFinset, ?_, (maskSublist S mB).toFinset, ?_, hlt, rfl⟩
        · intro g hg; exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (maskSublist_toFinset_subset S mA hg))
        · intro g hg; exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp (maskSublist_toFinset_subset S mB hg))
      · rintro ⟨L', hEq, A, hA, B, hB, hlt, rfl⟩
        injection hEq with hL'; subst hL'
        have hAS : A ⊆ S.toFinset := fun g hg => List.mem_toFinset.mpr ((Finset.mem_sort (· ≤ ·)).mpr (hA hg))
        have hBS : B ⊆ S.toFinset := fun g hg => List.mem_toFinset.mpr ((Finset.mem_sort (· ≤ ·)).mpr (hB hg))
        obtain ⟨mA, hmA, hmA_eq⟩ := exists_mask_of_subset (finset_sort_pairwise_lt L.toFinset) hAS
        obtain ⟨mB, hmB, hmB_eq⟩ := exists_mask_of_subset (finset_sort_pairwise_lt L.toFinset) hBS
        rw [hSlen] at hmA hmB
        change mA < 2 ^ L.length at hmA
        change mB < 2 ^ L.length at hmB
        refine ⟨mA, hmA, mB, hmB, by rw [hmA_eq, hmB_eq]; exact hlt, by rw [hmA_eq, hmB_eq]⟩

lemma eval_phase2ScanStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {st : State} (hly : HasLayoutRegs (mkLayout n F) n st)
    (hnumV : st.reg R_NUM_V = (liftV n F).card)
    (hedgeB_reg : st.reg R_EDGE_B = edgeBase n F)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0)
    (huniqV : ∀ t (ht : t < (uniqVList n F).length),
      st.mem ((mkLayout n F).uniqVBase + t) = (uniqVList n F)[t]) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase2ScanStmt st st' t ∧
      t ≤ 460 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 100 ∧
      HasLayoutRegs ly n st' ∧
      st'.reg R_NUM_V = (liftV n F).card ∧
      st'.reg R_EDGE_B = edgeBase n F ∧
      st'.reg R_WPOS ≤ ly.totRawE ∧
      (∀ a, a < ly.bufBase ∨
        (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase) ∨
        ly.rawEBase + ly.totRawE ≤ a → st'.mem a = st.mem a) ∧
      (∀ x, (∃ t < st'.reg R_WPOS, st'.mem (ly.rawEBase + t) = x) ↔
            x ∈ (liftEFinset n F).image (fun e => e.1 * edgeBase n F + e.2)) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have ⟨_, _, _, _, _, _, _, _, houtM, _, _, _, _⟩ := layout_bounds hF
  change ly.outBase + 2 + 2 * ly.totRawE + 3 * ly.totRawE + 100 < M at houtM
  have hly_ord : ly.encEnd = ly.bufBase ∧ ly.lblJBase + ly.max2K ≤ ly.uniqVBase ∧
      ly.uniqVBase + ly.totRawV = ly.rawEBase ∧ ly.rawEBase + ly.totRawE ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  have hcardV_le : (liftV n F).card ≤ ly.totRawV := liftV_card_le_totRawV F
  have hM_big : 100 < M := by omega
  have hn_lt_M : n < M := by
    have : n < (n + 2) ^ (6 * C + 10) := lt_of_lt_of_le (by omega)
      (Nat.le_self_pow (by omega) (n + 2))
    exact lt_trans this (pow_lt_modulus C n)
  have he1 := Eval.const (M := M) R_PTR 1 st
  set s1 : State := { st with reg := Function.update st.reg R_PTR (1 % M) }
  have he2 := Eval.const (M := M) R_WPOS 0 s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_WPOS (0 % M) }
  have he3 := Eval.const (M := M) R_I 0 s2
  set s3 : State := { s2 with reg := Function.update s2.reg R_I (0 % M) }
  have hs3_ly : HasLayoutRegs ly n s3 := hly.of_reg_eq (fun r hr => by
    simp [s3, s2, s1,
      Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega),
      Function.update_of_ne (show r ≠ R_WPOS by dsimp only [R_WPOS]; omega),
      Function.update_of_ne (show r ≠ R_PTR by dsimp only [R_PTR]; omega)])
  let cellB := 320 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 120
  have houter := eval_whileInc (M := M) (idx := R_I) (stop := R_N) (rOne := R_ONE)
    (body := stmts [sConst R_J 0, whileInc R_J R_N R_ONE phase2CellStmt])
    (Inv := fun i s =>
      HasLayoutRegs ly n s ∧
      s.reg R_NUM_V = (liftV n F).card ∧
      s.reg R_EDGE_B = edgeBase n F ∧
      s.reg R_PTR = matPrefLen n F i ∧
      s.reg R_WPOS ≤ matRawE n F i ∧
      (∀ a, a < ly.bufBase ∨
        (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase) ∨
        ly.rawEBase + ly.totRawE ≤ a → s.mem a = st.mem a) ∧
      (∀ x, (∃ t < s.reg R_WPOS, s.mem (ly.rawEBase + t) = x) ↔
            ∃ i' : Fin n, ∃ j' : Fin n, ∃ L A B, i'.val < i ∧ F i' j' = some L ∧
              A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
              liftLbl n F (i', A) < liftLbl n F (j', B) ∧
              liftLbl n F (i', A) * edgeBase n F + liftLbl n F (j', B) = x))
    (bound := fun _ => 1 + (2 + n * (cellB + 3)))
    (by decide) (by decide)
    (by
      intro i s ⟨hly_s, hnv_s, heb_s, hptr_s, hwp_s, hframe_s, hset_s⟩ hi_reg hone_s hlt _
      have hi : i < n := by rw [hly_s.2.2.2.2.2.1] at hlt; exact hlt
      let fi : Fin n := ⟨i, hi⟩
      have hj0 := Eval.const (M := M) R_J 0 s
      set sa : State := { s with reg := Function.update s.reg R_J (0 % M) }
      have hinner := eval_whileInc (M := M) (idx := R_J) (stop := R_N) (rOne := R_ONE)
        (body := phase2CellStmt)
        (Inv := fun j s' =>
          HasLayoutRegs ly n s' ∧
          s'.reg R_NUM_V = (liftV n F).card ∧
          s'.reg R_EDGE_B = edgeBase n F ∧
          s'.reg R_I = i ∧
          s'.reg R_PTR = cellPtr n F fi j ∧
          s'.reg R_WPOS ≤ matRawE n F i + rowRawE n F fi j ∧
          (∀ a, a < ly.bufBase ∨
            (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase) ∨
            ly.rawEBase + ly.totRawE ≤ a → s'.mem a = st.mem a) ∧
          (∀ x, (∃ t < s'.reg R_WPOS, s'.mem (ly.rawEBase + t) = x) ↔
            ((∃ i' : Fin n, ∃ j' : Fin n, ∃ L A B, i'.val < i ∧ F i' j' = some L ∧
                A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
                liftLbl n F (i', A) < liftLbl n F (j', B) ∧
                liftLbl n F (i', A) * edgeBase n F + liftLbl n F (j', B) = x) ∨
             (∃ j' : Fin n, ∃ L A B, j'.val < j ∧ F fi j' = some L ∧
                A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
                liftLbl n F (fi, A) < liftLbl n F (j', B) ∧
                liftLbl n F (fi, A) * edgeBase n F + liftLbl n F (j', B) = x))))
        (bound := fun _ => cellB)
        (by decide) (by decide)
        (by
          intro j s' ⟨hly', hnv', heb', hi', hptr', hwp', hframe', hset'⟩ hj_reg hone' hlt' _
          have hj : j < n := by rw [hly'.2.2.2.2.2.1] at hlt'; exact hlt'
          let fj : Fin n := ⟨j, hj⟩
          have hwle : s'.reg R_WPOS + cellRawE (F fi fj) ≤ ly.totRawE := by
            have h1 := matRawE_add_rowRawE_le F fi (by omega : j + 1 ≤ n)
            change matRawE n F i + rowRawE n F fi (j + 1) ≤ ly.totRawE at h1
            rw [rowRawE_succ F fi hj] at h1
            change matRawE n F i + (rowRawE n F fi j + cellRawE (F fi fj)) ≤ ly.totRawE at h1
            omega
          have henc' : ∀ a < ly.encEnd, s'.mem a = (matEnc n F).getD a 0 := fun a ha => by
            rw [hframe' a (by left; omega), henc a ha]
          have huniqV' : ∀ t (ht : t < (uniqVList n F).length), s'.mem (ly.uniqVBase + t) = (uniqVList n F)[t] := by
            intro t ht
            have ht' : t < ly.totRawV := by rw [uniqVList_length] at ht; omega
            rw [hframe' (ly.uniqVBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
            exact huniqV t ht
          obtain ⟨s'', t'', he'', ht'', hreg'', hptr'', hwlo'', hwhi'', hframe'', hcell''⟩ :=
            eval_phase2CellStmt (wpos := s'.reg R_WPOS) hsym hF hly' hnv' heb' hi' hj_reg hptr' rfl hwle henc' huniqV'
          change ∀ a, a < ly.bufBase ∨
            (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase + s'.reg R_WPOS) ∨
            ly.rawEBase + s''.reg R_WPOS ≤ a → s''.mem a = s'.mem a at hframe''
          change ∀ x, (∃ t, s'.reg R_WPOS ≤ t ∧ t < s''.reg R_WPOS ∧ s''.mem (ly.rawEBase + t) = x) ↔
            ∃ L, F fi fj = some L ∧ ∃ A ⊆ L.toFinset, ∃ B ⊆ L.toFinset,
              liftLbl n F (fi, A) < liftLbl n F (fj, B) ∧
              liftLbl n F (fi, A) * edgeBase n F + liftLbl n F (fj, B) = x at hcell''
          refine ⟨s'', t'', he'', ht'',
            by rw [hreg'' R_J (by decide), hj_reg],
            by rw [hreg'' R_N (by decide)],
            by rw [hreg'' R_ONE (by decide), hone'],
            hly'.of_reg_eq (fun r hr => by
              simp only [Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega)]
              exact hreg'' r (by omega)),
            by simp only [Function.update_of_ne (by decide : R_NUM_V ≠ R_J)]; rw [hreg'' R_NUM_V (by decide), hnv'],
            by simp only [Function.update_of_ne (by decide : R_EDGE_B ≠ R_J)]; rw [hreg'' R_EDGE_B (by decide), heb'],
            by simp only [Function.update_of_ne (by decide : R_I ≠ R_J)]; rw [hreg'' R_I (by decide), hi'],
            by simp only [Function.update_of_ne (by decide : R_PTR ≠ R_J)]; exact hptr'',
            by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_J)]
               rw [rowRawE_succ F fi hj]
               change s''.reg R_WPOS ≤ matRawE n F i + (rowRawE n F fi j + cellRawE (F fi fj))
               omega,
            fun a ha => by
              have ha' : a < ly.bufBase ∨
                  (ly.lblJBase + ly.max2K ≤ a ∧ a < ly.rawEBase + s'.reg R_WPOS) ∨
                  ly.rawEBase + s''.reg R_WPOS ≤ a := by
                rcases ha with h | ⟨h1, h2⟩ | h
                · exact Or.inl h
                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                · exact Or.inr (Or.inr (by omega))
              rw [hframe'' a ha', hframe' a ha],
            ?_⟩
          intro x
          simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_J)]
          change (∃ t < s''.reg R_WPOS, s''.mem (ly.rawEBase + t) = x) ↔ _
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases hlt_w : t < s'.reg R_WPOS
            · have hsame : s''.mem (ly.rawEBase + t) = s'.mem (ly.rawEBase + t) :=
                hframe'' (ly.rawEBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩))
              rw [hsame]
              rcases (hset' _).mp ⟨t, hlt_w, rfl⟩ with hprev | ⟨j', L, A, B, hj', hF', hA, hB, hltab, hveq⟩
              · exact Or.inl hprev
              · exact Or.inr ⟨j', L, A, B, by omega, hF', hA, hB, hltab, hveq⟩
            · obtain ⟨L, hFij, A, hA, B, hB, hltab, hvx⟩ := (hcell'' _).mp ⟨t, by omega, ht, rfl⟩
              exact Or.inr ⟨fj, L, A, B, by dsimp only [fj]; omega, hFij, hA, hB, hltab, hvx⟩
          · rintro (hprev | ⟨j', L, A, B, hj', hF', hA, hB, hltab, rfl⟩)
            · obtain ⟨t, ht, hteq⟩ := (hset' _).mpr (Or.inl hprev)
              refine ⟨t, by omega, ?_⟩
              rw [hframe'' (ly.rawEBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hteq]
            · by_cases hjeq : j'.val = j
              · have hfj : j' = fj := Fin.ext hjeq
                subst hfj
                obtain ⟨t, _, hthi, hteq⟩ := (hcell'' _).mpr ⟨L, hF', A, hA, B, hB, hltab, rfl⟩
                exact ⟨t, hthi, hteq⟩
              · obtain ⟨t, ht, hteq⟩ := (hset' _).mpr (Or.inr ⟨j', L, A, B, by omega, hF', hA, hB, hltab, rfl⟩)
                refine ⟨t, by omega, ?_⟩
                rw [hframe'' (ly.rawEBase + t) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hteq])
        (lo := 0) (hi := n) (st := sa) (Nat.zero_le n) hn_lt_M
        (by simp [sa, Nat.mod_eq_of_lt (by omega : 0 < M)])
        (by simp [sa, hly_s.2.2.2.2.2.1]) (by simp [sa, hone_s])
        ⟨hly_s.of_reg_eq (fun r hr => by simp [sa, Function.update_of_ne (show r ≠ R_J by dsimp only [R_J]; omega)]),
         by simp [sa, hnv_s], by simp [sa, heb_s],
         by simp [sa, hi_reg],
         by simp [sa, hptr_s, cellPtr, rowPrefLen_zero, fi],
         by simp [sa, rowRawE_zero]; exact hwp_s,
         hframe_s,
         fun x => by
           simp only [sa, Function.update_of_ne (by decide : R_WPOS ≠ R_J)]
           rw [hset_s x]
           constructor
           · exact Or.inl
           · rintro (h | ⟨j', _, _, _, hj', _⟩)
             · exact h
             · omega⟩
      obtain ⟨sb, tb, heb, htb, _, hnb, honeb, hlyb, hnvb, hebb, hib, hptrb, hwpb, hframeb, hsetb⟩ := hinner
      refine ⟨sb, 1 + tb, Eval.seq hj0 heb, ?_, hib,
        by rw [hnb, hly_s.2.2.2.2.2.1], honeb,
        hlyb.of_reg_eq (fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega)]),
        by simp only [Function.update_of_ne (by decide : R_NUM_V ≠ R_I)]; exact hnvb,
        by simp only [Function.update_of_ne (by decide : R_EDGE_B ≠ R_I)]; exact hebb,
        by simp only [Function.update_of_ne (by decide : R_PTR ≠ R_I)]
           rw [hptrb]; simp [cellPtr, fi, matPrefLen_succ F hi, rowPrefLen_end],
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_I)]
           rw [matRawE_succ F hi]; exact hwpb,
        hframeb,
        fun x => by
          simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_I)]
          change (∃ t < sb.reg R_WPOS, sb.mem (ly.rawEBase + t) = x) ↔ _
          rw [hsetb x]
          constructor
          · rintro (⟨i', j', L, A, B, hi', hF', hA, hB, hltab, rfl⟩ | ⟨j', L, A, B, _, hF', hA, hB, hltab, rfl⟩)
            · exact ⟨i', j', L, A, B, by omega, hF', hA, hB, hltab, rfl⟩
            · exact ⟨fi, j', L, A, B, by dsimp only [fi]; omega, hF', hA, hB, hltab, rfl⟩
          · rintro ⟨i', j', L, A, B, hi', hF', hA, hB, hltab, rfl⟩
            by_cases hieq : i'.val = i
            · have hfi : i' = fi := Fin.ext hieq
              subst hfi
              exact Or.inr ⟨j', L, A, B, j'.isLt, hF', hA, hB, hltab, rfl⟩
            · exact Or.inl ⟨i', j', L, A, B, by omega, hF', hA, hB, hltab, rfl⟩⟩
      simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at htb
      omega)
    (lo := 0) (hi := n) (st := s3) (Nat.zero_le n) hn_lt_M
    (by simp [s3, Nat.mod_eq_of_lt (by omega : 0 < M)])
    hs3_ly.2.2.2.2.2.1 hs3_ly.2.1
    ⟨hs3_ly, by simp [s3, s2, s1, hnumV], by simp [s3, s2, s1, hedgeB_reg],
     by simp [s3, s2, s1, matPrefLen_zero, Nat.mod_eq_of_lt (by omega : 1 < M)],
     by simp [s3, s2, matRawE_zero, Nat.mod_eq_of_lt (by omega : 0 < M)],
     fun _ _ => rfl,
     fun x => by
       simp only [s3, s2, Function.update_of_ne (by decide : R_WPOS ≠ R_I), Function.update_self,
         Nat.mod_eq_of_lt (by omega : 0 < M)]
       constructor
       · rintro ⟨t, ht, _⟩; omega
       · rintro ⟨i', _, _, _, _, hi', _⟩; omega⟩
  obtain ⟨s4, t4, h4, ht4, _, _, _, hly4, hnv4, heb4, _, hwp4, hframe4, hset4⟩ := houter
  refine ⟨s4, 1 + (1 + (1 + t4)), Eval.seq he1 (Eval.seq he2 (Eval.seq he3 h4)),
    ?_, hly4, hnv4, heb4, hwp4, hframe4, ?_⟩
  · simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht4
    have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hn1 : n ≤ (n + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega : 2 ≠ 0) (n + 2))
    have h1 : n * (1 + (2 + n * (cellB + 3)) + 3) = (n * n) * (cellB + 3) + 6 * n := by ring
    have h4k_pos : 1 ≤ (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pos_of_ne_zero (by positivity))
    have hcb : cellB + 3 ≤ 450 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by
      dsimp only [cellB]
      have : 320 * (C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          320 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      omega
    have hmul : (n * n) * (cellB + 3) ≤ 450 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      calc (n * n) * (cellB + 3)
          ≤ (n + 2) ^ 2 * (450 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK)) := Nat.mul_le_mul hn2 hcb
        _ = 450 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
    have h6n : 6 * n ≤ 6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      calc 6 * n ≤ 6 * (n + 2) ^ 2 := by omega
        _ ≤ 6 * (n + 2) ^ 2 * ((C + 1) * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := Nat.le_mul_of_pos_right _ h4k_pos
        _ = 6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
    have h460 : 450 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK ≤
        460 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      have : 450 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
          6 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          456 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      have : 460 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
          460 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
      omega
    omega
  · intro x
    rw [hset4 x, Finset.mem_image]
    constructor
    · rintro ⟨i', j', L, A, B, _, hF', hA, hB, hltab, rfl⟩
      exact ⟨(liftLbl n F (i', A), liftLbl n F (j', B)),
        mem_liftEFinset.mpr ⟨hltab, i', j', L, A, B, hF', hA, hB, rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, he, rfl⟩
      obtain ⟨hlt, i', j', L, A, B, hF', hA, hB, rfl, rfl⟩ := mem_liftEFinset.mp he
      exact ⟨i', j', L, A, B, i'.isLt, hF', hA, hB, hlt, rfl⟩

lemma eval_phase2CopyNre {M : ℕ} {ly : Layout} {n numRawE eb : ℕ} {s1 : State}
    (hly1 : HasLayoutRegs ly n s1)
    (heb1 : s1.reg R_EDGE_B = eb)
    (hwp : s1.reg R_WPOS = numRawE)
    (hnumM : numRawE < M) :
    ∃ s2, Eval M (sAdd R_NUM_RAWE R_WPOS R_ZERO) s1 s2 1 ∧
      s2.reg R_NUM_RAWE = numRawE ∧
      HasLayoutRegs ly n s2 ∧
      s2.reg R_EDGE_B = eb ∧
      s2.mem = s1.mem := by
  have h2 := Eval.binop (M := M) .add R_NUM_RAWE R_WPOS R_ZERO s1
  refine ⟨{ s1 with reg := Function.update s1.reg R_NUM_RAWE (wordOp M .add (s1.reg R_WPOS) (s1.reg R_ZERO)) },
    h2, ?_, ?_, ?_, rfl⟩
  · simp only [Function.update_self, wordOp, hly1.1, hwp, Nat.add_zero]
    exact Nat.mod_eq_of_lt hnumM
  · exact hly1.of_reg_eq (fun r hr => by
      simp [Function.update_of_ne (show r ≠ R_NUM_RAWE by dsimp only [R_NUM_RAWE]; omega)])
  · simp [Function.update_of_ne (by decide : R_EDGE_B ≠ R_NUM_RAWE), heb1]

lemma eval_phase2Stmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    {st : State} (hly : HasLayoutRegs (mkLayout n F) n st)
    (hnumV : st.reg R_NUM_V = (liftV n F).card)
    (hedgeB_reg : st.reg R_EDGE_B = edgeBase n F)
    (henc : ∀ a < (mkLayout n F).encEnd, st.mem a = (matEnc n F).getD a 0)
    (huniqV : ∀ t (ht : t < (uniqVList n F).length),
      st.mem ((mkLayout n F).uniqVBase + t) = (uniqVList n F)[t]) :
    let ly := mkLayout n F
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    ∃ st' t, Eval M phase2Stmt st st' t ∧
      t ≤ 1000 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK + 300 ∧
      HasLayoutRegs ly n st' ∧
      st'.reg R_EDGE_B = edgeBase n F ∧
      st'.reg R_NUM_E = (uniqEList n F).length ∧
      (uniqEList n F).length ≤ ly.totRawE ∧
      (∀ a, a < ly.bufBase ∨ ly.outBase ≤ a → st'.mem a = st.mem a) ∧
      (∀ t (ht : t < (uniqEList n F).length), st'.mem (ly.uniqEBase + t) = (uniqEList n F)[t]) := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  have hly_def : mkLayout n F = ly := rfl
  have hM_def : 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1)) = M := rfl
  have ⟨_, _, _, _, htotE_raw, _, _, htotE_C, houtM, _, _, hedgeB_M, _⟩ := layout_bounds hF
  rw [hly_def] at htotE_raw htotE_C houtM
  rw [hM_def] at houtM hedgeB_M
  have hly_ord : ly.bufBase ≤ ly.rawEBase ∧ ly.rawEBase + ly.totRawE = ly.tmpEBase ∧
      ly.tmpEBase + ly.totRawE = ly.uniqEBase ∧ ly.uniqEBase + ly.totRawE = ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  obtain ⟨s1, t1, h1, ht1, hly1, _, heb1, hwp1, hframe1, hset1⟩ :=
    eval_phase2ScanStmt hsym hF hly hnumV hedgeB_reg henc huniqV
  rw [hly_def] at ht1 hly1 hwp1 hframe1 hset1
  rw [hM_def] at h1
  obtain ⟨s2, h2, hs2_nre, hs2_ly, hs2_eb, hs2_mem⟩ :=
    eval_phase2CopyNre hly1 heb1 rfl (by omega : s1.reg R_WPOS < M)
  obtain ⟨s3, t3, h3, ht3, hs3_reg, hs3_frame, hs3_sort, hs3_set⟩ :=
    eval_mergeSortStmt (M := M) (srcBaseReg := R_RAWE_BASE) (tmpBaseReg := R_TMPE_BASE)
      (lenReg := R_NUM_RAWE) (srcBase := ly.rawEBase) (tmpBase := ly.tmpEBase)
      (len := s1.reg R_WPOS) (st := s2)
      (by decide) (by decide) (by decide)
      hs2_ly.1 hs2_ly.2.1
      hs2_ly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hs2_ly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hs2_nre (Or.inl (by omega)) (by omega) (by omega) (by omega)
  have hs3_valM : ∀ i < s1.reg R_WPOS, s3.mem (ly.rawEBase + i) < M := by
    intro i hi
    have hmem_im : s3.mem (ly.rawEBase + i) ∈ (liftEFinset n F).image (fun e => e.1 * edgeBase n F + e.2) := by
      rw [← hset1, ← hs2_mem, ← hs3_set]
      exact ⟨i, hi, rfl⟩
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem_im
    have ⟨h1e, h2e⟩ := liftEFinset_lt_edgeBase hsym he
    have hlt1 : e.1 * edgeBase n F + e.2 < (e.1 + 1) * edgeBase n F := by rw [add_mul, one_mul]; omega
    have hlt2 : (e.1 + 1) * edgeBase n F ≤ edgeBase n F * edgeBase n F := Nat.mul_le_mul_right _ (by omega)
    rw [← heq]; omega
  obtain ⟨s4, t4, h4, ht4, hs4_reg, hs4_frame, hs4_le, hs4_strict, hs4_set⟩ :=
    eval_dedupStmt (M := M) (srcBaseReg := R_RAWE_BASE) (dstBaseReg := R_UNIQE_BASE)
      (lenReg := R_NUM_RAWE) (outLenReg := R_NUM_E) (srcBase := ly.rawEBase)
      (dstBase := ly.uniqEBase) (len := s1.reg R_WPOS) (st := s3)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs3_reg R_ZERO (by decide), hs2_ly.1])
      (by rw [hs3_reg R_ONE (by decide), hs2_ly.2.1])
      (by rw [hs3_reg R_RAWE_BASE (by decide), hs2_ly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (by rw [hs3_reg R_UNIQE_BASE (by decide), hs2_ly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (by rw [hs3_reg R_NUM_RAWE (by decide), hs2_nre])
      (Or.inl (by omega)) (by omega) (by omega) (by omega) hs3_valM hs3_sort
  have hs4_mem_set : ∀ x, (∃ a < s4.reg R_NUM_E, s4.mem (ly.uniqEBase + a) = x) ↔
      x ∈ (liftEFinset n F).image (fun e => e.1 * edgeBase n F + e.2) := by
    intro x
    rw [hs4_set x, hs3_set x, hs2_mem]
    exact hset1 x
  have ⟨hnumE_card, huniqE_arr⟩ := sorted_strict_array_eq_finset_sort hs4_strict hs4_mem_set
  have hnumE_eq : s4.reg R_NUM_E = (uniqEList n F).length := by
    rw [hnumE_card]; unfold uniqEList; rw [Finset.length_sort]
  have hlen_le : (uniqEList n F).length ≤ ly.totRawE := by
    rw [← hnumE_eq]; exact le_trans hs4_le hwp1
  have hs4_ly : HasLayoutRegs ly n s4 :=
    hs2_ly.of_reg_eq (fun r hr => by
      rw [hs4_reg r (by omega) (by dsimp only [R_NUM_E]; omega), hs3_reg r (by omega)])
  have hs4_eb : s4.reg R_EDGE_B = edgeBase n F := by
    rw [hs4_reg R_EDGE_B (by decide) (by decide), hs3_reg R_EDGE_B (by decide), hs2_eb]
  have hs4_fr : ∀ a, a < ly.bufBase ∨ ly.outBase ≤ a → s4.mem a = st.mem a := fun a ha => by
    rw [hs4_frame a (by rcases ha with h | h <;> [left; right] <;> omega),
      hs3_frame a (by rcases ha with h | h <;> [left; right] <;> omega)
        (by rcases ha with h | h <;> [left; right] <;> omega),
      hs2_mem]
    exact hframe1 a (by rcases ha with h | h <;> [left; right] <;> [exact h; exact Or.inr (by omega)])
  refine ⟨s4, t1 + (1 + (t3 + t4)), Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4)), ?_,
    hs4_ly, hs4_eb, hnumE_eq, hlen_le, hs4_fr, fun t ht => huniqE_arr t ht⟩
  have hlogE : (s1.reg R_WPOS).log2 + 1 ≤ (2 * C + 3) * ((n + 2).log2 + 1) :=
    log2_le_of_le_pow_add2 (le_trans hwp1 htotE_C)
  have hlogE3 : (s1.reg R_WPOS).log2 + 1 ≤ 3 * (C + 1) * ((n + 2).log2 + 1) := by
    have : 2 * C + 3 ≤ 3 * (C + 1) := by omega
    exact le_trans hlogE (Nat.mul_le_mul_right _ this)
  have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hnumE_le : s1.reg R_WPOS ≤ (n + 2) ^ 2 * 4 ^ ly.maxK :=
    le_trans hwp1 (le_trans htotE_raw (Nat.mul_le_mul_right _ hn2))
  have h4k_pos : 1 ≤ (n + 2) ^ 2 * 4 ^ ly.maxK :=
    Nat.mul_pos (by rw [sq]; exact Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ (by omega))
  have ht3_le : (50 * s1.reg R_WPOS + 20) * ((s1.reg R_WPOS).log2 + 1) ≤
      210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    have h50 : 50 * s1.reg R_WPOS + 20 ≤ 70 * ((n + 2) ^ 2 * 4 ^ ly.maxK) := by omega
    calc (50 * s1.reg R_WPOS + 20) * ((s1.reg R_WPOS).log2 + 1)
        ≤ (70 * ((n + 2) ^ 2 * 4 ^ ly.maxK)) * (3 * (C + 1) * ((n + 2).log2 + 1)) :=
          Nat.mul_le_mul h50 hlogE3
      _ = 210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
  have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
  have ht4_le : 15 * s1.reg R_WPOS ≤ 15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    calc 15 * s1.reg R_WPOS ≤ 15 * ((n + 2) ^ 2 * 4 ^ ly.maxK) := Nat.mul_le_mul_left 15 hnumE_le
      _ ≤ 15 * ((C + 1) * ((n + 2).log2 + 1)) * ((n + 2) ^ 2 * 4 ^ ly.maxK) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 15 hC1L)
      _ = 15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by ring
  have hsum : 460 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
      210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
      15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK ≤
      1000 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
    have : 460 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        210 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK +
        15 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
        685 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
    have : 1000 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK =
        1000 * ((C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK) := by ring
    omega
  omega

/-! ### Section 4.5: Phase 3 (`phase3Stmt`) -/

lemma flatMap_pair_length (E : List (ℕ × ℕ)) :
    (E.flatMap (fun e => [e.1, e.2])).length = 2 * E.length := by
  induction E with
  | nil => simp
  | cons hd tl ih => simp [ih]; omega

lemma flatMap_pair_getD_even (E : List (ℕ × ℕ)) {t : ℕ} (ht : t < E.length) :
    (E.flatMap (fun e => [e.1, e.2])).getD (2 * t) 0 = E[t].1 := by
  induction E generalizing t with
  | nil => simp at ht
  | cons hd tl ih =>
    cases t with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simp at ht; omega
      have hidx : 2 * (k + 1) = (2 * k) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx, List.getD_cons_succ,
        List.getElem_cons_succ]
      exact ih hk

lemma flatMap_pair_getD_odd (E : List (ℕ × ℕ)) {t : ℕ} (ht : t < E.length) :
    (E.flatMap (fun e => [e.1, e.2])).getD (2 * t + 1) 0 = E[t].2 := by
  induction E generalizing t with
  | nil => simp at ht
  | cons hd tl ih =>
    cases t with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simp at ht; omega
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx, List.getD_cons_succ,
        List.getElem_cons_succ]
      exact ih hk

def phase3Stmt : Stmt :=
  stmts [
    sStore R_OUT_BASE R_N,
    sAdd R_WPOS R_OUT_BASE R_ONE,
    sStore R_WPOS R_NUM_E,
    sAdd R_WPOS R_WPOS R_ONE,
    sConst R_I 0,
    whileInc R_I R_NUM_E R_ONE (stmts [
      sAdd R_S0 R_UNIQE_BASE R_I,
      sLoad R_TMP R_S0,
      sDiv R_U R_TMP R_EDGE_B,
      sRem R_V R_TMP R_EDGE_B,
      sStore R_WPOS R_U,
      sAdd R_WPOS R_WPOS R_ONE,
      sStore R_WPOS R_V,
      sAdd R_WPOS R_WPOS R_ONE
    ]),
    sAdd R_OUT R_OUT_BASE R_ZERO
  ]

lemma eval_phase3Stmt {M n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {st : State} (hly : HasLayoutRegs (mkLayout n F) n st)
    (heb : st.reg R_EDGE_B = edgeBase n F)
    (hnumE : st.reg R_NUM_E = (uniqEList n F).length)
    (hnumE_le : (uniqEList n F).length ≤ (mkLayout n F).totRawE)
    (huniqE : ∀ t (ht : t < (uniqEList n F).length),
      st.mem ((mkLayout n F).uniqEBase + t) = (uniqEList n F)[t])
    (hzero_tail : ∀ a, (mkLayout n F).outBase ≤ a → st.mem a = 0)
    (houtM : (mkLayout n F).outBase + 2 + 2 * (mkLayout n F).totRawE + 3 * (mkLayout n F).totRawE + 100 < M) :
    let ly := mkLayout n F
    let E := lift n F
    let data := n :: E.length :: E.flatMap (fun e => [e.1, e.2])
    ∃ st' t, Eval M phase3Stmt st st' t ∧
      t ≤ 15 * ly.totRawE + 20 ∧
      st'.reg R_OUT = ly.outBase ∧
      ∀ a : ℕ, st'.mem (ly.outBase + a) = data.getD a 0 := by
  dsimp only
  set ly := mkLayout n F
  set numE := (uniqEList n F).length
  have hly_ord : ly.uniqEBase + ly.totRawE = ly.outBase := rfl
  have h1 := Eval.store (M := M) R_OUT_BASE R_N st
  set s1 : State := { st with mem := Function.update st.mem (st.reg R_OUT_BASE) (st.reg R_N) }
  have h2 := Eval.binop (M := M) .add R_WPOS R_OUT_BASE R_ONE s1
  set s2 : State := { s1 with reg := Function.update s1.reg R_WPOS (wordOp M .add (s1.reg R_OUT_BASE) (s1.reg R_ONE)) }
  have hs2_wp : s2.reg R_WPOS = ly.outBase + 1 := by
    simp only [s2, s1, Function.update_self, wordOp, hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hly.2.1]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 := Eval.store (M := M) R_WPOS R_NUM_E s2
  set s3 : State := { s2 with mem := Function.update s2.mem (s2.reg R_WPOS) (s2.reg R_NUM_E) }
  have h4 := Eval.binop (M := M) .add R_WPOS R_WPOS R_ONE s3
  set s4 : State := { s3 with reg := Function.update s3.reg R_WPOS (wordOp M .add (s3.reg R_WPOS) (s3.reg R_ONE)) }
  have hs4_wp : s4.reg R_WPOS = ly.outBase + 2 := by
    have h3one : s3.reg R_ONE = 1 := by simp [s3, s2, s1, hly.2.1]
    have h3wp : s3.reg R_WPOS = ly.outBase + 1 := by simp [s3, hs2_wp]
    simp only [s4, Function.update_self, wordOp, h3wp, h3one]
    exact Nat.mod_eq_of_lt (by omega)
  have h5 := Eval.const (M := M) R_I 0 s4
  set s5 : State := { s4 with reg := Function.update s4.reg R_I (0 % M) }
  have hs5_reg28 : ∀ r < 28, s5.reg r = st.reg r := fun r hr => by
    simp [s5, s4, s3, s2, s1,
      Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega),
      Function.update_of_ne (show r ≠ R_WPOS by dsimp only [R_WPOS]; omega)]
  have hs5_mem : ∀ a, s5.mem a =
      if a = ly.outBase + 1 then numE else if a = ly.outBase then n else st.mem a := by
    intro a
    have h2ne : s2.reg R_NUM_E = numE := by simp [s2, s1, hnumE]
    simp only [s5, s4, s3, hs2_wp, h2ne]
    by_cases ha1 : a = ly.outBase + 1
    · simp [ha1]
    · simp only [ha1, ↓reduceIte, Function.update_of_ne ha1, s2, s1,
        hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hly.2.2.2.2.2.1]
      by_cases ha0 : a = ly.outBase
      · simp [ha0]
      · simp [ha0, Function.update_of_ne ha0]
  have hloop := eval_whileInc (M := M) (idx := R_I) (stop := R_NUM_E) (rOne := R_ONE)
    (body := stmts [
      sAdd R_S0 R_UNIQE_BASE R_I,
      sLoad R_TMP R_S0,
      sDiv R_U R_TMP R_EDGE_B,
      sRem R_V R_TMP R_EDGE_B,
      sStore R_WPOS R_U,
      sAdd R_WPOS R_WPOS R_ONE,
      sStore R_WPOS R_V,
      sAdd R_WPOS R_WPOS R_ONE
    ])
    (Inv := fun t s =>
      (∀ r < 28, s.reg r = st.reg r) ∧
      s.reg R_WPOS = ly.outBase + 2 + 2 * t ∧
      (∀ a, a < ly.outBase ∨ ly.outBase + 2 + 2 * t ≤ a → s.mem a = st.mem a) ∧
      s.mem ly.outBase = n ∧
      s.mem (ly.outBase + 1) = numE ∧
      (∀ k (hk : k < t) (hk' : k < numE),
        s.mem (ly.outBase + 2 + 2 * k) = (uniqEList n F)[k]'hk' / edgeBase n F ∧
        s.mem (ly.outBase + 2 + 2 * k + 1) = (uniqEList n F)[k]'hk' % edgeBase n F))
    (bound := fun _ => 8)
    (by decide) (by decide)
    (by
      intro t s ⟨hreg, hwp, hframe, hmem0, hmem1, hdone⟩ ht_reg hone_s hlt _
      have ht_lt : t < numE := by rw [hreg R_NUM_E (by decide), hnumE] at hlt; exact hlt
      have hb1 := Eval.binop (M := M) .add R_S0 R_UNIQE_BASE R_I s
      set t1 : State := { s with reg := Function.update s.reg R_S0 (wordOp M .add (s.reg R_UNIQE_BASE) (s.reg R_I)) }
      have ht1_s0 : t1.reg R_S0 = ly.uniqEBase + t := by
        have hub : s.reg R_UNIQE_BASE = ly.uniqEBase := by
          rw [hreg R_UNIQE_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp only [t1, Function.update_self, wordOp, hub, ht_reg]
        exact Nat.mod_eq_of_lt (by omega)
      have hb2 := Eval.load (M := M) R_TMP R_S0 t1
      set t2 : State := { t1 with reg := Function.update t1.reg R_TMP (t1.mem (t1.reg R_S0)) }
      have ht2_tmp : t2.reg R_TMP = (uniqEList n F)[t] := by
        simp only [t2, Function.update_self, ht1_s0]
        change s.mem (ly.uniqEBase + t) = (uniqEList n F)[t]
        rw [hframe (ly.uniqEBase + t) (by left; omega)]
        exact huniqE t ht_lt
      have hb3 := Eval.binop (M := M) .div R_U R_TMP R_EDGE_B t2
      set t3 : State := { t2 with reg := Function.update t2.reg R_U (wordOp M .div (t2.reg R_TMP) (t2.reg R_EDGE_B)) }
      have ht3_u : t3.reg R_U = (uniqEList n F)[t] / edgeBase n F := by
        have hB : t2.reg R_EDGE_B = edgeBase n F := by simp [t2, t1, hreg R_EDGE_B (by decide), heb]
        simp only [t3, Function.update_self, wordOp, ht2_tmp, hB]
      have hb4 := Eval.binop (M := M) .rem R_V R_TMP R_EDGE_B t3
      set t4 : State := { t3 with reg := Function.update t3.reg R_V (wordOp M .rem (t3.reg R_TMP) (t3.reg R_EDGE_B)) }
      have ht4_v : t4.reg R_V = (uniqEList n F)[t] % edgeBase n F := by
        have hB : t3.reg R_EDGE_B = edgeBase n F := by simp [t3, t2, t1, hreg R_EDGE_B (by decide), heb]
        have htmp : t3.reg R_TMP = (uniqEList n F)[t] := by simp [t3, ht2_tmp]
        simp only [t4, Function.update_self, wordOp, htmp, hB]
      have hb5 := Eval.store (M := M) R_WPOS R_U t4
      set t5 : State := { t4 with mem := Function.update t4.mem (t4.reg R_WPOS) (t4.reg R_U) }
      have ht4_wp : t4.reg R_WPOS = ly.outBase + 2 + 2 * t := by simp [t4, t3, t2, t1, hwp]
      have hb6 := Eval.binop (M := M) .add R_WPOS R_WPOS R_ONE t5
      set t6 : State := { t5 with reg := Function.update t5.reg R_WPOS (wordOp M .add (t5.reg R_WPOS) (t5.reg R_ONE)) }
      have ht6_wp : t6.reg R_WPOS = ly.outBase + 2 + 2 * t + 1 := by
        have h5one : t5.reg R_ONE = 1 := by simp [t5, t4, t3, t2, t1, hone_s]
        have h5wp : t5.reg R_WPOS = ly.outBase + 2 + 2 * t := by simp [t5, ht4_wp]
        simp only [t6, Function.update_self, wordOp, h5wp, h5one]
        exact Nat.mod_eq_of_lt (by omega)
      have hb7 := Eval.store (M := M) R_WPOS R_V t6
      set t7 : State := { t6 with mem := Function.update t6.mem (t6.reg R_WPOS) (t6.reg R_V) }
      have hb8 := Eval.binop (M := M) .add R_WPOS R_WPOS R_ONE t7
      set t8 : State := { t7 with reg := Function.update t7.reg R_WPOS (wordOp M .add (t7.reg R_WPOS) (t7.reg R_ONE)) }
      have ht8_wp : t8.reg R_WPOS = ly.outBase + 2 + 2 * (t + 1) := by
        have h7one : t7.reg R_ONE = 1 := by simp [t7, t6, t5, t4, t3, t2, t1, hone_s]
        have h7wp : t7.reg R_WPOS = ly.outBase + 2 + 2 * t + 1 := by simp [t7, ht6_wp]
        simp only [t8, Function.update_self, wordOp, h7wp, h7one]
        rw [show ly.outBase + 2 + 2 * t + 1 + 1 = ly.outBase + 2 + 2 * (t + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have ht8_reg31 : ∀ r < 31, t8.reg r = s.reg r := fun r hr => by
        simp [t8, t7, t6, t5, t4, t3, t2, t1,
          Function.update_of_ne (show r ≠ R_WPOS by dsimp only [R_WPOS]; omega),
          Function.update_of_ne (show r ≠ R_V by dsimp only [R_V]; omega),
          Function.update_of_ne (show r ≠ R_U by dsimp only [R_U]; omega),
          Function.update_of_ne (show r ≠ R_TMP by dsimp only [R_TMP]; omega),
          Function.update_of_ne (show r ≠ R_S0 by dsimp only [R_S0]; omega)]
      have ht8_mem : ∀ a, t8.mem a =
          if a = ly.outBase + 2 + 2 * t + 1 then (uniqEList n F)[t] % edgeBase n F
          else if a = ly.outBase + 2 + 2 * t then (uniqEList n F)[t] / edgeBase n F
          else s.mem a := by
        intro a
        have h6v : t6.reg R_V = (uniqEList n F)[t] % edgeBase n F := by simp [t6, t5, ht4_v]
        have h4u : t4.reg R_U = (uniqEList n F)[t] / edgeBase n F := by simp [t4, ht3_u]
        simp only [t8, t7, ht6_wp, h6v]
        by_cases ha1 : a = ly.outBase + 2 + 2 * t + 1
        · simp [ha1]
        · simp only [ha1, ↓reduceIte, Function.update_of_ne ha1, t6, t5, ht4_wp, h4u]
          by_cases ha0 : a = ly.outBase + 2 + 2 * t
          · simp [ha0]
          · simp [ha0, Function.update_of_ne ha0, t4, t3, t2, t1]
      refine ⟨t8, 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))),
        Eval.seq hb1 (Eval.seq hb2 (Eval.seq hb3 (Eval.seq hb4 (Eval.seq hb5 (Eval.seq hb6 (Eval.seq hb7 hb8)))))),
        by omega,
        by rw [ht8_reg31 R_I (by decide), ht_reg],
        by rw [ht8_reg31 R_NUM_E (by decide)],
        by rw [ht8_reg31 R_ONE (by decide), hone_s],
        fun r hr => by
          simp only [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega)]
          rw [ht8_reg31 r (by omega), hreg r hr],
        by simp only [Function.update_of_ne (by decide : R_WPOS ≠ R_I), ht8_wp],
        fun a ha => by
          rw [ht8_mem a]
          simp [show a ≠ ly.outBase + 2 + 2 * t + 1 by omega,
            show a ≠ ly.outBase + 2 + 2 * t by omega, hframe a (by omega)],
        by rw [ht8_mem ly.outBase]; simp [show ly.outBase ≠ ly.outBase + 2 + 2 * t + 1 by omega,
            show ly.outBase ≠ ly.outBase + 2 + 2 * t by omega, hmem0],
        by rw [ht8_mem (ly.outBase + 1)]; simp [show ly.outBase ≠ ly.outBase + 2 + 2 * t by omega,
            show ly.outBase + 1 ≠ ly.outBase + 2 + 2 * t by omega, hmem1],
        fun k hk hk' => by
          rw [ht8_mem (ly.outBase + 2 + 2 * k), ht8_mem (ly.outBase + 2 + 2 * k + 1)]
          by_cases hkt : k = t
          · subst hkt; simp
          · simp [show ly.outBase + 2 + 2 * k ≠ ly.outBase + 2 + 2 * t + 1 by omega,
              show ly.outBase + 2 + 2 * k + 1 ≠ ly.outBase + 2 + 2 * t by omega,
              hkt, hdone k (by omega) hk']⟩)
    (lo := 0) (hi := numE) (st := s5) (Nat.zero_le _) (by omega)
    (by simp [s5, Nat.mod_eq_of_lt (by omega : 0 < M)])
    (by rw [hs5_reg28 R_NUM_E (by decide), hnumE])
    (by rw [hs5_reg28 R_ONE (by decide), hly.2.1])
    ⟨hs5_reg28, by simp [s5, hs4_wp],
     fun a ha => by rw [hs5_mem a]; simp [show a ≠ ly.outBase + 1 by omega, show a ≠ ly.outBase by omega],
     by rw [hs5_mem ly.outBase]; simp,
     by rw [hs5_mem (ly.outBase + 1)]; simp,
     fun k hk _ => by omega⟩
  obtain ⟨s6, t6, h6, ht6, _, _, _, hs6_reg28, _, hs6_frame, hs6_m0, hs6_m1, hs6_done⟩ := hloop
  have h7 := Eval.binop (M := M) .add R_OUT R_OUT_BASE R_ZERO s6
  set s7 : State := { s6 with reg := Function.update s6.reg R_OUT (wordOp M .add (s6.reg R_OUT_BASE) (s6.reg R_ZERO)) }
  have hs7_out : s7.reg R_OUT = ly.outBase := by
    have hob : s6.reg R_OUT_BASE = ly.outBase := by
      rw [hs6_reg28 R_OUT_BASE (by decide), hly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have hz : s6.reg R_ZERO = 0 := by rw [hs6_reg28 R_ZERO (by decide), hly.1]
    simp only [s7, Function.update_self, wordOp, hob, hz, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨s7, 1 + (1 + (1 + (1 + (1 + (t6 + 1))))),
    Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.seq h6 h7))))),
    ?_, hs7_out, ?_⟩
  · simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at ht6
    omega
  · intro a
    simp only [s7]
    have hElen : (lift n F).length = numE := by unfold lift; simp [numE]
    cases a with
    | zero => simpa using hs6_m0
    | succ a1 =>
      cases a1 with
      | zero => simp [hs6_m1, hElen]
      | succ r =>
        simp only [List.getD_cons_succ]
        by_cases hr : r < 2 * numE
        · set k := r / 2
          have hk : k < numE := by omega
          have hkE : k < (lift n F).length := by omega
          have hlift_k : (lift n F)[k]'hkE = ((uniqEList n F)[k] / edgeBase n F, (uniqEList n F)[k] % edgeBase n F) := by
            simp [lift]
          by_cases hpar : r % 2 = 0
          · have hr2 : r = 2 * k := by omega
            have haddr : ly.outBase + (r + 1 + 1) = ly.outBase + 2 + 2 * k := by omega
            rw [haddr, (hs6_done k hk hk).1, hr2, flatMap_pair_getD_even (lift n F) hkE, hlift_k]
          · have hr2 : r = 2 * k + 1 := by omega
            have haddr : ly.outBase + (r + 1 + 1) = ly.outBase + 2 + 2 * k + 1 := by omega
            rw [haddr, (hs6_done k hk hk).2, hr2, flatMap_pair_getD_odd (lift n F) hkE, hlift_k]
        · have hmem : s6.mem (ly.outBase + (r + 1 + 1)) = 0 := by
            rw [hs6_frame (ly.outBase + (r + 1 + 1)) (by right; omega)]
            exact hzero_tail _ (by omega)
          rw [hmem]
          have hlen_fm : ((lift n F).flatMap (fun e => [e.1, e.2])).length ≤ r := by
            rw [flatMap_pair_length, hElen]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_fm]

/-! ## Section 5: Main Program, Exponent Ledger, and Solution to `H2` -/

def mainStmt : Stmt :=
  stmts [phase0Stmt, phase1Stmt, phase2Stmt, phase3Stmt]

def mainProg : List Instr :=
  compile 0 mainStmt ++ [.halt]

lemma succ_le_four_pow (k : ℕ) : k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

lemma log2_succ_sq_le (m : ℕ) : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      cases m with
      | zero => norm_num
      | succ k =>
        have hstep : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
          have : 2 * (k + 3) ^ 2 = (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := by ring
          omega
        calc (k + 3 + 1) ^ 2 = (k + 4) ^ 2 := by ring
          _ ≤ 2 * (k + 3) ^ 2 := hstep
          _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 3) := by rw [pow_succ]; ring

lemma log2_add2_pow100_le (n : ℕ) :
    ((n + 2).log2 + 1) ^ 100 ≤ 4 ^ 50 * (n + 2) ^ 50 := by
  have hsq : ((n + 2).log2 + 1) ^ 2 ≤ 4 * (n + 2) := by
    calc ((n + 2).log2 + 1) ^ 2 ≤ 4 * 2 ^ (n + 2).log2 := log2_succ_sq_le _
      _ ≤ 4 * (n + 2) := Nat.mul_le_mul_left 4 (Nat.log2_self_le (by omega))
  calc ((n + 2).log2 + 1) ^ 100
      = (((n + 2).log2 + 1) ^ 2) ^ 50 := by rw [← pow_mul]
    _ ≤ (4 * (n + 2)) ^ 50 := Nat.pow_le_pow_left hsq 50
    _ = 4 ^ 50 * (n + 2) ^ 50 := mul_pow 4 (n + 2) 50

lemma eval_mainStmt {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hsym : ∀ i j, F i j = F j i)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C) :
    let M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
    let A := (3000 * (C + 1)) ^ 100 * 4 ^ 50 * 4 ^ (100 * (2 * 2 ^ (400 * C + 1)))
    let st0 : State := ⟨fun _ => 0, fun a => (matEnc n F).getD a 0⟩
    let E := lift n F
    let data := n :: E.length :: E.flatMap (fun e => [e.1, e.2])
    ∃ st' t, Eval M mainStmt st0 st' t ∧
      (t + 1) ^ 100 ≤ A * (n + 2) ^ 299 ∧
      st'.reg R_OUT = (mkLayout n F).outBase ∧
      ∀ a : ℕ, st'.mem ((mkLayout n F).outBase + a) = data.getD a 0 := by
  dsimp only
  set ly := mkLayout n F
  set M := 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))
  set st0 : State := ⟨fun _ => 0, fun a => (matEnc n F).getD a 0⟩
  have hly_def : mkLayout n F = ly := rfl
  have hM_def : 2 ^ ((6 * C + 10) * ((n + 2).log2 + 1)) = M := rfl
  have ⟨_, _, _, _, htotE_raw, _, _, _, houtM, _, _, _, hfact_maxK⟩ := layout_bounds hF
  rw [hly_def] at htotE_raw houtM hfact_maxK
  rw [hM_def] at houtM
  have hly_ord : ly.encEnd = ly.bufBase ∧ ly.bufBase ≤ ly.rawEBase ∧ ly.rawEBase ≤ ly.outBase := by
    dsimp only [ly, mkLayout]; omega
  obtain ⟨s1, t0, h0, ht0, hs1_mem, hly1⟩ := eval_phase0Stmt (C := C) hF (st0 := st0) (fun _ => rfl)
  rw [hly_def] at ht0
  rw [hM_def] at h0
  have henc1 : ∀ a < (mkLayout n F).encEnd, s1.mem a = (matEnc n F).getD a 0 := fun a _ => by rw [hs1_mem]
  obtain ⟨s2, t1, h1, ht1, hly2, hnumV2, heb2, hframe2, huniqV2⟩ :=
    eval_phase1Stmt (C := C) hF hly1 henc1
  rw [hly_def] at ht1 hframe2
  rw [hM_def] at h1
  have henc2 : ∀ a < (mkLayout n F).encEnd, s2.mem a = (matEnc n F).getD a 0 := fun a ha => by
    rw [hframe2 a (by left; rw [hly_def] at ha; omega), henc1 a ha]
  obtain ⟨s3, t2, h2, ht2, hly3, heb3, hnumE3, hlen3, hframe3, huniqE3⟩ :=
    eval_phase2Stmt (C := C) hsym hF hly2 hnumV2 heb2 henc2 huniqV2
  rw [hly_def] at ht2 hlen3 hframe3
  rw [hM_def] at h2
  have hzero3 : ∀ a, (mkLayout n F).outBase ≤ a → s3.mem a = 0 := fun a ha => by
    rw [hly_def] at ha
    rw [hframe3 a (by right; exact ha), hframe2 a (by right; omega), hs1_mem]
    have hlen_enc : (matEnc n F).length ≤ a := by
      have : ly.encEnd = (matEnc n F).length := rfl
      omega
    simp [st0, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_enc]
  obtain ⟨s4, t3, h3, ht3, hout4, hmem4⟩ :=
    eval_phase3Stmt (M := M) hly3 heb3 hnumE3 hlen3 huniqE3 hzero3 (by rw [hly_def]; exact houtM)
  rw [hly_def] at ht3
  refine ⟨s4, t0 + (t1 + (t2 + t3)), Eval.seq h0 (Eval.seq h1 (Eval.seq h2 h3)), ?_, hout4, hmem4⟩
  -- Total step bound and 100th-power exponent ledger
  set U := (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK
  have hU_pos : 1 ≤ U := by
    have h1 : 1 ≤ C + 1 := by omega
    have h2 : 1 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    have h3 : 1 ≤ (n + 2).log2 + 1 := by omega
    have h4 : 1 ≤ 4 ^ ly.maxK := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hC1L : 1 ≤ (C + 1) * ((n + 2).log2 + 1) := Nat.mul_pos (by omega) (by omega)
  have ht0_le : 40 * (n + 2) ^ 2 * (ly.maxK + 1) ≤ 40 * U := by
    have hk4 : ly.maxK + 1 ≤ 4 ^ ly.maxK := succ_le_four_pow ly.maxK
    calc 40 * (n + 2) ^ 2 * (ly.maxK + 1)
        ≤ 40 * (n + 2) ^ 2 * 4 ^ ly.maxK := Nat.mul_le_mul_left _ hk4
      _ = 1 * (40 * (n + 2) ^ 2 * 4 ^ ly.maxK) := by ring
      _ ≤ ((C + 1) * ((n + 2).log2 + 1)) * (40 * (n + 2) ^ 2 * 4 ^ ly.maxK) :=
          Nat.mul_le_mul_right _ hC1L
      _ = 40 * U := by dsimp only [U]; ring
  have ht3_le : 15 * ly.totRawE ≤ 15 * U := by
    have hn2 : n * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have he_le : ly.totRawE ≤ (n + 2) ^ 2 * 4 ^ ly.maxK :=
      le_trans htotE_raw (Nat.mul_le_mul_right _ hn2)
    calc 15 * ly.totRawE ≤ 15 * ((n + 2) ^ 2 * 4 ^ ly.maxK) := Nat.mul_le_mul_left 15 he_le
      _ = 1 * (15 * ((n + 2) ^ 2 * 4 ^ ly.maxK)) := by ring
      _ ≤ ((C + 1) * ((n + 2).log2 + 1)) * (15 * ((n + 2) ^ 2 * 4 ^ ly.maxK)) :=
          Nat.mul_le_mul_right _ hC1L
      _ = 15 * U := by dsimp only [U]; ring
  have htot_le : t0 + (t1 + (t2 + t3)) + 1 ≤ 3000 * U := by
    have h1' : 800 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK = 800 * U := by
      dsimp only [U]; ring
    have h2' : 1000 * (C + 1) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK = 1000 * U := by
      dsimp only [U]; ring
    omega
  have h4_100 := four_pow_100_le C ly.maxK n hfact_maxK
  have hlog_100 := log2_add2_pow100_le n
  have hpow : (3000 * U) ^ 100 =
      (3000 * (C + 1)) ^ 100 * (n + 2) ^ 200 * ((n + 2).log2 + 1) ^ 100 * (4 ^ ly.maxK) ^ 100 := by
    have hUeq : 3000 * U = (3000 * (C + 1)) * (n + 2) ^ 2 * ((n + 2).log2 + 1) * 4 ^ ly.maxK := by
      dsimp only [U]; ring
    rw [hUeq, mul_pow, mul_pow, mul_pow, ← pow_mul]
  have hrearr : ∀ a b c : ℕ,
      a * (n + 2) ^ 200 * (b * (n + 2) ^ 50) * (c * (n + 2)) =
      (a * b * c) * (n + 2) ^ 251 := by
    intro a b c
    have hexp : (n + 2) ^ 200 * (n + 2) ^ 50 * (n + 2) = (n + 2) ^ 251 := by
      rw [← pow_add, ← pow_succ]
    have hmul : ∀ x y z : ℕ, a * x * (b * y) * (c * z) = (a * b * c) * (x * y * z) := by
      intro x y z; ring
    rw [hmul, hexp]
  calc (t0 + (t1 + (t2 + t3)) + 1) ^ 100
      ≤ (3000 * U) ^ 100 := Nat.pow_le_pow_left htot_le 100
    _ = (3000 * (C + 1)) ^ 100 * (n + 2) ^ 200 * ((n + 2).log2 + 1) ^ 100 * (4 ^ ly.maxK) ^ 100 := hpow
    _ ≤ (3000 * (C + 1)) ^ 100 * (n + 2) ^ 200 * (4 ^ 50 * (n + 2) ^ 50) *
          (4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog_100) h4_100
    _ = ((3000 * (C + 1)) ^ 100 * 4 ^ 50 * 4 ^ (100 * (2 * 2 ^ (400 * C + 1)))) * (n + 2) ^ 251 :=
        hrearr _ _ _
    _ ≤ ((3000 * (C + 1)) ^ 100 * 4 ^ 50 * 4 ^ (100 * (2 * 2 ^ (400 * C + 1)))) * (n + 2) ^ 299 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end OMA.P_mo_104415_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_104415_R1_H2_R1.H2 := by
  intro C
  refine ⟨OMA.P_mo_104415_R1_H2_R1_H2.lift,
    OMA.P_mo_104415_R1_H2_R1_H2.mainProg,
    6 * C + 10,
    (3000 * (C + 1)) ^ 100 * 4 ^ 50 * 4 ^ (100 * (2 * 2 ^ (400 * C + 1))),
    by omega, ?_⟩
  intro n F ⟨_, hsym, hF⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨hnd, hlt, hiff⟩ := OMA.P_mo_104415_R1_H2_R1_H2.lift_spec n F hsym
    refine ⟨hnd, hlt, OMA.P_mo_104415_R1_H2_R1_H2.liftV n F,
      OMA.P_mo_104415_R1_H2_R1_H2.liftLbl n F,
      fun i A => OMA.P_mo_104415_R1_H2_R1_H2.mem_liftV,
      (OMA.P_mo_104415_R1_H2_R1_H2.liftLbl_spec n F).1,
      (OMA.P_mo_104415_R1_H2_R1_H2.liftLbl_spec n F).2,
      hiff⟩
  · obtain ⟨st', t, hev, ht100, hout, hmem⟩ :=
      OMA.P_mo_104415_R1_H2_R1_H2.eval_mainStmt (C := C) hsym hF
    refine ⟨t + 1, ht100, ?_⟩
    have hrun := OMA.P_mo_104415_R1_H2_R1_H2.eval_program_halt hev
    change (OMA.S_mo_104415.step OMA.P_mo_104415_R1_H2_R1_H2.mainProg
        (2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))))^[t + 1]
        ⟨0, fun _ => 0, fun a => (OMA.P_mo_104415_R1_H2_R1_H2.matEnc n F).getD a 0, false⟩ =
        ⟨OMA.P_mo_104415_R1_H2_R1_H2.mainStmt.len, st'.reg, st'.mem, true⟩ at hrun
    have hres :
        let out := (OMA.S_mo_104415.step OMA.P_mo_104415_R1_H2_R1_H2.mainProg
          (2 ^ ((6 * C + 10) * ((n + 2).log2 + 1))))^[t + 1]
          ⟨0, fun _ => 0, fun a => (OMA.P_mo_104415_R1_H2_R1_H2.matEnc n F).getD a 0, false⟩
        let data := n :: (OMA.P_mo_104415_R1_H2_R1_H2.lift n F).length ::
          (OMA.P_mo_104415_R1_H2_R1_H2.lift n F).flatMap (fun e => [e.1, e.2])
        out.halted = true ∧ ∀ a : ℕ, out.mem (out.reg 0 + a) = data.getD a 0 := by
      dsimp only
      rw [hrun]
      refine ⟨rfl, fun a => ?_⟩
      simpa only [OMA.P_mo_104415_R1_H2_R1_H2.R_OUT, hout] using hmem a
    exact hres
