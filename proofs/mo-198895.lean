import OMAStatements.S_mo_198895
import Mathlib

namespace OMA.S_mo_198895
open Filter
open scoped Asymptotics BigOperators

-- Structured RAM compiler

inductive RamOp where
  | natConst (dst value : ℕ)
  | natAdd (dst x y : ℕ)
  | natSub (dst x y : ℕ)
  | natLoad (dst addr : ℕ)
  | natStore (addr src : ℕ)
  | realAdd (dst x y : ℕ)
  | realSub (dst x y : ℕ)
  | realLoad (dst addr : ℕ)
  | realStore (addr src : ℕ)
  | readPoint (dst index : ℕ) (axis : Fin 3)
  | readTarget (dst : ℕ) (axis : Fin 3)
  | output (slot src : ℕ)

def RamOp.instruction : RamOp → Instruction
  | .natConst d v => .natConst d v
  | .natAdd d x y => .natAdd d x y
  | .natSub d x y => .natSub d x y
  | .natLoad d a => .natLoad d a
  | .natStore a x => .natStore a x
  | .realAdd d x y => .realAdd d x y
  | .realSub d x y => .realSub d x y
  | .realLoad d a => .realLoad d a
  | .realStore a x => .realStore a x
  | .readPoint d i c => .readPoint d i c
  | .readTarget d c => .readTarget d c
  | .output i x => .output i x

def State.atPC (s : State) (pc : ℕ) : State := {s with pc := pc}

@[simp] theorem State.atPC_atPC (s : State) (a b : ℕ) : (s.atPC a).atPC b = s.atPC b := rfl

/-- The scalar effect of an instruction, with the program counter held fixed. -/
noncomputable def RamOp.eval (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) :
    RamOp → State
  | .natConst d a => {s with natReg := Function.update s.natReg d a}
  | .natAdd d a b => {s with natReg := Function.update s.natReg d (s.natReg a + s.natReg b)}
  | .natSub d a b => {s with natReg := Function.update s.natReg d (s.natReg a - s.natReg b)}
  | .natLoad d a => {s with natReg := Function.update s.natReg d (s.natReg (s.natReg a))}
  | .natStore a b => {s with natReg := Function.update s.natReg (s.natReg a) (s.natReg b)}
  | .realAdd d a b => {s with realReg := Function.update s.realReg d (s.realReg a + s.realReg b)}
  | .realSub d a b => {s with realReg := Function.update s.realReg d (s.realReg a - s.realReg b)}
  | .realLoad d a => {s with realReg := Function.update s.realReg d (s.realReg (s.natReg a))}
  | .realStore a b => {s with realReg := Function.update s.realReg (s.natReg a) (s.realReg b)}
  | .readPoint d i c =>
    {s with realReg := Function.update s.realReg d (if s.natReg i < k then v (s.natReg i) c else 0)}
  | .readTarget d c => {s with realReg := Function.update s.realReg d (target c)}
  | .output a b => {s with result := Function.update s.result (s.natReg a) (s.natReg b)}

inductive RamTest where
  | natLE (x y : ℕ)
  | realLE (x y : ℕ)

def RamTest.holds (s : State) : RamTest → Prop
  | .natLE x y => s.natReg x ≤ s.natReg y
  | .realLE x y => s.realReg x ≤ s.realReg y

def RamTest.instruction (yes no : ℕ) : RamTest → Instruction
  | .natLE x y => .ifNatLE x y yes no
  | .realLE x y => .ifRealLE x y yes no

inductive RamCode where
  | skip
  | op (i : RamOp)
  | seq (first second : RamCode)
  | branch (test : RamTest) (yes no : RamCode)
  | loop (test : RamTest) (body : RamCode)

def RamCode.ops : List RamOp → RamCode
  | [] => .skip
  | i :: rest => .seq (.op i) (RamCode.ops rest)

def RamCode.tests (body : RamCode) : List RamTest → RamCode
  | [] => body
  | b :: rest => .branch b (RamCode.tests body rest) .skip

def RamCode.size : RamCode → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .branch _ a b => (1 + a.size + 1) + b.size
  | .loop _ a => 1 + a.size + 1

/-- Emit absolute jump targets. Each block starts at the supplied address and falls through. -/
def RamCode.compile (pc : ℕ) : RamCode → List Instruction
  | .skip => []
  | .op i => [i.instruction]
  | .seq a b => a.compile pc ++ b.compile (pc + a.size)
  | .branch b a d =>
    let q := pc + 1
    let r := q + a.size + 1
    b.instruction q r :: (a.compile q ++ [.jump (r + d.size)] ++ d.compile r)
  | .loop b a =>
    let q := pc + 1
    b.instruction q (q + a.size + 1) :: (a.compile q ++ [.jump pc])

@[simp] theorem RamCode.compile_length (pc : ℕ) (c : RamCode) :
    (c.compile pc).length = c.size := by
  induction c generalizing pc <;> simp [RamCode.compile, RamCode.size, *] <;> omega

inductive RamExec (k : ℕ) (v : ℕ → Vector) (target : Vector) :
    RamCode → State → ℕ → State → Prop where
  | skip (s : State) : RamExec k v target .skip s 0 s
  | op (i : RamOp) (s : State) : RamExec k v target (.op i) s 1 (i.eval k v target s)
  | seq {a b s t u m n} :
    RamExec k v target a s m t → RamExec k v target b t n u →
    RamExec k v target (.seq a b) s (m + n) u
  | yes {b a d s t n} :
    b.holds s → RamExec k v target a s n t →
    RamExec k v target (.branch b a d) s (1 + n + 1) t
  | no {b a d s t n} :
    ¬ b.holds s → RamExec k v target d s n t →
    RamExec k v target (.branch b a d) s (1 + n) t
  | done {b a s} : ¬ b.holds s → RamExec k v target (.loop b a) s 1 s
  | again {b a s t u m n} :
    b.holds s → RamExec k v target a s m t → RamExec k v target (.loop b a) t n u →
    RamExec k v target (.loop b a) s (1 + m + 1 + n) u

noncomputable def RamOp.evalList (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (s : State) : List RamOp → State
  | [] => s
  | i :: rest => RamOp.evalList k v target (i.eval k v target s) rest

theorem RamExec.ops (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) (ops : List RamOp) :
    RamExec k v target (RamCode.ops ops) s ops.length (RamOp.evalList k v target s ops) := by
  induction ops generalizing s with
  | nil => exact .skip s
  | cons i rest ih =>
    simpa [RamCode.ops, RamOp.evalList, Nat.add_comm] using
      RamExec.seq (.op i s) (ih (i.eval k v target s))

theorem RamExec.tests_pass {k v target body s t u} (run : RamExec k v target body s t u)
    (tests : List RamTest) (all : ∀ b ∈ tests, RamTest.holds s b) :
    ∃ cost, RamExec k v target (RamCode.tests body tests) s cost u := by
  induction tests with
  | nil => exact ⟨t, run⟩
  | cons b rest ih =>
    obtain ⟨cost, hc⟩ := ih (fun b' hb' => all b' (List.mem_cons_of_mem _ hb'))
    exact ⟨_, RamExec.yes (all b (by simp)) hc⟩

theorem RamExec.tests_fail (k : ℕ) (v : ℕ → Vector) (target : Vector) (body : RamCode)
    (s : State) (tests : List RamTest) (failed : ¬ ∀ b ∈ tests, RamTest.holds s b) :
    ∃ cost, RamExec k v target (RamCode.tests body tests) s cost s := by
  induction tests with
  | nil => simp at failed
  | cons b rest ih =>
    by_cases hb : b.holds s
    · have hrest : ¬ ∀ b' ∈ rest, RamTest.holds s b' := by
        intro h
        apply failed
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hb
        · exact h c hc
      obtain ⟨cost, hc⟩ := ih hrest
      exact ⟨_, RamExec.yes hb hc⟩
    · exact ⟨_, RamExec.no hb (RamExec.skip s)⟩

/-- A loop with a decreasing natural measure reaches a state where the test fails. -/
theorem RamExec.loop_of_decreasing {k v target} {b : RamTest} {a : RamCode}
    (I : State → Prop) (fuel : State → ℕ)
    (one : ∀ s, I s → b.holds s →
      ∃ m u, RamExec k v target a s m u ∧ I u ∧ fuel u < fuel s)
    (s : State) (hs : I s) :
    ∃ t u, RamExec k v target (.loop b a) s t u ∧ I u ∧ ¬ b.holds u := by
  induction hval : fuel s using Nat.strong_induction_on generalizing s with
  | h f ih =>
    by_cases hb : b.holds s
    · obtain ⟨m, u, hrun, hi, hlt⟩ := one s hs hb
      obtain ⟨n, w, hrest, hwi, hstop⟩ := ih (fuel u) (by omega) u hi rfl
      exact ⟨1 + m + 1 + n, w, .again hb hrun hrest, hwi, hstop⟩
    · exact ⟨1, s, .done hb, hs, hb⟩

/-- The same loop bound, with two control instructions charged per iteration. -/
theorem RamExec.loop_of_budget {k v target} {b : RamTest} {a : RamCode}
    (I : State → Prop) (fuel : State → ℕ)
    (one : ∀ s, I s → b.holds s →
      ∃ m u, RamExec k v target a s m u ∧ I u ∧ 1 + m + 1 + fuel u ≤ fuel s)
    (s : State) (hs : I s) :
    ∃ t u, RamExec k v target (.loop b a) s t u ∧ I u ∧ ¬ b.holds u ∧ t ≤ fuel s + 1 := by
  induction hval : fuel s using Nat.strong_induction_on generalizing s with
  | h f ih =>
    by_cases hb : b.holds s
    · obtain ⟨m, u, hrun, hi, hle⟩ := one s hs hb
      obtain ⟨n, w, hrest, hwi, hstop, ht⟩ := ih (fuel u) (by omega) u hi rfl
      exact ⟨1 + m + 1 + n, w, .again hb hrun hrest, hwi, hstop, by omega⟩
    · exact ⟨1, s, .done hb, hs, hb, by omega⟩

def RamCode.BlockAt (p : List Instruction) (pc : ℕ) (block : List Instruction) : Prop :=
  ∀ i < block.length, p[pc + i]? = block[i]?

theorem RamCode.blockAt_append (block rest : List Instruction) : BlockAt (block ++ rest) 0 block := by
  intro i hi
  simpa using List.getElem?_append_left (l₂ := rest) hi

theorem RamCode.BlockAt.append_left {p pc a b} (h : BlockAt p pc (a ++ b)) : BlockAt p pc a := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem RamCode.BlockAt.append_right {p pc a b} (h : BlockAt p pc (a ++ b)) :
    BlockAt p (pc + a.length) b := by
  intro i hi
  rw [Nat.add_assoc, h (a.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp

theorem RamCode.BlockAt.cons_head {p pc i rest} (h : BlockAt p pc (i :: rest)) :
    p[pc]? = some i := by
  simpa using h 0 (by simp)

theorem RamCode.BlockAt.cons_tail {p pc i rest} (h : BlockAt p pc (i :: rest)) :
    BlockAt p (pc + 1) rest := by
  exact append_right (a := [i]) (b := rest) h

private theorem ramStep_op {p pc} {i : RamOp} (h : p[pc]? = some i.instruction)
    (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) :
    step p k v target (s.atPC pc) = (i.eval k v target s).atPC (pc + 1) := by
  cases i <;> simp_all [step, State.atPC, RamOp.instruction, RamOp.eval, State.putNat, State.putReal]
  rfl

private theorem ramStep_yes {p pc y n} {b : RamTest} (h : p[pc]? = some (b.instruction y n))
    (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) (hb : b.holds s) :
    step p k v target (s.atPC pc) = s.atPC y := by
  cases b <;> simp_all [step, State.atPC, RamTest.instruction, RamTest.holds]

private theorem ramStep_no {p pc y n} {b : RamTest} (h : p[pc]? = some (b.instruction y n))
    (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) (hb : ¬ b.holds s) :
    step p k v target (s.atPC pc) = s.atPC n := by
  cases b <;> simp_all [step, State.atPC, RamTest.instruction, RamTest.holds, not_le_of_gt]

private theorem ramStep_jump {p pc q} (h : p[pc]? = some (.jump q))
    (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) :
    step p k v target (s.atPC pc) = s.atPC q := by
  simp [step, State.atPC, h]

private theorem iterate_forward {α : Type} (f : α → α) (m n : ℕ) (s : α) :
    (f^[m + n]) s = (f^[n]) ((f^[m]) s) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- A structured execution with cost `t` agrees with exactly `t` instruction steps. -/
theorem RamExec.run {k v target c s t u} (h : RamExec k v target c s t u)
    {p pc} (atCode : RamCode.BlockAt p pc (c.compile pc)) :
    ((step p k v target)^[t]) (s.atPC pc) = u.atPC (pc + c.size) := by
  induction h generalizing pc with
  | skip s => simp [RamCode.size]
  | op i s =>
    have hi := atCode.cons_head
    simpa [RamCode.size] using ramStep_op hi k v target s
  | @seq a b s t u m n ha hb iha ihb =>
    have hl := atCode.append_left
    have hr := atCode.append_right
    have hr' : RamCode.BlockAt p (pc + a.size) (b.compile (pc + a.size)) := by
      simpa using hr
    rw [iterate_forward, iha hl, ihb hr']
    simp [RamCode.size, Nat.add_assoc]
  | @yes b a d s t n ht ha iha =>
    let q := pc + 1
    let r := q + a.size + 1
    have split : RamCode.BlockAt p pc
        (b.instruction q r :: (a.compile q ++ [.jump (r + d.size)] ++ d.compile r)) := atCode
    have hl : RamCode.BlockAt p q (a.compile q) := split.cons_tail.append_left.append_left
    have hj₀ := split.cons_tail.append_left.append_right.cons_head
    have hj : p[q + a.size]? = some (.jump (r + d.size)) := by simpa [q, r] using hj₀
    rw [iterate_forward, iterate_forward, Function.iterate_one,
      ramStep_yes split.cons_head k v target s ht, iha hl, ramStep_jump hj k v target t]
    simp [RamCode.size, q, r, Nat.add_assoc]
  | @no b a d s t n ht hd ihd =>
    let q := pc + 1
    let r := q + a.size + 1
    have split : RamCode.BlockAt p pc
        (b.instruction q r :: (a.compile q ++ [.jump (r + d.size)] ++ d.compile r)) := atCode
    have hr : RamCode.BlockAt p r (d.compile r) := by
      simpa [r, q, Nat.add_assoc] using split.cons_tail.append_right
    rw [iterate_forward, Function.iterate_one, ramStep_no split.cons_head k v target s ht, ihd hr]
    simp [RamCode.size, q, r, Nat.add_assoc]
  | @done b a s ht =>
    let q := pc + 1
    have split : RamCode.BlockAt p pc (b.instruction q (q + a.size + 1) ::
        (a.compile q ++ [.jump pc])) := atCode
    rw [Function.iterate_one, ramStep_no split.cons_head k v target s ht]
    simp [RamCode.size, q, Nat.add_assoc]
  | @again b a s t u m n ht ha hb iha ihb =>
    let q := pc + 1
    have split : RamCode.BlockAt p pc (b.instruction q (q + a.size + 1) ::
        (a.compile q ++ [.jump pc])) := atCode
    have hl : RamCode.BlockAt p q (a.compile q) := split.cons_tail.append_left
    have hj : p[q + a.size]? = some (.jump pc) := by
      simpa [q] using split.cons_tail.append_right.cons_head
    rw [iterate_forward, iterate_forward, iterate_forward, Function.iterate_one,
      ramStep_yes split.cons_head k v target s ht, iha hl, ramStep_jump hj k v target t, ihb atCode]

/-- The final branch converts a comparison of two result registers to an explicit answer. -/
def RamCode.program (c : RamCode) (flag zreg : ℕ) : List Instruction :=
  c.compile 0 ++ [.ifNatLE flag zreg (c.size + 1) (c.size + 2), .reject, .accept]

theorem RamExec.finish {k n v target c t u flag zreg}
    (h : RamExec k v target c (start k n) t u)
    (rejects : u.natReg flag ≤ u.natReg zreg → ¬ ∃ f, Valid k n v target f)
    (accepts : u.natReg zreg < u.natReg flag → Valid k n v target (fun i => u.result i.val)) :
    CorrectAnswer (c.program flag zreg) k n v target
      ((step (c.program flag zreg) k v target)^[t + 1] (start k n)) := by
  let p := c.program flag zreg
  have atc : RamCode.BlockAt p 0 (c.compile 0) := RamCode.blockAt_append _ _
  have run : ((step p k v target)^[t]) (start k n) = u.atPC c.size := by
    simpa [show (start k n).atPC 0 = start k n from rfl] using h.run atc
  have ilook (j : ℕ) : p[c.size + j]? =
      [Instruction.ifNatLE flag zreg (c.size + 1) (c.size + 2), .reject, .accept][j]? := by
    simp [p, RamCode.program, List.getElem?_append_right]
  change CorrectAnswer p k n v target (((step p k v target)^[t + 1]) (start k n))
  rw [iterate_forward, Function.iterate_one, run]
  by_cases hle : u.natReg flag ≤ u.natReg zreg
  · have hs : step p k v target (u.atPC c.size) = u.atPC (c.size + 1) :=
      ramStep_yes (b := .natLE flag zreg) (by simpa [RamTest.instruction] using ilook 0) k v target u hle
    rw [hs]
    simpa [CorrectAnswer, State.atPC, ilook] using rejects hle
  · have hs : step p k v target (u.atPC c.size) = u.atPC (c.size + 2) :=
      ramStep_no (b := .natLE flag zreg) (by simpa [RamTest.instruction] using ilook 0) k v target u hle
    rw [hs]
    simpa [CorrectAnswer, State.atPC, ilook] using accepts (lt_of_not_ge hle)

-- General-size search

namespace VectorFallback

/-- Natural registers 0 and 1 contain `k` and `n`. Registers 2 through 11 are scalar
scratch registers. The current tuple is stored in natural addresses `64` through `64+n-1`. -/
def initialization : List RamOp :=
  [.natConst 2 0, .natConst 3 0, .natConst 4 1, .natConst 5 64, .natConst 6 1,
    .readTarget 4 0, .readTarget 5 1, .readTarget 6 2, .realSub 7 7 7]

def scanStart : List RamOp :=
  [.natAdd 7 1 3, .natAdd 10 0 3, .natConst 11 1,
    .realAdd 0 7 7, .realAdd 1 7 7, .realAdd 2 7 7]

def scanLoad : List RamOp :=
  [.natSub 7 7 4, .natAdd 8 5 7, .natLoad 9 8, .output 7 9]

def scanAdd : List RamOp :=
  [.natAdd 10 9 3,
    .readPoint 8 9 0, .realAdd 0 0 8,
    .readPoint 8 9 1, .realAdd 1 1 8,
    .readPoint 8 9 2, .realAdd 2 2 8]

def scanOne : RamCode :=
  .seq (RamCode.ops scanLoad)
    (.seq (.branch (.natLE 10 9) (.op (.natConst 11 0)) .skip) (RamCode.ops scanAdd))

def selectionTests : List RamTest := [.natLE 4 11, .realLE 4 0, .realLE 5 1, .realLE 6 2]

def markFound : List RamOp := [.natConst 2 1, .natConst 6 0]

def selectIfValid : RamCode := RamCode.tests (RamCode.ops markFound) selectionTests

def scan : RamCode :=
  .seq (RamCode.ops scanStart) (.seq (.loop (.natLE 4 7) scanOne) selectIfValid)

def carryLoad : List RamOp := [.natAdd 8 5 7, .natLoad 9 8, .natAdd 9 9 4]

def carryExhausted : List RamOp := [.natConst 6 0, .natAdd 7 1 4]

def carryWrap : List RamOp := [.natConst 9 0, .natStore 8 9, .natAdd 7 7 4]

def carryIncrement : List RamOp := [.natStore 8 9, .natAdd 7 1 4]

def carryOne : RamCode :=
  .branch (.natLE 1 7) (RamCode.ops carryExhausted)
    (.seq (RamCode.ops carryLoad)
      (.branch (.natLE 0 9) (RamCode.ops carryWrap) (RamCode.ops carryIncrement)))

def carry : RamCode :=
  .seq (.op (.natConst 7 0)) (.loop (.natLE 7 1) carryOne)

def searchOne : RamCode := .seq scan (.branch (.natLE 4 2) .skip carry)

def code : RamCode :=
  .seq (RamCode.ops initialization) (.branch (.natLE 1 0) (.loop (.natLE 4 6) searchOne) .skip)

def digits (s : State) (i : ℕ) : ℕ := s.natReg (64 + i)

/-- Read a little-endian tuple of `n` digits as a natural number in base `k`. -/
def rank (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rank k f n + k^n * f n

theorem rank_congr {k n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    rank k f n = rank k g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rank, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rank_lt {k n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < k) :
    rank k f n < k^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ : f n + 1 ≤ k := h n (by omega)
    have h₃ := Nat.mul_le_mul_left (k^n) h₂
    rw [rank, pow_succ, Nat.mul_add] at *
    omega

theorem eq_of_rank_eq {k n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < k) (hg : ∀ i < n, g i < k) (heq : rank k f n = rank k g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : 0 < k := Nat.zero_lt_of_lt (hf n (by omega))
    have hf' := rank_lt (n := n) (fun i hi => hf i (by omega))
    have hg' := rank_lt (n := n) (fun i hi => hg i (by omega))
    rw [rank, rank] at heq
    have hv : rank k f n = rank k g n := by
      have hm := congrArg (· % k^n) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hg'] using hm
    have hd : f n = g n := by
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k^n) (by omega)
    intro i hi
    by_cases hn : i = n
    · simpa [hn] using hd
    · exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) hv i (by omega)

theorem rank_zero_of {k n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i = 0) : rank k f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rank, hf n (by omega), ih (fun i hi => hf i (by omega))]

theorem rank_succ_of_maximal {k n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i + 1 = k) :
    rank k f n + 1 = k^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    calc
      rank k f (n+1) + 1 = (rank k f n + 1) + k^n * f n := by rw [rank]; omega
      _ = k^n * (f n + 1) := by rw [ih (fun i hi => hf i (by omega)), Nat.mul_add]; simp [Nat.add_comm]
      _ = k^(n+1) := by rw [hf n (by omega), pow_succ]

theorem rank_increment {k n j : ℕ} {f g : ℕ → ℕ} (hj : j < n)
    (h₁ : ∀ i < j, f i + 1 = k) (h₂ : ∀ i < j, g i = 0) (h₃ : g j = f j + 1)
    (h₄ : ∀ i, j < i → i < n → g i = f i) : rank k g n = rank k f n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      have hl : rank k f n + 1 = k^n := rank_succ_of_maximal h₁
      simp [rank, rank_zero_of h₂, h₃, Nat.mul_add]
      omega
    · have hl := ih (by omega) (fun i hi hin => h₄ i hi (by omega))
      simp [rank, hl, h₄ n (by omega) (by omega)]
      omega

structure InputFrame (k n : ℕ) (target : Vector) (s : State) : Prop where
  kreg : s.natReg 0 = k
  nreg : s.natReg 1 = n
  zreg : s.natReg 3 = 0
  oreg : s.natReg 4 = 1
  base : s.natReg 5 = 64
  targetReg : ∀ c : Fin 3, s.realReg (4 + c.val) = target c
  rzero : s.realReg 7 = 0

def OrderedTail (f : ℕ → ℕ) (n j : ℕ) : Prop :=
  ∀ i, j ≤ i → i + 1 < n → f i < f (i + 1)

def prefixSum (v : ℕ → Vector) (f : ℕ → ℕ) (c : Fin 3) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, v (f i) c

structure ScanAt (k n : ℕ) (v : ℕ → Vector) (target : Vector) (f : ℕ → ℕ)
    (j : ℕ) (s : State) : Prop extends InputFrame k n target s where
  cursor : s.natReg 7 = j
  digitsEq : ∀ i, digits s i = f i
  prev : s.natReg 10 = if j < n then f j else k
  ordered : 1 ≤ s.natReg 11 ↔ OrderedTail f n j
  sums : ∀ c : Fin 3, s.realReg c.val = prefixSum v f c n - prefixSum v f c j
  emitted : ∀ i, j ≤ i → i < n → s.result i = f i
  found : s.natReg 2 = 0
  active : s.natReg 6 = 1

theorem scanStart_spec {k n v target s}
    (hs : InputFrame k n target s) (hf : s.natReg 2 = 0) (ha : s.natReg 6 = 1) :
    ScanAt k n v target (digits s) n (RamOp.evalList k v target s scanStart) := by
  constructor
  · constructor
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.kreg
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.nreg
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.zreg
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.oreg
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.base
    · intro c
      have hc := hs.targetReg c
      fin_cases c <;> simpa [scanStart, RamOp.evalList, RamOp.eval] using hc
    · simpa [scanStart, RamOp.evalList, RamOp.eval] using hs.rzero
  · simp [scanStart, RamOp.evalList, RamOp.eval, hs.nreg, hs.zreg]
  · intro i
    simp (disch := omega) [digits, scanStart, RamOp.evalList, RamOp.eval]
  · simp [scanStart, RamOp.evalList, RamOp.eval, hs.kreg, hs.zreg]
  · simp [scanStart, RamOp.evalList, RamOp.eval, OrderedTail]
    omega
  · intro c
    fin_cases c <;> simp [scanStart, RamOp.evalList, RamOp.eval, hs.rzero]
  · intro i hi hlt
    omega
  · simpa [scanStart, RamOp.evalList, RamOp.eval] using hf
  · simpa [scanStart, RamOp.evalList, RamOp.eval] using ha

private theorem orderedTail_succ {k n j : ℕ} {f : ℕ → ℕ} (hf : f j < k) :
    OrderedTail f n j ↔
      OrderedTail f n (j+1) ∧ f j < (if j+1 < n then f (j+1) else k) := by
  constructor
  · intro h
    refine ⟨fun i hi hn => h i (by omega) hn, ?_⟩
    split
    · exact h j (by omega) (by assumption)
    · exact hf
  · rintro ⟨h, hb⟩ i hi hn
    by_cases he : i = j
    · have hlast : j+1 < n := by omega
      simpa [he, hlast] using hb
    · exact h i (by omega) hn

theorem scanOne_spec {k n v target f j s} (hs : ScanAt k n v target f j s)
    (hj : 0 < j) (hjn : j ≤ n) (hf : ∀ i < n, f i < k) :
    ∃ t u, RamExec k v target scanOne s t u ∧ ScanAt k n v target f (j-1) u := by
  classical
  let i := j - 1
  have hji : i + 1 = j := by dsimp [i]; omega
  have hin : i < n := by omega
  let s₀ := RamOp.evalList k v target s scanLoad
  have n₀keep (r : ℕ) (h₇ : r ≠ 7) (h₈ : r ≠ 8) (h₉ : r ≠ 9) : s₀.natReg r = s.natReg r := by
    simp [s₀, scanLoad, RamOp.evalList, RamOp.eval, Function.update_of_ne h₇,
      Function.update_of_ne h₈, Function.update_of_ne h₉]
  have n₀cursor : s₀.natReg 7 = i := by
    simp [s₀, scanLoad, RamOp.evalList, RamOp.eval, hs.cursor, hs.oreg, i]
  have n₀digit : s₀.natReg 9 = f i := by
    have hd := hs.digitsEq i
    simp only [digits] at hd
    simpa (disch := omega) [s₀, scanLoad, RamOp.evalList, RamOp.eval, hs.base,
      hs.cursor, hs.oreg, ← show j - 1 = i from rfl] using hd
  have r₀ : s₀.realReg = s.realReg := rfl
  have out₀ : s₀.result = Function.update s.result i (f i) := by
    change Function.update s.result (s₀.natReg 7) (s₀.natReg 9) = _
    rw [n₀cursor, n₀digit]
  let bad := (RamTest.natLE 10 9).holds s₀
  have badEq : bad ↔ (if j < n then f j else k) ≤ f i := by
    simp [bad, RamTest.holds, n₀keep 10 (by decide) (by decide) (by decide), n₀digit, hs.prev]
  let s₁ := if bad then (RamOp.natConst 11 0).eval k v target s₀ else s₀
  have n₁keep (r : ℕ) (h : r ≠ 11) : s₁.natReg r = s₀.natReg r := by
    by_cases hb : bad <;> simp [s₁, hb, RamOp.eval, Function.update_of_ne h]
  have n₁good : 1 ≤ s₁.natReg 11 ↔ OrderedTail f n i := by
    have ho : OrderedTail f n i ↔ OrderedTail f n j ∧ ¬ bad := by
      simpa [hji, badEq, not_le] using (orderedTail_succ (n := n) (hf i hin))
    by_cases hb : bad
    · simp [s₁, hb, RamOp.eval, ho]
    · simp [s₁, hb, ho, n₀keep 11 (by decide) (by decide) (by decide), hs.ordered]
  have r₁ : s₁.realReg = s.realReg := by
    by_cases hb : bad <;> simp [s₁, hb, RamOp.eval, r₀]
  have out₁ : s₁.result = s₀.result := by
    by_cases hb : bad <;> simp [s₁, hb, RamOp.eval]
  let s₂ := RamOp.evalList k v target s₁ scanAdd
  have n₂keep (r : ℕ) (h : r ≠ 10) : s₂.natReg r = s₁.natReg r := by
    simp [s₂, scanAdd, RamOp.evalList, RamOp.eval, Function.update_of_ne h]
  have keep (r : ℕ) (h₇ : r ≠ 7) (h₈ : r ≠ 8) (h₉ : r ≠ 9)
      (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) : s₂.natReg r = s.natReg r := by
    rw [n₂keep r h₁₀, n₁keep r h₁₁, n₀keep r h₇ h₈ h₉]
  have r₂keep (r : ℕ) (h₀ : r ≠ 0) (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₈ : r ≠ 8) :
      s₂.realReg r = s.realReg r := by
    simp [s₂, scanAdd, RamOp.evalList, RamOp.eval, r₁, Function.update_of_ne h₀,
      Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₈]
  have n₁digit : s₁.natReg 9 = f i := (n₁keep 9 (by decide)).trans n₀digit
  have r₂add (c : Fin 3) : s₂.realReg c.val = s.realReg c.val + v (f i) c := by
    have hfi : f i < k := hf i hin
    fin_cases c <;> simp [s₂, scanAdd, RamOp.evalList, RamOp.eval, n₁digit, r₁, hfi]
  have out₂ : s₂.result = Function.update s.result i (f i) := by
    change s₁.result = _
    rw [out₁, out₀]
  have frame : ScanAt k n v target f i s₂ := by
    constructor
    · constructor
      · rw [keep 0 (by decide) (by decide) (by decide) (by decide) (by decide), hs.kreg]
      · rw [keep 1 (by decide) (by decide) (by decide) (by decide) (by decide), hs.nreg]
      · rw [keep 3 (by decide) (by decide) (by decide) (by decide) (by decide), hs.zreg]
      · rw [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide), hs.oreg]
      · rw [keep 5 (by decide) (by decide) (by decide) (by decide) (by decide), hs.base]
      · intro c
        have hc := c.isLt
        rw [r₂keep _ (by omega) (by omega) (by omega) (by omega), hs.targetReg]
      · rw [r₂keep 7 (by decide) (by decide) (by decide) (by decide), hs.rzero]
    · rw [n₂keep 7 (by decide), n₁keep 7 (by decide), n₀cursor]
    · intro r
      unfold digits
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hs.digitsEq r
    · have hz : s₁.natReg 3 = 0 := by
        rw [n₁keep 3 (by decide), n₀keep 3 (by decide) (by decide) (by decide), hs.zreg]
      simp [s₂, scanAdd, RamOp.evalList, RamOp.eval, n₁digit, hz, hin]
    · rw [n₂keep 11 (by decide)]
      exact n₁good
    · intro c
      have hsum : prefixSum v f c j = prefixSum v f c i + v (f i) c := by
        rw [← hji]
        exact Finset.sum_range_succ _ _
      rw [r₂add, hs.sums, hsum]
      abel
    · intro r hir hr
      rw [out₂]
      by_cases he : r = i
      · simp [he]
      · rw [Function.update_of_ne he]
        exact hs.emitted _ (by omega) hr
    · rw [keep 2 (by decide) (by decide) (by decide) (by decide) (by decide), hs.found]
    · rw [keep 6 (by decide) (by decide) (by decide) (by decide) (by decide), hs.active]
  have hrun : ∃ t, RamExec k v target (.branch (.natLE 10 9) (.op (.natConst 11 0)) .skip) s₀ t s₁ := by
    by_cases hb : bad
    · exact ⟨3, by simpa [s₁, hb] using (RamExec.yes (d := .skip) hb (RamExec.op (.natConst 11 0) s₀))⟩
    · exact ⟨1, by simpa [s₁, hb] using (RamExec.no (a := .op (.natConst 11 0)) hb (RamExec.skip s₀))⟩
  obtain ⟨t, ht⟩ := hrun
  exact ⟨_, s₂, .seq (RamExec.ops k v target s scanLoad) (.seq ht (RamExec.ops k v target s₁ scanAdd)), frame⟩

def Candidate (n : ℕ) (v : ℕ → Vector) (target : Vector) (f : ℕ → ℕ) : Prop :=
  OrderedTail f n 0 ∧ ∀ c, target c ≤ prefixSum v f c n

structure ScanResult (k n : ℕ) (v : ℕ → Vector) (target : Vector) (f : ℕ → ℕ) (s : State) : Prop
    extends InputFrame k n target s where
  digitsEq : ∀ i, digits s i = f i
  emitted : ∀ i < n, s.result i = f i
  status : (s.natReg 2 = 1 ∧ s.natReg 6 = 0 ∧ Candidate n v target f) ∨
    (s.natReg 2 = 0 ∧ s.natReg 6 = 1 ∧ ¬ Candidate n v target f)

theorem selectIfValid_spec {k n v target f s} (hs : ScanAt k n v target f 0 s) :
    ∃ t u, RamExec k v target selectIfValid s t u ∧ ScanResult k n v target f u := by
  have hsum (c : Fin 3) : s.realReg c.val = prefixSum v f c n := by
    simp [hs.sums, prefixSum]
  have checks : (∀ b ∈ selectionTests, RamTest.holds s b) ↔ Candidate n v target f := by
    have hreal (c : Fin 3) : (RamTest.realLE (4 + c.val) c.val).holds s ↔
        target c ≤ prefixSum v f c n := by
      rw [RamTest.holds, hs.targetReg, hsum]
    constructor
    · intro h
      refine ⟨hs.ordered.mp (by simpa [RamTest.holds, hs.oreg] using h (.natLE 4 11) (by simp [selectionTests])), ?_⟩
      intro c
      apply (hreal c).mp
      apply h
      fin_cases c <;> simp [selectionTests]
    · rintro ⟨ho, hc⟩ b hb
      simp only [selectionTests, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simpa [RamTest.holds, hs.oreg] using hs.ordered.mpr ho
      · exact (hreal 0).mpr (hc 0)
      · exact (hreal 1).mpr (hc 1)
      · exact (hreal 2).mpr (hc 2)
  by_cases h : Candidate n v target f
  · let u := RamOp.evalList k v target s markFound
    obtain ⟨t, hrun⟩ := RamExec.tests_pass (RamExec.ops k v target s markFound) _ (checks.mpr h)
    refine ⟨t, u, hrun, ?_⟩
    constructor
    · constructor
      · simpa [u, markFound, RamOp.evalList, RamOp.eval] using hs.kreg
      · simpa [u, markFound, RamOp.evalList, RamOp.eval] using hs.nreg
      · simpa [u, markFound, RamOp.evalList, RamOp.eval] using hs.zreg
      · simpa [u, markFound, RamOp.evalList, RamOp.eval] using hs.oreg
      · simpa [u, markFound, RamOp.evalList, RamOp.eval] using hs.base
      · exact hs.targetReg
      · exact hs.rzero
    · intro i
      simpa (disch := omega) [u, digits, markFound, RamOp.evalList, RamOp.eval] using hs.digitsEq i
    · exact fun i hi => hs.emitted i (by omega) hi
    · exact Or.inl ⟨by simp [u, markFound, RamOp.evalList, RamOp.eval],
        by simp [u, markFound, RamOp.evalList, RamOp.eval], h⟩
  · obtain ⟨t, hrun⟩ := RamExec.tests_fail k v target _ s _ (fun hc => h (checks.mp hc))
    exact ⟨t, s, hrun, ⟨hs.toInputFrame, hs.digitsEq, fun i hi => hs.emitted i (by omega) hi,
      Or.inr ⟨hs.found, hs.active, h⟩⟩⟩

theorem scan_spec {k n v target s} (hs : InputFrame k n target s) (hfound : s.natReg 2 = 0)
    (ha : s.natReg 6 = 1) (hd : ∀ i < n, digits s i < k) :
    ∃ t u, RamExec k v target scan s t u ∧ ScanResult k n v target (digits s) u := by
  let first := RamOp.evalList k v target s scanStart
  let I := fun w => ∃ j ≤ n, ScanAt k n v target (digits s) j w
  have one : ∀ w, I w → (RamTest.natLE 4 7).holds w →
      ∃ m u, RamExec k v target scanOne w m u ∧ I u ∧ u.natReg 7 < w.natReg 7 := by
    rintro w ⟨j, hjn, hw⟩ hgo
    have hj₁ : 1 ≤ j := by simpa [RamTest.holds, hw.oreg, hw.cursor] using hgo
    have hj : 0 < j := by omega
    obtain ⟨t, u, hrun, hu⟩ := scanOne_spec hw hj hjn hd
    exact ⟨t, u, hrun, ⟨j-1, by omega, hu⟩, by rw [hu.cursor, hw.cursor]; omega⟩
  obtain ⟨t, u, hrun, ⟨j, hjn, hu⟩, hstop⟩ := RamExec.loop_of_decreasing I (fun w => w.natReg 7)
    one first ⟨n, by omega, scanStart_spec hs hfound ha⟩
  have hj : j = 0 := by simpa [RamTest.holds, hu.oreg, hu.cursor] using hstop
  obtain ⟨time, w, hlast, hw⟩ := selectIfValid_spec (by simpa [hj] using hu)
  exact ⟨_, w, .seq (RamExec.ops k v target s scanStart) (.seq hrun hlast), hw⟩

theorem InputFrame.transport {k n target s u} (hs : InputFrame k n target s)
    (hn : ∀ r < 6, u.natReg r = s.natReg r) (hr : u.realReg = s.realReg) :
    InputFrame k n target u :=
  ⟨(hn 0 (by decide)).trans hs.kreg, (hn 1 (by decide)).trans hs.nreg,
    (hn 3 (by decide)).trans hs.zreg, (hn 4 (by decide)).trans hs.oreg,
    (hn 5 (by decide)).trans hs.base, by simpa [hr] using hs.targetReg, by simpa [hr] using hs.rzero⟩

structure CarryAt (k n : ℕ) (target : Vector) (f : ℕ → ℕ) (j : ℕ) (s : State) : Prop
    extends InputFrame k n target s where
  cursor : s.natReg 7 = j
  active : s.natReg 6 = 1
  found : s.natReg 2 = 0
  wrapped : ∀ i < j, digits s i = 0 ∧ f i + 1 = k
  waiting : ∀ i, j ≤ i → digits s i = f i

structure CarryResult (k n : ℕ) (target : Vector) (f : ℕ → ℕ) (s : State) : Prop
    extends InputFrame k n target s where
  found : s.natReg 2 = 0
  status : (s.natReg 6 = 1 ∧ (∀ i < n, digits s i < k) ∧ rank k (digits s) n = rank k f n + 1) ∨
    (s.natReg 6 = 0 ∧ rank k f n + 1 = k^n)

theorem carryOne_spec {k n v target f j s} (hs : CarryAt k n target f j s)
    (hjn : j ≤ n) (hf : ∀ i < n, f i < k) :
    ∃ t u, RamExec k v target carryOne s t u ∧
      (CarryAt k n target f (j+1) u ∧ j < n ∨
        u.natReg 7 = n+1 ∧ CarryResult k n target f u) := by
  by_cases hn : j = n
  · let u := RamOp.evalList k v target s carryExhausted
    have keeps (r : ℕ) (hr : r < 6) : u.natReg r = s.natReg r := by
      simp (disch := omega) [u, carryExhausted, RamOp.evalList, RamOp.eval]
    have cursor : u.natReg 7 = n+1 := by
      simp [u, carryExhausted, RamOp.evalList, RamOp.eval, hs.nreg, hs.oreg]
    have done : u.natReg 6 = 0 := by simp [u, carryExhausted, RamOp.evalList, RamOp.eval]
    have hexh : rank k f n + 1 = k^n := rank_succ_of_maximal (fun i hi => (hs.wrapped i (by omega)).2)
    have branch : (RamTest.natLE 1 7).holds s := by simp [RamTest.holds, hs.nreg, hs.cursor, hn]
    exact ⟨_, u, .yes branch (RamExec.ops k v target s carryExhausted),
      Or.inr ⟨cursor, hs.toInputFrame.transport keeps rfl, (keeps 2 (by decide)).trans hs.found,
        Or.inr ⟨done, hexh⟩⟩⟩
  · have hj : j < n := by omega
    have branch : ¬ (RamTest.natLE 1 7).holds s := by
      simp [RamTest.holds, hs.nreg, hs.cursor, not_le, hj]
    let q := RamOp.evalList k v target s carryLoad
    have qkeep (r : ℕ) (hr₈ : r ≠ 8) (hr₉ : r ≠ 9) : q.natReg r = s.natReg r := by
      simp [q, carryLoad, RamOp.evalList, RamOp.eval, Function.update_of_ne hr₈, Function.update_of_ne hr₉]
    have qaddr : q.natReg 8 = 64+j := by
      simp [q, carryLoad, RamOp.evalList, RamOp.eval, hs.base, hs.cursor]
    have qnext : q.natReg 9 = f j + 1 := by
      have hh := hs.waiting j (by omega)
      unfold digits at hh
      simp (disch := omega) [q, carryLoad, RamOp.evalList, RamOp.eval, hs.base, hs.cursor, hs.oreg, hh]
    have qk : q.natReg 0 = k := (qkeep 0 (by decide) (by decide)).trans hs.kreg
    have qn : q.natReg 1 = n := (qkeep 1 (by decide) (by decide)).trans hs.nreg
    have qo : q.natReg 4 = 1 := (qkeep 4 (by decide) (by decide)).trans hs.oreg
    have qj : q.natReg 7 = j := (qkeep 7 (by decide) (by decide)).trans hs.cursor
    by_cases hwrap : k ≤ f j + 1
    · let u := RamOp.evalList k v target q carryWrap
      have hit : (RamTest.natLE 0 9).holds q := by simpa [RamTest.holds, qk, qnext] using hwrap
      have hex : f j+1 = k := by have := hf j hj; omega
      have keep (r : ℕ) (hr : r < 7) : u.natReg r = s.natReg r := by
        simp (disch := omega) [u, carryWrap, RamOp.evalList, RamOp.eval, qaddr, qkeep]
      have cursor : u.natReg 7 = j+1 := by
        simp (disch := omega) [u, carryWrap, RamOp.evalList, RamOp.eval, qaddr, qj, qo]
      have du (i : ℕ) : digits u i = if i = j then 0 else digits s i := by
        by_cases hij : i = j <;> simp (disch := omega)
          [digits, u, carryWrap, RamOp.evalList, RamOp.eval, qaddr, qkeep, hij]
      have ready : CarryAt k n target f (j+1) u := by
        refine ⟨hs.toInputFrame.transport (fun r hr => keep r (by omega)) rfl, cursor,
          (keep 6 (by decide)).trans hs.active, (keep 2 (by decide)).trans hs.found, ?_, ?_⟩
        · intro i hi
          by_cases hij : i = j
          · simp [du, hij, hex]
          · simpa [du, hij] using hs.wrapped i (by omega)
        · intro i hi
          simp [du, show i ≠ j by omega, hs.waiting i (by omega)]
      exact ⟨_, u, .no branch (.seq (RamExec.ops k v target s carryLoad)
        (.yes hit (RamExec.ops k v target q carryWrap))), Or.inl ⟨ready, hj⟩⟩
    · let u := RamOp.evalList k v target q carryIncrement
      have miss : ¬ (RamTest.natLE 0 9).holds q := by simpa [RamTest.holds, qk, qnext] using hwrap
      have keep (r : ℕ) (hr : r < 7) : u.natReg r = s.natReg r := by
        simp (disch := omega) [u, carryIncrement, RamOp.evalList, RamOp.eval, qaddr, qkeep]
      have cursor : u.natReg 7 = n+1 := by
        simp (disch := omega) [u, carryIncrement, RamOp.evalList, RamOp.eval, qaddr, qn, qo]
      have du (i : ℕ) : digits u i = if i = j then f j+1 else digits s i := by
        by_cases hij : i = j <;> simp (disch := omega)
          [digits, u, carryIncrement, RamOp.evalList, RamOp.eval, qaddr, qnext, qkeep, hij]
      have hd (i : ℕ) (hi : i < n) : digits u i < k := by
        by_cases hij : i = j
        · simpa [du, hij, not_le] using hwrap
        · by_cases hh : i < j
          · simp [du, hij, (hs.wrapped i hh).1, Nat.zero_lt_of_lt (hf i hi)]
          · simp [du, hij, hs.waiting i (by omega), hf i hi]
      have hr : rank k (digits u) n = rank k f n + 1 := by
        apply rank_increment hj (fun i hi => (hs.wrapped i hi).2)
        · intro i hi
          simp [du, show i ≠ j by omega, (hs.wrapped i hi).1]
        · simp [du]
        · intro i hi hin
          simp [du, show i ≠ j by omega, hs.waiting i (by omega)]
      exact ⟨_, u, .no branch (.seq (RamExec.ops k v target s carryLoad)
        (.no miss (RamExec.ops k v target q carryIncrement))), Or.inr
        ⟨cursor, hs.toInputFrame.transport (fun r hl => keep r (by omega)) rfl, (keep 2 (by decide)).trans hs.found,
          Or.inl ⟨(keep 6 (by decide)).trans hs.active, hd, hr⟩⟩⟩

theorem carry_spec {k n v target s} (hs : InputFrame k n target s) (hfound : s.natReg 2 = 0)
    (ha : s.natReg 6 = 1) (hd : ∀ i < n, digits s i < k) :
    ∃ t u, RamExec k v target carry s t u ∧ CarryResult k n target (digits s) u := by
  let first := (RamOp.natConst 7 0).eval k v target s
  let I := fun w => (∃ j ≤ n, CarryAt k n target (digits s) j w) ∨
    w.natReg 7 = n+1 ∧ CarryResult k n target (digits s) w
  have natKeep (r : ℕ) (hr : r ≠ 7) : first.natReg r = s.natReg r := by
    simp [first, RamOp.eval, Function.update_of_ne hr]
  have hi : I first := Or.inl ⟨0, by omega,
    hs.transport (fun r hr => natKeep r (by omega)) rfl, by simp [first, RamOp.eval],
    by rwa [natKeep 6 (by decide)], by rwa [natKeep 2 (by decide)],
    by simp, by intro i _; exact natKeep (64+i) (by omega)⟩
  have one : ∀ w, I w → (RamTest.natLE 7 1).holds w →
      ∃ t u, RamExec k v target carryOne w t u ∧ I u ∧ n+1-u.natReg 7 < n+1-w.natReg 7 := by
    intro w hw htest
    rcases hw with ⟨j, hj, hw⟩ | ⟨hj, hw⟩
    · obtain ⟨t, u, hu, h⟩ := carryOne_spec hw hj hd
      rcases h with ⟨hcont, hjlt⟩ | ⟨hend, hres⟩
      · exact ⟨t, u, hu, Or.inl ⟨j+1, by omega, hcont⟩, by rw [hcont.cursor, hw.cursor]; omega⟩
      · exact ⟨t, u, hu, Or.inr ⟨hend, hres⟩, by rw [hend, hw.cursor]; omega⟩
    · simp [RamTest.holds, hj, hw.nreg] at htest
  obtain ⟨t, u, hrun, hInv, hstop⟩ := RamExec.loop_of_decreasing I (fun w => n+1-w.natReg 7) one first hi
  rcases hInv with ⟨j, hj, hu⟩ | ⟨_, hu⟩
  · exact False.elim (hstop (by simpa [RamTest.holds, hu.cursor, hu.nreg] using hj))
  · exact ⟨_, u, .seq (RamExec.op (.natConst 7 0) s) hrun, hu⟩

theorem candidate_congr {n v target f g} (h : ∀ i < n, f i = g i) :
    Candidate n v target f ↔ Candidate n v target g := by
  have hs (c : Fin 3) : prefixSum v f c n = prefixSum v g c n := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]
  have ho : OrderedTail f n 0 ↔ OrderedTail g n 0 := by
    constructor <;> intro hm i hi hj
    · simpa [h i (by omega), h (i+1) hj] using hm i hi hj
    · simpa [h i (by omega), h (i+1) hj] using hm i hi hj
  simp only [Candidate, ho, hs]

def Bounded (k n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < k

def Impossible (k n : ℕ) (v : ℕ → Vector) (target : Vector) : Prop :=
  ∀ f, Bounded k n f → ¬ Candidate n v target f

def Before (k n : ℕ) (v : ℕ → Vector) (target : Vector) (p : ℕ) : Prop :=
  ∀ f, Bounded k n f → rank k f n < p → ¬ Candidate n v target f

inductive SearchStatus (k n : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) : Prop where
  | working : s.natReg 6 = 1 → s.natReg 2 = 0 → Bounded k n (digits s) →
    Before k n v target (rank k (digits s) n) → SearchStatus k n v target s
  | accepted : s.natReg 6 = 0 → s.natReg 2 = 1 → Bounded k n s.result →
    Candidate n v target s.result → SearchStatus k n v target s
  | exhausted : s.natReg 6 = 0 → s.natReg 2 = 0 → Impossible k n v target → SearchStatus k n v target s

def searchFuel (k n : ℕ) (s : State) : ℕ :=
  if s.natReg 6 = 1 then k^n - rank k (digits s) n else 0

theorem searchOne_spec {k n v target s} (hs : InputFrame k n target s)
    (hfound : s.natReg 2 = 0) (ha : s.natReg 6 = 1) (hd : Bounded k n (digits s))
    (before : Before k n v target (rank k (digits s) n)) :
    ∃ t u, RamExec k v target searchOne s t u ∧ InputFrame k n target u ∧
      SearchStatus k n v target u ∧ searchFuel k n u < searchFuel k n s := by
  have hr : rank k (digits s) n < k^n := rank_lt hd
  obtain ⟨t, u, hrun, hu⟩ := scan_spec (v := v) hs hfound ha hd
  rcases hu.status with ⟨hflag, hactive, hgood⟩ | ⟨hflag, hactive, hbad⟩
  · have guard : (RamTest.natLE 4 2).holds u := by simp [RamTest.holds, hu.oreg, hflag]
    have valid : Candidate n v target u.result :=
      (candidate_congr (fun i hi => (hu.emitted i hi).symm)).mp hgood
    have hbound : Bounded k n u.result := fun i hi => by rw [hu.emitted i hi]; exact hd i hi
    exact ⟨_, u, .seq hrun (.yes guard (.skip u)), hu.toInputFrame,
      .accepted hactive hflag hbound valid, by simp [searchFuel, hactive, ha, Nat.sub_pos_of_lt hr]⟩
  · have guard : ¬ (RamTest.natLE 4 2).holds u := by simp [RamTest.holds, hu.oreg, hflag]
    have hdu (i : ℕ) (hi : i < n) : digits u i < k := by rw [hu.digitsEq]; exact hd i hi
    have hsame : rank k (digits u) n = rank k (digits s) n := rank_congr (fun i _ => hu.digitsEq i)
    have tested : Before k n v target (rank k (digits s) n + 1) := by
      intro f hf hlt hc
      by_cases h : rank k f n < rank k (digits s) n
      · exact before f hf h hc
      · exact hbad ((candidate_congr (eq_of_rank_eq hf hd (by omega))).mp hc)
    obtain ⟨tc, w, hcnt, hw⟩ := carry_spec (v := v) hu.toInputFrame hflag hactive hdu
    refine ⟨_, w, .seq hrun (.no guard hcnt), hw.toInputFrame, ?_⟩
    rcases hw.status with ⟨hwa, hwd, hwr⟩ | ⟨hwa, hwe⟩
    · rw [hsame] at hwr
      refine ⟨.working hwa hw.found hwd (by rwa [hwr]), ?_⟩
      simp [searchFuel, hwa, ha, hwr]
      omega
    · rw [hsame] at hwe
      refine ⟨.exhausted hwa hw.found (fun f hf => tested f hf (by rw [hwe]; exact rank_lt hf)), ?_⟩
      simp [searchFuel, hwa, ha, Nat.sub_pos_of_lt hr]

def CandidateAnswer (k n : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) : Prop :=
  (s.natReg 2 = 1 ∧ Bounded k n s.result ∧ Candidate n v target s.result) ∨
    (s.natReg 2 = 0 ∧ (k < n ∨ Impossible k n v target))

theorem execCandidate (k n : ℕ) (v : ℕ → Vector) (target : Vector) :
    ∃ t u, RamExec k v target code (start k n) t u ∧
      u.natReg 3 = 0 ∧ CandidateAnswer k n v target u := by
  let s := RamOp.evalList k v target (start k n) initialization
  have hs : InputFrame k n target s := by
    constructor
    · simp [s, initialization, RamOp.evalList, RamOp.eval, start]
    · simp [s, initialization, RamOp.evalList, RamOp.eval, start]
    · simp [s, initialization, RamOp.evalList, RamOp.eval]
    · simp [s, initialization, RamOp.evalList, RamOp.eval]
    · simp [s, initialization, RamOp.evalList, RamOp.eval]
    · intro c
      fin_cases c <;> simp [s, initialization, RamOp.evalList, RamOp.eval]
    · simp [s, initialization, RamOp.evalList, RamOp.eval]
  have hflag : s.natReg 2 = 0 := by simp [s, initialization, RamOp.evalList, RamOp.eval]
  have ha : s.natReg 6 = 1 := by simp [s, initialization, RamOp.evalList, RamOp.eval]
  have d0 (i : ℕ) : digits s i = 0 := by
    simp (disch := omega) [s, digits, initialization, RamOp.evalList, RamOp.eval, start,
      show 64+i ≠ 1 by omega]
  have initialRun := RamExec.ops k v target (start k n) initialization
  by_cases hnk : n ≤ k
  · let I := fun w => InputFrame k n target w ∧ SearchStatus k n v target w
    have one : ∀ w, I w → (RamTest.natLE 4 6).holds w →
        ∃ m u, RamExec k v target searchOne w m u ∧ I u ∧ searchFuel k n u < searchFuel k n w := by
      rintro w ⟨hw, hst⟩ htest
      cases hst with
      | working h₁ h₂ h₃ h₄ =>
        obtain ⟨t, u, hrun, hu, hstat, hfu⟩ := searchOne_spec hw h₂ h₁ h₃ h₄
        exact ⟨t, u, hrun, ⟨hu, hstat⟩, hfu⟩
      | accepted h₁ => simp [RamTest.holds, hw.oreg, h₁] at htest
      | exhausted h₁ => simp [RamTest.holds, hw.oreg, h₁] at htest
    have hinit : I s := ⟨hs, .working ha hflag (fun i hi => by rw [d0]; omega)
      (by simp [Before, rank_zero_of (fun i _ => d0 i)])⟩
    obtain ⟨t, u, hloop, ⟨hu, hstat⟩, hstop⟩ := RamExec.loop_of_decreasing I (searchFuel k n) one s hinit
    have htest : (RamTest.natLE 1 0).holds s := by simpa [RamTest.holds, hs.kreg, hs.nreg] using hnk
    refine ⟨_, u, .seq initialRun (.yes htest hloop), hu.zreg, ?_⟩
    cases hstat with
    | working h₁ => exact False.elim (hstop (by simp [RamTest.holds, hu.oreg, h₁]))
    | accepted h₁ h₂ h₃ h₄ => exact Or.inl ⟨h₂, h₃, h₄⟩
    | exhausted h₁ h₂ h₃ => exact Or.inr ⟨h₂, Or.inr h₃⟩
  · have htest : ¬ (RamTest.natLE 1 0).holds s := by simpa [RamTest.holds, hs.kreg, hs.nreg] using hnk
    exact ⟨_, s, .seq initialRun (.no htest (.skip s)), hs.zreg, Or.inr ⟨hflag, Or.inl (by omega)⟩⟩

end VectorFallback

end OMA.S_mo_198895

open Filter Asymptotics

namespace VectorAsymptotic

theorem growthLittleO (C : ℕ) :
    (fun k : ℕ => ((C * (k + 1) ^ 4 : ℕ) : ℝ)) =o[atTop] (fun k => (k : ℝ) ^ 5) := by
  have hpow : (fun k : ℕ => (k : ℝ) ^ 4) =o[atTop] (fun k => (k : ℝ) ^ 5) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 4 < 5 by decide)).natCast_atTop
  refine IsBigO.trans_isLittleO ?_ hpow
  refine isBigO_iff.mpr ⟨16 * (C : ℝ), (eventually_ge_atTop (1 : ℕ)).mono ?_⟩
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    (C : ℝ) * ((k : ℝ) + 1) ^ 4 ≤ (C : ℝ) * (2 * k) ^ 4 := by
      gcongr
      linarith
    _ = 16 * (C : ℝ) * (k : ℝ) ^ 4 := by ring


end VectorAsymptotic

namespace OMA.S_mo_198895.VectorDispatch

open Filter Asymptotics

private def enter : RamOp := .natConst 63 5
private def restore : RamOp := .natConst 63 0
private def lower : RamTest := .natLE 1 63
private def upper : RamTest := .natLE 63 1

/-- Compare the input size to five, then restore the scratch register before running either branch. -/
def dispatch (fast fallback : RamCode) : RamCode :=
  .seq (.op enter)
    (.branch lower (.branch upper (.seq (.op restore) fast) (.seq (.op restore) fallback))
      (.seq (.op restore) fallback))

private theorem dispatch_run {fast fallback : RamCode} {k n t : ℕ} {v : ℕ → Vector}
    {target : Vector} {u : State}
    (h : RamExec k v target (if n = 5 then fast else fallback) (start k n) t u) :
    ∃ total, RamExec k v target (dispatch fast fallback) (start k n) total u ∧ total ≤ t + 6 := by
  let s := enter.eval k v target (start k n)
  have hs : restore.eval k v target s = start k n := by
    change {start k n with natReg := Function.update (Function.update (start k n).natReg 63 5) 63 0} =
      start k n
    rw [Function.update_idem]
    have hzero : (start k n).natReg 63 = 0 := by simp [start]
    rw [← hzero, Function.update_eq_self]
  have hl : lower.holds s ↔ n ≤ 5 := by simp [lower, s, enter, RamTest.holds, RamOp.eval, start]
  have hu : upper.holds s ↔ 5 ≤ n := by simp [upper, s, enter, RamTest.holds, RamOp.eval, start]
  let restFast := RamCode.seq (.op restore) fast
  let restFallback := RamCode.seq (.op restore) fallback
  have henter : RamExec k v target (.op enter) (start k n) 1 s := .op _ _
  have hrestore : RamExec k v target (.op restore) s 1 (start k n) := by
    rw [← hs]
    exact .op _ _
  change ∃ total,
    RamExec k v target (.seq (.op enter) (.branch lower (.branch upper restFast restFallback)
      restFallback)) (start k n) total u ∧ total ≤ t + 6
  by_cases hn : n = 5
  · have hf : RamExec k v target restFast s (1 + t) u := .seq hrestore (by simpa [hn] using h)
    exact ⟨1 + (1 + (1 + (1 + t) + 1) + 1),
      .seq henter (.yes (hl.mpr (by omega)) (.yes (hu.mpr (by omega)) hf)), by omega⟩
  · have hb : RamExec k v target restFallback s (1 + t) u :=
      .seq hrestore (by simpa [hn] using h)
    by_cases hle : n ≤ 5
    · exact ⟨1 + (1 + (1 + (1 + t)) + 1),
        .seq henter (.yes (hl.mpr hle) (.no (by rw [hu]; omega) hb)), by omega⟩
    · exact ⟨1 + (1 + (1 + t)), .seq henter (.no (by rwa [hl]) hb), by omega⟩

/-- Assemble the two branch contracts into the registered algorithmic target. -/
theorem assemble (fast fallback : RamCode) (C : ℕ)
    (fastCorrect : ∀ (k : ℕ) (v : ℕ → Vector) (target : Vector), ∃ t u,
      RamExec k v target fast (start k 5) t u ∧ t ≤ C * (k + 1) ^ 4 ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k 5 v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k 5 v target (fun i => u.result i.val)))
    (fallbackCorrect : ∀ (k n : ℕ) (v : ℕ → Vector) (target : Vector), n ≠ 5 → ∃ t u,
      RamExec k v target fallback (start k n) t u ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k n v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k n v target (fun i => u.result i.val))) :
    ∃ (prog : List Instruction) (g : ℕ → ℕ),
      (fun k : ℕ => (g k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ 5) ∧
      ∀ (k n : ℕ) (v : ℕ → Vector) (target : Vector), ∃ t : ℕ,
        (n = 5 → t ≤ g k) ∧
        CorrectAnswer prog k n v target ((step prog k v target)^[t] (start k n)) := by
  refine ⟨(dispatch fast fallback).program 2 3, fun k => (C + 7) * (k + 1) ^ 4,
    VectorAsymptotic.growthLittleO (C + 7), ?_⟩
  intro k n v target
  by_cases hn : n = 5
  · subst n
    obtain ⟨t, u, hrun, hbound, hreject, haccept⟩ := fastCorrect k v target
    have hbranch : RamExec k v target (if (5 : ℕ) = 5 then fast else fallback) (start k 5) t u :=
      by simpa using hrun
    obtain ⟨total, htotal, hcost⟩ := dispatch_run hbranch
    refine ⟨total + 1, fun _ => ?_, htotal.finish hreject haccept⟩
    have hp : 1 ≤ (k + 1) ^ 4 := Nat.succ_le_of_lt (by positivity)
    have h7 : 7 ≤ 7 * (k + 1) ^ 4 := by simpa using Nat.mul_le_mul_left 7 hp
    change total + 1 ≤ (C + 7) * (k + 1) ^ 4
    rw [Nat.add_mul]
    omega
  · obtain ⟨t, u, hrun, hreject, haccept⟩ := fallbackCorrect k n v target hn
    have hbranch : RamExec k v target (if n = 5 then fast else fallback) (start k n) t u :=
      by simpa [hn] using hrun
    obtain ⟨total, htotal, _⟩ := dispatch_run hbranch
    exact ⟨total + 1, fun h => (hn h).elim, htotal.finish hreject haccept⟩


end OMA.S_mo_198895.VectorDispatch

namespace OMA.S_mo_198895.VectorSearch

open scoped BigOperators

/-- Zero encodes an empty set. A positive code names the greatest qualifying input index. -/
def BestFor (p : ℕ → Prop) (code : ℕ) : Prop :=
  (code = 0 ∨ ∃ i, p i ∧ code = i + 1) ∧ ∀ i, p i → i + 1 ≤ code

theorem bestFor_empty {p : ℕ → Prop} (hp : ∀ i, ¬ p i) : BestFor p 0 :=
  ⟨Or.inl rfl, fun i hi => (hp i hi).elim⟩

theorem bestFor_singleton {p : ℕ → Prop} {j : ℕ} (hp : ∀ i, p i ↔ i = j) :
    BestFor p (j + 1) := by
  refine ⟨Or.inr ⟨j, (hp j).mpr rfl, rfl⟩, ?_⟩
  intro i hi
  rw [(hp i).mp hi]

theorem BestFor.congr {p q : ℕ → Prop} {code : ℕ} (h : BestFor p code)
    (hpq : ∀ i, p i ↔ q i) : BestFor q code := by
  refine ⟨?_, fun i hi => h.2 i ((hpq i).mpr hi)⟩
  rcases h.1 with he | ⟨i, hi, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨i, (hpq i).mp hi, he⟩

theorem BestFor.max {p q : ℕ → Prop} {a b : ℕ} (ha : BestFor p a)
    (hb : BestFor q b) : BestFor (fun i => p i ∨ q i) (max a b) := by
  constructor
  · by_cases hab : a ≤ b
    · rw [max_eq_right hab]
      rcases hb.1 with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inr hi, h⟩
    · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hab))]
      rcases ha.1 with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inl hi, h⟩
  · intro i hi
    rcases hi with hi | hi
    · exact (ha.2 i hi).trans (le_max_left a b)
    · exact (hb.2 i hi).trans (le_max_right a b)

theorem BestFor.exists_gt_iff {p : ℕ → Prop} {code d : ℕ} (h : BestFor p code) :
    d + 1 < code ↔ ∃ e, d < e ∧ p e := by
  constructor
  · intro hl
    rcases h.1 with hzero | ⟨i, hi, hcode⟩
    · omega
    · exact ⟨i, by omega, hi⟩
  · rintro ⟨i, hi, hp⟩
    exact (Nat.succ_lt_succ hi).trans_le (h.2 i hp)

theorem BestFor.decode {p : ℕ → Prop} {code d : ℕ} (h : BestFor p code)
    (hd : d + 1 < code) : d < code - 1 ∧ p (code - 1) := by
  rcases h.1 with hzero | ⟨i, hi, hcode⟩
  · omega
  · have heq : code - 1 = i := by omega
    exact ⟨by omega, heq.symm ▸ hi⟩

abbrev AxisRank := Fin 3 → ℕ → ℕ

def AtCell (k : ℕ) (rank : AxisRank) (x y z i : ℕ) : Prop :=
  i < k ∧ rank 0 i = x ∧ rank 1 i = y ∧ rank 2 i = z

def InOrthant (k : ℕ) (rank : AxisRank) (x y z i : ℕ) : Prop :=
  i < k ∧ x ≤ rank 0 i ∧ y ≤ rank 1 i ∧ z ≤ rank 2 i

theorem orthant_split (k : ℕ) (rank : AxisRank) (x y z i : ℕ) :
    InOrthant k rank x y z i ↔
      AtCell k rank x y z i ∨ InOrthant k rank (x + 1) y z i ∨
        InOrthant k rank x (y + 1) z i ∨ InOrthant k rank x y (z + 1) i := by
  unfold InOrthant AtCell
  constructor
  · rintro ⟨hi, hx, hy, hz⟩
    by_cases ex : x = rank 0 i
    · by_cases ey : y = rank 1 i
      · by_cases ez : z = rank 2 i
        · exact Or.inl ⟨hi, ex.symm, ey.symm, ez.symm⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hi, hx, hy, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hi, hx, by omega, hz⟩))
    · exact Or.inr (Or.inl ⟨hi, by omega, hy, hz⟩)
  · rintro (⟨hi, hx, hy, hz⟩ | ⟨hi, hx, hy, hz⟩ | ⟨hi, hx, hy, hz⟩ | ⟨hi, hx, hy, hz⟩)
    all_goals exact ⟨hi, by omega, by omega, by omega⟩

theorem suffix_cell_step {k x y z a b c d : ℕ} {rank : AxisRank}
    (ha : BestFor (AtCell k rank x y z) a)
    (hb : BestFor (InOrthant k rank (x + 1) y z) b)
    (hc : BestFor (InOrthant k rank x (y + 1) z) c)
    (hd : BestFor (InOrthant k rank x y (z + 1)) d) :
    BestFor (InOrthant k rank x y z) (max a (max b (max c d))) :=
  (ha.max (hb.max (hc.max hd))).congr fun i => (orthant_split k rank x y z i).symm

theorem suffix_cell_boundary {k x y z : ℕ} {rank : AxisRank}
    (hRank : ∀ axis i, i < k → rank axis i < k)
    (h : k ≤ x ∨ k ≤ y ∨ k ≤ z) : BestFor (InOrthant k rank x y z) 0 := by
  apply bestFor_empty
  rintro i ⟨hi, hx, hy, hz⟩
  rcases h with h | h | h
  · have := hRank 0 i hi
    omega
  · have := hRank 1 i hi
    omega
  · have := hRank 2 i hi
    omega

theorem cell_seed {k x y z i : ℕ} {rank : AxisRank}
    (hInj : ∀ a b, a < k → b < k → rank 0 a = rank 0 b → a = b)
    (hi : AtCell k rank x y z i) : BestFor (AtCell k rank x y z) (i + 1) := by
  apply bestFor_singleton
  intro j
  constructor
  · intro hj
    exact hInj j i hj.1 hi.1 (hj.2.1.trans hi.2.1.symm)
  · rintro rfl
    exact hi

/-- At each sweep position the half-open interval of qualifying ranks is
    `[lo, k)`. A smaller real threshold can only lower its left endpoint. -/
def ThresholdRank (k : ℕ) (coord : ℕ → ℝ) (need : ℝ) (lo : ℕ) : Prop :=
  lo ≤ k ∧ ∀ r, r < k → (need ≤ coord r ↔ lo ≤ r)

theorem sweep_init {k : ℕ} {coord : ℕ → ℝ} {need : ℝ} :
    ∀ r, k ≤ r → r < k → need ≤ coord r := by
  intro r h₁ h₂
  omega

theorem ThresholdRank.lower {k lo : ℕ} {coord : ℕ → ℝ} {old new : ℝ}
    (h : ThresholdRank k coord old lo) (hn : new ≤ old) :
    ∀ r, lo ≤ r → r < k → new ≤ coord r :=
  fun r hlo hr => hn.trans ((h.2 r hr).mpr hlo)

theorem sweep_decrease {k lo : ℕ} {coord : ℕ → ℝ} {need : ℝ}
    (hlo : 0 < lo) (hpass : need ≤ coord (lo - 1))
    (hqual : ∀ r, lo ≤ r → r < k → need ≤ coord r) :
    ∀ r, lo - 1 ≤ r → r < k → need ≤ coord r := by
  intro r h rlt
  by_cases he : lo - 1 = r
  · exact he ▸ hpass
  · exact hqual r (by omega) rlt

theorem sweep_finish {k lo : ℕ} {coord : ℕ → ℝ} {need : ℝ}
    (hlo : lo ≤ k)
    (hmono : ∀ r s, r ≤ s → s < k → coord r ≤ coord s)
    (hqual : ∀ r, lo ≤ r → r < k → need ≤ coord r)
    (hstop : lo = 0 ∨ coord (lo - 1) < need) :
    ThresholdRank k coord need lo := by
  refine ⟨hlo, fun r hr => ⟨?_, fun h => hqual r h hr⟩⟩
  intro h
  rcases hstop with hzero | hfail
  · omega
  · by_contra! hlt
    have hle := hmono r (lo - 1) (by omega) (by omega)
    exact (not_le_of_gt hfail) (h.trans hle)

theorem sweep_next_need {k r s : ℕ} {coord : ℕ → ℝ} {residual : ℝ}
    (hmono : ∀ r s, r ≤ s → s < k → coord r ≤ coord s) (hrs : r ≤ s)
    (hs : s < k) : residual - coord s ≤ residual - coord r :=
  sub_le_sub_left (hmono r s hrs hs) residual

theorem orthant_iff_dominates {k : ℕ} {rank order : AxisRank}
    {v : ℕ → Fin 3 → ℝ} {need : Fin 3 → ℝ} {x y z i : ℕ}
    (hRank : ∀ axis j, j < k → rank axis j < k)
    (hInv : ∀ axis j, j < k → order axis (rank axis j) = j)
    (hx : ThresholdRank k (fun r => v (order 0 r) 0) (need 0) x)
    (hy : ThresholdRank k (fun r => v (order 1 r) 1) (need 1) y)
    (hz : ThresholdRank k (fun r => v (order 2 r) 2) (need 2) z) :
    InOrthant k rank x y z i ↔ i < k ∧ ∀ axis, need axis ≤ v i axis := by
  rcases lt_or_ge i k with hi | hi
  · have h0 := hx.2 (rank 0 i) (hRank 0 i hi)
    have h1 := hy.2 (rank 1 i) (hRank 1 i hi)
    have h2 := hz.2 (rank 2 i) (hRank 2 i hi)
    simp only [hInv _ i hi] at h0 h1 h2
    unfold InOrthant
    constructor
    · rintro ⟨_, hX, hY, hZ⟩
      exact ⟨hi, fun axis => by
        fin_cases axis
        · exact h0.mpr hX
        · exact h1.mpr hY
        · exact h2.mpr hZ⟩
    · rintro ⟨_, h⟩
      exact ⟨hi, h0.mp (h 0), h1.mp (h 1), h2.mp (h 2)⟩
  · simp [InOrthant, Nat.not_lt.mpr hi]

theorem increasing_witness {k n : ℕ} {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ}
    {f : Fin n → ℕ} (hf : Function.Injective f)
    (hb : ∀ i, f i < k) (hs : ∀ axis, target axis ≤ ∑ i, v (f i) axis) :
    ∃ g : Fin n → ℕ, StrictMono g ∧ (∀ i, g i < k) ∧
      ∀ axis, target axis ≤ ∑ i, v (g i) axis := by
  let e : Fin n ↪ ℕ := ⟨f, hf⟩
  let s := Finset.univ.map e
  have card : s.card = n := by simp [s]
  let g := s.orderEmbOfFin card
  refine ⟨g, g.strictMono, ?_, ?_⟩
  · intro i
    have hi : g i ∈ s := s.orderEmbOfFin_mem card i
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    exact hj ▸ hb j
  · intro axis
    have hreindex : ∑ i, v (g i) axis = ∑ i, v (f i) axis := by
      calc
        (∑ i, v (g i) axis) = ∑ j ∈ s, v j axis := by
          rw [← Finset.map_orderEmbOfFin_univ s card, Finset.sum_map]
          rfl
        _ = ∑ i, v (f i) axis := Finset.sum_map _ _ _
    rw [hreindex]
    exact hs axis

def indices5 (a b c d e : ℕ) : Fin 5 → ℕ := ![a, b, c, d, e]

theorem indices5_strict {a b c d e : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) : StrictMono (indices5 a b c d e) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [indices5] <;> omega

theorem indices5_bound {k a b c d e : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hek : e < k) : ∀ i, indices5 a b c d e i < k := by
  intro i
  fin_cases i <;> simp [indices5] <;> omega

theorem indices5_sum (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (a b c d e : ℕ) :
    (∑ i, v (indices5 a b c d e i) axis) =
      v a axis + v b axis + v c axis + v d axis + v e axis := by
  simp [Fin.sum_univ_succ, indices5, add_assoc]

theorem indices5_feasible {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ}
    {a b c d e : ℕ} :
    (∀ axis, target axis - v a axis - v b axis - v c axis - v d axis ≤ v e axis) ↔
      (∀ axis, target axis ≤ ∑ i, v (indices5 a b c d e i) axis) := by
  constructor <;> intro h axis
  · rw [indices5_sum]
    have := h axis
    linarith
  · have hAxis := h axis
    rw [indices5_sum] at hAxis
    linarith

theorem increasing_five {k : ℕ} {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ}
    {f : Fin 5 → ℕ} (hf : Function.Injective f)
    (hb : ∀ i, f i < k) (hs : ∀ axis, target axis ≤ ∑ i, v (f i) axis) :
    ∃ a b c d e : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < k ∧
      ∀ axis, target axis - v a axis - v b axis - v c axis - v d axis ≤ v e axis := by
  obtain ⟨g, hm, hg, hs⟩ := increasing_witness hf hb hs
  refine ⟨g 0, g 1, g 2, g 3, g 4,
    hm (by decide), hm (by decide), hm (by decide), hm (by decide), hg 4, ?_⟩
  apply indices5_feasible.mpr
  have he : indices5 (g 0) (g 1) (g 2) (g 3) (g 4) = g := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using hs

/-- A suffix table that satisfies the seeded recurrence has the maximum-index
    semantics at every address, including the three sentinel faces. -/
theorem suffix_correct_from_recurrence {k : ℕ} {rank : AxisRank}
    (hRank : ∀ axis i, i < k → rank axis i < k)
    (seed table : ℕ → ℕ → ℕ → ℕ)
    (hseed : ∀ x y z, x < k → y < k → z < k →
      BestFor (AtCell k rank x y z) (seed x y z))
    (hboundary : ∀ x y z, x ≤ k → y ≤ k → z ≤ k →
      (x = k ∨ y = k ∨ z = k) → table x y z = 0)
    (hrec : ∀ x y z, x < k → y < k → z < k → table x y z =
      max (seed x y z) (max (table (x + 1) y z) (max (table x (y + 1) z)
        (table x y (z + 1))))) :
    ∀ x y z, x ≤ k → y ≤ k → z ≤ k →
      BestFor (InOrthant k rank x y z) (table x y z) := by
  have h : ∀ m x y z : ℕ, x ≤ k → y ≤ k → z ≤ k →
      (k - x) + (k - y) + (k - z) = m →
      BestFor (InOrthant k rank x y z) (table x y z) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y z hx hy hz hm
      by_cases he : x = k ∨ y = k ∨ z = k
      · rw [hboundary x y z hx hy hz he]
        exact suffix_cell_boundary hRank (by omega)
      · have hX : x < k := by omega
        have hY : y < k := by omega
        have hZ : z < k := by omega
        rw [hrec x y z hX hY hZ]
        apply suffix_cell_step (hseed x y z hX hY hZ)
        · exact ih _ (by omega) (x + 1) y z (by omega) hy hz rfl
        · exact ih _ (by omega) x (y + 1) z hx (by omega) hz rfl
        · exact ih _ (by omega) x y (z + 1) hx hy (by omega) rfl
  exact fun x y z hx hy hz => h _ x y z hx hy hz rfl

/-- The machine moves left from a qualifying suffix until its predecessor
    fails. At zero there is no predecessor to read. -/
noncomputable def sweepLeft (coord : ℕ → ℝ) (need : ℝ) : ℕ → ℕ
  | 0 => 0
  | lo + 1 => if need ≤ coord lo then sweepLeft coord need lo else lo + 1

theorem sweepLeft_correct {k : ℕ} {coord : ℕ → ℝ} {need : ℝ}
    (hmono : ∀ r s, r ≤ s → s < k → coord r ≤ coord s)
    {start : ℕ} (hstart : start ≤ k)
    (hqual : ∀ r, start ≤ r → r < k → need ≤ coord r) :
    sweepLeft coord need start ≤ start ∧
      ThresholdRank k coord need (sweepLeft coord need start) := by
  induction start with
  | zero =>
    rw [sweepLeft]
    exact ⟨Nat.le_refl 0, sweep_finish hstart hmono hqual (Or.inl rfl)⟩
  | succ lo ih =>
    rw [sweepLeft]
    by_cases hp : need ≤ coord lo
    · rw [if_pos hp]
      have hnext : ∀ r, lo ≤ r → r < k → need ≤ coord r := by
        apply sweep_decrease (by omega : 0 < lo + 1) hp hqual
      obtain ⟨hle, hs⟩ := ih (by omega) hnext
      exact ⟨hle.trans (Nat.le_succ lo), hs⟩
    · rw [if_neg hp]
      exact ⟨Nat.le_refl _, sweep_finish hstart hmono hqual (Or.inr (by simpa using hp))⟩

/-- A downward-moving cursor consumes one unit of its initial budget per
    decrement, independently of how the movements are split across queries. -/
theorem sweep_decrease_budget {initial intermediate final : ℕ}
    (h₁ : intermediate ≤ initial) (h₂ : final ≤ intermediate) :
    (initial - intermediate) + (intermediate - final) = initial - final := by omega

def FifthFits (k : ℕ) (v : ℕ → Fin 3 → ℝ) (target : Fin 3 → ℝ)
    (a b c d e : ℕ) : Prop :=
  e < k ∧ ∀ axis, target axis - v a axis - v b axis - v c axis - v d axis ≤ v e axis

theorem query_best {k : ℕ} {rank order : AxisRank}
    {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ} {a b c d x y z code : ℕ}
    (hRank : ∀ axis i, i < k → rank axis i < k)
    (hInv : ∀ axis i, i < k → order axis (rank axis i) = i)
    (hx : ThresholdRank k (fun r => v (order 0 r) 0)
      (target 0 - v a 0 - v b 0 - v c 0 - v d 0) x)
    (hy : ThresholdRank k (fun r => v (order 1 r) 1)
      (target 1 - v a 1 - v b 1 - v c 1 - v d 1) y)
    (hz : ThresholdRank k (fun r => v (order 2 r) 2)
      (target 2 - v a 2 - v b 2 - v c 2 - v d 2) z)
    (htable : BestFor (InOrthant k rank x y z) code) :
    BestFor (FifthFits k v target a b c d) code :=
  htable.congr fun _ => orthant_iff_dominates
    (need := fun axis => target axis - v a axis - v b axis - v c axis - v d axis)
    hRank hInv hx hy hz

/-- The successful query produces the actual output tuple, with the same order
    as the machine's output slots. -/
theorem query_accept {k : ℕ} {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ}
    {a b c d code : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (htable : BestFor (FifthFits k v target a b c d) code) (hfound : d + 1 < code) :
    let f := indices5 a b c d (code - 1)
    Function.Injective f ∧ (∀ i, f i < k) ∧
      ∀ axis, target axis ≤ ∑ i, v (f i) axis := by
  obtain ⟨hde, hek, hfit⟩ := htable.decode hfound
  exact ⟨(indices5_strict hab hbc hcd hde).injective,
    indices5_bound hab hbc hcd hde hek, indices5_feasible.mp hfit⟩

/-- If every enumerated fourth index fails its best-fifth query, no indexed
    five-vector witness exists. -/
theorem queries_reject {k : ℕ} {v : ℕ → Fin 3 → ℝ} {target : Fin 3 → ℝ}
    (query : ℕ → ℕ → ℕ → ℕ → ℕ)
    (htable : ∀ a b c d, a < b → b < c → c < d → d < k →
      BestFor (FifthFits k v target a b c d) (query a b c d))
    (hmiss : ∀ a b c d, a < b → b < c → c < d → d < k → query a b c d ≤ d + 1) :
    ¬ ∃ f : Fin 5 → ℕ, Function.Injective f ∧ (∀ i, f i < k) ∧
      ∀ axis, target axis ≤ ∑ i, v (f i) axis := by
  rintro ⟨f, hinj, hb, hsum⟩
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hek, hfit⟩ := increasing_five hinj hb hsum
  have hdk := hde.trans hek
  have hfail := hmiss a b c d hab hbc hcd hdk
  have hfound := (htable a b c d hab hbc hcd hdk).exists_gt_iff.mpr ⟨e, hde, hek, hfit⟩
  omega

def LowerEntry (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (j i : ℕ) : Prop :=
  v j axis < v i axis ∨ (v j axis = v i axis ∧ j < i)

theorem lowerEntry_irrefl (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (i : ℕ) :
    ¬ LowerEntry v axis i i := by simp [LowerEntry]

theorem LowerEntry.trans {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {i j r : ℕ}
    (hij : LowerEntry v axis i j) (hjr : LowerEntry v axis j r) : LowerEntry v axis i r := by
  rcases hij with hij | ⟨hij, hij'⟩
  · rcases hjr with hjr | ⟨hjr, _⟩
    · exact Or.inl (hij.trans hjr)
    · exact Or.inl (hij.trans_le hjr.le)
  · rcases hjr with hjr | ⟨hjr, hjr'⟩
    · exact Or.inl (hij.le.trans_lt hjr)
    · exact Or.inr ⟨hij.trans hjr, hij'.trans hjr'⟩

theorem lowerEntry_total {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {i j : ℕ}
    (hne : i ≠ j) : LowerEntry v axis i j ∨ LowerEntry v axis j i := by
  rcases lt_trichotomy (v i axis) (v j axis) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
  · exact Or.inr (Or.inl h)

noncomputable def rankAt (k : ℕ) (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (i : ℕ) : ℕ :=
  open Classical in ((Finset.range k).filter (fun j => LowerEntry v axis j i)).card

theorem rankAt_zero (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (i : ℕ) : rankAt 0 v axis i = 0 := by
  classical
  simp [rankAt]

theorem rankAt_succ (v : ℕ → Fin 3 → ℝ) (axis : Fin 3) (i j : ℕ) :
    open Classical in
    rankAt (j + 1) v axis i = rankAt j v axis i + if LowerEntry v axis j i then 1 else 0 := by
  classical
  unfold rankAt
  have hr : Finset.range (j + 1) = insert j (Finset.range j) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hr, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rankAt_bound {k : ℕ} {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {i : ℕ}
    (hi : i < k) : rankAt k v axis i < k := by
  classical
  conv => rhs; rw [← Finset.card_range k]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hm : i ∈ (Finset.range k).filter (fun j => LowerEntry v axis j i) := by
    rw [he]
    exact Finset.mem_range.mpr hi
  exact lowerEntry_irrefl v axis i (Finset.mem_filter.mp hm).2

theorem rankAt_strict {k : ℕ} {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {i j : ℕ}
    (hi : i < k) (hij : LowerEntry v axis i j) : rankAt k v axis i < rankAt k v axis j := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro p hp
    obtain ⟨hpk, hpi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpk, hpi.trans hij⟩
  · intro he
    have hm : i ∈ (Finset.range k).filter (fun p => LowerEntry v axis p i) := by
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hij⟩
    exact lowerEntry_irrefl v axis i (Finset.mem_filter.mp hm).2

theorem rankAt_injective {k : ℕ} {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {i j : ℕ}
    (hi : i < k) (hj : j < k) (he : rankAt k v axis i = rankAt k v axis j) : i = j := by
  by_contra h
  rcases lowerEntry_total (v := v) (axis := axis) h with hij | hji
  · exact (rankAt_strict hi hij).ne he
  · exact (rankAt_strict hj hji).ne he.symm

theorem rankAt_surjective {k : ℕ} {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {r : ℕ} (hr : r < k) :
    ∃ i, i < k ∧ rankAt k v axis i = r := by
  let f : Fin k → Fin k := fun i => ⟨rankAt k v axis i, rankAt_bound i.isLt⟩
  have hF : Function.Injective f := by
    intro i j he
    exact Fin.ext (rankAt_injective i.isLt j.isLt (congrArg Fin.val he))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hF) ⟨r, hr⟩
  exact ⟨i, i.isLt, congrArg Fin.val hi⟩

theorem rankAt_sorted {k : ℕ} {v : ℕ → Fin 3 → ℝ} {axis : Fin 3} {order : ℕ → ℕ}
    (horder : ∀ r, r < k → order r < k ∧ rankAt k v axis (order r) = r)
    {r s : ℕ} (hrs : r ≤ s) (hs : s < k) : v (order r) axis ≤ v (order s) axis := by
  apply le_of_not_gt
  intro h
  have hlt := rankAt_strict (horder s hs).1 (Or.inl h : LowerEntry v axis (order s) (order r))
  rw [(horder s hs).2, (horder r (hrs.trans_lt hs)).2] at hlt
  omega

theorem packed_lt {stride x y x' y' : ℕ} (hy : y < stride) (hx : x < x') :
    x * stride + y < x' * stride + y' := by
  calc
    x * stride + y < (x + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ x' * stride := Nat.mul_le_mul_right stride hx
    _ ≤ x' * stride + y' := Nat.le_add_right _ _

theorem packed_inj {stride x y x' y' : ℕ} (hy : y < stride) (hy' : y' < stride)
    (he : x * stride + y = x' * stride + y') : x = x' ∧ y = y' := by
  have hx : x = x' := by
    rcases lt_trichotomy x x' with hl | h | hg
    · exact ((packed_lt (y' := y') hy hl).ne he).elim
    · exact h
    · exact ((packed_lt (y' := y) hy' hg).ne he.symm).elim
  exact ⟨hx, by rw [hx] at he; omega⟩

def cubeOffset (side x y z : ℕ) : ℕ :=
  (x * side + y) * side + z

theorem cubeOffset_inj {side x y z x' y' z' : ℕ}
    (hy : y < side) (hy' : y' < side) (hz : z < side) (hz' : z' < side)
    (he : cubeOffset side x y z = cubeOffset side x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hxy, hzz⟩ := packed_inj hz hz' he
  obtain ⟨hx, hyy⟩ := packed_inj hy hy' hxy
  exact ⟨hx, hyy, hzz⟩

theorem cubeOffset_as_offsets (side x y z : ℕ) :
    cubeOffset side x y z = x * (side * side) + y * side + z := by
  simp [cubeOffset, Nat.add_mul, Nat.mul_assoc]

theorem cubeOffset_bound {side x y z : ℕ} (hx : x < side) (hy : y < side) (hz : z < side) :
    cubeOffset side x y z < side * (side * side) := by
  unfold cubeOffset
  have hxy : x * side + y < side * side := by
    simpa using (packed_lt (y' := 0) hy hx)
  simpa [Nat.mul_assoc] using (packed_lt (y' := 0) hz hxy)

end OMA.S_mo_198895.VectorSearch

namespace OMA.S_mo_198895.VectorFallback

open scoped BigOperators

theorem valid_of_candidate {n k : ℕ} {v : ℕ → Vector} {target : Vector} {f : ℕ → ℕ}
    (candidate : Candidate n v target f) (bounds : ∀ i < n, f i < k) :
    Valid k n v target (fun i => f i.val) := by
  have mono : StrictMono (fun i : Fin n => f i.val) := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact candidate.1 i.val (Nat.zero_le _) (Nat.succ_lt_succ i.isLt)
  refine ⟨mono.injective, fun i => bounds i.val i.isLt, ?_⟩
  intro c
  simpa only [prefixSum, ← Fin.sum_univ_eq_sum_range] using candidate.2 c

theorem bounded_candidate_of_valid {n k : ℕ} {v : ℕ → Vector} {target : Vector}
    {f : Fin n → ℕ} (valid : Valid k n v target f) :
    ∃ g : ℕ → ℕ, Candidate n v target g ∧ ∀ i < n, g i < k := by
  obtain ⟨a,order,bounds,sums⟩ := VectorSearch.increasing_witness valid.1 valid.2.1 valid.2.2
  let g (i : ℕ) := if hi : i < n then a ⟨i,hi⟩ else 0
  have eq (i : Fin n) : g i.val = a i := by simp [g, i.isLt]
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i _ hi
    have hi' : i < n := by omega
    simpa [g,hi,hi'] using order (show (⟨i,hi'⟩ : Fin n) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)
  · intro c
    rw [prefixSum, ← Fin.sum_univ_eq_sum_range]
    simpa only [eq] using sums c
  · intro i hi
    simpa only [eq ⟨i,hi⟩] using bounds ⟨i,hi⟩

/-- The fallback returns a valid selection on acceptance and rules out every
valid selection on rejection. -/
theorem fallbackCorrect (k n : ℕ) (v : ℕ → Vector) (target : Vector) (_hn : n ≠ 5) :
    ∃ t u, RamExec k v target code (start k n) t u ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k n v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k n v target (fun i => u.result i.val)) := by
  obtain ⟨t,u,run,zero,status⟩ := execCandidate k n v target
  refine ⟨t,u,run,?_⟩
  rcases status with ⟨flag,bounds,accepted⟩ | ⟨flag,rejected⟩
  · exact ⟨by omega, fun _ => valid_of_candidate accepted bounds⟩
  · refine ⟨?_,by omega⟩
    rintro _ ⟨f,valid⟩
    rcases rejected with tooFew | exhausted
    · let g (i : Fin n) : Fin k := ⟨f i, valid.2.1 i⟩
      have inj : Function.Injective g := fun _ _ eq => valid.1 (congrArg Fin.val eq)
      have size := Fintype.card_le_of_injective g inj
      simp only [Fintype.card_fin] at size
      omega
    · obtain ⟨g,candidate,bounds⟩ := bounded_candidate_of_valid valid
      exact exhausted g bounds candidate

end OMA.S_mo_198895.VectorFallback

namespace OMA.S_mo_198895.VectorFive

open VectorSearch

abbrev kReg := 0
abbrev found := 2
abbrev zero := 3
abbrev one := 4
abbrev five := 5
abbrev last := 6
abbrev side := 7
abbrev area := 8

abbrev ranksX := 9
abbrev ranksY := 10
abbrev ranksZ := 11
abbrev orderX := 12
abbrev orderY := 13
abbrev orderZ := 14
abbrev lowerX := 15
abbrev lowerY := 16
abbrev lowerZ := 17
abbrev rows := 18
abbrev planes := 19
abbrev table := 20
abbrev tableLast := 21

abbrev i := 22
abbrev j := 23
abbrev rankCount := 24
abbrev a := 25
abbrev b := 26
abbrev c := 27
abbrev d := 28
abbrev countX := 29
abbrev countY := 30
abbrev countZ := 31
abbrev x := 32
abbrev y := 33
abbrev z := 34
abbrev addr := 35
abbrev offset := 36
abbrev planeOffset := 37
abbrev rowOffset := 38
abbrev code := 39
abbrev candidate := 40
abbrev next := 41
abbrev cursor := 42
abbrev predPoint := 43
abbrev scanning := 44
abbrev orderPos := 45
abbrev point := 46
abbrev best := 47
abbrev e := 48
abbrev slot := 49
abbrev clearAddr := 50

-- Real registers use a separate address space.
abbrev residual := 0
abbrev coord := 1
abbrev need := 2
abbrev compareCoord := 3

def blocks : List RamCode → RamCode
  | [] => .skip
  | code₁ :: rest => .seq code₁ (blocks rest)

def op (x : RamOp) : RamCode := .op x
def ops (xs : List RamOp) : RamCode := RamCode.ops xs

def set (dst value : ℕ) : RamCode := op (.natConst dst value)
def copy (dst src : ℕ) : RamCode := op (.natAdd dst src zero)
def inc (r : ℕ) : RamCode := op (.natAdd r r one)
def dec (r : ℕ) : RamCode := op (.natSub r r one)

/-- Run the body at indices zero through the inclusive bound, in increasing order. -/
def up (r bound : ℕ) (body : RamCode) : RamCode :=
  .seq (set r 0) (.loop (.natLE r bound) (.seq body (inc r)))

/-- Run the body with the counter ranging from its source value down through one. -/
def down (r startAt : ℕ) (body : RamCode) : RamCode :=
  .seq (copy r startAt) (.loop (.natLE one r) (.seq body (dec r)))

def load (dst base index : ℕ) : RamCode :=
  ops [.natAdd addr base index, .natLoad dst addr]

def store (base index src : ℕ) : RamCode :=
  ops [.natAdd addr base index, .natStore addr src]

/-- The two lookup arrays implement the row-major address using additions. -/
def cellAddr (rx ry rz : ℕ) : RamCode :=
  blocks [
    load planeOffset planes rx,
    load rowOffset rows ry,
    ops [.natAdd offset planeOffset rowOffset, .natAdd offset offset rz,
      .natAdd addr table offset]]

def loadCell (dst rx ry rz : ℕ) : RamCode :=
  .seq (cellAddr rx ry rz) (op (.natLoad dst addr))

def storeCell (rx ry rz src : ℕ) : RamCode :=
  .seq (cellAddr rx ry rz) (op (.natStore addr src))

/-- Rank, inverse order, and temporary threshold arrays each occupy three
    length-`k` blocks. The suffix cube follows the row and plane offsets. -/
def allocate : RamCode :=
  blocks [
    ops [.natSub last kReg one, .natAdd side kReg one, .natConst ranksX 64,
      .natAdd ranksY ranksX kReg, .natAdd ranksZ ranksY kReg,
      .natAdd orderX ranksZ kReg, .natAdd orderY orderX kReg, .natAdd orderZ orderY kReg,
      .natAdd lowerX orderZ kReg, .natAdd lowerY lowerX kReg, .natAdd lowerZ lowerY kReg,
      .natAdd rows lowerZ kReg, .natAdd planes rows side, .natAdd table planes side,
      .natConst next 0],
    up i kReg (blocks [store rows i next, op (.natAdd next next side)]),
    copy area next,
    set next 0,
    up i kReg (blocks [store planes i next, op (.natAdd next next area)]),
    ops [.natAdd tableLast table next, .natSub tableLast tableLast one,
      .natAdd clearAddr table zero],
    .loop (.natLE clearAddr tableLast) (ops [.natStore clearAddr zero, .natAdd clearAddr clearAddr one])]

/-- Stable ranks are counts of lower entries in the lexicographic order
    (coordinate, original index). Each count is computed in one linear scan. -/
def rankAxis (axis : Fin 3) (rankBase orderBase : ℕ) : RamCode :=
  up i last (blocks [
    ops [.readPoint coord i axis, .natConst rankCount 0],
    up j last (blocks [
      op (.readPoint compareCoord j axis),
      .branch (.realLE compareCoord coord)
        (.branch (.realLE coord compareCoord)
          (.branch (.natLE i j) .skip (inc rankCount))
          (inc rankCount))
        .skip]),
    store rankBase i rankCount,
    store orderBase rankCount i])

def seedCells : RamCode :=
  up i last (blocks [
    load x ranksX i, load y ranksY i, load z ranksZ i,
    op (.natAdd code i one), storeCell x y z code])

def takeMax : RamCode :=
  .branch (.natLE best candidate) (copy best candidate) .skip

def fillCell : RamCode :=
  blocks [
    ops [.natSub x countX one, .natSub y countY one, .natSub z countZ one],
    loadCell best x y z,
    op (.natAdd next x one), loadCell candidate next y z, takeMax,
    op (.natAdd next y one), loadCell candidate x next z, takeMax,
    op (.natAdd next z one), loadCell candidate x y next, takeMax,
    storeCell x y z best]

def fillSuffix : RamCode :=
  down countX kReg (down countY kReg (down countZ kReg fillCell))

def residualOps (axis : Fin 3) : List RamOp :=
  [.readTarget residual axis,
    .readPoint coord a axis, .realSub residual residual coord,
    .readPoint coord b axis, .realSub residual residual coord,
    .readPoint coord c axis, .realSub residual residual coord]

def sweepProbe (axis : Fin 3) (orderBase : ℕ) : List RamOp :=
  [.natSub next cursor one, .natAdd addr orderBase next, .natLoad predPoint addr,
    .readPoint compareCoord predPoint axis]

def sweepTick (axis : Fin 3) (orderBase : ℕ) : RamCode :=
  .branch (.natLE one cursor)
    (.seq (ops (sweepProbe axis orderBase))
      (.branch (.realLE need compareCoord) (copy cursor next) (set scanning 0)))
    (set scanning 0)

def sweepDown (axis : Fin 3) (orderBase : ℕ) : RamCode :=
  .loop (.natLE one scanning) (sweepTick axis orderBase)

def sweepStartOps (axis : Fin 3) : List RamOp :=
  residualOps axis ++ [.natAdd cursor kReg zero]

def sweepPointOps (axis : Fin 3) (orderBase : ℕ) : List RamOp :=
  [.natAdd addr orderBase orderPos, .natLoad point addr, .readPoint coord point axis,
    .realSub need residual coord, .natConst scanning 1]

def sweepStoreOps (lowerBase : ℕ) : List RamOp :=
  [.natAdd addr lowerBase point, .natStore addr cursor]

def sweepBody (axis : Fin 3) (orderBase lowerBase : ℕ) : RamCode :=
  .seq (ops (sweepPointOps axis orderBase))
    (.seq (sweepDown axis orderBase) (ops (sweepStoreOps lowerBase)))

/-- Walk fourth points in sorted coordinate order while maintaining a cursor
    that only moves toward rank zero. Store each answer by original index. -/
def sweepAxis (axis : Fin 3) (orderBase lowerBase : ℕ) : RamCode :=
  .seq (ops (sweepStartOps axis)) (up orderPos last (sweepBody axis orderBase lowerBase))

def outputFive : RamCode :=
  ops [.natSub e code one, .natConst found 1, .natConst slot 0, .output slot a,
    .natAdd slot slot one, .output slot b, .natAdd slot slot one, .output slot c,
    .natAdd slot slot one, .output slot d, .natAdd slot slot one, .output slot e]

def queryFourth : RamCode :=
  blocks [
    load x lowerX d,
    load y lowerY d,
    load z lowerZ d,
    loadCell code x y z,
    op (.natAdd next d one),
    .branch (.natLE code next) .skip outputFive]

def sweepAxes : RamCode :=
  blocks [
    sweepAxis 0 orderX lowerX,
    sweepAxis 1 orderY lowerY,
    sweepAxis 2 orderZ lowerZ]

def searchTriple : RamCode :=
  .seq sweepAxes (up d last (.branch (.natLE d c) .skip queryFourth))

def search : RamCode :=
  up a last (up b last (
    .branch (.natLE b a) .skip (
      up c last (.branch (.natLE c b) .skip searchTriple))))

def rankAxes : RamCode :=
  blocks [
    rankAxis 0 ranksX orderX,
    rankAxis 1 ranksY orderY,
    rankAxis 2 ranksZ orderZ]

def full : RamCode :=
  blocks [
    allocate,
    rankAxes,
    seedCells,
    fillSuffix,
    search]

/-- The five-vector branch. Registers 0 and 1 hold the entry parameters.
    Register 2 is zero on rejection and one on success. The branch may replace
    one successful witness by another as it finishes the search. -/
def initOps : List RamOp :=
  [.natConst found 0, .natConst zero 0, .natConst one 1, .natConst five 5]

def program : RamCode :=
  .seq (ops initOps) (.branch (.natLE five kReg) full .skip)

theorem run_up {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {r bound upper unit : ℕ} {body : RamCode}
    (hr : r ≠ bound) (I : ℕ → State → Prop) (extra : State → ℕ)
    (hStep : ∀ s m, m ≤ upper → s.natReg r = m → s.natReg bound = upper → I m s →
      ∃ cost u, RamExec k v target (.seq body (inc r)) s cost u ∧
        u.natReg r = m + 1 ∧ u.natReg bound = upper ∧ I (m + 1) u ∧
        cost + extra u ≤ unit + extra s)
    {s : State} (hb : s.natReg bound = upper)
    (hi : I 0 ((RamOp.natConst r 0).eval k v target s)) :
    ∃ time u, RamExec k v target (up r bound body) s time u ∧
      u.natReg r = upper + 1 ∧ u.natReg bound = upper ∧ I (upper + 1) u ∧
      time ≤ (upper + 1) * (unit + 2) + extra ((RamOp.natConst r 0).eval k v target s) + 2 := by
  let s0 := (RamOp.natConst r 0).eval k v target s
  have h0r : s0.natReg r = 0 := by simp [s0, RamOp.eval]
  have h0b : s0.natReg bound = upper := by simp [s0, RamOp.eval, Ne.symm hr, hb]
  let J (w : State) := w.natReg r ≤ upper + 1 ∧ w.natReg bound = upper ∧ I (w.natReg r) w
  let fuel (w : State) := (upper + 1 - w.natReg r) * (unit + 2) + extra w
  have hInit : J s0 := by
    exact ⟨by omega, h0b, by simpa only [h0r] using hi⟩
  have hTick (w : State) (hw : J w) (test : (RamTest.natLE r bound).holds w) :
      ∃ cost u, RamExec k v target (.seq body (inc r)) w cost u ∧ J u ∧
        1 + cost + 1 + fuel u ≤ fuel w := by
    have hle : w.natReg r ≤ upper := by
      simpa [RamTest.holds, hw.2.1] using test
    obtain ⟨cost, u, hu, hur, hub, hI, hcost⟩ :=
      hStep w (w.natReg r) hle rfl hw.2.1 hw.2.2
    have hrem : upper + 1 - w.natReg r = (upper + 1 - u.natReg r) + 1 := by omega
    refine ⟨cost, u, hu, ⟨by omega, hub, by simpa only [hur] using hI⟩, ?_⟩
    simp only [fuel, hrem, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨time, u, hRun, hu, hStop, hTime⟩ :=
    RamExec.loop_of_budget J fuel hTick s0 hInit
  have hgt : upper < u.natReg r := by
    simpa [RamTest.holds, hu.2.1, Nat.not_le] using hStop
  have hur : u.natReg r = upper + 1 := by have := hu.1; omega
  refine ⟨1 + time, u, .seq (.op _ s) hRun, hur, hu.2.1, ?_, ?_⟩
  · simpa only [hur] using hu.2.2
  · simp only [fuel, h0r, Nat.sub_zero] at hTime
    change 1 + time ≤ (upper + 1) * (unit + 2) + extra s0 + 2
    omega

theorem run_down {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {r origin startAt unit : ℕ} {body : RamCode}
    (I : ℕ → State → Prop) (extra : State → ℕ)
    (hStep : ∀ s m, 0 < m → s.natReg r = m → s.natReg one = 1 → I m s →
      ∃ cost u, RamExec k v target (.seq body (dec r)) s cost u ∧
        u.natReg r = m - 1 ∧ u.natReg one = 1 ∧ I (m - 1) u ∧
        cost + extra u ≤ unit + extra s)
    {s : State}
    (hInit : let s0 := (RamOp.natAdd r origin zero).eval k v target s
      s0.natReg r = startAt ∧ s0.natReg one = 1 ∧ I startAt s0) :
    ∃ time u, RamExec k v target (down r origin body) s time u ∧
      u.natReg r = 0 ∧ u.natReg one = 1 ∧ I 0 u ∧
      time ≤ startAt * (unit + 2) + extra ((RamOp.natAdd r origin zero).eval k v target s) + 2 := by
  let s0 := (RamOp.natAdd r origin zero).eval k v target s
  obtain ⟨h0r, h0one, h0I⟩ := hInit
  change s0.natReg r = startAt at h0r
  change s0.natReg one = 1 at h0one
  change I startAt s0 at h0I
  let J (w : State) := w.natReg one = 1 ∧ I (w.natReg r) w
  let fuel (w : State) := w.natReg r * (unit + 2) + extra w
  have h0 : J s0 := ⟨h0one, by simpa only [h0r] using h0I⟩
  have hTick (w : State) (hw : J w) (test : (RamTest.natLE one r).holds w) :
      ∃ cost u, RamExec k v target (.seq body (dec r)) w cost u ∧ J u ∧
        1 + cost + 1 + fuel u ≤ fuel w := by
    have hpos : 0 < w.natReg r := by
      change w.natReg one ≤ w.natReg r at test
      have := hw.1
      omega
    obtain ⟨cost, u, hu, hur, huone, hI, hcost⟩ :=
      hStep w (w.natReg r) hpos rfl hw.1 hw.2
    have hrem : w.natReg r = u.natReg r + 1 := by omega
    refine ⟨cost, u, hu, ⟨huone, by simpa only [hur] using hI⟩, ?_⟩
    simp only [fuel, hrem, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨time, u, hRun, hu, hStop, hTime⟩ :=
    RamExec.loop_of_budget J fuel hTick s0 h0
  have hur : u.natReg r = 0 := by
    change ¬ u.natReg one ≤ u.natReg r at hStop
    have := hu.1
    omega
  refine ⟨1 + time, u, .seq (.op _ s) hRun, hur, hu.1, ?_, ?_⟩
  · simpa only [hur] using hu.2
  · simp only [fuel, h0r] at hTime
    change 1 + time ≤ startAt * (unit + 2) + extra s0 + 2
    omega

theorem program_small {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : s.natReg 0 = k) (hf : k < 5) :
    ∃ u, RamExec k v target program s 5 u ∧ u.natReg 2 = 0 ∧ u.natReg 3 = 0 ∧
      (¬ ∃ f, Valid k 5 v target f) := by
  let u := RamOp.evalList k v target s initOps
  have ntest : ¬ (RamTest.natLE five kReg).holds u := by
    simpa [u, initOps, RamOp.evalList, RamOp.eval, RamTest.holds,
      found, zero, one, five, kReg, hk, Nat.not_le] using hf
  refine ⟨u, .seq (RamExec.ops k v target s initOps) (.no ntest (.skip u)), ?_, ?_, ?_⟩
  · simp [u, initOps, RamOp.evalList, RamOp.eval, found, zero, one, five]
  · simp [u, initOps, RamOp.evalList, RamOp.eval, found, zero, one, five]
  · rintro ⟨f, hinj, hb, _⟩
    let f' : Fin 5 → Fin k := fun i => ⟨f i, hb i⟩
    have hi : Function.Injective f' := fun i j he => hinj (congrArg Fin.val he)
    have hcard := Fintype.card_le_of_injective f' hi
    simp only [Fintype.card_fin] at hcard
    omega

/-- The cursor's inner loop preserves all fields outside its scratch registers. -/
structure SweepFrame (s u : State) : Prop where
  nat : ∀ r, r ≠ addr → r ≠ next → r ≠ cursor → r ≠ predPoint → r ≠ scanning →
    u.natReg r = s.natReg r
  real : ∀ r, r ≠ compareCoord → u.realReg r = s.realReg r
  result : u.result = s.result

theorem SweepFrame.refl (s : State) : SweepFrame s s :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem SweepFrame.trans {s t u : State} (h₁ : SweepFrame s t) (h₂ : SweepFrame t u) :
    SweepFrame s u :=
  ⟨fun r h₁' h₂' h₃' h₄' h₅' => (h₂.nat r h₁' h₂' h₃' h₄' h₅').trans
      (h₁.nat r h₁' h₂' h₃' h₄' h₅'),
    fun r hr => (h₂.real r hr).trans (h₁.real r hr), h₂.result.trans h₁.result⟩

theorem SweepFrame.low {s u : State} (h : SweepFrame s u) {r : ℕ} (hr : r < 29) :
    u.natReg r = s.natReg r :=
  h.nat r (by change r ≠ 35; omega) (by change r ≠ 41; omega)
    (by change r ≠ 42; omega) (by change r ≠ 43; omega) (by change r ≠ 44; omega)

theorem SweepFrame.heap {s u : State} (h : SweepFrame s u) {r : ℕ} (hr : 64 ≤ r) :
    u.natReg r = s.natReg r :=
  h.nat r (by change r ≠ 35; omega) (by change r ≠ 41; omega)
    (by change r ≠ 42; omega) (by change r ≠ 43; omega) (by change r ≠ 44; omega)

theorem run_sweepTick {k : ℕ} {v : ℕ → Vector} {target : Vector} {axis : Fin 3}
    {orderBase : ℕ} {order : ℕ → ℕ} {s : State} {required : ℝ}
    (hbase : orderBase < 29) (hLarge : 64 ≤ s.natReg orderBase)
    (hOne : s.natReg one = 1) (hZero : s.natReg zero = 0)
    (hNeed : s.realReg need = required) (hCursor : s.natReg cursor ≤ k)
    (hOrder : ∀ r, r < k → s.natReg (s.natReg orderBase + r) = order r ∧ order r < k) :
    ∃ time u, RamExec k v target (sweepTick axis orderBase) s time u ∧
      SweepFrame s u ∧ time ≤ 9 ∧
      ((u.natReg scanning = 0 ∧ u.natReg cursor = s.natReg cursor ∧
        (s.natReg cursor = 0 ∨ v (order (s.natReg cursor - 1)) axis < required)) ∨
      (u.natReg scanning = s.natReg scanning ∧ 0 < s.natReg cursor ∧
        u.natReg cursor + 1 = s.natReg cursor ∧ required ≤ v (order (u.natReg cursor)) axis)) := by
  by_cases hp : 0 < s.natReg cursor
  · have ht : (RamTest.natLE one cursor).holds s := by
      change s.natReg one ≤ s.natReg cursor
      omega
    let r := s.natReg cursor - 1
    have hr : r < k := by change s.natReg cursor - 1 < k; omega
    let w := RamOp.evalList k v target s (sweepProbe axis orderBase)
    have hPrep : RamExec k v target (ops (sweepProbe axis orderBase)) s 4 w :=
      RamExec.ops k v target s (sweepProbe axis orderBase)
    have hKeep : SweepFrame s w := by
      constructor
      · intro q hq₀ hq₁ _ hq₃ _
        simp [w, sweepProbe, RamOp.evalList, RamOp.eval, hq₀, hq₁, hq₃]
      · intro q hq
        simp [w, sweepProbe, RamOp.evalList, RamOp.eval, hq]
      · rfl
    have hbase' : orderBase ≠ next := by change orderBase ≠ 41; omega
    have hAddr : s.natReg orderBase + r ≠ addr := by change _ ≠ 35; omega
    have hNext : s.natReg orderBase + r ≠ next := by change _ ≠ 41; omega
    have hreal : w.realReg compareCoord = v (order r) axis := by
      simp [w, sweepProbe, RamOp.evalList, RamOp.eval, hOne, hbase',
        show s.natReg cursor - 1 = r from rfl, (hOrder r hr).1, (hOrder r hr).2, hAddr, hNext]
    have hnr : w.realReg need = required := (hKeep.real _ (by decide)).trans hNeed
    have hrNext : w.natReg next = r := by simp [w, sweepProbe, RamOp.evalList, RamOp.eval, hOne, r]
    have hrCur : w.natReg cursor = s.natReg cursor := by
      simp [w, sweepProbe, RamOp.evalList, RamOp.eval]
    have hrScan : w.natReg scanning = s.natReg scanning := by
      simp [w, sweepProbe, RamOp.evalList, RamOp.eval]
    by_cases hpass : required ≤ v (order r) axis
    · have hTestReal : (RamTest.realLE need compareCoord).holds w := by
        simpa [RamTest.holds, hnr, hreal] using hpass
      let u := (RamOp.natAdd cursor next zero).eval k v target w
      have hKeep' : SweepFrame w u := by
        exact ⟨fun q _ _ hq _ _ => by simp [u, RamOp.eval, hq], fun _ _ => rfl, rfl⟩
      have huc : u.natReg cursor = r := by
        have hZ : w.natReg zero = 0 := (hKeep.low (by decide)).trans hZero
        simp [u, RamOp.eval, hrNext, hZ]
      have hus : u.natReg scanning = s.natReg scanning := by simp [u, RamOp.eval, hrScan]
      refine ⟨9, u, .yes ht (.seq hPrep (.yes hTestReal (.op _ w))), hKeep.trans hKeep', by decide, ?_⟩
      exact Or.inr ⟨hus, hp, by rw [huc]; change s.natReg cursor - 1 + 1 = _; omega,
        by simpa only [huc] using hpass⟩
    · have hTestReal : ¬ (RamTest.realLE need compareCoord).holds w := by
        simpa [RamTest.holds, hnr, hreal] using hpass
      let u := (RamOp.natConst scanning 0).eval k v target w
      have hKeep' : SweepFrame w u := by
        exact ⟨fun q _ _ _ _ hq => by simp [u, RamOp.eval, hq], fun _ _ => rfl, rfl⟩
      refine ⟨8, u, .yes ht (.seq hPrep (.no hTestReal (.op _ w))), hKeep.trans hKeep',
        by decide, Or.inl ⟨by simp [u, RamOp.eval], ?_, Or.inr (lt_of_not_ge hpass)⟩⟩
      simpa [u, RamOp.eval] using hrCur
  · have ht : ¬ (RamTest.natLE one cursor).holds s := by
      change ¬ s.natReg one ≤ s.natReg cursor
      omega
    let u := (RamOp.natConst scanning 0).eval k v target s
    have hKeep' : SweepFrame s u := by
      exact ⟨fun q _ _ _ _ hq => by simp [u, RamOp.eval, hq], fun _ _ => rfl, rfl⟩
    exact ⟨2, u, .no ht (.op _ s), hKeep', by decide,
      Or.inl ⟨by simp [u, RamOp.eval], by simp [u, RamOp.eval], Or.inl (by omega)⟩⟩

/-- Keep the remaining budget in the result so a surrounding loop can
    amortize work measured by the same cursor. -/
theorem run_loop_budget {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {test : RamTest} {body : RamCode} (I : State → Prop) (fuel : State → ℕ)
    (hStep : ∀ s, I s → test.holds s →
      ∃ cost u, RamExec k v target body s cost u ∧ I u ∧ 1 + cost + 1 + fuel u ≤ fuel s)
    (s : State) (hs : I s) :
    ∃ time u, RamExec k v target (.loop test body) s time u ∧ I u ∧ ¬ test.holds u ∧
      time + fuel u ≤ fuel s + 1 := by
  induction hf : fuel s using Nat.strong_induction_on generalizing s with
  | h f ih =>
    by_cases htest : test.holds s
    · obtain ⟨cost, u, hRun, hu, hbudget⟩ := hStep s hs htest
      obtain ⟨rest, final, hRest, hfin, hstop, htime⟩ := ih (fuel u) (by omega) u hu rfl
      exact ⟨1 + cost + 1 + rest, final, .again htest hRun hRest, hfin, hstop, by omega⟩
    · exact ⟨1, s, .done htest, hs, htest, by omega⟩

theorem run_sweepDown {k : ℕ} {v : ℕ → Vector} {target : Vector} {axis : Fin 3}
    {orderBase : ℕ} {order : ℕ → ℕ} {s : State} {required : ℝ}
    (hbase : orderBase < 29) (hLarge : 64 ≤ s.natReg orderBase)
    (hOne : s.natReg one = 1) (hZero : s.natReg zero = 0)
    (hNeed : s.realReg need = required) (hCursor : s.natReg cursor ≤ k)
    (hStart : 0 < s.natReg scanning)
    (hOrder : ∀ r, r < k → s.natReg (s.natReg orderBase + r) = order r ∧ order r < k)
    (hMonotone : ∀ r s, r ≤ s → s < k → v (order r) axis ≤ v (order s) axis)
    (hQual : ∀ r, s.natReg cursor ≤ r → r < k → required ≤ v (order r) axis) :
    ∃ time u, RamExec k v target (sweepDown axis orderBase) s time u ∧
      SweepFrame s u ∧ u.natReg scanning = 0 ∧ u.natReg cursor ≤ s.natReg cursor ∧
      ThresholdRank k (fun r => v (order r) axis) required (u.natReg cursor) ∧
      time + 12 * u.natReg cursor ≤ 12 * s.natReg cursor + 13 := by
  let J (w : State) := SweepFrame s w ∧ w.natReg cursor ≤ s.natReg cursor ∧
    (∀ r, w.natReg cursor ≤ r → r < k → required ≤ v (order r) axis) ∧
    (w.natReg scanning = 0 →
      w.natReg cursor = 0 ∨ v (order (w.natReg cursor - 1)) axis < required)
  let fuel (w : State) :=
    12 * w.natReg cursor + if w.natReg scanning = 0 then 0 else 12
  have init : J s := ⟨SweepFrame.refl s, le_rfl, hQual, fun hh => (by omega : False).elim⟩
  have advance (w : State) (hw : J w) (test : (RamTest.natLE one scanning).holds w) :
      ∃ cost u, RamExec k v target (sweepTick axis orderBase) w cost u ∧ J u ∧
        1 + cost + 1 + fuel u ≤ fuel w := by
    have hwbase : w.natReg orderBase = s.natReg orderBase := hw.1.low hbase
    have hwLarge : 64 ≤ w.natReg orderBase := hwbase ▸ hLarge
    have hwOne : w.natReg one = 1 := (hw.1.low (by decide)).trans hOne
    have hwZero : w.natReg zero = 0 := (hw.1.low (by decide)).trans hZero
    have hwNeed : w.realReg need = required := (hw.1.real _ (by decide)).trans hNeed
    have hwOrder (r : ℕ) (hr : r < k) :
        w.natReg (w.natReg orderBase + r) = order r ∧ order r < k := by
      rw [hwbase, hw.1.heap (by omega : 64 ≤ s.natReg orderBase + r)]
      exact hOrder r hr
    have hNotStopped : w.natReg scanning ≠ 0 := by
      change w.natReg one ≤ w.natReg scanning at test
      omega
    obtain ⟨cost, u, hRun, hFrame, hcost, hCase⟩ :=
      run_sweepTick (target := target) (axis := axis) hbase hwLarge hwOne hwZero hwNeed
        (hw.2.1.trans hCursor) hwOrder
    refine ⟨cost, u, hRun, ?_, ?_⟩
    · rcases hCase with ⟨hstop, hsame, hfail⟩ | ⟨hscan, hpos, hprev, hpass⟩
      · exact ⟨hw.1.trans hFrame, hsame ▸ hw.2.1,
          fun r h₁ h₂ => hw.2.2.1 r (by omega) h₂, fun _ => by simpa only [hsame] using hfail⟩
      · have hPred : u.natReg cursor = w.natReg cursor - 1 := by omega
        refine ⟨hw.1.trans hFrame, by have := hw.2.1; omega, ?_, ?_⟩
        · rw [hPred]
          exact sweep_decrease hpos (hPred ▸ hpass) hw.2.2.1
        · intro hz
          exact (hNotStopped (hscan.symm.trans hz)).elim
    · rcases hCase with ⟨hstop, hsame, _⟩ | ⟨hscan, _, hprev, _⟩
      · simp [fuel, hstop, hNotStopped, hsame]
        omega
      · simp only [fuel, hscan, if_neg hNotStopped]
        omega
  obtain ⟨time, u, hRun, hu, hTest, hTime⟩ := run_loop_budget J fuel advance s init
  have hFinish : u.natReg scanning = 0 := by
    change ¬ u.natReg one ≤ u.natReg scanning at hTest
    have hOne' : u.natReg one = 1 := (hu.1.low (by decide)).trans hOne
    omega
  refine ⟨time, u, hRun, hu.1, hFinish, hu.2.1,
    sweep_finish (hu.2.1.trans hCursor) hMonotone hu.2.2.1 (hu.2.2.2 hFinish), ?_⟩
  simp [fuel, hFinish, show s.natReg scanning ≠ 0 by omega] at hTime
  omega

def SweepScratch (r : ℕ) : Prop :=
  r = addr ∨ r = next ∨ r = cursor ∨ r = predPoint ∨ r = scanning ∨ r = orderPos ∨ r = point

structure AxisFrame (k lowerAddr : ℕ) (s u : State) : Prop where
  nat : ∀ r, ¬ SweepScratch r → (r < lowerAddr ∨ lowerAddr + k ≤ r) → u.natReg r = s.natReg r
  result : u.result = s.result

theorem AxisFrame.trans {k base : ℕ} {s t u : State}
    (h₁ : AxisFrame k base s t) (h₂ : AxisFrame k base t u) : AxisFrame k base s u :=
  ⟨fun r hs ha => (h₂.nat r hs ha).trans (h₁.nat r hs ha), h₂.result.trans h₁.result⟩

theorem AxisFrame.low {k base : ℕ} {s u : State} (h : AxisFrame k base s u)
    (hbase : 64 ≤ base) {r : ℕ} (hr : r < 29) : u.natReg r = s.natReg r := by
  apply h.nat r
  · simp [SweepScratch, addr, next, cursor, predPoint, scanning, orderPos, point]
    omega
  · exact Or.inl (by omega)

theorem AxisFrame.heap {k base : ℕ} {s u : State} (h : AxisFrame k base s u)
    {r : ℕ} (hr : 64 ≤ r) (hout : r < base ∨ base + k ≤ r) : u.natReg r = s.natReg r := by
  apply h.nat r _ hout
  simp [SweepScratch, addr, next, cursor, predPoint, scanning, orderPos, point]
  omega

theorem SweepFrame.axisFrame {s u : State} (h : SweepFrame s u) (k base : ℕ) :
    AxisFrame k base s u := by
  refine ⟨?_, h.result⟩
  intro r hr _
  simp only [SweepScratch, not_or] at hr
  exact h.nat r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1

def residualValue (v : ℕ → Vector) (target : Vector) (axis : Fin 3) (s : State) : ℝ :=
  target axis - v (s.natReg a) axis - v (s.natReg b) axis - v (s.natReg c) axis

theorem run_sweepBody {k : ℕ} {v : ℕ → Vector} {target : Vector} {axis : Fin 3}
    {orderBase lowerBase m : ℕ} {order : ℕ → ℕ} {remain : ℝ} {s : State}
    (hOrderBase : orderBase < 29) (hLowerBase : lowerBase < 29)
    (hOrderLarge : 64 ≤ s.natReg orderBase) (hLowerLarge : 64 ≤ s.natReg lowerBase)
    (hOne : s.natReg one = 1) (hZero : s.natReg zero = 0)
    (hPos : s.natReg orderPos = m) (hm : m < k) (hRemain : s.realReg residual = remain)
    (hCursor : s.natReg cursor ≤ k)
    (hOrder : ∀ r, r < k → s.natReg (s.natReg orderBase + r) = order r ∧ order r < k)
    (hMono : ∀ r t, r ≤ t → t < k → v (order r) axis ≤ v (order t) axis)
    (hQual : ∀ r, s.natReg cursor ≤ r → r < k →
      remain - v (order m) axis ≤ v (order r) axis) :
    ∃ time u, RamExec k v target (.seq (sweepBody axis orderBase lowerBase) (inc orderPos)) s time u ∧
      AxisFrame k (s.natReg lowerBase) s u ∧ u.realReg residual = remain ∧
      u.natReg orderPos = m + 1 ∧ u.natReg cursor ≤ s.natReg cursor ∧
      ThresholdRank k (fun r => v (order r) axis) (remain - v (order m) axis) (u.natReg cursor) ∧
      (∀ p, p < k → u.natReg (s.natReg lowerBase + p) =
        if p = order m then u.natReg cursor else s.natReg (s.natReg lowerBase + p)) ∧
      time + 12 * u.natReg cursor ≤ 21 + 12 * s.natReg cursor := by
  let base := s.natReg lowerBase
  let w := RamOp.evalList k v target s (sweepPointOps axis orderBase)
  have hPrep : RamExec k v target (ops (sweepPointOps axis orderBase)) s 5 w :=
    RamExec.ops k v target s (sweepPointOps axis orderBase)
  have hPrepNat (r : ℕ) (h₁ : r ≠ addr) (h₂ : r ≠ point) (h₃ : r ≠ scanning) :
      w.natReg r = s.natReg r := by
    simp [w, sweepPointOps, RamOp.evalList, RamOp.eval, h₁, h₂, h₃]
  have hPrepLow (r : ℕ) (hr : r < 29) : w.natReg r = s.natReg r :=
    hPrepNat r (by change r ≠ 35; omega) (by change r ≠ 46; omega) (by change r ≠ 44; omega)
  have hPrepHeap (r : ℕ) (hr : 64 ≤ r) : w.natReg r = s.natReg r :=
    hPrepNat r (by change r ≠ 35; omega) (by change r ≠ 46; omega) (by change r ≠ 44; omega)
  have hPrepFrame : AxisFrame k base s w := by
    refine ⟨?_, rfl⟩
    intro r hr _
    simp only [SweepScratch, not_or] at hr
    exact hPrepNat r hr.1 hr.2.2.2.2.2.2 hr.2.2.2.2.1
  have hReadAddr : s.natReg orderBase + m ≠ addr := by change _ ≠ 35; omega
  have hPoint : w.natReg point = order m := by
    simp [w, sweepPointOps, RamOp.evalList, RamOp.eval, hPos, hReadAddr, (hOrder _ hm).1]
  have hRequired : w.realReg need = remain - v (order m) axis := by
    simp [w, sweepPointOps, RamOp.evalList, RamOp.eval, hPos, hReadAddr, (hOrder _ hm).1,
      (hOrder _ hm).2, hRemain]
  have hWCursor : w.natReg cursor = s.natReg cursor := hPrepNat _ (by decide) (by decide) (by decide)
  have hActive : 0 < w.natReg scanning := by
    simp [w, sweepPointOps, RamOp.evalList, RamOp.eval]
  have hWOrder (r : ℕ) (hr : r < k) :
      w.natReg (w.natReg orderBase + r) = order r ∧ order r < k := by
    rw [hPrepLow _ hOrderBase, hPrepHeap _ (by omega : 64 ≤ s.natReg orderBase + r)]
    exact hOrder r hr
  obtain ⟨downTime, t, hDown, hDF, _, hCursorLe, hRank, hDownTime⟩ :=
    run_sweepDown (target := target) (axis := axis) hOrderBase
      (by simpa only [hPrepLow _ hOrderBase] using hOrderLarge)
      ((hPrepLow _ (by decide)).trans hOne) ((hPrepLow _ (by decide)).trans hZero)
      hRequired (by simpa only [hWCursor] using hCursor) hActive hWOrder hMono
      (by simpa only [hWCursor] using hQual)
  have hTFrame : AxisFrame k base s t := hPrepFrame.trans (hDF.axisFrame k base)
  have hTLower : t.natReg lowerBase = base := hTFrame.low hLowerLarge hLowerBase
  have hTPoint : t.natReg point = order m :=
    (hDF.nat _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPoint
  have hTPos : t.natReg orderPos = m := by
    rw [hDF.nat _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hPrepNat _ (by decide) (by decide) (by decide), hPos]
  have hTRemain : t.realReg residual = remain := by
    rw [hDF.real _ (by decide)]
    simpa [w, sweepPointOps, RamOp.evalList, RamOp.eval] using hRemain
  let out := RamOp.evalList k v target t (sweepStoreOps lowerBase)
  let u := (RamOp.natAdd orderPos orderPos one).eval k v target out
  have hStore : RamExec k v target (ops (sweepStoreOps lowerBase)) t 2 out :=
    RamExec.ops k v target t (sweepStoreOps lowerBase)
  have hWriteLarge : 64 ≤ base + order m := by change 64 ≤ s.natReg lowerBase + order m; omega
  have hUC : u.natReg cursor = t.natReg cursor := by
    have hh : cursor ≠ base + order m := by change 42 ≠ _; omega
    simp [u, out, sweepStoreOps, RamOp.evalList, RamOp.eval, hTLower, hTPoint, hh]
  have hTOne : t.natReg one = 1 := (hTFrame.low hLowerLarge (by decide)).trans hOne
  have hUPos : u.natReg orderPos = m + 1 := by
    have h₁ : orderPos ≠ base + order m := by change 45 ≠ _; omega
    have h₂ : one ≠ base + order m := by change 4 ≠ _; omega
    simp [u, out, sweepStoreOps, RamOp.evalList, RamOp.eval, hTLower, hTPoint, h₁, h₂,
      hTPos, hTOne]
  have hUFrame : AxisFrame k base t u := by
    refine ⟨?_, rfl⟩
    intro r hscratch hout
    simp only [SweepScratch, not_or] at hscratch
    have hh : r ≠ base + order m := by
      have hmp := (hOrder m hm).2
      omega
    simp [u, out, sweepStoreOps, RamOp.evalList, RamOp.eval, hTLower, hTPoint,
      hscratch.1, hscratch.2.2.2.2.2.1, hh]
  have hLowerEntry (p : ℕ) (hp : p < k) :
      u.natReg (base + p) = if p = order m then u.natReg cursor else s.natReg (base + p) := by
    have hLarge : 64 ≤ base + p := by change 64 ≤ s.natReg lowerBase + p; omega
    have h₁ : base + p ≠ orderPos := by change _ ≠ 45; omega
    have h₂ : base + p ≠ addr := by change _ ≠ 35; omega
    by_cases h : p = order m
    · subst p
      rw [if_pos rfl, hUC]
      simp [u, out, sweepStoreOps, RamOp.evalList, RamOp.eval, hTLower, hTPoint,
        h₁]
    · have hOrig : t.natReg (base + p) = s.natReg (base + p) := by
        rw [hDF.heap hLarge, hPrepHeap _ hLarge]
      simp [u, out, sweepStoreOps, RamOp.evalList, RamOp.eval, hTLower, hTPoint,
        h₁, h₂, h, hOrig]
  refine ⟨5 + (downTime + 2) + 1, u,
    .seq (.seq hPrep (.seq hDown hStore)) (.op _ out),
    hTFrame.trans hUFrame, hTRemain, hUPos, ?_, ?_, hLowerEntry, ?_⟩
  · simpa only [hUC, hWCursor] using hCursorLe
  · simpa only [hUC] using hRank
  · rw [hUC]
    rw [hWCursor] at hDownTime
    omega

theorem run_sweepAxis {k : ℕ} {v : ℕ → Vector} {target : Vector} {axis : Fin 3}
    {orderBase lowerBase : ℕ} {order : ℕ → ℕ} {s : State}
    (hkpos : 0 < k) (hK : s.natReg kReg = k) (hLast : s.natReg last = k - 1)
    (hOne : s.natReg one = 1) (hZero : s.natReg zero = 0)
    (ha : s.natReg a < k) (hb : s.natReg b < k) (hc : s.natReg c < k)
    (hOrderBase : orderBase < 29) (hLowerBase : lowerBase < 29)
    (hLarge : 64 ≤ s.natReg orderBase) (hBefore : s.natReg orderBase + k ≤ s.natReg lowerBase)
    (hOrder : ∀ r, r < k → s.natReg (s.natReg orderBase + r) = order r ∧ order r < k)
    (hInj : ∀ r t, r < k → t < k → order r = order t → r = t)
    (hOnto : ∀ p, p < k → ∃ r, r < k ∧ order r = p)
    (hMono : ∀ r t, r ≤ t → t < k → v (order r) axis ≤ v (order t) axis) :
    ∃ time u, RamExec k v target (sweepAxis axis orderBase lowerBase) s time u ∧
      AxisFrame k (s.natReg lowerBase) s u ∧
      (∀ p, p < k → ThresholdRank k (fun r => v (order r) axis)
        (residualValue v target axis s - v p axis) (u.natReg (s.natReg lowerBase + p))) ∧
      time ≤ 40 * (k + 1) := by
  let base := s.natReg lowerBase
  let remain := residualValue v target axis s
  have hBaseLarge : 64 ≤ base := by change 64 ≤ s.natReg lowerBase; omega
  let J (m : ℕ) (t : State) :=
    AxisFrame k base s t ∧ t.realReg residual = remain ∧ t.natReg cursor ≤ k ∧
    (m = 0 → t.natReg cursor = k) ∧
    (∀ r, r + 1 = m → r < k → ThresholdRank k (fun q => v (order q) axis)
      (remain - v (order r) axis) (t.natReg cursor)) ∧
    (∀ r, r < m → r < k → ThresholdRank k (fun q => v (order q) axis)
      (remain - v (order r) axis) (t.natReg (base + order r)))
  let prep := RamOp.evalList k v target s (sweepStartOps axis)
  let first := (RamOp.natConst orderPos 0).eval k v target prep
  have hPrep : RamExec k v target (ops (sweepStartOps axis)) s 8 prep :=
    RamExec.ops k v target s (sweepStartOps axis)
  have hPrepLast : prep.natReg last = k - 1 := by
    simpa [prep, sweepStartOps, residualOps, RamOp.evalList, RamOp.eval] using hLast
  have hFirstCursor : first.natReg cursor = k := by
    simp [first, prep, sweepStartOps, residualOps, RamOp.evalList, RamOp.eval, hK, hZero]
  have hInit : J 0 first := by
    have hFrame : AxisFrame k base s first := by
      refine ⟨?_, rfl⟩
      intro r hr _
      simp only [SweepScratch, not_or] at hr
      simp [first, prep, sweepStartOps, residualOps, RamOp.evalList, RamOp.eval,
        hr.2.2.1, hr.2.2.2.2.2.1]
    have hResidual : first.realReg residual = remain := by
      simp [first, prep, sweepStartOps, residualOps, RamOp.evalList, RamOp.eval,
        remain, residualValue, ha, hb, hc]
    exact ⟨hFrame, hResidual, hFirstCursor.le, fun _ => hFirstCursor,
      fun r he _ => (by omega : False).elim, fun r hr _ => (by omega : False).elim⟩
  have hStep (w : State) (m : ℕ) (hm : m ≤ k - 1) (hPos : w.natReg orderPos = m)
      (_ : w.natReg last = k - 1) (hw : J m w) :
      ∃ time u, RamExec k v target (.seq (sweepBody axis orderBase lowerBase) (inc orderPos)) w time u ∧
        u.natReg orderPos = m + 1 ∧ u.natReg last = k - 1 ∧ J (m + 1) u ∧
        time + 12 * u.natReg cursor ≤ 21 + 12 * w.natReg cursor := by
    obtain ⟨hF, hRes, hC, hC0, hPrev, hStore⟩ := hw
    have hmk : m < k := by omega
    have hWOrderBase : w.natReg orderBase = s.natReg orderBase :=
      hF.low hBaseLarge hOrderBase
    have hWLowerBase : w.natReg lowerBase = base := hF.low hBaseLarge hLowerBase
    have hWOrder (r : ℕ) (hr : r < k) :
        w.natReg (w.natReg orderBase + r) = order r ∧ order r < k := by
      rw [hWOrderBase]
      have hBound : s.natReg orderBase + r < base := by
        change s.natReg orderBase + r < s.natReg lowerBase
        omega
      rw [hF.heap (by omega : 64 ≤ s.natReg orderBase + r) (Or.inl hBound)]
      exact hOrder r hr
    have hQual : ∀ r, w.natReg cursor ≤ r → r < k →
        remain - v (order m) axis ≤ v (order r) axis := by
      by_cases hz : m = 0
      · simpa only [hC0 hz] using (sweep_init :
          ∀ r, k ≤ r → r < k → remain - v (order m) axis ≤ v (order r) axis)
      · have hp := hPrev (m - 1) (by omega) (by omega)
        exact hp.lower (sweep_next_need hMono (by omega : m - 1 ≤ m) hmk)
    obtain ⟨time, u, hRun, hUFrame, hURemain, hUPos, hUBound, hURank, hUStore, hTime⟩ :=
      run_sweepBody (target := target) hOrderBase hLowerBase
        (by simpa only [hWOrderBase] using hLarge)
        (by simpa only [hWLowerBase] using hBaseLarge)
        ((hF.low hBaseLarge (by decide)).trans hOne) ((hF.low hBaseLarge (by decide)).trans hZero)
        hPos hmk hRes hC hWOrder hMono hQual
    rw [hWLowerBase] at hUFrame hUStore
    have hUF := hF.trans hUFrame
    refine ⟨time, u, hRun, hUPos, (hUF.low hBaseLarge (by decide)).trans hLast, ?_, hTime⟩
    refine ⟨hUF, hURemain, hUBound.trans hC, fun he => (by omega : False).elim, ?_, ?_⟩
    · intro r he _
      have hEq : r = m := by omega
      simpa only [hEq] using hURank
    · intro r hr hrk
      have hEntry := hUStore (order r) (hOrder r hrk).2
      by_cases he : r = m
      · subst r
        rw [if_pos rfl] at hEntry
        rwa [hEntry]
      · have hDistinct : order r ≠ order m := fun h => he (hInj r m hrk hmk h)
        rw [if_neg hDistinct] at hEntry
        rw [hEntry]
        exact hStore r (by omega) hrk
  obtain ⟨time, u, hRun, _, _, hFinal, hTime⟩ :=
    run_up (r := orderPos) (bound := last) (unit := 21) (by decide) J
      (fun t => 12 * t.natReg cursor) hStep hPrepLast hInit
  have hEq : k - 1 + 1 = k := by omega
  rw [hEq] at hFinal hTime
  obtain ⟨hFrame, _, _, _, _, hStore⟩ := hFinal
  refine ⟨8 + time, u, .seq hPrep hRun, hFrame, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, he⟩ := hOnto p hp
    simpa only [he] using hStore r hr hr
  · change time ≤ k * (21 + 2) + 12 * first.natReg cursor + 2 at hTime
    rw [hFirstCursor] at hTime
    omega

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorAllocation

open VectorFive
open VectorSearch

def rowBase (k : ℕ) : ℕ := 64 + 9 * k
def planeBase (k : ℕ) : ℕ := rowBase k + (k + 1)
def cubeBase (k : ℕ) : ℕ := planeBase k + (k + 1)
def cubeLength (k : ℕ) : ℕ := (k + 1) ^ 3

/-- Read-only allocation data used throughout the five-vector branch. -/
structure Layout (k : ℕ) (s : State) : Prop where
  input : s.natReg kReg = k
  zero_reg : s.natReg zero = 0
  one_reg : s.natReg one = 1
  last_reg : s.natReg last = k - 1
  side_reg : s.natReg side = k + 1
  area_reg : s.natReg area = (k + 1) * (k + 1)
  rank_x : s.natReg ranksX = 64
  rank_y : s.natReg ranksY = 64 + k
  rank_z : s.natReg ranksZ = 64 + 2 * k
  order_x : s.natReg orderX = 64 + 3 * k
  order_y : s.natReg orderY = 64 + 4 * k
  order_z : s.natReg orderZ = 64 + 5 * k
  lower_x : s.natReg lowerX = 64 + 6 * k
  lower_y : s.natReg lowerY = 64 + 7 * k
  lower_z : s.natReg lowerZ = 64 + 8 * k
  rows_reg : s.natReg rows = rowBase k
  planes_reg : s.natReg planes = planeBase k
  table_reg : s.natReg table = cubeBase k
  table_last : s.natReg tableLast = cubeBase k + cubeLength k - 1
  row_values : ∀ j ≤ k, s.natReg (rowBase k + j) = j * (k + 1)
  plane_values : ∀ j ≤ k, s.natReg (planeBase k + j) = j * ((k + 1) * (k + 1))

def CubeZero (k : ℕ) (s : State) : Prop :=
  ∀ j < cubeLength k, s.natReg (cubeBase k + j) = 0

/-- A later phase preserves the layout if it preserves the low address
registers and the two offset arrays. -/
theorem Layout.transport {k : ℕ} {s u : State} (h : Layout k s)
    (hreg : ∀ q < 22, u.natReg q = s.natReg q)
    (hmem : ∀ q, rowBase k ≤ q → q < cubeBase k → u.natReg q = s.natReg q) :
    Layout k u := by
  refine ⟨(hreg _ (by decide)).trans h.input, (hreg _ (by decide)).trans h.zero_reg,
    (hreg _ (by decide)).trans h.one_reg, (hreg _ (by decide)).trans h.last_reg,
    (hreg _ (by decide)).trans h.side_reg, (hreg _ (by decide)).trans h.area_reg,
    (hreg _ (by decide)).trans h.rank_x, (hreg _ (by decide)).trans h.rank_y,
    (hreg _ (by decide)).trans h.rank_z, (hreg _ (by decide)).trans h.order_x,
    (hreg _ (by decide)).trans h.order_y, (hreg _ (by decide)).trans h.order_z,
    (hreg _ (by decide)).trans h.lower_x, (hreg _ (by decide)).trans h.lower_y,
    (hreg _ (by decide)).trans h.lower_z, (hreg _ (by decide)).trans h.rows_reg,
    (hreg _ (by decide)).trans h.planes_reg, (hreg _ (by decide)).trans h.table_reg,
    (hreg _ (by decide)).trans h.table_last, ?_, ?_⟩
  · intro j hj
    exact (hmem _ (by omega) (by unfold cubeBase planeBase; omega)).trans (h.row_values j hj)
  · intro j hj
    exact (hmem _ (by unfold planeBase; omega) (by unfold cubeBase; omega)).trans (h.plane_values j hj)

theorem CubeZero.at_cell {k : ℕ} {s : State} (h : CubeZero k s) (hl : Layout k s)
    {x y z : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    s.natReg (s.natReg table + cubeOffset (k + 1) x y z) = 0 := by
  rw [hl.table_reg]
  apply h
  simpa [cubeLength, pow_succ, Nat.mul_assoc] using
    cubeOffset_bound (side := k + 1) (by omega : x < k + 1) (by omega : y < k + 1)
      (by omega : z < k + 1)

private def offsetBody (baseReg strideReg : ℕ) : RamCode :=
  blocks [store baseReg i next, op (.natAdd next next strideReg)]

private def clearBody : RamCode :=
  ops [.natStore clearAddr zero, .natAdd clearAddr clearAddr one]

private structure OffsetInvariant (startState : State) (base stride m : ℕ) (s : State) : Prop where
  next_reg : s.natReg next = m * stride
  written : ∀ j < m, s.natReg (base + j) = j * stride
  keep : ∀ q, q ≠ i → q ≠ addr → q ≠ next → (q < base ∨ base + m ≤ q) →
    s.natReg q = startState.natReg q
  real_keep : s.realReg = startState.realReg
  result_keep : s.result = startState.result

private theorem run_offsets {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {baseReg strideReg base stride : ℕ}
    (hbase : s.natReg baseReg = base) (hstride : s.natReg strideReg = stride)
    (hk : s.natReg kReg = k) (hone : s.natReg one = 1) (hnext : s.natReg next = 0)
    (hbaseMem : 64 ≤ base)
    (hbaseReg : baseReg = rows ∨ baseReg = planes)
    (hstrideReg : strideReg = side ∨ strideReg = area) :
    ∃ time u, RamExec k v target (up i kReg (offsetBody baseReg strideReg)) s time u ∧
      OffsetInvariant s base stride (k + 1) u ∧ time ≤ 6 * (k + 1) + 2 := by
  classical
  have hbaseLow : baseReg < 64 := by rcases hbaseReg with rfl | rfl <;> decide
  have hstrideLow : strideReg < 64 := by rcases hstrideReg with rfl | rfl <;> decide
  have hbI : baseReg ≠ i := by rcases hbaseReg with rfl | rfl <;> decide
  have hbA : baseReg ≠ addr := by rcases hbaseReg with rfl | rfl <;> decide
  have hbN : baseReg ≠ next := by rcases hbaseReg with rfl | rfl <;> decide
  have hsI : strideReg ≠ i := by rcases hstrideReg with rfl | rfl <;> decide
  have hsA : strideReg ≠ addr := by rcases hstrideReg with rfl | rfl <;> decide
  have hsN : strideReg ≠ next := by rcases hstrideReg with rfl | rfl <;> decide
  have hoff (w : State) (m : ℕ) (_hm : m ≤ k) (hi : w.natReg i = m)
      (hk' : w.natReg kReg = k) (hW : OffsetInvariant s base stride m w) :
      ∃ n u, RamExec k v target (.seq (offsetBody baseReg strideReg) (inc i)) w n u ∧
        u.natReg i = m + 1 ∧ u.natReg kReg = k ∧ OffsetInvariant s base stride (m + 1) u ∧
        n + 0 ≤ 4 + 0 := by
    have hwbase : w.natReg baseReg = base :=
      (hW.keep _ hbI hbA hbN (.inl (hbaseLow.trans_le hbaseMem))).trans hbase
    have hwstride : w.natReg strideReg = stride :=
      (hW.keep _ hsI hsA hsN (.inl (hstrideLow.trans_le hbaseMem))).trans hstride
    have hwone : w.natReg one = 1 :=
      (hW.keep _ (by decide) (by decide) (by decide) (.inl ((show one < 64 by decide).trans_le hbaseMem))).trans hone
    let used : List RamOp := [.natAdd addr baseReg i, .natStore addr next]
    let w₁ := RamOp.evalList k v target w used
    let w₂ := (RamOp.natAdd next next strideReg).eval k v target w₁
    let u := (RamOp.natAdd i i one).eval k v target w₂
    have hbody : RamExec k v target (.seq (offsetBody baseReg strideReg) (inc i)) w 4 u := by
      exact .seq (.seq (RamExec.ops k v target w used)
        (.seq (.op (.natAdd next next strideReg) w₁) (.skip w₂))) (.op (.natAdd i i one) w₂)
    have w₁Regs :
        w₁.natReg = Function.update (Function.update w.natReg addr (base + m)) (base + m) (m * stride) := by
      simp [w₁, used, RamOp.evalList, RamOp.eval, hi, hwbase, hW.next_reg, addr, next]
    have w₁read (q : ℕ) (ha : q ≠ addr) (hm : q ≠ base + m) : w₁.natReg q = w.natReg q := by
      rw [w₁Regs, Function.update_of_ne hm, Function.update_of_ne ha]
    have w₂Regs : w₂.natReg = Function.update w₁.natReg next ((m+1)*stride) := by
      have hn : w₁.natReg next = m * stride := by
        rw [w₁read _ (by decide) (by dsimp [next]; omega), hW.next_reg]
      have hs : w₁.natReg strideReg = stride :=
        (w₁read _ hsA (by omega)).trans hwstride
      simp [w₂, RamOp.eval, hn, hs, Nat.add_mul]
    have uRegs : u.natReg = Function.update w₂.natReg i (m + 1) := by
      have w₂i : w₂.natReg i = m := by
        rw [w₂Regs, Function.update_of_ne (show i ≠ next by decide),
          w₁read _ (by decide) (by dsimp [i]; omega), hi]
      have w₂one : w₂.natReg one = 1 := by
        rw [w₂Regs, Function.update_of_ne (show one ≠ next by decide),
          w₁read _ (by decide) (by dsimp [one]; omega), hwone]
      simp [u, RamOp.eval, w₂i, w₂one]
    have uRead (q : ℕ) (hi' : q ≠ i) (hn' : q ≠ next) (ha' : q ≠ addr) (hm : q ≠ base + m) :
        u.natReg q = w.natReg q := by
      rw [uRegs, Function.update_of_ne hi', w₂Regs, Function.update_of_ne hn', w₁read _ ha' hm]
    refine ⟨4, u, hbody, by simp [uRegs], ?_, ?_, by omega⟩
    · exact (uRead _ (by decide) (by decide) (by decide) (by dsimp [kReg]; omega)).trans hk'
    · constructor
      · rw [uRegs, Function.update_of_ne (show next ≠ i by decide), w₂Regs, Function.update_self]
      · intro j hj
        by_cases h : j = m
        · subst j
          rw [uRegs, Function.update_of_ne (show base + m ≠ i by dsimp [i]; omega),
            w₂Regs, Function.update_of_ne (show base + m ≠ next by dsimp [next]; omega),
            w₁Regs, Function.update_self]
        · rw [uRead _ (by dsimp [i]; omega) (by dsimp [next]; omega)
            (by dsimp [addr]; omega) (by omega), hW.written _ (by omega)]
      · intro q hi' ha' hn' hout
        rw [uRead _ hi' hn' ha' (by omega), hW.keep _ hi' ha' hn' (by omega)]
      · exact hW.real_keep
      · exact hW.result_keep
  have hInit : OffsetInvariant s base stride 0 ((RamOp.natConst i 0).eval k v target s) := by
    constructor
    · simpa [RamOp.eval, i, next] using hnext
    · omega
    · intro q hi' _ _ _
      exact Function.update_of_ne hi' _ _
    · rfl
    · rfl
  obtain ⟨t, u, hRun, _, _, hInv, hCost⟩ :=
    run_up (r := i) (bound := kReg) (unit := 4) (by decide)
      (OffsetInvariant s base stride) (fun _ => 0) hoff hk hInit
  exact ⟨t, u, hRun, hInv, by simpa [Nat.mul_comm] using hCost⟩

private structure ClearInvariant (startState : State) (base len : ℕ) (s : State) : Prop where
  lo : base ≤ s.natReg clearAddr
  hi : s.natReg clearAddr ≤ base + len
  written : ∀ q, base ≤ q → q < s.natReg clearAddr → s.natReg q = 0
  keep : ∀ q, q ≠ clearAddr → (q < base ∨ s.natReg clearAddr ≤ q) →
    s.natReg q = startState.natReg q
  real_keep : s.realReg = startState.realReg
  result_keep : s.result = startState.result

private theorem run_clear {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {base len : ℕ}
    (hbase : 64 ≤ base) (hpos : 0 < len)
    (hstart : s.natReg clearAddr = base) (hLast : s.natReg tableLast = base + len - 1)
    (hzero : s.natReg zero = 0) (hone : s.natReg one = 1) :
    ∃ time u, RamExec k v target (.loop (.natLE clearAddr tableLast) clearBody) s time u ∧
      u.natReg clearAddr = base + len ∧ ClearInvariant s base len u ∧ time ≤ 4 * len + 1 := by
  classical
  have hread (w : State) (hw : ClearInvariant s base len w) (q : ℕ) (hq : q < 64)
      (hneq : q ≠ clearAddr) : w.natReg q = s.natReg q := hw.keep _ hneq (.inl (hq.trans_le hbase))
  have hWLast (w : State) (hw : ClearInvariant s base len w) :
      w.natReg tableLast = base + len - 1 :=
    (hread w hw _ (by decide) (by decide)).trans hLast
  let fuel (w : State) := (base + len - w.natReg clearAddr) * 4
  have step (w : State) (hw : ClearInvariant s base len w)
      (test : (RamTest.natLE clearAddr tableLast).holds w) :
      ∃ cost u, RamExec k v target clearBody w cost u ∧ ClearInvariant s base len u ∧
        1 + cost + 1 + fuel u ≤ fuel w := by
    have hloc := hw.lo
    have hlt : w.natReg clearAddr < base + len := by
      rw [RamTest.holds, hWLast w hw] at test
      omega
    have hwzero : w.natReg zero = 0 := (hread w hw _ (by decide) (by decide)).trans hzero
    have hwone : w.natReg one = 1 := (hread w hw _ (by decide) (by decide)).trans hone
    let pos := w.natReg clearAddr
    let u := RamOp.evalList k v target w [.natStore clearAddr zero, .natAdd clearAddr clearAddr one]
    have hu : u.natReg = Function.update (Function.update w.natReg pos 0) clearAddr (pos + 1) := by
      have hpA : clearAddr ≠ pos := ne_of_lt ((show clearAddr < 64 by decide).trans_le (hbase.trans hloc))
      have hpOne : one ≠ pos := ne_of_lt ((show one < 64 by decide).trans_le (hbase.trans hloc))
      simp [u, RamOp.evalList, RamOp.eval, pos, hwzero, hwone, hpA, hpOne]
    have hCur : u.natReg clearAddr = pos + 1 := by simp [hu]
    refine ⟨2, u, RamExec.ops k v target w _, ?_, ?_⟩
    · constructor
      · rw [hCur]; dsimp [pos]; omega
      · rw [hCur]; dsimp [pos]; omega
      · intro q hqlo hqhi
        have hqA : q ≠ clearAddr := by dsimp [clearAddr]; omega
        rw [hu, Function.update_of_ne hqA]
        by_cases he : q = pos
        · simp [he]
        · rw [Function.update_of_ne he]
          exact hw.written _ hqlo (by rw [hCur] at hqhi; dsimp [pos] at *; omega)
      · intro q hqA hqout
        have hqP : q ≠ pos := by rw [hCur] at hqout; dsimp [pos] at *; omega
        rw [hu, Function.update_of_ne hqA, Function.update_of_ne hqP]
        exact hw.keep _ hqA (by rw [hCur] at hqout; dsimp [pos] at *; omega)
      · exact hw.real_keep
      · exact hw.result_keep
    · simp only [fuel, hCur, pos]
      omega
  have hInit : ClearInvariant s base len s := by
    constructor
    · rw [hstart]
    · omega
    · omega
    · simp
    · rfl
    · rfl
  obtain ⟨t, u, hRun, hu, hstop, hcost⟩ :=
    RamExec.loop_of_budget (ClearInvariant s base len) fuel step s hInit
  have hEnd : u.natReg clearAddr = base + len := by
    rw [RamTest.holds, hWLast u hu] at hstop
    have := hu.hi
    omega
  exact ⟨t, u, hRun, hEnd, hu, by simpa [fuel, hstart, Nat.mul_comm] using hcost⟩


set_option maxHeartbeats 1200000 in
/-- Execute the actual allocation block, including both offset tables and a
full clear of the suffix cube, while preserving the search's entry flag. -/
theorem allocate_spec {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : s.natReg kReg = k) (hz : s.natReg zero = 0) (ho : s.natReg one = 1) :
    ∃ time u, RamExec k v target allocate s time u ∧ Layout k u ∧ CubeZero k u ∧
      u.natReg found = s.natReg found ∧ u.realReg = s.realReg ∧ u.result = s.result ∧
      time ≤ 4 * cubeLength k + 12 * (k + 1) + 25 := by
  classical
  let setup : List RamOp :=
    [.natSub last kReg one, .natAdd side kReg one, .natConst ranksX 64,
      .natAdd ranksY ranksX kReg, .natAdd ranksZ ranksY kReg,
      .natAdd orderX ranksZ kReg, .natAdd orderY orderX kReg, .natAdd orderZ orderY kReg,
      .natAdd lowerX orderZ kReg, .natAdd lowerY lowerX kReg, .natAdd lowerZ lowerY kReg,
      .natAdd rows lowerZ kReg, .natAdd planes rows side, .natAdd table planes side,
      .natConst next 0]
  let s₀ := RamOp.evalList k v target s setup
  have h₀k : s₀.natReg kReg = k := by simpa [s₀, setup, RamOp.evalList, RamOp.eval] using hk
  have h₀one : s₀.natReg one = 1 := by simpa [s₀, setup, RamOp.evalList, RamOp.eval] using ho
  have h₀zero : s₀.natReg zero = 0 := by simpa [s₀, setup, RamOp.evalList, RamOp.eval] using hz
  have h₀next : s₀.natReg next = 0 := by simp [s₀, setup, RamOp.evalList, RamOp.eval]
  have h₀side : s₀.natReg side = k + 1 := by simp [s₀, setup, RamOp.evalList, RamOp.eval, hk, ho]
  have h₀rows : s₀.natReg rows = rowBase k := by
    simp [s₀, setup, RamOp.evalList, RamOp.eval, hk, rowBase]
    omega
  have h₀planes : s₀.natReg planes = planeBase k := by
    simp [s₀, setup, RamOp.evalList, RamOp.eval, hk, ho, planeBase, rowBase]
    omega
  have h₀table : s₀.natReg table = cubeBase k := by
    simp [s₀, setup, RamOp.evalList, RamOp.eval, hk, ho, cubeBase, planeBase, rowBase]
    omega
  have hRowLow : 64 ≤ rowBase k := by simp [rowBase]
  have hPlaneLow : 64 ≤ planeBase k := by unfold planeBase; omega
  have hCubeLow : 64 ≤ cubeBase k := by unfold cubeBase; omega
  obtain ⟨tRow, s₁, hRows, hRow, cRow⟩ :=
    run_offsets (v := v) (target := target) h₀rows h₀side h₀k h₀one h₀next hRowLow
      (.inl rfl) (.inl rfl)
  have s₁low (q : ℕ) (hq : q < 22) : s₁.natReg q = s₀.natReg q :=
    hRow.keep _ (by dsimp [i]; omega) (by dsimp [addr]; omega) (by dsimp [next]; omega) (by omega)
  let s₁a := (RamOp.natAdd area next zero).eval k v target s₁
  let s₂ := (RamOp.natConst next 0).eval k v target s₁a
  have s₂low (q : ℕ) (hq : q < 22) (ha : q ≠ area) : s₂.natReg q = s₀.natReg q := by
    simp [s₂, s₁a, RamOp.eval, Function.update_of_ne ha, s₁low _ hq,
      Function.update_of_ne (show q ≠ next by dsimp [next]; omega)]
  have s₂area : s₂.natReg area = (k + 1) * (k + 1) := by
    simp [s₂, s₁a, RamOp.eval, hRow.next_reg, s₁low zero (by decide), h₀zero]
  have s₂next : s₂.natReg next = 0 := by simp [s₂, RamOp.eval]
  have s₂rows (j : ℕ) (hj : j ≤ k) : s₂.natReg (rowBase k + j) = j * (k + 1) := by
    simpa [s₂, s₁a, RamOp.eval,
      Function.update_of_ne (show rowBase k + j ≠ area by dsimp [area]; omega),
      Function.update_of_ne (show rowBase k + j ≠ next by dsimp [next]; omega)]
      using hRow.written j (by omega)
  obtain ⟨tPlane, s₃, hPlanes, hPlane, cPlane⟩ := run_offsets
    ((s₂low planes (by decide) (by decide)).trans h₀planes)
    s₂area ((s₂low kReg (by decide) (by decide)).trans h₀k)
    ((s₂low one (by decide) (by decide)).trans h₀one) s₂next hPlaneLow (.inr rfl) (.inr rfl)
  have s₃low (q : ℕ) (hq : q < 22) : s₃.natReg q = s₂.natReg q :=
    hPlane.keep _ (by dsimp [i]; omega) (by dsimp [addr]; omega) (by dsimp [next]; omega) (by omega)
  have s₃next : s₃.natReg next = cubeLength k := by rw [hPlane.next_reg]; unfold cubeLength; ring
  have s₃rows (j : ℕ) (hj : j ≤ k) : s₃.natReg (rowBase k + j) = j * (k + 1) := by
    rw [hPlane.keep _ (by dsimp [i]; omega) (by dsimp [addr]; omega) (by dsimp [next]; omega)
      (.inl (by unfold planeBase; omega))]
    exact s₂rows j hj
  let close : List RamOp := [.natAdd tableLast table next, .natSub tableLast tableLast one,
    .natAdd clearAddr table zero]
  let s₄ := RamOp.evalList k v target s₃ close
  have s₄keep (q : ℕ) (he₁ : q ≠ tableLast) (he₂ : q ≠ clearAddr) :
      s₄.natReg q = s₃.natReg q := by simp [s₄, close, RamOp.evalList, RamOp.eval, he₁, he₂]
  have s₄tableLast : s₄.natReg tableLast = cubeBase k + cubeLength k - 1 := by
    simp [s₄, close, RamOp.evalList, RamOp.eval, s₃next,
      s₃low table (by decide), s₂low table (by decide) (by decide), h₀table,
      s₃low one (by decide), s₂low one (by decide) (by decide), h₀one]
  have s₄start : s₄.natReg clearAddr = cubeBase k := by
    simp [s₄, close, RamOp.evalList, RamOp.eval,
      s₃low table (by decide), s₂low table (by decide) (by decide), h₀table,
      s₃low zero (by decide), s₂low zero (by decide) (by decide), h₀zero]
  have hCubePos : 0 < cubeLength k := by unfold cubeLength; positivity
  obtain ⟨tClear, u, hClear, huCursor, hu, cClear⟩ := run_clear hCubeLow hCubePos s₄start s₄tableLast
    ((s₄keep zero (by decide) (by decide)).trans
      ((s₃low zero (by decide)).trans ((s₂low zero (by decide) (by decide)).trans h₀zero)))
    ((s₄keep one (by decide) (by decide)).trans
      ((s₃low one (by decide)).trans ((s₂low one (by decide) (by decide)).trans h₀one)))
  have uBefore (q : ℕ) (hq : q < cubeBase k) (hLast : q ≠ tableLast) (hClear' : q ≠ clearAddr) :
      u.natReg q = s₃.natReg q :=
    (hu.keep _ hClear' (.inl hq)).trans (s₄keep q hLast hClear')
  have uLow (q : ℕ) (hq : q < 22) (ha : q ≠ area) (ht : q ≠ tableLast) :
      u.natReg q = s₀.natReg q :=
    (uBefore _ (by omega) ht (by dsimp [clearAddr]; omega)).trans
      ((s₃low _ hq).trans (s₂low _ hq ha))
  let total := 15 + (tRow + (1 + (1 + (tPlane + (3 + (tClear + 0))))))
  have hRun : RamExec k v target allocate s total u := by
    exact .seq (RamExec.ops k v target s setup)
      (.seq hRows (.seq (.op (.natAdd area next zero) s₁)
        (.seq (.op (.natConst next 0) s₁a) (.seq hPlanes
          (.seq (RamExec.ops k v target s₃ close) (.seq hClear (.skip u)))))))
  have hLayout : Layout k u := by
    constructor
    · exact (uLow kReg (by decide) (by decide) (by decide)).trans h₀k
    · exact (uLow zero (by decide) (by decide) (by decide)).trans h₀zero
    · exact (uLow one (by decide) (by decide) (by decide)).trans h₀one
    · rw [uLow last (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk, ho]
    · exact (uLow side (by decide) (by decide) (by decide)).trans h₀side
    · exact (uBefore area (by dsimp [area]; omega) (by decide) (by decide)).trans
        ((s₃low area (by decide)).trans s₂area)
    · rw [uLow ranksX (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval]
    · rw [uLow ranksY (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]
    · rw [uLow ranksZ (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow orderX (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow orderY (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow orderZ (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow lowerX (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow lowerY (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · rw [uLow lowerZ (by decide) (by decide) (by decide)]
      simp [s₀, setup, RamOp.evalList, RamOp.eval, hk]; omega
    · exact (uLow rows (by decide) (by decide) (by decide)).trans h₀rows
    · exact (uLow planes (by decide) (by decide) (by decide)).trans h₀planes
    · exact (uLow table (by decide) (by decide) (by decide)).trans h₀table
    · exact (hu.keep _ (by decide) (.inl (by dsimp [tableLast]; omega))).trans s₄tableLast
    · intro j hj
      rw [uBefore _ (by unfold cubeBase planeBase; omega)
        (by dsimp [tableLast]; omega) (by dsimp [clearAddr]; omega)]
      exact s₃rows j hj
    · intro j hj
      rw [uBefore _ (by unfold cubeBase; omega)
        (by dsimp [tableLast]; omega) (by dsimp [clearAddr]; omega)]
      exact hPlane.written j (by omega)
  refine ⟨total, u, hRun, hLayout, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hu.written _ (Nat.le_add_right _ _) (by rw [huCursor]; omega)
  · rw [uLow found (by decide) (by decide) (by decide)]
    simp [s₀, setup, RamOp.evalList, RamOp.eval]
  · calc
      u.realReg = s₄.realReg := hu.real_keep
      _ = s₃.realReg := rfl
      _ = s₂.realReg := hPlane.real_keep
      _ = s₁.realReg := rfl
      _ = s₀.realReg := hRow.real_keep
      _ = s.realReg := rfl
  · calc
      u.result = s₄.result := hu.result_keep
      _ = s₃.result := rfl
      _ = s₂.result := hPlane.result_keep
      _ = s₁.result := rfl
      _ = s₀.result := hRow.result_keep
      _ = s.result := rfl
  · dsimp [total]; omega

/-- The allocation execution certificate also gives an exact trace of the
compiled instructions wherever the allocation block appears in a program. -/
theorem allocate_instruction_trace {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    {prog : List Instruction} {pc : ℕ}
    (hblock : RamCode.BlockAt prog pc (allocate.compile pc))
    (hk : s.natReg kReg = k) (hz : s.natReg zero = 0) (ho : s.natReg one = 1) :
    ∃ time u, ((step prog k v target)^[time]) (s.atPC pc) = u.atPC (pc + allocate.size) ∧
      Layout k u ∧ CubeZero k u ∧ time ≤ 4 * cubeLength k + 12 * (k + 1) + 25 := by
  obtain ⟨time, u, hRun, hLayout, hCube, _, _, _, hCost⟩ := allocate_spec (v := v) (target := target) hk hz ho
  exact ⟨time, u, hRun.run hblock, hLayout, hCube, hCost⟩


end OMA.S_mo_198895.VectorAllocation

namespace OMA.S_mo_198895.VectorFive

open VectorSearch
open VectorAllocation

private def markLower : RamCode :=
  .branch (.realLE compareCoord coord)
    (.branch (.realLE coord compareCoord)
      (.branch (.natLE i j) .skip (inc rankCount))
      (inc rankCount))
    .skip

private def comparePoint (axis : Fin 3) : RamCode :=
  blocks [op (.readPoint compareCoord j axis), markLower]

private theorem mark_lower {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {axis : Fin 3} {p q : ℕ}
    (hi : s.natReg i = p) (hj : s.natReg j = q) (hOne : s.natReg one = 1)
    (hx : s.realReg coord = v p axis) (hy : s.realReg compareCoord = v q axis) :
    open Classical in
    ∃ t u, RamExec k v target markLower s t u ∧ t ≤ 6 ∧
      u.realReg = s.realReg ∧
      u.natReg = Function.update s.natReg rankCount
        (s.natReg rankCount + if LowerEntry v axis q p then 1 else 0) := by
  classical
  let u := (RamOp.natAdd rankCount rankCount one).eval k v target s
  have hu : RamExec k v target (inc rankCount) s 1 u := .op _ _
  have heval : u.natReg = Function.update s.natReg rankCount (s.natReg rankCount + 1) := by
    simp [u, RamOp.eval, hOne]
  by_cases hqp : v q axis ≤ v p axis
  · have hyes : (RamTest.realLE compareCoord coord).holds s := by
      simpa [RamTest.holds, hx, hy] using hqp
    by_cases hpq : v p axis ≤ v q axis
    · have hyes' : (RamTest.realLE coord compareCoord).holds s := by
        simpa [RamTest.holds, hx, hy] using hpq
      have he : v q axis = v p axis := le_antisymm hqp hpq
      by_cases hpq' : p ≤ q
      · have hi' : (RamTest.natLE i j).holds s := by
          simpa [RamTest.holds, hi, hj] using hpq'
        have hn : ¬ LowerEntry v axis q p := by
          simp [LowerEntry, he, Nat.not_lt.mpr hpq']
        refine ⟨6, s, .yes hyes (.yes hyes' (.yes hi' (.skip s))), by decide, rfl, ?_⟩
        simp [hn]
      · have hi' : ¬ (RamTest.natLE i j).holds s := by
          simpa [RamTest.holds, hi, hj] using hpq'
        have hl : LowerEntry v axis q p := Or.inr ⟨he, Nat.lt_of_not_ge hpq'⟩
        refine ⟨6, u, .yes hyes (.yes hyes' (.no hi' hu)), by decide, rfl, ?_⟩
        simpa [hl] using heval
    · have hno' : ¬ (RamTest.realLE coord compareCoord).holds s := by
        simpa [RamTest.holds, hx, hy] using hpq
      have hl : LowerEntry v axis q p := Or.inl (lt_of_not_ge hpq)
      refine ⟨4, u, .yes hyes (.no hno' hu), by decide, rfl, ?_⟩
      simpa [hl] using heval
  · have hno : ¬ (RamTest.realLE compareCoord coord).holds s := by
      simpa [RamTest.holds, hx, hy] using hqp
    have hn : ¬ LowerEntry v axis q p := by
      rintro (h | ⟨h, _⟩)
      · exact hqp h.le
      · exact hqp h.le
    refine ⟨1, s, .no hno (.skip s), by decide, rfl, ?_⟩
    simp [hn]

private theorem run_compare {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {axis : Fin 3} {p q : ℕ}
    (hi : s.natReg i = p) (hj : s.natReg j = q) (hq : q < k)
    (hOne : s.natReg one = 1) (hx : s.realReg coord = v p axis)
    (hc : s.natReg rankCount = rankAt q v axis p) :
    ∃ t u, RamExec k v target (.seq (comparePoint axis) (inc j)) s t u ∧ t ≤ 8 ∧
      u.realReg coord = v p axis ∧ u.natReg j = q + 1 ∧
      u.natReg rankCount = rankAt (q + 1) v axis p ∧
      (∀ r, r ≠ j → r ≠ rankCount → u.natReg r = s.natReg r) := by
  classical
  let s₀ := (RamOp.readPoint compareCoord j axis).eval k v target s
  have s₀nat : s₀.natReg = s.natReg := rfl
  have s₀x : s₀.realReg coord = v p axis := by simp [s₀, RamOp.eval, hx]
  have s₀y : s₀.realReg compareCoord = v q axis := by simp [s₀, RamOp.eval, hj, hq]
  obtain ⟨t, w, hw, ht, hwr, hwn⟩ :=
    mark_lower (s := s₀) hi hj hOne s₀x s₀y (k := k) (target := target)
  let u := (RamOp.natAdd j j one).eval k v target w
  have hu : RamExec k v target (inc j) w 1 u := .op _ _
  have hc' : w.natReg rankCount = rankAt (q + 1) v axis p := by
    rw [hwn, Function.update_self, s₀nat, hc, rankAt_succ]
  have hj' : w.natReg j = q := by simp [hwn, s₀nat, hj]
  have hOne' : w.natReg one = 1 := by simp [hwn, s₀nat, hOne]
  refine ⟨1 + (t + 0) + 1, u, .seq (.seq (.op _ _) (.seq hw (.skip w))) hu,
    by omega, ?_, ?_, ?_, ?_⟩
  · simpa [u, RamOp.eval, hwr] using s₀x
  · simp [u, RamOp.eval, hj', hOne']
  · simp [u, RamOp.eval, hc']
  · intro r hrj hrc
    simp [u, RamOp.eval, hrj, hrc, hwn, s₀nat]

private theorem count_lower {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {axis : Fin 3} {p : ℕ}
    (hk : 0 < k) (hi : s.natReg i = p) (hlast : s.natReg last = k - 1)
    (hOne : s.natReg one = 1) (hx : s.realReg coord = v p axis)
    (hc : s.natReg rankCount = 0) :
    ∃ t u, RamExec k v target (up j last (comparePoint axis)) s t u ∧ t ≤ k * 10 + 2 ∧
      u.natReg rankCount = rankAt k v axis p ∧
      (∀ r, r ≠ j → r ≠ rankCount → u.natReg r = s.natReg r) := by
  let inv (q : ℕ) (u : State) :=
    u.realReg coord = v p axis ∧ u.natReg rankCount = rankAt q v axis p ∧
      (∀ r, r ≠ j → r ≠ rankCount → u.natReg r = s.natReg r)
  have step (u : State) (q : ℕ) (hq : q ≤ k - 1) (hJ : u.natReg j = q)
      (hLast : u.natReg last = k - 1) (hI : inv q u) :
      ∃ cost w, RamExec k v target (.seq (comparePoint axis) (inc j)) u cost w ∧
        w.natReg j = q + 1 ∧ w.natReg last = k - 1 ∧ inv (q + 1) w ∧
        cost + (0 : ℕ) ≤ 8 + 0 := by
    have hi' : u.natReg i = p := (hI.2.2 i (by decide) (by decide)).trans hi
    have hOne' : u.natReg one = 1 := (hI.2.2 one (by decide) (by decide)).trans hOne
    obtain ⟨t, w, hw, ht, hX, hj', hrc, hFrame⟩ :=
      run_compare (k := k) hi' hJ (by omega) hOne' hI.1 hI.2.1 (target := target)
    refine ⟨t, w, hw, hj', (hFrame last (by decide) (by decide)).trans hLast,
      ⟨hX, hrc, fun r h₁ h₂ => (hFrame r h₁ h₂).trans (hI.2.2 r h₁ h₂)⟩, by omega⟩
  have init : inv 0 ((RamOp.natConst j 0).eval k v target s) := by
    refine ⟨hx, ?_, ?_⟩
    · simp [RamOp.eval, hc, rankAt_zero]
    · intro r h₁ _
      simp [RamOp.eval, h₁]
  obtain ⟨t, w, hw, _, _, hI, ht⟩ := run_up (by decide) inv (fun _ => 0) step hlast init
  have he : k - 1 + 1 = k := by omega
  exact ⟨t, w, hw, by simpa [he] using ht, by simpa [he] using hI.2⟩

def RankWrites (k rBase oBase r : ℕ) : Prop :=
  r = i ∨ r = j ∨ r = rankCount ∨ r = addr ∨
    (rBase ≤ r ∧ r < rBase + k) ∨ (oBase ≤ r ∧ r < oBase + k)

private def prepareRank (axis : Fin 3) : List RamOp :=
  [.readPoint coord i axis, .natConst rankCount 0]

private theorem commit_rank {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {rankBase orderBase rBase oBase p rc : ℕ}
    (hr : s.natReg rankBase = rBase) (ho : s.natReg orderBase = oBase)
    (hoReg : orderBase < i) (hrBase : 64 ≤ rBase)
    (hi : s.natReg i = p) (hc : s.natReg rankCount = rc) :
    ∃ u, RamExec k v target (blocks [store rankBase i rankCount, store orderBase rankCount i])
      s 4 u ∧ (∀ q, q ≠ addr →
      u.natReg q = Function.update (Function.update s.natReg (rBase + p) rc) (oBase + rc) p q) := by
  classical
  let first : List RamOp := [.natAdd addr rankBase i, .natStore addr rankCount]
  let lastOps : List RamOp := [.natAdd addr orderBase rankCount, .natStore addr i]
  let w := RamOp.evalList k v target s first
  let u := RamOp.evalList k v target w lastOps
  have hw (q : ℕ) (hq : q ≠ addr) :
      w.natReg q = Function.update s.natReg (rBase + p) rc q := by
    by_cases he : q = rBase + p
    · simp [w, first, RamOp.evalList, RamOp.eval, hr, hi, hc, he]
    · simp [w, first, RamOp.evalList, RamOp.eval, hr, hi, hc, he, hq]
  have hw₁ : w.natReg orderBase = oBase := by
    have h₁ : orderBase ≠ addr := by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega
    have h₂ : orderBase ≠ rBase + p := by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega
    rw [hw orderBase h₁, Function.update_of_ne h₂, ho]
  have hw₂ : w.natReg i = p := by
    have h₁ : i ≠ rBase + p := by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega
    simpa [h₁, hi] using hw i (by decide)
  have hw₃ : w.natReg rankCount = rc := by
    have h₁ : rankCount ≠ rBase + p := by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega
    simpa [h₁, hc] using hw rankCount (by decide)
  refine ⟨u, .seq (RamExec.ops k v target s first)
    (.seq (RamExec.ops k v target w lastOps) (.skip u)), ?_⟩
  intro q hq
  by_cases he : q = oBase + rc
  · simp [u, lastOps, RamOp.evalList, RamOp.eval, hw₁, hw₂, hw₃, he]
  · simp [u, lastOps, RamOp.evalList, RamOp.eval, hw₁, hw₂, hw₃, he, hq, hw q hq]

theorem run_rankAxis {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {axis : Fin 3} {rankBase orderBase rBase oBase : ℕ}
    (hk : 0 < k) (hLast : s.natReg last = k - 1) (hOne : s.natReg one = 1)
    (hRankReg : rankBase < i) (hOrderReg : orderBase < i)
    (hRankBase : 64 ≤ rBase) (hSeparated : rBase + k ≤ oBase)
    (hRank : s.natReg rankBase = rBase) (hOrder : s.natReg orderBase = oBase) :
    ∃ t u, RamExec k v target (rankAxis axis rankBase orderBase) s t u ∧
      t ≤ k * (k * 10 + 11) + 2 ∧
      (∀ p, p < k → u.natReg (rBase + p) = rankAt k v axis p ∧
        u.natReg (oBase + rankAt k v axis p) = p) ∧
      (∀ r, ¬ RankWrites k rBase oBase r → u.natReg r = s.natReg r) := by
  classical
  let body := blocks [ops (prepareRank axis), up j last (comparePoint axis),
    store rankBase i rankCount, store orderBase rankCount i]
  let inv (p : ℕ) (u : State) :=
    (∀ n, n < p → u.natReg (rBase + n) = rankAt k v axis n ∧
      u.natReg (oBase + rankAt k v axis n) = n) ∧
    (∀ r, ¬ RankWrites k rBase oBase r → u.natReg r = s.natReg r)
  have hOrderBase : 64 ≤ oBase := by omega
  have step (u : State) (p : ℕ) (hp : p ≤ k - 1) (hi : u.natReg i = p)
      (hL : u.natReg last = k - 1) (hI : inv p u) :
      ∃ cost w, RamExec k v target (.seq body (inc i)) u cost w ∧
        w.natReg i = p + 1 ∧ w.natReg last = k - 1 ∧ inv (p + 1) w ∧
        cost + (0 : ℕ) ≤ k * 10 + 9 + 0 := by
    have hp' : p < k := by omega
    have hConst (r : ℕ) (hr : r < i) : u.natReg r = s.natReg r := by
      apply hI.2
      simp only [RankWrites]
      simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *
      omega
    let w₀ := RamOp.evalList k v target u (prepareRank axis)
    have h₀ (r : ℕ) (hr : r ≠ rankCount) : w₀.natReg r = u.natReg r := by
      simp [w₀, prepareRank, RamOp.evalList, RamOp.eval, hr]
    have h₀i : w₀.natReg i = p := (h₀ i (by decide)).trans hi
    have h₀last : w₀.natReg last = k - 1 := (h₀ last (by decide)).trans hL
    have h₀one : w₀.natReg one = 1 :=
      (h₀ one (by decide)).trans ((hConst one (by decide)).trans hOne)
    have h₀x : w₀.realReg coord = v p axis := by
      simp [w₀, prepareRank, RamOp.evalList, RamOp.eval, hi, hp']
    have h₀c : w₀.natReg rankCount = 0 := by
      simp [w₀, prepareRank, RamOp.evalList, RamOp.eval]
    obtain ⟨t, w₁, hw₁, ht, h₁c, h₁⟩ := count_lower (target := target) hk h₀i h₀last h₀one h₀x h₀c
    have hU (r : ℕ) (hj : r ≠ j) (hc : r ≠ rankCount) : w₁.natReg r = u.natReg r :=
      (h₁ r hj hc).trans (h₀ r hc)
    have h₁rank : w₁.natReg rankBase = rBase := by
      exact (hU rankBase (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
        (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)).trans ((hConst rankBase hRankReg).trans hRank)
    have h₁order : w₁.natReg orderBase = oBase := by
      exact (hU orderBase (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
        (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)).trans ((hConst orderBase hOrderReg).trans hOrder)
    have h₁i : w₁.natReg i = p := (hU i (by decide) (by decide)).trans hi
    obtain ⟨w₂, hw₂, h₂⟩ := commit_rank (k := k) (v := v) (target := target)
      h₁rank h₁order hOrderReg hRankBase h₁i h₁c
    let w := (RamOp.natAdd i i one).eval k v target w₂
    have hLow (r : ℕ) (hr : r ≤ i) : w₂.natReg r = w₁.natReg r := by
      have hr₁ : r ≠ rBase + p := by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega
      have hr₂ : r ≠ oBase + rankAt k v axis p := by
        simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *
        omega
      simpa [hr₁, hr₂] using h₂ r (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
    have hFinal (r : ℕ) (hr : r ≠ i) (ha : r ≠ addr) :
        w.natReg r = Function.update (Function.update w₁.natReg (rBase + p)
          (rankAt k v axis p)) (oBase + rankAt k v axis p) p r := by
      simpa [w, RamOp.eval, hr] using h₂ r ha
    refine ⟨(2 + (t + 4)) + 1, w,
      .seq (.seq (RamExec.ops k v target u (prepareRank axis)) (.seq hw₁ hw₂)) (.op _ _),
      ?_, ?_, ?_, by omega⟩
    · have h₂i := (hLow i (by decide)).trans h₁i
      have h₂one := (hLow one (by decide)).trans ((hU one (by decide) (by decide)).trans
        ((hConst one (by decide)).trans hOne))
      simp [w, RamOp.eval, h₂i, h₂one]
    · simpa [w, RamOp.eval] using (hLow last (by decide)).trans
        ((hU last (by decide) (by decide)).trans hL)
    · constructor
      · intro n hn
        have hn' : n < k := by omega
        have hrcp : rankAt k v axis p < k := rankAt_bound hp'
        have hrcn : rankAt k v axis n < k := rankAt_bound hn'
        have hX := hFinal (rBase + n) (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
          (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
        have hY := hFinal (oBase + rankAt k v axis n) (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
          (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
        have hxy : rBase + n ≠ oBase + rankAt k v axis p := by omega
        have hyx : oBase + rankAt k v axis n ≠ rBase + p := by omega
        by_cases he : n = p
        · subst n
          exact ⟨by simpa [hxy] using hX, by simpa using hY⟩
        · have hprev := hI.1 n (by omega)
          have hxn : rBase + n ≠ rBase + p := by omega
          have hyn : oBase + rankAt k v axis n ≠ oBase + rankAt k v axis p := by
            intro h
            apply he
            exact rankAt_injective (v := v) (axis := axis) hn' hp' (by omega)
          have hxold := hU (rBase + n) (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
            (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
          have hyold := hU (oBase + rankAt k v axis n) (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
            (by simp only [VectorFive.i, VectorFive.j, rankCount, addr, last, one] at *; omega)
          rw [Function.update_of_ne hxy, Function.update_of_ne hxn, hxold] at hX
          rw [Function.update_of_ne hyn, Function.update_of_ne hyx, hyold] at hY
          exact ⟨hX.trans hprev.1, hY.trans hprev.2⟩
      · intro r hr
        have hri : r ≠ i := by intro h; exact hr (Or.inl h)
        have hrj : r ≠ j := by intro h; exact hr (Or.inr (Or.inl h))
        have hrc : r ≠ rankCount := by intro h; exact hr (Or.inr (Or.inr (Or.inl h)))
        have hra : r ≠ addr := by intro h; exact hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have hrx : r ≠ rBase + p := by
          intro h
          apply hr
          simp only [RankWrites]
          omega
        have hry : r ≠ oBase + rankAt k v axis p := by
          have := rankAt_bound (v := v) (axis := axis) hp'
          intro h
          apply hr
          simp only [RankWrites]
          omega
        have hEq : w.natReg r = w₁.natReg r := by simpa [hrx, hry] using hFinal r hri hra
        exact hEq.trans ((hU r hrj hrc).trans (hI.2 r hr))
  have init : inv 0 ((RamOp.natConst i 0).eval k v target s) := by
    refine ⟨by simp, ?_⟩
    intro r hr
    have hri : r ≠ i := by intro h; exact hr (Or.inl h)
    simp [RamOp.eval, hri]
  obtain ⟨t, u, hu, _, _, hI, ht⟩ := run_up (by decide) inv (fun _ => 0) step hLast init
  have he : k - 1 + 1 = k := by omega
  exact ⟨t, u, hu, by simpa [he, Nat.add_assoc] using ht, by simpa [he] using hI⟩

/-- Address registers for the three rank arrays. -/
def rankRegister (axis : Fin 3) : ℕ := ranksX + axis.val

private def orderRegister (axis : Fin 3) : ℕ := orderX + axis.val

def rankMemory (k : ℕ) (axis : Fin 3) : ℕ := 64 + axis.val * k

def orderMemory (k : ℕ) (axis : Fin 3) : ℕ := 64 + (3 + axis.val) * k

def Ranked (k : ℕ) (v : ℕ → Vector) (s : State) : Prop :=
  ∀ axis p, p < k → s.natReg (rankMemory k axis + p) = rankAt k v axis p ∧
    s.natReg (orderMemory k axis + rankAt k v axis p) = p

def SeedScratch (q : ℕ) : Prop :=
  q = i ∨ q = x ∨ q = y ∨ q = z ∨ q = addr ∨ q = code ∨
    q = planeOffset ∨ q = rowOffset ∨ q = offset

private def seedBody : RamCode := blocks [
  load x ranksX i, load y ranksY i, load z ranksZ i,
  op (.natAdd code i one), storeCell x y z code]

private theorem load_regs {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {dst b idx p data : ℕ} (hp : s.natReg b + s.natReg idx = p)
    (ha : p ≠ addr) (hd : s.natReg p = data) :
    (RamOp.evalList k v target s [.natAdd addr b idx, .natLoad dst addr]).natReg =
      Function.update (Function.update s.natReg addr p) dst data := by
  simp [RamOp.evalList, RamOp.eval, hp, ha, hd]

set_option maxHeartbeats 1000000 in
private theorem eval_seed {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    {p rb₁ rb₂ rb₃ rowBase planeBase cubeBase rx ry rz rowVal planeVal : ℕ}
    (hi : s.natReg i = p) (hOne : s.natReg one = 1)
    (hrx : s.natReg ranksX = rb₁) (hry : s.natReg ranksY = rb₂) (hrz : s.natReg ranksZ = rb₃)
    (h₁ : 64 ≤ rb₁) (h₂ : 64 ≤ rb₂) (h₃ : 64 ≤ rb₃)
    (hx : s.natReg (rb₁ + p) = rx) (hy : s.natReg (rb₂ + p) = ry)
    (hz : s.natReg (rb₃ + p) = rz)
    (hRow : s.natReg rows = rowBase) (hPlane : s.natReg planes = planeBase)
    (hCube : s.natReg table = cubeBase)
    (h₄ : 64 ≤ rowBase) (h₅ : 64 ≤ planeBase) (h₆ : 64 ≤ cubeBase)
    (hRv : s.natReg (rowBase + ry) = rowVal) (hPv : s.natReg (planeBase + rx) = planeVal) :
    ∃ u, RamExec k v target (.seq seedBody (inc i)) s 16 u ∧
      u.natReg i = p + 1 ∧
      (∀ q, ¬ SeedScratch q → u.natReg q =
        Function.update s.natReg (cubeBase + (planeVal + rowVal + rz)) (p + 1) q) := by
  let lx : List RamOp := [.natAdd addr ranksX i, .natLoad x addr]
  let ly : List RamOp := [.natAdd addr ranksY i, .natLoad y addr]
  let lz : List RamOp := [.natAdd addr ranksZ i, .natLoad z addr]
  let lp : List RamOp := [.natAdd addr planes x, .natLoad planeOffset addr]
  let lr : List RamOp := [.natAdd addr rows y, .natLoad rowOffset addr]
  let la : List RamOp := [.natAdd offset planeOffset rowOffset, .natAdd offset offset z,
    .natAdd addr table offset]
  let w₁ := RamOp.evalList k v target s lx
  let w₂ := RamOp.evalList k v target w₁ ly
  let w₃ := RamOp.evalList k v target w₂ lz
  let w₄ := (RamOp.natAdd code i one).eval k v target w₃
  let w₅ := RamOp.evalList k v target w₄ lp
  let w₆ := RamOp.evalList k v target w₅ lr
  let w₇ := RamOp.evalList k v target w₆ la
  let w₈ := (RamOp.natStore addr code).eval k v target w₇
  let u := (RamOp.natAdd i i one).eval k v target w₈
  have r₁ : w₁.natReg = Function.update (Function.update s.natReg addr (rb₁ + p)) x rx := by
    exact load_regs (by rw [hrx, hi]) (by dsimp [addr]; omega) hx
  have r₂ : w₂.natReg = Function.update (Function.update w₁.natReg addr (rb₂ + p)) y ry := by
    apply load_regs (by simp [r₁, hry, hi]) (by dsimp [addr]; omega)
    have hx' : rb₂ + p ≠ x := by dsimp [x]; omega
    have ha' : rb₂ + p ≠ addr := by dsimp [addr]; omega
    simp [r₁, hx', ha', hy]
  have r₃ : w₃.natReg = Function.update (Function.update w₂.natReg addr (rb₃ + p)) z rz := by
    apply load_regs (by simp [r₂, r₁, hrz, hi]) (by dsimp [addr]; omega)
    have hx' : rb₃ + p ≠ x := by dsimp [x]; omega
    have hy' : rb₃ + p ≠ y := by dsimp [y]; omega
    have ha' : rb₃ + p ≠ addr := by dsimp [addr]; omega
    simp [r₂, r₁, hx', hy', ha', hz]
  have r₄ : w₄.natReg = Function.update w₃.natReg code (p + 1) := by
    simp [w₄, RamOp.eval, r₃, r₂, r₁, hi, hOne]
  have r₅ : w₅.natReg = Function.update (Function.update w₄.natReg addr (planeBase + rx))
      planeOffset planeVal := by
    apply load_regs (by simp [r₄, r₃, r₂, r₁, hPlane]) (by dsimp [addr]; omega)
    have hx' : planeBase + rx ≠ x := by dsimp [x]; omega
    have hy' : planeBase + rx ≠ y := by dsimp [y]; omega
    have hz' : planeBase + rx ≠ z := by dsimp [z]; omega
    have hc' : planeBase + rx ≠ code := by dsimp [code]; omega
    have ha' : planeBase + rx ≠ addr := by dsimp [addr]; omega
    simp [r₄, r₃, r₂, r₁, hx', hy', hz', hc', ha', hPv]
  have r₆ : w₆.natReg = Function.update (Function.update w₅.natReg addr (rowBase + ry))
      rowOffset rowVal := by
    apply load_regs (by simp [r₅, r₄, r₃, r₂, r₁, hRow]) (by dsimp [addr]; omega)
    have hx' : rowBase + ry ≠ x := by dsimp [x]; omega
    have hy' : rowBase + ry ≠ y := by dsimp [y]; omega
    have hz' : rowBase + ry ≠ z := by dsimp [z]; omega
    have hc' : rowBase + ry ≠ code := by dsimp [code]; omega
    have ha' : rowBase + ry ≠ addr := by dsimp [addr]; omega
    have hp' : rowBase + ry ≠ planeOffset := by dsimp [planeOffset]; omega
    simp [r₅, r₄, r₃, r₂, r₁, hx', hy', hz', hc', ha', hp', hRv]
  let writeAt := cubeBase + (planeVal + rowVal + rz)
  have r₇ : w₇.natReg = Function.update (Function.update (Function.update w₆.natReg offset
      (planeVal + rowVal)) offset (planeVal + rowVal + rz)) addr writeAt := by
    simp [w₇, la, RamOp.evalList, RamOp.eval, r₆, r₅, r₄, r₃, r₂, r₁, hCube, writeAt]
  have r₈ : w₈.natReg = Function.update w₇.natReg writeAt (p + 1) := by
    simp [w₈, RamOp.eval, r₇, r₆, r₅, r₄, r₃, r₂, r₁]
  have hi' : i ≠ writeAt := by dsimp [writeAt, i]; omega
  have ho' : one ≠ writeAt := by dsimp [writeAt, one]; omega
  have ru : u.natReg = Function.update w₈.natReg i (p + 1) := by
    simp [u, RamOp.eval, r₈, r₇, r₆, r₅, r₄, r₃, r₂, r₁, hi', ho', hi, hOne]
  have hAddr : RamExec k v target (cellAddr x y z) w₄ 7 w₇ := by
    exact .seq (RamExec.ops k v target w₄ lp) (.seq (RamExec.ops k v target w₅ lr)
      (.seq (RamExec.ops k v target w₆ la) (.skip w₇)))
  have hStore : RamExec k v target (storeCell x y z code) w₄ 8 w₈ := by
    exact .seq hAddr (.op (.natStore addr code) w₇)
  have hBody : RamExec k v target seedBody s 15 w₈ := by
    exact .seq (RamExec.ops k v target s lx) (.seq (RamExec.ops k v target w₁ ly)
      (.seq (RamExec.ops k v target w₂ lz) (.seq (.op (.natAdd code i one) w₃)
        (.seq hStore (.skip w₈)))))
  refine ⟨u, .seq hBody (.op (.natAdd i i one) w₈), by simp [ru], ?_⟩
  intro q hq
  simp only [SeedScratch, not_or] at hq
  obtain ⟨hi'', hx', hy', hz', ha', hc', hp', hr', hf'⟩ := hq
  by_cases hw : q = writeAt
  · rw [ru, Function.update_of_ne hi'', r₈, hw, Function.update_self]
    simp only [writeAt, Function.update_self]
  · have hw' : q ≠ cubeBase + (planeVal + rowVal + rz) := hw
    simp [ru, r₈, r₇, r₆, r₅, r₄, r₃, r₂, r₁, hi'', hx', hy', hz', ha', hc', hp', hr', hf', hw, hw']

private theorem seedScratch_low {q : ℕ} (h : SeedScratch q) : q < 64 := by
  simp only [SeedScratch] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> subst q <;> decide

private theorem cube_base_low (k : ℕ) : 64 ≤ cubeBase k := by
  dsimp [cubeBase, planeBase, rowBase]
  omega

private theorem seed_address_eq {k x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (hy₁ : y₁ ≤ k) (hy₂ : y₂ ≤ k) (hz₁ : z₁ ≤ k) (hz₂ : z₂ ≤ k)
    (h : cubeBase k + cubeOffset (k + 1) x₁ y₁ z₁ =
      cubeBase k + cubeOffset (k + 1) x₂ y₂ z₂) : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  cubeOffset_inj (side := k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem run_seedCells {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : 0 < k) (layout : Layout k s) (hRank : Ranked k v s) (hZero : CubeZero k s) :
    ∃ t u, RamExec k v target seedCells s t u ∧ t ≤ k * 18 + 2 ∧
      (∀ rx ry rz, rx ≤ k → ry ≤ k → rz ≤ k →
        BestFor (AtCell k (rankAt k v) rx ry rz)
          (u.natReg (cubeBase k + cubeOffset (k + 1) rx ry rz))) ∧
      (∀ q, ¬ SeedScratch q → q < cubeBase k → u.natReg q = s.natReg q) := by
  let home (rx ry rz : ℕ) := cubeBase k + cubeOffset (k + 1) rx ry rz
  let inv (p : ℕ) (u : State) :=
    (∀ rx ry rz, rx ≤ k → ry ≤ k → rz ≤ k →
      BestFor (fun m => m < p ∧ AtCell k (rankAt k v) rx ry rz m) (u.natReg (home rx ry rz))) ∧
    (∀ q, ¬ SeedScratch q → q < cubeBase k → u.natReg q = s.natReg q)
  have hCubeLow := cube_base_low k
  have hRowLow : 64 ≤ rowBase k := by simp [rowBase]
  have hPlaneLow : 64 ≤ planeBase k := by dsimp [planeBase, rowBase]; omega
  have step (u : State) (p : ℕ) (hp : p ≤ k - 1) (hi : u.natReg i = p)
      (hLast : u.natReg last = k - 1) (hI : inv p u) :
      ∃ cost w, RamExec k v target (.seq seedBody (inc i)) u cost w ∧
        w.natReg i = p + 1 ∧ w.natReg last = k - 1 ∧ inv (p + 1) w ∧
        cost + (0 : ℕ) ≤ 16 + 0 := by
    have hp' : p < k := by omega
    have hRead (q : ℕ) (h₁ : ¬ SeedScratch q) (h₂ : q < 64) : u.natReg q = s.natReg q :=
      hI.2 q h₁ (h₂.trans_le hCubeLow)
    have hOne : u.natReg one = 1 :=
      (hRead one (by simp [SeedScratch]) (by decide)).trans layout.one_reg
    have hRx : u.natReg ranksX = 64 :=
      (hRead ranksX (by simp [SeedScratch]) (by decide)).trans layout.rank_x
    have hRy : u.natReg ranksY = 64 + k :=
      (hRead ranksY (by simp [SeedScratch]) (by decide)).trans layout.rank_y
    have hRz : u.natReg ranksZ = 64 + 2 * k :=
      (hRead ranksZ (by simp [SeedScratch]) (by decide)).trans layout.rank_z
    have hRow : u.natReg rows = rowBase k :=
      (hRead rows (by simp [SeedScratch]) (by decide)).trans layout.rows_reg
    have hPlane : u.natReg planes = planeBase k :=
      (hRead planes (by simp [SeedScratch]) (by decide)).trans layout.planes_reg
    have hCube : u.natReg table = cubeBase k :=
      (hRead table (by simp [SeedScratch]) (by decide)).trans layout.table_reg
    let rx := rankAt k v 0 p
    let ry := rankAt k v 1 p
    let rz := rankAt k v 2 p
    have hxp : rx < k := rankAt_bound hp'
    have hyp : ry < k := rankAt_bound hp'
    have hzp : rz < k := rankAt_bound hp'
    have hBelow (q : ℕ) (h₁ : 64 ≤ q) (h₂ : q < cubeBase k) : u.natReg q = s.natReg q :=
      hI.2 q (fun h => Nat.not_lt_of_ge h₁ (seedScratch_low h)) h₂
    have hx : u.natReg (64 + p) = rx := by
      rw [hBelow _ (by omega) (by dsimp [cubeBase, planeBase, rowBase]; omega)]
      simpa [rankMemory] using (hRank 0 p hp').1
    have hy : u.natReg (64 + k + p) = ry := by
      rw [hBelow _ (by omega) (by dsimp [cubeBase, planeBase, rowBase]; omega)]
      simpa [rankMemory] using (hRank 1 p hp').1
    have hz : u.natReg (64 + 2 * k + p) = rz := by
      rw [hBelow _ (by omega) (by dsimp [cubeBase, planeBase, rowBase]; omega)]
      simpa [rankMemory] using (hRank 2 p hp').1
    have hRv : u.natReg (rowBase k + ry) = ry * (k + 1) := by
      rw [hBelow _ (by omega) (by dsimp [cubeBase, planeBase]; omega)]
      exact layout.row_values _ (by omega)
    have hPv : u.natReg (planeBase k + rx) = rx * ((k + 1) * (k + 1)) := by
      rw [hBelow _ (by omega) (by dsimp [cubeBase]; omega)]
      exact layout.plane_values _ (by omega)
    obtain ⟨w, hw, hwi, hW⟩ := eval_seed (k := k) (v := v) (target := target)
      hi hOne hRx hRy hRz (by decide) (by omega) (by omega) hx hy hz
      hRow hPlane hCube hRowLow hPlaneLow hCubeLow hRv hPv
    have hWrite (q : ℕ) (hq : ¬ SeedScratch q) :
        w.natReg q = Function.update u.natReg (home rx ry rz) (p + 1) q := by
      simpa [home, cubeOffset_as_offsets] using hW q hq
    have hHome (a b c : ℕ) : 64 ≤ home a b c := by dsimp [home]; omega
    have hHomeScratch (a b c : ℕ) : ¬ SeedScratch (home a b c) := by
      intro h
      exact Nat.not_lt_of_ge (hHome a b c) (seedScratch_low h)
    refine ⟨16, w, hw, hwi, ?_, ⟨?_, ?_⟩, by decide⟩
    · have hn : last ≠ home rx ry rz := by have := hHome rx ry rz; dsimp [last]; omega
      simpa [hn, hLast] using hWrite last (by simp [SeedScratch])
    · intro a b c ha hb hc
      rw [hWrite _ (hHomeScratch a b c)]
      by_cases hsame : home a b c = home rx ry rz
      · obtain ⟨he₁, he₂, he₃⟩ := seed_address_eq hb (by omega) hc (by omega) hsame
        rw [hsame, Function.update_self]
        apply bestFor_singleton
        intro m
        constructor
        · rintro ⟨_, hm, hxm, _, _⟩
          exact rankAt_injective hm hp' (hxm.trans he₁)
        · rintro rfl
          exact ⟨by omega, hp', he₁.symm, he₂.symm, he₃.symm⟩
      · rw [Function.update_of_ne hsame]
        apply (hI.1 a b c ha hb hc).congr
        intro m
        constructor
        · rintro ⟨hm, hAt⟩
          exact ⟨by omega, hAt⟩
        · rintro ⟨hm, hAt⟩
          refine ⟨?_, hAt⟩
          by_contra hn
          have he : m = p := by omega
          subst m
          apply hsame
          obtain ⟨_, hax, hay, haz⟩ := hAt
          change rx = a at hax
          change ry = b at hay
          change rz = c at haz
          rw [hax, hay, haz]
    · intro q hq hq'
      rw [hWrite q hq, Function.update_of_ne (show q ≠ home rx ry rz by dsimp [home]; omega)]
      exact hI.2 q hq hq'
  have init : inv 0 ((RamOp.natConst i 0).eval k v target s) := by
    constructor
    · intro a b c ha hb hc
      have hout : cubeOffset (k + 1) a b c < cubeLength k := by
        unfold cubeLength
        rw [pow_succ, pow_two, Nat.mul_comm ((k + 1) * (k + 1))]
        exact cubeOffset_bound (by omega) (by omega) (by omega)
      have hne : home a b c ≠ i := by dsimp [home, i]; omega
      rw [show ((RamOp.natConst i 0).eval k v target s).natReg (home a b c) = 0 by
        simpa [RamOp.eval, hne] using hZero _ hout]
      exact bestFor_empty (by intro m hm; omega)
    · intro q hq _
      have hn : q ≠ i := fun he => hq (Or.inl he)
      simp [RamOp.eval, hn]
  obtain ⟨t, u, hExec, _, _, hu, ht⟩ := run_up (r := i) (bound := last) (unit := 16)
    (by decide) inv (fun _ => 0) step layout.last_reg init
  have he : k - 1 + 1 = k := by omega
  have hu' : inv k u := he ▸ hu
  refine ⟨t, u, hExec, by simpa [he] using ht, ?_, hu'.2⟩
  intro a b c ha hb hc
  apply (hu'.1 a b c ha hb hc).congr
  exact fun m => and_iff_right_of_imp fun h => h.1

theorem Ranked.order_info {k : ℕ} {v : ℕ → Vector} {s : State}
    (ranked : Ranked k v s) (axis : Fin 3) {r : ℕ} (hr : r < k) :
    s.natReg (orderMemory k axis + r) < k ∧
      rankAt k v axis (s.natReg (orderMemory k axis + r)) = r := by
  obtain ⟨p, hp, he⟩ := rankAt_surjective (v := v) (axis := axis) hr
  have hOrder : s.natReg (orderMemory k axis + r) = p := he ▸ (ranked axis p hp).2
  rw [hOrder]
  exact ⟨hp, he⟩

def SeededCube (k : ℕ) (v : ℕ → Vector) (u : State) : Prop :=
  ∀ rx ry rz, rx ≤ k → ry ≤ k → rz ≤ k →
    BestFor (AtCell k (rankAt k v) rx ry rz)
      (u.natReg (cubeBase k + cubeOffset (k + 1) rx ry rz))

theorem run_seed_layout {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : 0 < k) (layout : Layout k s) (hRank : Ranked k v s) (hZero : CubeZero k s) :
    ∃ t u, RamExec k v target seedCells s t u ∧ t ≤ k * 18 + 2 ∧
      Layout k u ∧ Ranked k v u ∧ SeededCube k v u ∧ u.natReg found = s.natReg found := by
  obtain ⟨t, u, hRun, ht, hSeed, hFrame⟩ := run_seedCells (target := target) hk layout hRank hZero
  have hLow (q : ℕ) (hq : q < 22) : u.natReg q = s.natReg q := by
    apply hFrame
    · simp only [SeedScratch, i, x, y, z, addr, code, planeOffset, rowOffset, offset]
      omega
    · have := cube_base_low k
      omega
  have hMem (q : ℕ) (hq : 64 ≤ q) (hq' : q < cubeBase k) : u.natReg q = s.natReg q :=
    hFrame q (fun hs => Nat.not_lt_of_ge hq (seedScratch_low hs)) hq'
  refine ⟨t, u, hRun, ht, layout.transport hLow (fun q hq => hMem q (by dsimp [rowBase] at hq; omega)),
    ?_, hSeed, hLow found (by decide)⟩
  intro axis p hp
  have ha := axis.isLt
  have hr := rankAt_bound (v := v) (axis := axis) hp
  have hAxis : axis.val * k ≤ 2 * k :=
    Nat.mul_le_mul_right k (by omega)
  have hOrderAxis : (3 + axis.val) * k ≤ 5 * k :=
    Nat.mul_le_mul_right k (by omega)
  rw [hMem (rankMemory k axis + p) (by dsimp [rankMemory]; omega)
      (by dsimp [rankMemory, cubeBase, planeBase, rowBase]; omega),
    hMem (orderMemory k axis + rankAt k v axis p) (by dsimp [orderMemory]; omega)
      (by dsimp [orderMemory, cubeBase, planeBase, rowBase]; omega)]
  exact hRank axis p hp

private theorem run_rank_stage {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (axis : Fin 3) (hk : 0 < k) (layout : Layout k s) (hZero : CubeZero k s) :
    ∃ t u, RamExec k v target (rankAxis axis (rankRegister axis) (orderRegister axis)) s t u ∧
      t ≤ k * (k * 10 + 11) + 2 ∧ Layout k u ∧ CubeZero k u ∧
      u.natReg found = s.natReg found ∧
      (∀ p, p < k → u.natReg (rankMemory k axis + p) = rankAt k v axis p ∧
        u.natReg (orderMemory k axis + rankAt k v axis p) = p) ∧
      (∀ other, other ≠ axis → ∀ p, p < k →
        u.natReg (rankMemory k other + p) = s.natReg (rankMemory k other + p) ∧
        u.natReg (orderMemory k other + p) = s.natReg (orderMemory k other + p)) := by
  have hR : s.natReg (rankRegister axis) = rankMemory k axis := by
    fin_cases axis
    · simpa [rankRegister, rankMemory] using layout.rank_x
    · simpa [rankRegister, rankMemory] using layout.rank_y
    · simpa [rankRegister, rankMemory] using layout.rank_z
  have hO : s.natReg (orderRegister axis) = orderMemory k axis := by
    fin_cases axis
    · exact layout.order_x
    · exact layout.order_y
    · exact layout.order_z
  have hRr : rankRegister axis < i := by
    have := axis.isLt
    dsimp [rankRegister, ranksX, i]
    omega
  have hOr : orderRegister axis < i := by
    have := axis.isLt
    dsimp [orderRegister, orderX, i]
    omega
  have hRlo : 64 ≤ rankMemory k axis := Nat.le_add_right _ _
  have hSep : rankMemory k axis + k ≤ orderMemory k axis := by
    simp only [rankMemory, orderMemory, Nat.add_mul]
    omega
  obtain ⟨t, u, hRun, ht, hAxis, hFrame⟩ := run_rankAxis (v := v) (target := target) (axis := axis)
    hk layout.last_reg layout.one_reg hRr hOr hRlo hSep hR hO
  have hLow (q : ℕ) (hq : q < 22) : u.natReg q = s.natReg q := by
    apply hFrame
    simp only [RankWrites, rankMemory, orderMemory, i, j, rankCount, addr]
    omega
  have hHigh (q : ℕ) (hq : 64 + 6 * k ≤ q) : u.natReg q = s.natReg q := by
    have h₁ : axis.val * k ≤ 2 * k := Nat.mul_le_mul_right k (by have := axis.isLt; omega)
    have h₂ : (3 + axis.val) * k ≤ 5 * k := Nat.mul_le_mul_right k (by have := axis.isLt; omega)
    apply hFrame
    simp only [RankWrites, rankMemory, orderMemory, i, j, rankCount, addr]
    omega
  refine ⟨t, u, hRun, ht, layout.transport hLow (fun q hq _ => hHigh q (by dsimp [rowBase] at hq; omega)),
    ?_, hLow found (by decide), hAxis, ?_⟩
  · intro q hq
    rw [hHigh _ (by dsimp [cubeBase, planeBase, rowBase]; omega)]
    exact hZero q hq
  · intro other hne p hp
    constructor <;> apply hFrame <;>
      fin_cases axis <;> fin_cases other <;>
      simp [rankMemory, orderMemory, RankWrites, i, j, rankCount, addr] at * <;> omega

theorem run_rankAxes {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : 0 < k) (layout : Layout k s) (hZero : CubeZero k s) :
    ∃ t u, RamExec k v target rankAxes s t u ∧
      t ≤ 3 * (k * (k * 10 + 11) + 2) ∧ Layout k u ∧ Ranked k v u ∧
      CubeZero k u ∧ u.natReg found = s.natReg found := by
  obtain ⟨t₀, w₀, run₀, cost₀, layout₀, zero₀, found₀, rank₀, _⟩ :=
    run_rank_stage (v := v) (target := target) 0 hk layout hZero
  obtain ⟨t₁, w₁, run₁, cost₁, layout₁, zero₁, found₁, rank₁, keep₁⟩ :=
    run_rank_stage (v := v) (target := target) 1 hk layout₀ zero₀
  obtain ⟨t₂, w₂, run₂, cost₂, layout₂, zero₂, found₂, rank₂, keep₂⟩ :=
    run_rank_stage (v := v) (target := target) 2 hk layout₁ zero₁
  refine ⟨t₀ + (t₁ + (t₂ + 0)), w₂, .seq run₀ (.seq run₁ (.seq run₂ (.skip w₂))),
    by omega, layout₂, ?_, zero₂, found₂.trans (found₁.trans found₀)⟩
  intro axis p hp
  have hr := rankAt_bound (v := v) (axis := axis) hp
  fin_cases axis
  · exact ⟨(keep₂ 0 (by decide) p hp).1.trans ((keep₁ 0 (by decide) p hp).1.trans (rank₀ p hp).1),
      (keep₂ 0 (by decide) _ hr).2.trans ((keep₁ 0 (by decide) _ hr).2.trans (rank₀ p hp).2)⟩
  · exact ⟨(keep₂ 1 (by decide) p hp).1.trans (rank₁ p hp).1,
      (keep₂ 1 (by decide) _ hr).2.trans (rank₁ p hp).2⟩
  · exact rank₂ p hp

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorCube

open VectorFive VectorSearch

def address (k base a b c : ℕ) : ℕ := base + cubeOffset (k + 1) a b c

structure AddressLayout (k base : ℕ) (s : State) : Prop where
  baseHigh : 64 ≤ base
  baseReg : s.natReg table = base
  rowHigh : 64 ≤ s.natReg rows
  planeHigh : 64 ≤ s.natReg planes
  rowLow : ∀ a ≤ k, s.natReg rows + a < base
  planeLow : ∀ a ≤ k, s.natReg planes + a < base
  rowValue : ∀ a ≤ k, s.natReg (s.natReg rows + a) = a * (k + 1)
  planeValue : ∀ a ≤ k, s.natReg (s.natReg planes + a) = a * ((k + 1) * (k + 1))

structure Frame (base : ℕ) (s u : State) : Prop where
  nat : ∀ q, q < 29 ∨ (64 ≤ q ∧ q < base) → u.natReg q = s.natReg q
  real : u.realReg = s.realReg
  result : u.result = s.result

theorem Frame.refl (base : ℕ) (s : State) : Frame base s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Frame.trans {base s t u} (hst : Frame base s t) (htu : Frame base t u) : Frame base s u :=
  ⟨fun q hq => (htu.nat q hq).trans (hst.nat q hq), htu.real.trans hst.real,
    htu.result.trans hst.result⟩

theorem AddressLayout.frame {k base s u} (h : AddressLayout k base s) (hf : Frame base s u) :
    AddressLayout k base u := by
  have hr := hf.nat rows (Or.inl (by decide))
  have hp := hf.nat planes (Or.inl (by decide))
  have ht := hf.nat table (Or.inl (by decide))
  refine ⟨h.baseHigh, ht.trans h.baseReg, hr.symm ▸ h.rowHigh, hp.symm ▸ h.planeHigh, ?_, ?_, ?_, ?_⟩
  · simpa only [hr] using h.rowLow
  · simpa only [hp] using h.planeLow
  · intro a ha
    rw [hr, hf.nat _ (.inr ⟨by have := h.rowHigh; omega, h.rowLow a ha⟩)]
    exact h.rowValue a ha
  · intro a ha
    rw [hp, hf.nat _ (.inr ⟨by have := h.planeHigh; omega, h.planeLow a ha⟩)]
    exact h.planeValue a ha

private def addressOps (rx ry rz : ℕ) : List RamOp :=
  [.natAdd addr planes rx, .natLoad planeOffset addr,
    .natAdd addr rows ry, .natLoad rowOffset addr,
    .natAdd offset planeOffset rowOffset, .natAdd offset offset rz, .natAdd addr table offset]

private noncomputable def addressed (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (s : State) (rx ry rz : ℕ) : State := RamOp.evalList k v target s (addressOps rx ry rz)

private theorem address_run (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) (rx ry rz : ℕ) :
    RamExec k v target (cellAddr rx ry rz) s 7 (addressed k v target s rx ry rz) := by
  let s₁ := RamOp.evalList k v target s [.natAdd addr planes rx, .natLoad planeOffset addr]
  let s₂ := RamOp.evalList k v target s₁ [.natAdd addr rows ry, .natLoad rowOffset addr]
  let s₃ := RamOp.evalList k v target s₂
    [.natAdd offset planeOffset rowOffset, .natAdd offset offset rz, .natAdd addr table offset]
  exact .seq (RamExec.ops k v target s _) (.seq (RamExec.ops k v target s₁ _)
    (.seq (RamExec.ops k v target s₂ _) (.skip s₃)))

private theorem address_keep {k v target s rx ry rz q}
    (ha : q ≠ addr) (hp : q ≠ planeOffset) (hr : q ≠ rowOffset) (ho : q ≠ offset) :
    (addressed k v target s rx ry rz).natReg q = s.natReg q := by
  simp [addressed, addressOps, RamOp.evalList, RamOp.eval, Function.update_of_ne, ha, hp, hr, ho]

private theorem address_value {k base v target s rx ry rz}
    (h : AddressLayout k base s)
    (hx : s.natReg rx ≤ k) (hy : s.natReg ry ≤ k)
    (hry : ry ≠ addr) (hry' : ry ≠ planeOffset)
    (hrz : rz ≠ addr) (hrz' : rz ≠ planeOffset) (hrz'' : rz ≠ rowOffset)
    (hrz₀ : rz ≠ offset) :
    (addressed k v target s rx ry rz).natReg addr =
      address k base (s.natReg rx) (s.natReg ry) (s.natReg rz) := by
  have hpHigh : 64 ≤ s.natReg planes + s.natReg rx := by have := h.planeHigh; omega
  have hrHigh : 64 ≤ s.natReg rows + s.natReg ry := by have := h.rowHigh; omega
  have hpAddr : s.natReg planes + s.natReg rx ≠ addr := by dsimp [addr]; omega
  have hrAddr : s.natReg rows + s.natReg ry ≠ addr := by dsimp [addr]; omega
  have hrPlane : s.natReg rows + s.natReg ry ≠ planeOffset := by dsimp [planeOffset]; omega
  simp [addressed, addressOps, RamOp.evalList, RamOp.eval, Function.update_of_ne, hry, hry',
    hrz, hrz', hrz'', hrz₀, address, cubeOffset_as_offsets, hpAddr, hrAddr, hrPlane,
    h.rowValue _ hy, h.planeValue _ hx, h.baseReg, addr, planes, rows, planeOffset, rowOffset, offset,
    table]

theorem loadCell_run {k base v target s rx ry rz dst}
    (h : AddressLayout k base s)
    (hx : s.natReg rx ≤ k) (hy : s.natReg ry ≤ k) (_hz : s.natReg rz ≤ k)
    (hry : ry ≠ addr) (hry' : ry ≠ planeOffset)
    (hrz : rz ≠ addr) (hrz' : rz ≠ planeOffset) (hrz'' : rz ≠ rowOffset)
    (hrz₀ : rz ≠ offset) :
    ∃ u, RamExec k v target (loadCell dst rx ry rz) s 8 u ∧
      u.natReg dst = s.natReg (address k base (s.natReg rx) (s.natReg ry) (s.natReg rz)) ∧
      (∀ q, q ≠ addr → q ≠ offset → q ≠ planeOffset → q ≠ rowOffset → q ≠ dst →
        u.natReg q = s.natReg q) ∧ u.realReg = s.realReg ∧ u.result = s.result := by
  let s₁ := addressed k v target s rx ry rz
  let p := address k base (s.natReg rx) (s.natReg ry) (s.natReg rz)
  have hp : s₁.natReg addr = p := address_value h hx hy hry hry' hrz hrz' hrz'' hrz₀
  have hpge : 64 ≤ p := by have := h.baseHigh; dsimp [p, address]; omega
  refine ⟨(RamOp.natLoad dst addr).eval k v target s₁,
    .seq (address_run k v target s rx ry rz) (.op _ _), ?_, ?_, rfl, rfl⟩
  · simp only [RamOp.eval, Function.update_self, hp]
    exact address_keep (by dsimp [addr]; omega) (by dsimp [planeOffset]; omega)
      (by dsimp [rowOffset]; omega) (by dsimp [offset]; omega)
  · intro q qa qo qp qr qd
    simp only [RamOp.eval, Function.update_of_ne qd]
    exact address_keep qa qp qr qo

private theorem storeXYZ_run {k base v target s}
    (h : AddressLayout k base s) (hx : s.natReg x ≤ k) (hy : s.natReg y ≤ k) :
    ∃ u, RamExec k v target (storeCell x y z best) s 8 u ∧
      u.natReg (address k base (s.natReg x) (s.natReg y) (s.natReg z)) = s.natReg best ∧
      (∀ q, q < 32 ∨ 64 ≤ q →
        q ≠ address k base (s.natReg x) (s.natReg y) (s.natReg z) → u.natReg q = s.natReg q) ∧
      u.realReg = s.realReg ∧ u.result = s.result := by
  let s₁ := addressed k v target s x y z
  let p := address k base (s.natReg x) (s.natReg y) (s.natReg z)
  have hp : s₁.natReg addr = p :=
    address_value h hx hy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbest : s₁.natReg best = s.natReg best :=
    address_keep (by decide) (by decide) (by decide) (by decide)
  refine ⟨(RamOp.natStore addr best).eval k v target s₁,
    .seq (address_run k v target s x y z) (.op _ _), ?_, ?_, rfl, rfl⟩
  · simp only [RamOp.eval, hp, hbest]
    change Function.update s₁.natReg p (s.natReg best) p = s.natReg best
    exact Function.update_self _ _ _
  · intro q hq hne
    change q ≠ p at hne
    simp only [RamOp.eval, hp, Function.update_of_ne hne]
    exact address_keep (by dsimp [addr]; omega) (by dsimp [planeOffset]; omega)
      (by dsimp [rowOffset]; omega) (by dsimp [offset]; omega)

private structure Stable (low : ℕ) (s u : State) : Prop where
  nat : ∀ q, q < low ∨ 64 ≤ q → u.natReg q = s.natReg q
  real : u.realReg = s.realReg
  result : u.result = s.result

private theorem Stable.asFrame {base low s u} (h : Stable low s u) (hl : 29 ≤ low) : Frame base s u :=
  ⟨fun q hq => h.nat q (by omega), h.real, h.result⟩

private theorem Stable.trans {low s t u} (hst : Stable low s t) (htu : Stable low t u) : Stable low s u :=
  ⟨fun q hq => (htu.nat q hq).trans (hst.nat q hq), htu.real.trans hst.real,
    htu.result.trans hst.result⟩

private theorem takeMax_run {k v target s} (hzero : s.natReg zero = 0) :
    ∃ t u, RamExec k v target takeMax s t u ∧ t ≤ 3 ∧
      u.natReg best = max (s.natReg best) (s.natReg candidate) ∧ Stable 35 s u := by
  have hcopy : s.natReg zero = 0 → ∃ t u, RamExec k v target takeMax s t u ∧ t ≤ 3 ∧
      u.natReg best = max (s.natReg best) (s.natReg candidate) ∧ Stable 35 s u := by
    intro hz
    by_cases h : s.natReg best ≤ s.natReg candidate
    · refine ⟨3, (RamOp.natAdd best candidate zero).eval k v target s,
        .yes (b := .natLE best candidate) h (.op _ _), by decide, ?_, ⟨?_, rfl, rfl⟩⟩
      · simp [RamOp.eval, hz, max_eq_right h]
      · intro q hq
        simp [RamOp.eval, Function.update_of_ne (show q ≠ best by dsimp [best]; omega)]
    · exact ⟨1, s, .no (b := .natLE best candidate) h (.skip _), by decide, (max_eq_left (by omega)).symm,
        ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  -- Every call is from the initialized five-vector branch.
  exact hcopy hzero

private theorem blocks_append_run {k v target s t u m n} {xs ys : List RamCode}
    (hx : RamExec k v target (blocks xs) s m t)
    (hy : RamExec k v target (blocks ys) t n u) :
    RamExec k v target (blocks (xs ++ ys)) s (m + n) u := by
  induction xs generalizing s m with
  | nil => cases hx; simpa using hy
  | cons c cs ih =>
    cases hx with
    | seq ha hb =>
      simpa [blocks, Nat.add_assoc] using (RamExec.seq ha (ih hb))

private def xyz : Fin 3 → ℕ := ![x, y, z]

private def probeReg (axis j : Fin 3) : ℕ := if j = axis then next else xyz j

private def neighbor (axis : Fin 3) : List RamCode :=
  [op (.natAdd next (xyz axis) one),
    loadCell candidate (probeReg axis 0) (probeReg axis 1) (probeReg axis 2), takeMax]

private theorem neighbor_run {k base v target s axis}
    (h : AddressLayout k base s) (hz0 : s.natReg zero = 0) (ho : s.natReg one = 1)
    (hcoords : ∀ j, s.natReg (xyz j) < k) :
    ∃ t u, RamExec k v target (blocks (neighbor axis)) s t u ∧ t ≤ 12 ∧
      Stable 35 s u ∧ u.natReg best = max (s.natReg best) (s.natReg
        (address k base (s.natReg (xyz 0) + if (0 : Fin 3) = axis then 1 else 0)
          (s.natReg (xyz 1) + if (1 : Fin 3) = axis then 1 else 0)
          (s.natReg (xyz 2) + if (2 : Fin 3) = axis then 1 else 0))) := by
  let s₁ := (RamOp.natAdd next (xyz axis) one).eval k v target s
  have hfst : Stable 35 s s₁ := by
    refine ⟨?_, rfl, rfl⟩
    intro q hq
    simp [s₁, RamOp.eval, Function.update_of_ne (show q ≠ next by dsimp [next]; omega)]
  have hfirstBest : s₁.natReg best = s.natReg best := by simp [s₁, RamOp.eval, next, best]
  have hprobe (j : Fin 3) : s₁.natReg (probeReg axis j) =
      s.natReg (xyz j) + if j = axis then 1 else 0 := by
    by_cases hj : j = axis
    · subst j; simp [s₁, probeReg, RamOp.eval, ho]
    · simp only [probeReg, if_neg hj, Nat.add_zero]
      exact hfst.nat _ (.inl (by fin_cases j <;> decide))
  have hbounded (j : Fin 3) : s₁.natReg (probeReg axis j) ≤ k := by
    rw [hprobe]; split_ifs <;> (have := hcoords j; omega)
  obtain ⟨s₂, hload, hcand, hkeep, hreal, hresult⟩ := loadCell_run (dst := candidate)
    (h.frame (hfst.asFrame (by decide)))
    (hbounded 0) (hbounded 1) (hbounded 2)
    (by fin_cases axis <;> decide) (by fin_cases axis <;> decide) (by fin_cases axis <;> decide)
    (by fin_cases axis <;> decide) (by fin_cases axis <;> decide) (by fin_cases axis <;> decide)
  have hs₂ : Stable 35 s₁ s₂ := by
    refine ⟨fun q hq => hkeep q (by dsimp [addr]; omega) (by dsimp [offset]; omega)
      (by dsimp [planeOffset]; omega) (by dsimp [rowOffset]; omega)
      (by dsimp [candidate]; omega), hreal, hresult⟩
  have hsecondBest : s₂.natReg best = s₁.natReg best :=
    hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzero₂ : s₂.natReg zero = 0 := ((hfst.trans hs₂).nat _ (.inl (by decide))).trans hz0
  obtain ⟨t, u, hmax, htime, hbest, hlast⟩ := takeMax_run (k := k) (v := v) (target := target) hzero₂
  refine ⟨1 + (8 + (t + 0)), u, .seq (.op _ _) (.seq hload (.seq hmax (.skip _))),
    by omega, (hfst.trans hs₂).trans hlast, ?_⟩
  rw [hbest, hsecondBest, hfirstBest, hcand, hprobe, hprobe, hprobe]
  have hm : 64 ≤ address k base (s.natReg (xyz 0) + if (0 : Fin 3) = axis then 1 else 0)
      (s.natReg (xyz 1) + if (1 : Fin 3) = axis then 1 else 0)
      (s.natReg (xyz 2) + if (2 : Fin 3) = axis then 1 else 0) := by
    have := h.baseHigh; unfold address; omega
  rw [hfst.nat _ (.inr hm)]

private theorem Stable.restrict {low bound s u} (h : Stable bound s u) (hlt : low ≤ bound) :
    Stable low s u := ⟨fun q hq => h.nat q (by omega), h.real, h.result⟩

private def HasXYZ (s : State) (a b c : ℕ) : Prop :=
  s.natReg x = a ∧ s.natReg y = b ∧ s.natReg z = c

private theorem HasXYZ.keep {s u a b c} (h : HasXYZ s a b c) (hf : Stable 35 s u) :
    HasXYZ u a b c := ⟨(hf.nat x (Or.inl (by decide))).trans h.1,
      (hf.nat y (Or.inl (by decide))).trans h.2.1, (hf.nat z (Or.inl (by decide))).trans h.2.2⟩

private theorem fillCell_run {k base v target s a b c}
    (h : AddressLayout k base s) (hzero : s.natReg zero = 0) (hone : s.natReg one = 1)
    (ha : a < k) (hb : b < k) (hc : c < k)
    (hX : s.natReg countX = a + 1) (hY : s.natReg countY = b + 1) (hZ : s.natReg countZ = c + 1) :
    ∃ t u, RamExec k v target fillCell s t u ∧ t ≤ 55 ∧ Frame base s u ∧
      (∀ q, q < 32 ∨ 64 ≤ q → q ≠ address k base a b c → u.natReg q = s.natReg q) ∧
      u.natReg (address k base a b c) = max (s.natReg (address k base a b c))
        (max (s.natReg (address k base (a + 1) b c))
          (max (s.natReg (address k base a (b + 1) c)) (s.natReg (address k base a b (c + 1))))) := by
  let prep : List RamOp := [.natSub x countX one, .natSub y countY one, .natSub z countZ one]
  let s₁ := RamOp.evalList k v target s prep
  have hrun₁ : RamExec k v target (blocks [ops prep]) s 3 s₁ := .seq (RamExec.ops k v target s prep) (.skip _)
  have hst₁ : Stable 32 s s₁ := by
    refine ⟨?_, rfl, rfl⟩
    intro q hq
    simp [s₁, prep, RamOp.evalList, RamOp.eval, Function.update_of_ne,
      show q ≠ x by dsimp [x]; omega, show q ≠ y by dsimp [y]; omega,
      show q ≠ z by dsimp [z]; omega]
  have hxyz₁ : HasXYZ s₁ a b c := by
    simp [HasXYZ, s₁, prep, RamOp.evalList, RamOp.eval, x, y, z, one, countX, countY, countZ,
      hX, hY, hZ, hone]
  obtain ⟨s₂, hload, hseed, hkeep, hreal, hresult⟩ := loadCell_run (dst := best)
    (h.frame (hst₁.asFrame (by decide)))
    (hxyz₁.1.trans_le ha.le) (hxyz₁.2.1.trans_le hb.le) (hxyz₁.2.2.trans_le hc.le)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun₂ : RamExec k v target (blocks [loadCell best x y z]) s₁ 8 s₂ := .seq hload (.skip _)
  have hst₂ : Stable 35 s₁ s₂ := ⟨fun q hq => hkeep q (by dsimp [addr]; omega)
    (by dsimp [offset]; omega) (by dsimp [planeOffset]; omega) (by dsimp [rowOffset]; omega)
    (by dsimp [best]; omega), hreal, hresult⟩
  have hst0₂ : Stable 32 s s₂ := hst₁.trans (hst₂.restrict (by decide))
  have hxyz₂ := hxyz₁.keep hst₂
  have hcoords' (state : State) (hc' : HasXYZ state a b c) (j : Fin 3) : state.natReg (xyz j) < k := by
    fin_cases j
    · exact hc'.1.trans_lt ha
    · exact hc'.2.1.trans_lt hb
    · exact hc'.2.2.trans_lt hc
  have hneighbor (state : State) (hf : Stable 32 s state) (hc' : HasXYZ state a b c) (axis : Fin 3) :=
    neighbor_run (v := v) (target := target) (axis := axis) (h.frame (hf.asFrame (by decide)))
      ((hf.nat zero (.inl (by decide))).trans hzero) ((hf.nat one (.inl (by decide))).trans hone)
      (hcoords' state hc')
  obtain ⟨t₃, s₃, hrun₃, ht₃, hst₃, hbest₃⟩ := hneighbor s₂ hst0₂ hxyz₂ 0
  have hst0₃ : Stable 32 s s₃ := hst0₂.trans (hst₃.restrict (by decide))
  have hxyz₃ := hxyz₂.keep hst₃
  obtain ⟨t₄, s₄, hrun₄, ht₄, hst₄, hbest₄⟩ := hneighbor s₃ hst0₃ hxyz₃ 1
  have hst0₄ : Stable 32 s s₄ := hst0₃.trans (hst₄.restrict (by decide))
  have hxyz₄ := hxyz₃.keep hst₄
  obtain ⟨t₅, s₅, hrun₅, ht₅, hst₅, hbest₅⟩ := hneighbor s₄ hst0₄ hxyz₄ 2
  have hst0₅ : Stable 32 s s₅ := hst0₄.trans (hst₅.restrict (by decide))
  have hxyz₅ := hxyz₄.keep hst₅
  obtain ⟨u, hstore, hvalue, hkeep', hreal', hresult'⟩ := storeXYZ_run (h.frame (hst0₅.asFrame (by decide)))
    (hxyz₅.1.trans_le ha.le) (hxyz₅.2.1.trans_le hb.le)
  have hrun₆ : RamExec k v target (blocks [storeCell x y z best]) s₅ 8 u := .seq hstore (.skip _)
  have hrun := blocks_append_run hrun₁ (blocks_append_run hrun₂
    (blocks_append_run hrun₃ (blocks_append_run hrun₄ (blocks_append_run hrun₅ hrun₆))))
  have hmem (state : State) (hf : Stable 32 s state) (i j l : ℕ) :
      state.natReg (address k base i j l) = s.natReg (address k base i j l) :=
    hf.nat _ (.inr (by have := h.baseHigh; unfold address; omega))
  have hkeep'' (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) (hne : q ≠ address k base a b c) :
      u.natReg q = s.natReg q := by
    refine (hkeep' q hq ?_).trans (hst0₅.nat q hq)
    simpa only [hxyz₅.1, hxyz₅.2.1, hxyz₅.2.2] using hne
  have hf : Frame base s u := ⟨fun q hq => hkeep'' q (by omega)
    (by have := h.baseHigh; unfold address; omega), hreal'.trans hst0₅.real,
    hresult'.trans hst0₅.result⟩
  refine ⟨3 + (8 + (t₃ + (t₄ + (t₅ + 8)))), u, hrun, by omega, hf, hkeep'', ?_⟩
  rw [hxyz₅.1, hxyz₅.2.1, hxyz₅.2.2] at hvalue
  rw [hvalue, hbest₅, hbest₄, hbest₃, hseed]
  simp [xyz, hxyz₁.1, hxyz₁.2.1, hxyz₁.2.2, hxyz₂.1, hxyz₂.2.1, hxyz₂.2.2,
    hxyz₃.1, hxyz₃.2.1, hxyz₃.2.2, hxyz₄.1, hxyz₄.2.1, hxyz₄.2.2, hmem _ hst₁,
    hmem _ hst0₂, hmem _ hst0₃, hmem _ hst0₄, max_assoc]

private structure Ready (k base : ℕ) (s : State) : Prop where
  layout : AddressLayout k base s
  input : s.natReg kReg = k
  zero_reg : s.natReg zero = 0
  one_reg : s.natReg one = 1

private theorem Ready.keep {k base s u} (h : Ready k base s) (hf : Frame base s u) :
    Ready k base u :=
  ⟨h.layout.frame hf, (hf.nat _ (.inl (by decide))).trans h.input,
    (hf.nat _ (.inl (by decide))).trans h.zero_reg, (hf.nat _ (.inl (by decide))).trans h.one_reg⟩

private def Done (a b c i j l : ℕ) : Prop :=
  a ≤ i ∨ (i + 1 = a ∧ (b ≤ j ∨ (j + 1 = b ∧ c ≤ l)))

private structure Progress (k base : ℕ) (rank : AxisRank) (a b c : ℕ) (s : State) : Prop where
  boundary : ∀ i j l, i ≤ k → j ≤ k → l ≤ k → (i = k ∨ j = k ∨ l = k) →
    s.natReg (address k base i j l) = 0
  finished : ∀ i j l, i < k → j < k → l < k → Done a b c i j l →
    BestFor (InOrthant k rank i j l) (s.natReg (address k base i j l))
  unfinished : ∀ i j l, i < k → j < k → l < k → ¬ Done a b c i j l →
    BestFor (AtCell k rank i j l) (s.natReg (address k base i j l))

private theorem Progress.ortho {k base rank a b c s i j l}
    (hrank : ∀ axis p, p < k → rank axis p < k) (h : Progress k base rank a b c s)
    (hi : i ≤ k) (hj : j ≤ k) (hl : l ≤ k) (hd : Done a b c i j l) :
    BestFor (InOrthant k rank i j l) (s.natReg (address k base i j l)) := by
  by_cases he : i = k ∨ j = k ∨ l = k
  · rw [h.boundary i j l hi hj hl he]
    exact suffix_cell_boundary hrank (by omega)
  · exact h.finished i j l (by omega) (by omega) (by omega) hd

private theorem Progress.reindex {k base rank a b c a' b' c' s}
    (p : Progress k base rank a b c s)
    (he : ∀ i j l, i < k → j < k → l < k → (Done a b c i j l ↔ Done a' b' c' i j l)) :
    Progress k base rank a' b' c' s :=
  ⟨p.boundary, fun i j l hi hj hl h => p.finished i j l hi hj hl ((he i j l hi hj hl).mpr h),
    fun i j l hi hj hl h => p.unfinished i j l hi hj hl (fun hd => h ((he i j l hi hj hl).mp hd))⟩

private theorem Progress.keep {k base rank a b c s u} (p : Progress k base rank a b c s)
    (h : ∀ q, base ≤ q → u.natReg q = s.natReg q) : Progress k base rank a b c u := by
  have H (i j l : ℕ) : u.natReg (address k base i j l) = s.natReg (address k base i j l) :=
    h _ (by unfold address; omega)
  exact ⟨fun i j l hi hj hl he => (H i j l).trans (p.boundary i j l hi hj hl he),
    fun i j l hi hj hl hd => by rw [H]; exact p.finished i j l hi hj hl hd,
    fun i j l hi hj hl hd => by rw [H]; exact p.unfinished i j l hi hj hl hd⟩

private theorem cell_other {k base a b c i j l : ℕ} (hb : b ≤ k) (hc : c ≤ k)
    (hj : j ≤ k) (hl : l ≤ k) (hne : ¬ (i = a ∧ j = b ∧ l = c)) :
    address k base i j l ≠ address k base a b c := by
  intro h
  have h' : cubeOffset (k + 1) i j l = cubeOffset (k + 1) a b c := by unfold address at h; omega
  exact hne (cubeOffset_inj (by omega) (by omega) (by omega) (by omega) h')

private theorem fill_tick {k base A B C : ℕ} {v : ℕ → Vector} {target : Vector}
    {rank : AxisRank} {s : State}
    (h : Ready k base s) (p : Progress k base rank A B C s)
    (hrank : ∀ axis q, q < k → rank axis q < k)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hAk : A ≤ k) (hBk : B ≤ k) (hCk : C ≤ k)
    (hX : s.natReg countX = A) (hY : s.natReg countY = B) (hZ : s.natReg countZ = C) :
    ∃ t u, RamExec k v target fillCell s t u ∧ t ≤ 55 ∧ Frame base s u ∧
      u.natReg countX = A ∧ u.natReg countY = B ∧ u.natReg countZ = C ∧
      Progress k base rank A B (C - 1) u := by
  let a := A - 1
  let b := B - 1
  let c := C - 1
  have ha : a < k := by dsimp [a]; omega
  have hb : b < k := by dsimp [b]; omega
  have hc : c < k := by dsimp [c]; omega
  have haa : a + 1 = A := by dsimp [a]; omega
  have hbb : b + 1 = B := by dsimp [b]; omega
  have hcc : c + 1 = C := by dsimp [c]; omega
  obtain ⟨t, u, hrun, htime, hframe, hkeep, hwrite⟩ := fillCell_run h.layout h.zero_reg h.one_reg
    ha hb hc (hX.trans haa.symm) (hY.trans hbb.symm) (hZ.trans hcc.symm)
  have hpKeep (q : ℕ) (hq : q < 32) : u.natReg q = s.natReg q :=
    hkeep q (.inl hq) (by have := h.layout.baseHigh; unfold address; omega)
  have hfinal : BestFor (InOrthant k rank a b c) (u.natReg (address k base a b c)) := by
    rw [hwrite]
    apply suffix_cell_step (p.unfinished a b c ha hb hc (by unfold Done; omega))
    · exact p.ortho hrank (by omega) hb.le hc.le (by unfold Done; omega)
    · exact p.ortho hrank ha.le (by omega) hc.le (by unfold Done; omega)
    · exact p.ortho hrank ha.le hb.le (by omega) (by unfold Done; omega)
  have hsame (i j l : ℕ) (hj : j ≤ k) (hl : l ≤ k) (hne : ¬ (i = a ∧ j = b ∧ l = c)) :
      u.natReg (address k base i j l) = s.natReg (address k base i j l) :=
    hkeep _ (.inr (by have := h.layout.baseHigh; unfold address; omega))
      (cell_other hb.le hc.le hj hl hne)
  refine ⟨t, u, hrun, htime, hframe, (hpKeep _ (by decide)).trans hX,
    (hpKeep _ (by decide)).trans hY, (hpKeep _ (by decide)).trans hZ, ⟨?_, ?_, ?_⟩⟩
  · intro i j l hi hj hl he
    rw [hsame i j l hj hl (by omega)]
    exact p.boundary i j l hi hj hl he
  · intro i j l hi hj hl hd
    by_cases he : i = a ∧ j = b ∧ l = c
    · rcases he with ⟨rfl, rfl, rfl⟩
      exact hfinal
    · rw [hsame i j l hj.le hl.le he]
      exact p.finished i j l hi hj hl (by unfold Done at hd ⊢; dsimp [c] at he; omega)
  · intro i j l hi hj hl hd
    have he : ¬ (i = a ∧ j = b ∧ l = c) := by unfold Done at hd; dsimp [c]; omega
    rw [hsame i j l hj.le hl.le he]
    exact p.unfinished i j l hi hj hl (by unfold Done at hd ⊢; omega)

private def editCounter (s : State) (r n : ℕ) : State :=
  { s with natReg := Function.update s.natReg r n }

private theorem edit_read {s : State} {r n q : ℕ} (h : q ≠ r) :
    (editCounter s r n).natReg q = s.natReg q := by simp [editCounter, h]

private theorem edit_frame {base r n s} (hr : 29 ≤ r ∧ r < 32) : Frame base s (editCounter s r n) :=
  ⟨fun _ hq => edit_read (by omega), rfl, rfl⟩

private theorem Progress.edit {k base rank a b c s r n} (p : Progress k base rank a b c s)
    (hb : 64 ≤ base) (hr : r < 32) : Progress k base rank a b c (editCounter s r n) :=
  p.keep (fun _ hq => edit_read (by omega))

private theorem run_down_frame {k base v target s r body unit}
    (hr : 29 ≤ r ∧ r < 32) (hready : Ready k base s) (I : ℕ → State → Prop)
    (hedit : ∀ m u amount, I m u → I m (editCounter u r amount))
    (hbody : ∀ m w, 0 < m → m ≤ k → w.natReg r = m → Ready k base w → I m w →
      ∃ t u, RamExec k v target body w t u ∧ t ≤ unit ∧ Frame base w u ∧
        u.natReg r = m ∧ I (m - 1) u)
    (hinit : I k s) :
    ∃ t u, RamExec k v target (down r kReg body) s t u ∧ t ≤ k * (unit + 3) + 2 ∧
      Frame base s u ∧ I 0 u := by
  let J (m : ℕ) (u : State) := m ≤ k ∧ Frame base s u ∧ I m u
  have hStart : let u := (RamOp.natAdd r kReg zero).eval k v target s
      u.natReg r = k ∧ u.natReg one = 1 ∧ J k u := by
    change ((RamOp.natAdd r kReg zero).eval k v target s).natReg r = k ∧
      ((RamOp.natAdd r kReg zero).eval k v target s).natReg one = 1 ∧
      J k ((RamOp.natAdd r kReg zero).eval k v target s)
    have he : (RamOp.natAdd r kReg zero).eval k v target s = editCounter s r k := by
      simp [RamOp.eval, editCounter, hready.input, hready.zero_reg]
    rw [he]
    refine ⟨by simp [editCounter], ?_, le_rfl, edit_frame hr, hedit k s k hinit⟩
    rw [edit_read (by dsimp [one]; omega), hready.one_reg]
  have hStep (w : State) (m : ℕ) (hm : 0 < m) (hmw : w.natReg r = m) (_ : w.natReg one = 1)
      (hj : J m w) : ∃ time u, RamExec k v target (.seq body (dec r)) w time u ∧
        u.natReg r = m - 1 ∧ u.natReg one = 1 ∧ J (m - 1) u ∧ time + 0 ≤ (unit + 1) + 0 := by
    obtain ⟨t, u, hrun, htime, hf, hu, hi⟩ := hbody m w hm hj.1 hmw (hready.keep hj.2.1) hj.2.2
    let u' := editCounter u r (m - 1)
    have hone := ((hready.keep hj.2.1).keep hf).one_reg
    have he : (RamOp.natSub r r one).eval k v target u = u' := by
      simp [RamOp.eval, u', editCounter, hu, hone]
    have hdec : RamExec k v target (dec r) u 1 u' := by rw [← he]; exact .op _ _
    refine ⟨t + 1, u', .seq hrun hdec, by simp [u', editCounter], ?_, ?_, by omega⟩
    · rw [edit_read (by dsimp [one]; omega), hone]
    · exact ⟨by omega, (hj.2.1.trans hf).trans (edit_frame hr), hedit _ _ _ hi⟩
  obtain ⟨t, u, hrun, _, _, hfin, ht⟩ := run_down (unit := unit + 1) J (fun _ => 0) hStep hStart
  exact ⟨t, u, hrun, by simpa [Nat.add_assoc] using ht, hfin.2.1, hfin.2.2⟩

private theorem fill_row {k base v target rank s A B}
    (h : Ready k base s) (hrank : ∀ axis q, q < k → rank axis q < k)
    (hA : 0 < A) (hB : 0 < B) (hAk : A ≤ k) (hBk : B ≤ k)
    (hX : s.natReg countX = A) (hY : s.natReg countY = B)
    (p : Progress k base rank A B k s) :
    ∃ t u, RamExec k v target (down countZ kReg fillCell) s t u ∧ t ≤ k * 58 + 2 ∧
      Frame base s u ∧ u.natReg countX = A ∧ u.natReg countY = B ∧ Progress k base rank A B 0 u := by
  let I (m : ℕ) (u : State) := u.natReg countX = A ∧ u.natReg countY = B ∧ Progress k base rank A B m u
  refine run_down_frame (unit := 55) (r := countZ) (by decide) h I ?_ ?_ ⟨hX, hY, p⟩
  · intro m u amt hu
    exact ⟨(edit_read (by decide : countX ≠ countZ)).trans hu.1,
      (edit_read (by decide : countY ≠ countZ)).trans hu.2.1,
      hu.2.2.edit h.layout.baseHigh (by decide)⟩
  · intro m w hm hmk hZ hw hi
    obtain ⟨t, u, hr, ht, hf, hx, hy, hz, hp⟩ :=
      fill_tick hw hi.2.2 hrank hA hB hm hAk hBk hmk hi.1 hi.2.1 hZ
    exact ⟨t, u, hr, ht, hf, hz, hx, hy, hp⟩

private theorem fill_plane {k base v target rank s A}
    (h : Ready k base s) (hrank : ∀ axis q, q < k → rank axis q < k)
    (hA : 0 < A) (hAk : A ≤ k) (hX : s.natReg countX = A)
    (p : Progress k base rank A k k s) :
    ∃ t u, RamExec k v target (down countY kReg (down countZ kReg fillCell)) s t u ∧
      t ≤ k * (k * 58 + 5) + 2 ∧ Frame base s u ∧ u.natReg countX = A ∧ Progress k base rank A 0 k u := by
  let I (m : ℕ) (u : State) := u.natReg countX = A ∧ Progress k base rank A m k u
  refine run_down_frame (unit := k * 58 + 2) (r := countY) (by decide) h I ?_ ?_ ⟨hX, p⟩
  · intro m u amt hu
    exact ⟨(edit_read (by decide : countX ≠ countY)).trans hu.1,
      hu.2.edit h.layout.baseHigh (by decide)⟩
  · intro m w hm hmk hY hw hi
    obtain ⟨t, u, hr, ht, hf, hx, hy, hp⟩ := fill_row hw hrank hA hm hAk hmk hi.1 hY hi.2
    refine ⟨t, u, hr, ht, hf, hy, hx, hp.reindex ?_⟩
    intro i j l hi hj hl
    unfold Done
    omega

theorem run_fillSuffix {k base v target rank s}
    (hlayout : AddressLayout k base s) (hinput : s.natReg kReg = k)
    (hzero : s.natReg zero = 0) (hone : s.natReg one = 1)
    (hrank : ∀ axis q, q < k → rank axis q < k)
    (hseed : ∀ i j l, i ≤ k → j ≤ k → l ≤ k →
      BestFor (AtCell k rank i j l) (s.natReg (address k base i j l))) :
    ∃ t u, RamExec k v target fillSuffix s t u ∧ t ≤ 70 * (k + 1) ^ 3 ∧ Frame base s u ∧
      ∀ i j l, i ≤ k → j ≤ k → l ≤ k →
        BestFor (InOrthant k rank i j l) (u.natReg (address k base i j l)) := by
  have hready : Ready k base s := ⟨hlayout, hinput, hzero, hone⟩
  let I (m : ℕ) (u : State) := Progress k base rank m k k u
  have p : I k s := by
    refine ⟨?_, ?_, fun i j l hi hj hl _ => hseed i j l hi.le hj.le hl.le⟩
    · intro i j l hi hj hl he
      rcases (hseed i j l hi hj hl).1 with h0 | ⟨q, hq, _⟩
      · exact h0
      · obtain ⟨hqk, hqi, hqj, hql⟩ := hq
        have hx := hrank 0 q hqk
        have hy := hrank 1 q hqk
        have hz := hrank 2 q hqk
        omega
    · intro i j l hi hj hl hd
      unfold Done at hd
      omega
  have hI (m : ℕ) (u : State) (amt : ℕ) (hu : I m u) : I m (editCounter u countX amt) :=
    hu.edit hlayout.baseHigh (by decide)
  have hbody : ∀ m w, 0 < m → m ≤ k → w.natReg countX = m → Ready k base w → I m w →
      ∃ t u, RamExec k v target (down countY kReg (down countZ kReg fillCell)) w t u ∧
        t ≤ k * (k * 58 + 5) + 2 ∧ Frame base w u ∧ u.natReg countX = m ∧ I (m - 1) u := by
    intro m w hm hmk hX hw hi
    obtain ⟨t, u, hr, ht, hf, hx, hp⟩ := fill_plane hw hrank hm hmk hX hi
    refine ⟨t, u, hr, ht, hf, hx, hp.reindex ?_⟩
    intro i j l hi hj hl
    unfold Done
    omega
  obtain ⟨t, u, hrun, htime, hframe, hfinish⟩ := run_down_frame (r := countX)
    (by decide) hready I hI hbody p
  have hbound : k * (k * (k * 58 + 5) + 5) + 2 ≤ 70 * (k + 1) ^ 3 := by
    refine Nat.le.intro (k := 12 * k ^ 3 + 205 * k ^ 2 + 205 * k + 68) ?_
    ring
  refine ⟨t, u, hrun, ?_, hframe, ?_⟩
  · exact htime.trans (by simpa [Nat.add_assoc] using hbound)
  · intro i j l hi hj hl
    exact hfinish.ortho hrank hi hj hl (Or.inl (Nat.zero_le _))


end OMA.S_mo_198895.VectorCube

namespace OMA.S_mo_198895.VectorFive

open VectorSearch

def OuterFrame (k : ℕ) (s : State) : Prop := s.natReg one = 1 ∧ s.natReg last = k - 1

def OuterSafe (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) : Prop :=
  s.natReg found ≠ 0 → Valid k 5 v target (fun j => s.result j.val)

def HeadPossible (k : ℕ) (v : ℕ → Vector) (target : Vector) (A B C : ℕ) : Prop :=
  ∃ D E, C < D ∧ D < E ∧ E < k ∧
    ∀ axis, target axis - v A axis - v B axis - v C axis - v D axis ≤ v E axis

def CursorStable (P : State → Prop) (r : ℕ) : Prop :=
  ∀ s u, (∀ q, q ≠ r → u.natReg q = s.natReg q) →
    u.realReg = s.realReg → u.result = s.result → P s → P u

def SearchTripleSpec (k : ℕ) (v : ℕ → Vector) (target : Vector) (P : State → Prop) (cost : ℕ) : Prop :=
  ∀ s, P s → OuterFrame k s → OuterSafe k v target s →
    s.natReg a < s.natReg b → s.natReg b < s.natReg c → s.natReg c < k →
    ∃ t u, RamExec k v target searchTriple s t u ∧ t ≤ cost * (k+1) ∧
      P u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
      u.natReg a = s.natReg a ∧ u.natReg b = s.natReg b ∧ u.natReg c = s.natReg c ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ¬ HeadPossible k v target (s.natReg a) (s.natReg b) (s.natReg c))

/-- A bounded upward search preserves answers and rules out every failed cursor value. -/
private theorem run_search_up {k : ℕ} {v : ℕ → Vector} {target : Vector} {r cap : ℕ}
    {body : RamCode} {P : State → Prop} {ruledOut : ℕ → Prop} (hk : 0 < k)
    (hOne : r ≠ one) (hLast : r ≠ last) (hFound : r ≠ found) (stable : CursorStable P r)
    (step : ∀ s m, m < k → s.natReg r = m → P s → OuterFrame k s → OuterSafe k v target s →
      ∃ t u, RamExec k v target body s t u ∧ t ≤ cap ∧ u.natReg r = m ∧
        P u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
        (u.natReg found = 0 → s.natReg found = 0 ∧ ruledOut m))
    {s : State} (hs : P s) (hf : OuterFrame k s) (hsafe : OuterSafe k v target s) :
    ∃ t u, RamExec k v target (up r last body) s t u ∧ t ≤ k * (cap + 3) + 2 ∧
      P u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧ ∀ m < k, ruledOut m) := by
  let I (m : ℕ) (w : State) := P w ∧ OuterFrame k w ∧ OuterSafe k v target w ∧
    (w.natReg found = 0 → s.natReg found = 0 ∧ ∀ p < m, ruledOut p)
  have transfer {x y : State} (hn : ∀ q, q ≠ r → y.natReg q = x.natReg q)
      (hr : y.realReg = x.realReg) (hout : y.result = x.result)
      (hp : P x) (hf : OuterFrame k x) (hsafe : OuterSafe k v target x) :
      P y ∧ OuterFrame k y ∧ OuterSafe k v target y := by
    refine ⟨stable x y hn hr hout hp, ⟨?_, ?_⟩, ?_⟩
    · exact (hn one hOne.symm).trans hf.1
    · exact (hn last hLast.symm).trans hf.2
    · intro h
      rw [hout]
      exact hsafe (by rwa [hn found hFound.symm] at h)
  have tick : ∀ w m, m ≤ k-1 → w.natReg r = m → w.natReg last = k-1 → I m w →
      ∃ cost u, RamExec k v target (.seq body (inc r)) w cost u ∧
        u.natReg r = m+1 ∧ u.natReg last = k-1 ∧ I (m+1) u ∧ cost + 0 ≤ cap+1+0 := by
    rintro w m hm hw _ ⟨hp, hframe, hsafe₁, hinv⟩
    obtain ⟨t, y, hrun, hcost, hyr, hyp, hyf, hysafe, hyout⟩ :=
      step w m (by omega) hw hp hframe hsafe₁
    let u := (RamOp.natAdd r r one).eval k v target y
    have hn (q : ℕ) (hq : q ≠ r) : u.natReg q = y.natReg q := by
      simp [u, RamOp.eval, Function.update_of_ne hq]
    have hur : u.natReg r = m+1 := by simp [u, RamOp.eval, hyr, hyf.1]
    obtain ⟨hup, huf, husafe⟩ := transfer hn rfl rfl hyp hyf hysafe
    refine ⟨t+1, u, .seq hrun (.op _ y), hur, huf.2, ⟨hup, huf, husafe, ?_⟩, by omega⟩
    intro hzero
    obtain ⟨hwzero, hmout⟩ := hyout ((hn found hFound.symm).symm.trans hzero)
    obtain ⟨hszero, hall⟩ := hinv hwzero
    refine ⟨hszero, fun p hp => ?_⟩
    by_cases he : p = m
    · simpa [he] using hmout
    · exact hall p (by omega)
  let first := (RamOp.natConst r 0).eval k v target s
  have initN (q : ℕ) (hq : q ≠ r) : first.natReg q = s.natReg q := by
    simp [first, RamOp.eval, Function.update_of_ne hq]
  obtain ⟨hip, hif, hisafe⟩ := transfer initN rfl rfl hs hf hsafe
  have initial : I 0 first := ⟨hip, hif, hisafe, fun hz => ⟨
    (initN found hFound.symm).symm.trans hz, by simp⟩⟩
  obtain ⟨t, u, hrun, _, _, ⟨hup, huf, husafe, huall⟩, htime⟩ :=
    run_up hLast I (fun _ => 0) tick hf.2 initial
  have hk' : k-1+1 = k := by omega
  refine ⟨t, u, hrun, ?_, hup, huf, husafe, ?_⟩
  · simpa [hk', Nat.add_assoc] using htime
  · simpa [hk'] using huall

private def searchC : RamCode := up c last (.branch (.natLE c b) .skip searchTriple)

private def searchB : RamCode := up b last (.branch (.natLE b a) .skip searchC)

private def cBudget (k cost : ℕ) : ℕ := k * (cost * (k+1) + 5) + 2

private def bBudget (k cost : ℕ) : ℕ := k * (cBudget k cost + 5) + 2

private theorem run_searchC {k : ℕ} {v : ℕ → Vector} {target : Vector} {cost A B : ℕ}
    {P : State → Prop} (hk : 0 < k) (hab : A < B) (st : CursorStable P c)
    (triple : SearchTripleSpec k v target P cost) {s : State} (hs : P s) (hf : OuterFrame k s)
    (hsafe : OuterSafe k v target s) (ha : s.natReg a = A) (hb : s.natReg b = B) :
    ∃ t u, RamExec k v target searchC s t u ∧ t ≤ cBudget k cost ∧ P u ∧
      OuterFrame k u ∧ OuterSafe k v target u ∧ u.natReg a = A ∧ u.natReg b = B ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ∀ C < k, B < C → ¬ HeadPossible k v target A B C) := by
  let Q (w : State) := P w ∧ w.natReg a = A ∧ w.natReg b = B
  let noHead C := B < C → ¬ HeadPossible k v target A B C
  have stable : CursorStable Q c := by
    rintro w u hn hr hout ⟨hp, hwa, hwb⟩
    exact ⟨st w u hn hr hout hp, (hn a (by decide)).trans hwa, (hn b (by decide)).trans hwb⟩
  have step : ∀ w m, m < k → w.natReg c = m → Q w → OuterFrame k w → OuterSafe k v target w →
      ∃ t u, RamExec k v target (.branch (.natLE c b) .skip searchTriple) w t u ∧
        t ≤ cost*(k+1)+2 ∧ u.natReg c = m ∧ Q u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
        (u.natReg found = 0 → w.natReg found = 0 ∧ noHead m) := by
    rintro w m hm hw ⟨hp, hwa, hwb⟩ hwf hws
    by_cases h : m ≤ B
    · have guard : (RamTest.natLE c b).holds w := by simpa [RamTest.holds, hw, hwb] using h
      exact ⟨2, w, .yes guard (.skip w), by omega, hw, ⟨hp, hwa, hwb⟩, hwf, hws,
        fun hz => ⟨hz, fun hl => False.elim (by omega)⟩⟩
    · have guard : ¬ (RamTest.natLE c b).holds w := by simpa [RamTest.holds, hw, hwb] using h
      obtain ⟨t, u, hrun, ht, hup, huf, hus, hua, hub, huc, hlast⟩ :=
        triple w hp hwf hws (by rwa [hwa, hwb]) (by rw [hwb, hw]; omega) (by rwa [hw])
      refine ⟨_, u, .no guard hrun, by omega, huc.trans hw, ⟨hup, hua.trans hwa, hub.trans hwb⟩,
        huf, hus, fun hz => ⟨(hlast hz).1, fun _ => ?_⟩⟩
      simpa [hwa, hwb, hw] using (hlast hz).2
  obtain ⟨t, u, hrun, ht, ⟨hup, hua, hub⟩, huf, hus, hfinal⟩ :=
    run_search_up hk (by decide) (by decide) (by decide) stable step ⟨hs, ha, hb⟩ hf hsafe
  exact ⟨t, u, hrun, by simpa [cBudget, Nat.add_assoc] using ht, hup, huf, hus, hua, hub, hfinal⟩

private theorem run_searchB {k : ℕ} {v : ℕ → Vector} {target : Vector} {cost A : ℕ}
    {P : State → Prop} (hk : 0 < k) (stB : CursorStable P b) (stC : CursorStable P c)
    (triple : SearchTripleSpec k v target P cost) {s : State} (hs : P s) (hf : OuterFrame k s)
    (hsafe : OuterSafe k v target s) (ha : s.natReg a = A) :
    ∃ t u, RamExec k v target searchB s t u ∧ t ≤ bBudget k cost ∧ P u ∧
      OuterFrame k u ∧ OuterSafe k v target u ∧ u.natReg a = A ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ∀ B < k, A < B → ∀ C < k, B < C → ¬ HeadPossible k v target A B C) := by
  let Q (w : State) := P w ∧ w.natReg a = A
  let noHead B := A < B → ∀ C < k, B < C → ¬ HeadPossible k v target A B C
  have stable : CursorStable Q b := by
    rintro w u hn hr hout ⟨hp, hwa⟩
    exact ⟨stB w u hn hr hout hp, (hn a (by decide)).trans hwa⟩
  have step : ∀ w m, m < k → w.natReg b = m → Q w → OuterFrame k w → OuterSafe k v target w →
      ∃ t u, RamExec k v target (.branch (.natLE b a) .skip searchC) w t u ∧
        t ≤ cBudget k cost + 2 ∧ u.natReg b = m ∧ Q u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
        (u.natReg found = 0 → w.natReg found = 0 ∧ noHead m) := by
    rintro w m hm hw ⟨hp, hwa⟩ hwf hws
    by_cases h : m ≤ A
    · have guard : (RamTest.natLE b a).holds w := by simpa [RamTest.holds, hw, hwa] using h
      exact ⟨2, w, .yes guard (.skip w), by omega, hw, ⟨hp, hwa⟩, hwf, hws,
        fun hz => ⟨hz, fun hl => False.elim (by omega)⟩⟩
    · have guard : ¬ (RamTest.natLE b a).holds w := by simpa [RamTest.holds, hw, hwa] using h
      obtain ⟨t, u, hrun, ht, hup, huf, hus, hua, hub, hlast⟩ :=
        run_searchC hk (by omega : A < m) stC triple hp hwf hws hwa hw
      exact ⟨_, u, .no guard hrun, by omega, hub, ⟨hup, hua⟩, huf, hus,
        fun hz => ⟨(hlast hz).1, fun _ => (hlast hz).2⟩⟩
  obtain ⟨t, u, hrun, ht, ⟨hup, hua⟩, huf, hus, hfinal⟩ :=
    run_search_up hk (by decide) (by decide) (by decide) stable step ⟨hs, ha⟩ hf hsafe
  exact ⟨t, u, hrun, by simpa [bBudget, Nat.add_assoc] using ht, hup, huf, hus, hua, hfinal⟩

private theorem raise_budget {k T C d j : ℕ} (hT : T ≤ C*(k+1)^d) :
    k*(T+j)+2 ≤ (C+j+2)*(k+1)^(d+1) := by
  let x := k+1
  have hx : 0 < x := by dsimp [x]; omega
  have hd (p : ℕ) : 1 ≤ x^p := Nat.pow_pos hx
  have hj : j ≤ j*x^d := by simpa using Nat.mul_le_mul_left j (hd d)
  have h₂ : 2 ≤ 2*x^(d+1) := by simpa using Nat.mul_le_mul_left 2 (hd (d+1))
  calc
    k*(T+j)+2 ≤ x*(T+j)+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by dsimp [x]; omega)) _
    _ ≤ x*(C*x^d+j*x^d)+2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hT hj)) _
    _ = (C+j)*x^(d+1)+2 := by rw [pow_succ]; ring
    _ ≤ (C+j)*x^(d+1)+2*x^(d+1) := Nat.add_le_add_left h₂ _
    _ = (C+j+2)*x^(d+1) := (Nat.add_mul (C+j) 2 _).symm

theorem run_outer_search {k : ℕ} {v : ℕ → Vector} {target : Vector} {cost : ℕ}
    {P : State → Prop} (hk : 0 < k) (stA : CursorStable P a) (stB : CursorStable P b)
    (stC : CursorStable P c) (triple : SearchTripleSpec k v target P cost)
    {s : State} (hs : P s) (hf : OuterFrame k s) (hsafe : OuterSafe k v target s) :
    ∃ t u, RamExec k v target search s t u ∧ t ≤ (cost+20)*(k+1)^4 ∧ P u ∧
      OuterFrame k u ∧ OuterSafe k v target u ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧ ¬ ∃ f, Valid k 5 v target f) := by
  let noHead A := ∀ B < k, A < B → ∀ C < k, B < C → ¬ HeadPossible k v target A B C
  have step : ∀ w m, m < k → w.natReg a = m → P w → OuterFrame k w → OuterSafe k v target w →
      ∃ t u, RamExec k v target searchB w t u ∧ t ≤ bBudget k cost ∧ u.natReg a = m ∧
        P u ∧ OuterFrame k u ∧ OuterSafe k v target u ∧
        (u.natReg found = 0 → w.natReg found = 0 ∧ noHead m) := by
    intro w m hm hw hp hwf hws
    obtain ⟨t, u, ht, htime, hu, huf, hus, hua, hlast⟩ := run_searchB hk stB stC triple hp hwf hws hw
    exact ⟨t, u, ht, htime, hua, hu, huf, hus, hlast⟩
  obtain ⟨t, u, hrun, htime, hu, huf, hus, hlast⟩ :=
    run_search_up hk (by decide) (by decide) (by decide) stA step hs hf hsafe
  have hC : cBudget k cost ≤ (cost+7)*(k+1)^2 := by
    simpa [cBudget] using raise_budget (k := k) (C := cost) (d := 1) (j := 5)
      (T := cost*(k+1)) (by simp)
  have hB : bBudget k cost ≤ (cost+14)*(k+1)^3 := by
    simpa [bBudget, Nat.add_assoc] using raise_budget (j := 5) hC
  have hA : k*(bBudget k cost+3)+2 ≤ (cost+19)*(k+1)^4 := by
    simpa [Nat.add_assoc] using raise_budget (j := 3) hB
  refine ⟨t, u, hrun, htime.trans (hA.trans (Nat.mul_le_mul_right _ (by omega))), hu, huf, hus, ?_⟩
  intro hz
  obtain ⟨hprior, hall⟩ := hlast hz
  refine ⟨hprior, ?_⟩
  rintro ⟨f, hvalid⟩
  obtain ⟨A, B, C, D, E, hAB, hBC, hCD, hDE, hEk, hfit⟩ :=
    increasing_five hvalid.1 hvalid.2.1 hvalid.2.2
  exact hall A (by omega) B (by omega) hAB C (by omega) hBC ⟨D, E, hCD, hDE, hEk, hfit⟩

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorSweepTrace

open VectorAllocation VectorFive VectorSearch

def orderRegister (axis : Fin 3) : ℕ := orderX + axis.val
def lowerRegister (axis : Fin 3) : ℕ := lowerX + axis.val
def lowerMemory (k : ℕ) (axis : Fin 3) : ℕ := 64 + (6 + axis.val) * k

def orderFrom (k : ℕ) (s : State) : AxisRank :=
  fun axis r => if r < k then s.natReg (orderMemory k axis + r) else 0

theorem orderFrom_info {k : ℕ} {v : ℕ → Vector} {s : State} (hrank : Ranked k v s)
    (axis : Fin 3) {r : ℕ} (hr : r < k) :
    orderFrom k s axis r < k ∧ rankAt k v axis (orderFrom k s axis r) = r := by
  simpa [orderFrom, hr] using Ranked.order_info hrank axis hr

theorem orderFrom_inverse {k : ℕ} {v : ℕ → Vector} {s : State} (hrank : Ranked k v s)
    (axis : Fin 3) {p : ℕ} (hp : p < k) : orderFrom k s axis (rankAt k v axis p) = p := by
  simp [orderFrom, rankAt_bound hp, (hrank axis p hp).2]

theorem orderFrom_injective {k : ℕ} {v : ℕ → Vector} {s : State} (hrank : Ranked k v s)
    (axis : Fin 3) {r t : ℕ} (hr : r < k) (ht : t < k)
    (he : orderFrom k s axis r = orderFrom k s axis t) : r = t := by
  rw [← (orderFrom_info hrank axis hr).2, he, (orderFrom_info hrank axis ht).2]

theorem orderFrom_sorted {k : ℕ} {v : ℕ → Vector} {s : State} (hrank : Ranked k v s)
    (axis : Fin 3) {r t : ℕ} (hrt : r ≤ t) (ht : t < k) :
    v (orderFrom k s axis r) axis ≤ v (orderFrom k s axis t) axis :=
  rankAt_sorted (fun _ hr => orderFrom_info hrank axis hr) hrt ht

theorem order_reg_eq {k : ℕ} {s : State} (lay : Layout k s) (axis : Fin 3) :
    s.natReg (orderRegister axis) = orderMemory k axis := by
  fin_cases axis
  · exact lay.order_x
  · exact lay.order_y
  · exact lay.order_z

theorem lower_reg_eq {k : ℕ} {s : State} (lay : Layout k s) (axis : Fin 3) :
    s.natReg (lowerRegister axis) = lowerMemory k axis := by
  fin_cases axis
  · exact lay.lower_x
  · exact lay.lower_y
  · exact lay.lower_z

theorem lower_mem_ge {k : ℕ} (axis : Fin 3) : 64 + 6 * k ≤ lowerMemory k axis := by
  fin_cases axis <;> simp [lowerMemory] <;> omega

theorem lower_mem_end {k : ℕ} (axis : Fin 3) : lowerMemory k axis + k ≤ rowBase k := by
  fin_cases axis <;> simp [lowerMemory, rowBase] <;> omega

theorem order_addr_before {k r : ℕ} (axis : Fin 3) (hr : r < k) :
    64 ≤ orderMemory k axis + r ∧ orderMemory k axis + r < 64 + 6 * k := by
  fin_cases axis <;> simp [orderMemory] <;> omega

theorem rank_addr_before {k p : ℕ} (axis : Fin 3) (hp : p < k) :
    64 ≤ rankMemory k axis + p ∧ rankMemory k axis + p < 64 + 6 * k := by
  fin_cases axis <;> simp [rankMemory] <;> omega

structure SweepsFrame (k : ℕ) (s u : State) : Prop where
  nat : ∀ r, ¬ SweepScratch r → (r < 64 + 6 * k ∨ rowBase k ≤ r) → u.natReg r = s.natReg r
  result : u.result = s.result

theorem SweepsFrame.trans {k : ℕ} {s t u : State}
    (h₁ : SweepsFrame k s t) (h₂ : SweepsFrame k t u) : SweepsFrame k s u :=
  ⟨fun r hs ho => (h₂.nat r hs ho).trans (h₁.nat r hs ho), h₂.result.trans h₁.result⟩

theorem SweepScratch.lt64 {r : ℕ} (h : SweepScratch r) : r < 64 := by
  simp only [SweepScratch] at h
  rcases h with h | h | h | h | h | h | h <;> subst r <;> decide

theorem SweepsFrame.low {k : ℕ} {s u : State} (h : SweepsFrame k s u)
    {r : ℕ} (hr : r < 29) : u.natReg r = s.natReg r := by
  apply h.nat r _ (Or.inl (by omega))
  simp [SweepScratch, addr, next, cursor, predPoint, scanning, orderPos, point]
  omega

theorem SweepsFrame.heap {k : ℕ} {s u : State} (h : SweepsFrame k s u)
    {r : ℕ} (hr : 64 ≤ r) (hout : r < 64 + 6 * k ∨ rowBase k ≤ r) : u.natReg r = s.natReg r :=
  h.nat r (fun hs => (Nat.not_lt.mpr hr) (SweepScratch.lt64 hs)) hout

theorem AxisFrame.sweeps {k : ℕ} {s u : State} {axis : Fin 3}
    (h : AxisFrame k (lowerMemory k axis) s u) : SweepsFrame k s u := by
  refine ⟨?_, h.result⟩
  intro r hs ho
  apply h.nat r hs
  rcases ho with hlo | hhi
  · exact Or.inl (hlo.trans_le (lower_mem_ge axis))
  · exact Or.inr ((lower_mem_end axis).trans hhi)

theorem SweepsFrame.layout {k : ℕ} {s u : State} (h : SweepsFrame k s u)
    (lay : Layout k s) : Layout k u := by
  refine lay.transport (fun r hr => h.low (by omega)) ?_
  intro r hr _
  exact h.heap (by unfold rowBase at hr; omega) (Or.inr hr)

theorem SweepsFrame.ranked {k : ℕ} {s u : State} {v : ℕ → Vector}
    (h : SweepsFrame k s u) (ranked : Ranked k v s) : Ranked k v u := by
  intro axis p hp
  obtain ⟨h₁, h₂⟩ := rank_addr_before axis hp
  obtain ⟨h₃, h₄⟩ := order_addr_before axis (rankAt_bound (v := v) (axis := axis) hp)
  rw [h.heap h₁ (Or.inl h₂), h.heap h₃ (Or.inl h₄)]
  exact ranked axis p hp

theorem SweepsFrame.orderFrom {k : ℕ} {s u : State} (h : SweepsFrame k s u) :
    orderFrom k u = orderFrom k s := by
  funext axis r
  by_cases hr : r < k
  · obtain ⟨ha, hb⟩ := order_addr_before axis hr
    simp [VectorSweepTrace.orderFrom, hr, h.heap ha (Or.inl hb)]
  · simp [VectorSweepTrace.orderFrom, hr]

theorem SweepsFrame.residual {k : ℕ} {s u : State} (h : SweepsFrame k s u)
    (v : ℕ → Vector) (target : Vector) (axis : Fin 3) :
    residualValue v target axis u = residualValue v target axis s := by
  unfold residualValue
  rw [h.low (show a < 29 by decide), h.low (show b < 29 by decide), h.low (show c < 29 by decide)]

theorem run_axis {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State} (axis : Fin 3)
    (hk : 0 < k) (lay : Layout k s) (ranked : Ranked k v s)
    (ha : s.natReg a < k) (hb : s.natReg b < k) (hc : s.natReg c < k) :
    ∃ time u, RamExec k v target (sweepAxis axis (orderRegister axis) (lowerRegister axis)) s time u ∧
      AxisFrame k (lowerMemory k axis) s u ∧
      (∀ p, p < k → ThresholdRank k (fun r => v (orderFrom k s axis r) axis)
        (residualValue v target axis s - v p axis) (u.natReg (lowerMemory k axis + p))) ∧
      time ≤ 40 * (k + 1) := by
  have hOrderLow : orderRegister axis < 29 := by
    unfold orderRegister orderX
    have := axis.isLt
    omega
  have hLowerLow : lowerRegister axis < 29 := by
    unfold lowerRegister lowerX
    have := axis.isLt
    omega
  have hOrderLarge : 64 ≤ s.natReg (orderRegister axis) := by
    rw [order_reg_eq lay]
    simp [orderMemory]
  have hBefore : s.natReg (orderRegister axis) + k ≤ s.natReg (lowerRegister axis) := by
    rw [order_reg_eq lay, lower_reg_eq lay]
    fin_cases axis <;> simp [lowerMemory, orderMemory] <;> omega
  have hOrder (r : ℕ) (hr : r < k) :
      s.natReg (s.natReg (orderRegister axis) + r) = orderFrom k s axis r ∧
        orderFrom k s axis r < k := by
    exact ⟨by simp [order_reg_eq lay, orderFrom, hr], (orderFrom_info ranked axis hr).1⟩
  have hOnto (p : ℕ) (hp : p < k) : ∃ r, r < k ∧ orderFrom k s axis r = p :=
    ⟨rankAt k v axis p, rankAt_bound hp, orderFrom_inverse ranked axis hp⟩
  obtain ⟨time, u, hRun, hFrame, hStore, hTime⟩ :=
    run_sweepAxis (target := target) hk lay.input lay.last_reg lay.one_reg lay.zero_reg ha hb hc
      hOrderLow hLowerLow hOrderLarge hBefore hOrder
      (fun _ _ => orderFrom_injective ranked axis) hOnto (fun _ _ => orderFrom_sorted ranked axis)
  rw [lower_reg_eq lay] at hFrame hStore
  exact ⟨time, u, hRun, hFrame, hStore, hTime⟩

theorem run_sweepAxes {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hk : 0 < k) (lay : Layout k s) (ranked : Ranked k v s)
    (ha : s.natReg a < k) (hb : s.natReg b < k) (hc : s.natReg c < k) :
    ∃ time u, RamExec k v target sweepAxes s time u ∧
      SweepsFrame k s u ∧
      (∀ (axis : Fin 3) p, p < k → ThresholdRank k (fun r => v (orderFrom k s axis r) axis)
        (residualValue v target axis s - v p axis) (u.natReg (lowerMemory k axis + p))) ∧
      time ≤ 120 * (k + 1) := by
  obtain ⟨time₀, s₁, hRun₀, hFrame₀, hLower₀, hTime₀⟩ :=
    run_axis (target := target) 0 hk lay ranked ha hb hc
  have hF₀ := AxisFrame.sweeps hFrame₀
  obtain ⟨time₁, s₂, hRun₁, hFrame₁, hLower₁, hTime₁⟩ :=
    run_axis (target := target) 1 hk (hF₀.layout lay) (hF₀.ranked ranked)
      (by simpa only [hF₀.low (show a < 29 by decide)] using ha)
      (by simpa only [hF₀.low (show b < 29 by decide)] using hb)
      (by simpa only [hF₀.low (show c < 29 by decide)] using hc)
  have hF₀₁ := hF₀.trans (AxisFrame.sweeps hFrame₁)
  obtain ⟨time₂, u, hRun₂, hFrame₂, hLower₂, hTime₂⟩ :=
    run_axis (target := target) 2 hk (hF₀₁.layout lay) (hF₀₁.ranked ranked)
      (by simpa only [hF₀₁.low (show a < 29 by decide)] using ha)
      (by simpa only [hF₀₁.low (show b < 29 by decide)] using hb)
      (by simpa only [hF₀₁.low (show c < 29 by decide)] using hc)
  refine ⟨time₀ + (time₁ + (time₂ + 0)), u,
    .seq hRun₀ (.seq hRun₁ (.seq hRun₂ (.skip u))),
    hF₀₁.trans (AxisFrame.sweeps hFrame₂), ?_, by omega⟩
  intro axis p hp
  have hLowerLarge (axis : Fin 3) : 64 ≤ lowerMemory k axis + p := by
    have := lower_mem_ge (k := k) axis
    omega
  fin_cases axis
  · change ThresholdRank k (fun r => v (orderFrom k s 0 r) 0)
      (residualValue v target 0 s - v p 0) (u.natReg (lowerMemory k 0 + p))
    have hBefore₁ : lowerMemory k 0 + p < lowerMemory k 1 := by
      change 64 + 6 * k + p < 64 + 7 * k
      omega
    have hBefore₂ : lowerMemory k 0 + p < lowerMemory k 2 := by
      change 64 + 6 * k + p < 64 + 8 * k
      omega
    rw [hFrame₂.heap (hLowerLarge 0) (Or.inl hBefore₂),
      hFrame₁.heap (hLowerLarge 0) (Or.inl hBefore₁)]
    exact hLower₀ p hp
  · change ThresholdRank k (fun r => v (orderFrom k s 1 r) 1)
      (residualValue v target 1 s - v p 1) (u.natReg (lowerMemory k 1 + p))
    have hBefore₂ : lowerMemory k 1 + p < lowerMemory k 2 := by
      change 64 + 7 * k + p < 64 + 8 * k
      omega
    rw [hFrame₂.heap (hLowerLarge 1) (Or.inl hBefore₂)]
    simpa only [hF₀.orderFrom, hF₀.residual v target 1] using hLower₁ p hp
  · change ThresholdRank k (fun r => v (orderFrom k s 2 r) 2)
      (residualValue v target 2 s - v p 2) (u.natReg (lowerMemory k 2 + p))
    simpa only [hF₀₁.orderFrom, hF₀₁.residual v target 2] using hLower₂ p hp

end OMA.S_mo_198895.VectorSweepTrace

namespace OMA.S_mo_198895.VectorFive

open VectorAllocation VectorSearch

/-- The read-only rank, address and suffix data consumed by the search. -/
def SearchData (k : ℕ) (v : ℕ → Vector) (s : State) : Prop :=
  Layout k s ∧ Ranked k v s ∧ ∀ x y z, x ≤ k → y ≤ k → z ≤ k →
    BestFor (InOrthant k (rankAt k v) x y z)
      (s.natReg (VectorCube.address k (cubeBase k) x y z))

theorem layout_addressLayout {k : ℕ} {s : State} (h : Layout k s) :
    VectorCube.AddressLayout k (cubeBase k) s := by
  refine ⟨?_,h.table_reg,?_,?_,?_,?_,?_,?_⟩
  · unfold cubeBase planeBase rowBase
    omega
  · rw [h.rows_reg]
    unfold rowBase
    omega
  · rw [h.planes_reg]
    unfold planeBase rowBase
    omega
  · intro j hj
    rw [h.rows_reg]
    unfold cubeBase planeBase
    omega
  · intro j hj
    rw [h.planes_reg]
    unfold cubeBase
    omega
  · simpa only [h.rows_reg] using h.row_values
  · simpa only [h.planes_reg] using h.plane_values

theorem SearchData.addressLayout {k : ℕ} {v : ℕ → Vector} {s : State} (data : SearchData k v s) :
    VectorCube.AddressLayout k (cubeBase k) s := layout_addressLayout data.1

theorem SearchData.transportCore {k : ℕ} {v : ℕ → Vector} {s u : State} (data : SearchData k v s)
    (keep : ∀ q, q < 22 ∧ q ≠ found ∨ 64 ≤ q → u.natReg q = s.natReg q) :
    SearchData k v u := by
  obtain ⟨lay,ranked,cube⟩ := data
  have layout' : Layout k u := by
    rcases lay with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,h₁₈,rv,pv⟩
    constructor
    all_goals first | (rw [keep _ (Or.inl ⟨by decide, by decide⟩)]; assumption) | skip
    · intro j hj
      rw [keep _ (Or.inr (by unfold rowBase; omega))]
      exact rv j hj
    · intro j hj
      rw [keep _ (Or.inr (by unfold planeBase rowBase; omega))]
      exact pv j hj
  refine ⟨layout',?_,?_⟩
  · intro axis j hj
    rw [keep _ (Or.inr (by unfold rankMemory; omega)),
      keep _ (Or.inr (by unfold orderMemory; omega))]
    exact ranked axis j hj
  · intro x y z hx hy hz
    rw [keep _ (Or.inr (by unfold VectorCube.address cubeBase planeBase rowBase; omega))]
    exact cube x y z hx hy hz

theorem SearchData.transport {k : ℕ} {v : ℕ → Vector} {s u : State} (data : SearchData k v s)
    (keep : ∀ q, q < 29 ∧ q ≠ found ∨ 64 ≤ q → u.natReg q = s.natReg q) :
    SearchData k v u :=
  data.transportCore (fun q hq => keep q (hq.imp (fun h => ⟨by omega,h.2⟩) id))

theorem SearchData.cursorStable {k : ℕ} {v : ℕ → Vector} {r : ℕ}
    (lower : 22 ≤ r) (upper : r < 64) : CursorStable (SearchData k v) r := by
  intro s u keep _ _ data
  exact data.transportCore (fun q hq => keep q (by rcases hq with h | h <;> omega))

theorem SearchData.cursorStableA {k : ℕ} {v : ℕ → Vector} : CursorStable (SearchData k v) a :=
  SearchData.cursorStable (by decide) (by decide)

theorem SearchData.cursorStableB {k : ℕ} {v : ℕ → Vector} : CursorStable (SearchData k v) b :=
  SearchData.cursorStable (by decide) (by decide)

theorem SearchData.cursorStableC {k : ℕ} {v : ℕ → Vector} : CursorStable (SearchData k v) c :=
  SearchData.cursorStable (by decide) (by decide)

theorem SearchData.afterSweeps {k : ℕ} {v : ℕ → Vector} {s u : State}
    (data : SearchData k v s) (frame : VectorSweepTrace.SweepsFrame k s u) :
    SearchData k v u := by
  refine ⟨frame.layout data.1, frame.ranked data.2.1, ?_⟩
  intro x y z hx hy hz
  have high : rowBase k ≤ VectorCube.address k (cubeBase k) x y z := by
    unfold VectorCube.address cubeBase planeBase
    omega
  have heap : 64 ≤ VectorCube.address k (cubeBase k) x y z := by
    unfold rowBase at high
    omega
  rw [frame.heap heap (Or.inr high)]
  exact data.2.2 x y z hx hy hz

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorFastAssemble

open VectorFive VectorAllocation VectorSearch

/-- The suffix phase preserves the result flag and establishes the search data. -/
def CubePhaseSpec (k : ℕ) (v : ℕ → Vector) (target : Vector) (P : State → Prop) (cost : ℕ) : Prop :=
  ∀ s, Layout k s → Ranked k v s → SeededCube k v s →
    ∃ t u, RamExec k v target fillSuffix s t u ∧ t ≤ cost*(k+1)^3 ∧
      P u ∧ u.natReg found = s.natReg found

private theorem preparation_budget (k : ℕ) :
    6 + (4*cubeLength k + 12*(k+1)+25) + 3*(k*(k*10+11)+2) + (k*18+2) ≤
      140*(k+1)^4 := by
  have hx : 1 ≤ k+1 := by omega
  have h2 : (k+1)^2 ≤ (k+1)^4 := Nat.pow_le_pow_right hx (by decide)
  have h3 : (k+1)^3 ≤ (k+1)^4 := Nat.pow_le_pow_right hx (by decide)
  have h4 : 1 ≤ (k+1)^4 := Nat.pow_pos (by omega : 0 < k+1)
  have hp : k*k ≤ (k+1)^2 := by nlinarith
  have hk2 := hp.trans h2
  have h1 : k+1 ≤ (k+1)^4 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 4 by decide)
  dsimp [cubeLength]
  nlinarith only [h1, hk2, h3, h4]

theorem fastCorrectOfPhases {P : ℕ → (ℕ → Vector) → State → Prop} {cubeCost tripleCost : ℕ}
    (layoutOf : ∀ k v s, P k v s → Layout k s)
    (stableA : ∀ k v, CursorStable (P k v) a) (stableB : ∀ k v, CursorStable (P k v) b)
    (stableC : ∀ k v, CursorStable (P k v) c)
    (cube : ∀ k v target, 0 < k → CubePhaseSpec k v target (P k v) cubeCost)
    (triple : ∀ k v target, 0 < k → SearchTripleSpec k v target (P k v) tripleCost)
    (k : ℕ) (v : ℕ → Vector) (target : Vector) : ∃ t u,
      RamExec k v target program (start k 5) t u ∧ t ≤ (cubeCost + tripleCost + 160)*(k+1)^4 ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k 5 v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k 5 v target (fun j => u.result j.val)) := by
  have hk : (start k 5).natReg kReg = k := by simp [start, kReg]
  have hp : 1 ≤ (k+1)^4 := Nat.pow_pos (by omega : 0 < k+1)
  by_cases hsmall : k < 5
  · obtain ⟨u, hrun, hfound, hzero, hfailed⟩ :=
      program_small (v := v) (target := target) hk hsmall
    refine ⟨5, u, hrun, ?_, fun _ => hfailed, ?_⟩
    · have h := Nat.mul_le_mul_left (cubeCost+tripleCost+160) hp
      rw [Nat.mul_one] at h
      omega
    · simp [hfound, hzero]
  · have hk' : 0 < k := by omega
    let s := RamOp.evalList k v target (start k 5) initOps
    have hstart : RamExec k v target (ops initOps) (start k 5) 4 s :=
      RamExec.ops k v target (start k 5) initOps
    have hsk : s.natReg kReg = k := by simp [s, initOps, RamOp.evalList, RamOp.eval, start]
    have hsz : s.natReg zero = 0 := by simp [s, initOps, RamOp.evalList, RamOp.eval]
    have hso : s.natReg one = 1 := by simp [s, initOps, RamOp.evalList, RamOp.eval]
    have hsf : s.natReg found = 0 := by simp [s, initOps, RamOp.evalList, RamOp.eval]
    have htest : (RamTest.natLE five kReg).holds s := by
      simpa [s, initOps, RamOp.evalList, RamOp.eval, start, RamTest.holds] using (by omega : 5 ≤ k)
    obtain ⟨tA, sA, runA, layoutA, zeroA, foundA, _, _, costA⟩ :=
      allocate_spec (v := v) (target := target) hsk hsz hso
    obtain ⟨tR, sR, runR, costR, layoutR, rankR, zeroR, foundR⟩ :=
      run_rankAxes (v := v) (target := target) hk' layoutA zeroA
    obtain ⟨tS, sS, runS, costS, layoutS, rankS, seedS, foundS⟩ :=
      run_seed_layout (target := target) hk' layoutR rankR zeroR
    obtain ⟨tC, sC, runC, costC, dataC, foundC⟩ := cube k v target hk' sS layoutS rankS seedS
    have layoutC := layoutOf k v sC dataC
    have noFound : sC.natReg found = 0 := foundC.trans (foundS.trans (foundR.trans (foundA.trans hsf)))
    have outerFrame : OuterFrame k sC := ⟨layoutC.one_reg, layoutC.last_reg⟩
    have outerSafe : OuterSafe k v target sC := fun h => (h noFound).elim
    obtain ⟨tQ, u, runQ, costQ, dataQ, _, safeQ, noQ⟩ := run_outer_search hk'
      (stableA k v) (stableB k v) (stableC k v) (triple k v target hk') dataC outerFrame outerSafe
    have layoutQ := layoutOf k v u dataQ
    have runFull : RamExec k v target full s (tA + (tR + (tS + (tC + (tQ + 0))))) u :=
      .seq runA (.seq runR (.seq runS (.seq runC (.seq runQ (.skip u)))))
    refine ⟨_, u, .seq hstart (.yes htest runFull), ?_, ?_, ?_⟩
    · have hpre := preparation_budget k
      have hpc : (k+1)^3 ≤ (k+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have costC' := costC.trans (Nat.mul_le_mul_left cubeCost hpc)
      rw [Nat.add_mul] at costQ
      repeat rw [Nat.add_mul]
      omega
    · intro h
      change u.natReg found ≤ u.natReg zero at h
      rw [layoutQ.zero_reg] at h
      exact (noQ (by omega)).2
    · intro h
      change u.natReg zero < u.natReg found at h
      rw [layoutQ.zero_reg] at h
      exact safeQ (by omega)

private theorem searchDataAfterCube {k : ℕ} {v : ℕ → Vector} {s u : State}
    (layout : Layout k s) (ranked : Ranked k v s) (frame : VectorCube.Frame (cubeBase k) s u)
    (filled : ∀ x y z, x ≤ k → y ≤ k → z ≤ k →
      BestFor (InOrthant k (rankAt k v) x y z)
        (u.natReg (VectorCube.address k (cubeBase k) x y z))) :
    SearchData k v u := by
  have heap (q : ℕ) (hlo : 64 ≤ q) (hhi : q < cubeBase k) : u.natReg q = s.natReg q :=
    frame.nat q (Or.inr ⟨hlo, hhi⟩)
  refine ⟨layout.transport (fun q hq => frame.nat q (Or.inl (by omega)))
    (fun q hq hhi => heap q (by unfold rowBase at hq; omega) hhi), ?_, filled⟩
  intro axis p hp
  have hAxis := axis.isLt
  have hRank : rankAt k v axis p < k := rankAt_bound hp
  have hm : axis.val * k ≤ 2*k := Nat.mul_le_mul_right k (by omega)
  have ho : (3 + axis.val)*k ≤ 5*k := Nat.mul_le_mul_right k (by omega)
  rw [heap (rankMemory k axis + p) (by unfold rankMemory; omega)
      (by unfold rankMemory cubeBase planeBase rowBase; omega),
    heap (orderMemory k axis + rankAt k v axis p) (by unfold orderMemory; omega)
      (by unfold orderMemory cubeBase planeBase rowBase; omega)]
  exact ranked axis p hp

/-- Interface of the suffix-cube execution specialized to the allocated rank data. -/
def FillTrace : Prop :=
  ∀ k v target s, Layout k s → SeededCube k v s →
    ∃ t u, RamExec k v target fillSuffix s t u ∧ t ≤ 70*(k+1)^3 ∧
      VectorCube.Frame (cubeBase k) s u ∧
      ∀ x y z, x ≤ k → y ≤ k → z ≤ k → BestFor (InOrthant k (rankAt k v) x y z)
        (u.natReg (VectorCube.address k (cubeBase k) x y z))

theorem fastCorrectOfFill (fill : FillTrace)
    (triple : ∀ k v target, 0 < k → SearchTripleSpec k v target (SearchData k v) 160)
    (k : ℕ) (v : ℕ → Vector) (target : Vector) : ∃ t u,
      RamExec k v target program (start k 5) t u ∧ t ≤ 390*(k+1)^4 ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k 5 v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k 5 v target (fun j => u.result j.val)) := by
  have cube (k : ℕ) (v : ℕ → Vector) (target : Vector) (_hk : 0 < k) :
      CubePhaseSpec k v target (SearchData k v) 70 := by
    intro s layout rank seed
    obtain ⟨t, u, hrun, ht, frame, hfilled⟩ := fill k v target s layout seed
    exact ⟨t, u, hrun, ht, searchDataAfterCube layout rank frame hfilled,
      frame.nat found (Or.inl (by decide))⟩
  exact fastCorrectOfPhases (fun _ _ _ data => data.1) (fun _ _ => SearchData.cursorStableA)
    (fun _ _ => SearchData.cursorStableB) (fun _ _ => SearchData.cursorStableC) cube triple k v target

theorem fillTrace : FillTrace := by
  intro k v target s layout seed
  exact VectorCube.run_fillSuffix (v := v) (target := target) (rank := rankAt k v)
    (layout_addressLayout layout) layout.input layout.zero_reg layout.one_reg
    (fun _ _ hq => rankAt_bound hq) seed

theorem fastCorrect
    (triple : ∀ k v target, 0 < k → SearchTripleSpec k v target (SearchData k v) 160)
    (k : ℕ) (v : ℕ → Vector) (target : Vector) : ∃ t u,
      RamExec k v target program (start k 5) t u ∧ t ≤ 390*(k+1)^4 ∧
      (u.natReg 2 ≤ u.natReg 3 → ¬ ∃ f, Valid k 5 v target f) ∧
      (u.natReg 3 < u.natReg 2 → Valid k 5 v target (fun j => u.result j.val)) :=
  fastCorrectOfFill fillTrace triple k v target

end OMA.S_mo_198895.VectorFastAssemble

namespace OMA.S_mo_198895.VectorFive

/-- A bounded index scan retains all of its negative answers while the
    output flag is zero. The body's cost excludes the counter increment. -/
theorem run_fourth_indexed {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    {body : RamCode} {unit : ℕ} (P Safe : State → Prop) (miss : ℕ → Prop)
    (hk : 0 < k) (hLast : s.natReg last = k - 1) (hOne : s.natReg one = 1)
    (hP : P s) (hSafe : Safe s)
    (hSet : ∀ w n, P w → Safe w →
      P {w with natReg := Function.update w.natReg d n} ∧
        Safe {w with natReg := Function.update w.natReg d n})
    (hStep : ∀ w n, n < k → w.natReg d = n → w.natReg last = k - 1 → w.natReg one = 1 →
      P w → Safe w → ∃ cost u, RamExec k v target body w cost u ∧ cost ≤ unit ∧
        u.natReg d = n ∧ u.natReg last = k - 1 ∧ u.natReg one = 1 ∧ P u ∧ Safe u ∧
        (u.natReg found = 0 → w.natReg found = 0 ∧ miss n)) :
    ∃ t u, RamExec k v target (up d last body) s t u ∧ t ≤ k * (unit + 3) + 2 ∧
      P u ∧ Safe u ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧ ∀ j < k, miss j) := by
  let I (n : ℕ) (w : State) :=
    P w ∧ Safe w ∧ w.natReg one = 1 ∧
      (w.natReg found = 0 → s.natReg found = 0 ∧ ∀ j < n, miss j)
  have init : I 0 ((RamOp.natConst d 0).eval k v target s) := by
    have hKeep := hSet s 0 hP hSafe
    refine ⟨hKeep.1, hKeep.2, ?_, ?_⟩
    · simpa [RamOp.eval] using hOne
    · intro hFlag
      exact ⟨by simpa [RamOp.eval] using hFlag, by omega⟩
  have iter (w : State) (n : ℕ) (hn : n ≤ k - 1) (hD : w.natReg d = n)
      (hL : w.natReg last = k - 1) (hI : I n w) :
      ∃ cost u, RamExec k v target (.seq body (inc d)) w cost u ∧
        u.natReg d = n + 1 ∧ u.natReg last = k - 1 ∧ I (n + 1) u ∧
        cost + (0 : ℕ) ≤ unit + 1 + 0 := by
    obtain ⟨cost, u, hRun, hTime, hUd, hUl, hUone, hUP, hUSafe, hUMiss⟩ :=
      hStep w n (by omega) hD hL hI.2.2.1 hI.1 hI.2.1
    let u' := (RamOp.natAdd d d one).eval k v target u
    have hRegs : u' = {u with natReg := Function.update u.natReg d (n + 1)} := by
      simp [u', RamOp.eval, hUd, hUone]
    have hKeep := hSet u (n + 1) hUP hUSafe
    refine ⟨cost + 1, u', .seq hRun (.op _ u), by simp [hRegs], ?_, ?_, by omega⟩
    · simpa [hRegs] using hUl
    · refine ⟨by simpa [hRegs] using hKeep.1, by simpa [hRegs] using hKeep.2, ?_, ?_⟩
      · simpa [hRegs] using hUone
      · intro hFlag
        obtain ⟨hWFlag, hMiss⟩ := hUMiss (by simpa [hRegs] using hFlag)
        obtain ⟨hStartFlag, hEarlier⟩ := hI.2.2.2 hWFlag
        refine ⟨hStartFlag, ?_⟩
        intro j hj
        by_cases he : j = n
        · simpa [he] using hMiss
        · exact hEarlier j (by omega)
  obtain ⟨t, u, hRun, _, _, hI, hTime⟩ :=
    run_up (r := d) (bound := last) (unit := unit + 1) (by decide) I (fun _ => 0) iter hLast init
  have he : k - 1 + 1 = k := by omega
  have hFinal : I k u := he ▸ hI
  exact ⟨t, u, hRun, by simpa [he, Nat.add_assoc] using hTime, hFinal.1, hFinal.2.1, hFinal.2.2.2⟩

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorFive

open VectorSearch VectorCube VectorAllocation VectorSweepTrace

def SearchSafe (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) : Prop :=
  s.natReg found ≠ 0 → Valid k 5 v target (fun j => s.result j.val)

theorem run_query_load {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (dst base index : ℕ) (hn : s.natReg base + s.natReg index ≠ addr) :
    ∃ u, RamExec k v target (load dst base index) s 2 u ∧
      u.natReg dst = s.natReg (s.natReg base + s.natReg index) ∧
      (∀ q, q ≠ addr → q ≠ dst → u.natReg q = s.natReg q) ∧
      u.realReg = s.realReg ∧ u.result = s.result := by
  let out := RamOp.evalList k v target s [.natAdd addr base index, .natLoad dst addr]
  refine ⟨out, RamExec.ops k v target s _, ?_, ?_, rfl, rfl⟩
  · simp [out, RamOp.evalList, RamOp.eval, hn]
  · intro q hq₁ hq₂
    simp [out, RamOp.evalList, RamOp.eval, hq₁, hq₂]

theorem run_outputFive {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hOne : s.natReg one = 1) :
    ∃ u, RamExec k v target outputFive s 12 u ∧ u.natReg found = 1 ∧
      (∀ q, q ≠ found → q ≠ e → q ≠ slot → u.natReg q = s.natReg q) ∧
      ∀ j : Fin 5, u.result j.val = indices5 (s.natReg a) (s.natReg b) (s.natReg c)
        (s.natReg d) (s.natReg code - 1) j := by
  let instructions : List RamOp := [.natSub e code one, .natConst found 1, .natConst slot 0,
    .output slot a, .natAdd slot slot one, .output slot b, .natAdd slot slot one, .output slot c,
    .natAdd slot slot one, .output slot d, .natAdd slot slot one, .output slot e]
  let u := RamOp.evalList k v target s instructions
  refine ⟨u, RamExec.ops k v target s instructions, ?_, ?_, ?_⟩
  · simp [u, instructions, RamOp.evalList, RamOp.eval, found, slot, e]
  · intro q hq₁ hq₂ hq₃
    simp [u, instructions, RamOp.evalList, RamOp.eval, hq₁, hq₂, hq₃]
  · intro j
    fin_cases j <;> simp [u, instructions, RamOp.evalList, RamOp.eval, hOne, indices5,
      found, slot, e, a, b, c, d, code, one]


theorem run_threeLookups {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hx : 64 ≤ s.natReg lowerX) (hy : 64 ≤ s.natReg lowerY) (hz : 64 ≤ s.natReg lowerZ) :
    ∃ u, RamExec k v target
      (blocks [load x lowerX d, load y lowerY d, load z lowerZ d]) s 6 u ∧
      u.natReg x = s.natReg (s.natReg lowerX + s.natReg d) ∧
      u.natReg y = s.natReg (s.natReg lowerY + s.natReg d) ∧
      u.natReg z = s.natReg (s.natReg lowerZ + s.natReg d) ∧
      (∀ q, q < 32 ∨ 64 ≤ q → u.natReg q = s.natReg q) ∧
      u.realReg = s.realReg ∧ u.result = s.result := by
  obtain ⟨s₁, h₁, h₁x, h₁nat, h₁real, h₁res⟩ := run_query_load (k := k) (v := v) (target := target)
    x lowerX d (s := s) (by dsimp [addr]; omega)
  have keep₁ (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) : s₁.natReg q = s.natReg q :=
    h₁nat q (by dsimp [addr]; omega) (by dsimp [x]; omega)
  have hy₁ : 64 ≤ s₁.natReg lowerY := by rw [keep₁ _ (Or.inl (by decide))]; exact hy
  obtain ⟨s₂, h₂, h₂y, h₂nat, h₂real, h₂res⟩ := run_query_load (k := k) (v := v) (target := target)
    y lowerY d (s := s₁) (by dsimp [addr]; omega)
  have keep₂ (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) : s₂.natReg q = s.natReg q :=
    (h₂nat q (by dsimp [addr]; omega) (by dsimp [y]; omega)).trans (keep₁ q hq)
  have hz₂ : 64 ≤ s₂.natReg lowerZ := by rw [keep₂ _ (Or.inl (by decide))]; exact hz
  obtain ⟨u, h₃, h₃z, h₃nat, h₃real, h₃res⟩ := run_query_load (k := k) (v := v) (target := target)
    z lowerZ d (s := s₂) (by dsimp [addr]; omega)
  have keep₃ (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) : u.natReg q = s.natReg q :=
    (h₃nat q (by dsimp [addr]; omega) (by dsimp [z]; omega)).trans (keep₂ q hq)
  refine ⟨u, .seq h₁ (.seq h₂ (.seq h₃ (.skip u))), ?_, ?_, ?_, keep₃, ?_, ?_⟩
  · rwa [h₃nat x (by decide) (by decide), h₂nat x (by decide) (by decide)]
  · rw [h₃nat y (by decide) (by decide), h₂y,
      keep₁ _ (Or.inl (by decide : lowerY < 32)), keep₁ _ (Or.inl (by decide : d < 32)),
      keep₁ _ (Or.inr (by omega))]
  · rw [h₃z, keep₂ _ (Or.inl (by decide : lowerZ < 32)), keep₂ _ (Or.inl (by decide : d < 32)),
      keep₂ _ (Or.inr (by omega))]
  · exact h₃real.trans (h₂real.trans h₁real)
  · exact h₃res.trans (h₂res.trans h₁res)


theorem run_blocks_append {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s u w : State} {t q : ℕ} {first rest : List RamCode}
    (h₁ : RamExec k v target (blocks first) s t u)
    (h₂ : RamExec k v target (blocks rest) u q w) :
    RamExec k v target (blocks (first ++ rest)) s (t + q) w := by
  induction first generalizing s t with
  | nil =>
    cases h₁
    simpa using h₂
  | cons c cs ih =>
    cases h₁ with
    | seq head tail =>
      simpa only [List.cons_append, blocks, Nat.add_assoc] using
        RamExec.seq head (ih tail)

def QueryFrame (s u : State) : Prop :=
  ∀ q, q < 32 ∨ 64 ≤ q → q ≠ found → u.natReg q = s.natReg q

theorem run_queryFourth {k base : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hLayout : AddressLayout k base s)
    (hxHigh : 64 ≤ s.natReg lowerX) (hyHigh : 64 ≤ s.natReg lowerY)
    (hzHigh : 64 ≤ s.natReg lowerZ) (hOne : s.natReg one = 1)
    (hab : s.natReg a < s.natReg b) (hbc : s.natReg b < s.natReg c)
    (hcd : s.natReg c < s.natReg d)
    (hSafe : SearchSafe k v target s)
    {rx ry rz : ℕ}
    (hrx : s.natReg (s.natReg lowerX + s.natReg d) = rx) (hx : rx ≤ k)
    (hry : s.natReg (s.natReg lowerY + s.natReg d) = ry) (hy : ry ≤ k)
    (hrz : s.natReg (s.natReg lowerZ + s.natReg d) = rz) (hz : rz ≤ k)
    (hBest : BestFor (FifthFits k v target (s.natReg a) (s.natReg b) (s.natReg c) (s.natReg d))
      (s.natReg (address k base rx ry rz))) :
    ∃ t u, RamExec k v target queryFourth s t u ∧ t ≤ 28 ∧ QueryFrame s u ∧
      SearchSafe k v target u ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ¬ ∃ j, s.natReg d < j ∧ FifthFits k v target (s.natReg a) (s.natReg b) (s.natReg c)
          (s.natReg d) j) := by
  obtain ⟨s₁, hLoads, h₁x, h₁y, h₁z, h₁keep, h₁real, h₁res⟩ := run_threeLookups
    (k := k) (v := v) (target := target) hxHigh hyHigh hzHigh
  rw [hrx] at h₁x
  rw [hry] at h₁y
  rw [hrz] at h₁z
  have hLayout₁ := hLayout.frame ⟨fun q hq => h₁keep q (by omega), h₁real, h₁res⟩
  obtain ⟨s₂, hLoadCell, h₂code, h₂keep, _, h₂res⟩ := loadCell_run (k := k) (base := base)
    (v := v) (target := target) (s := s₁) (rx := x) (ry := y) (rz := z) (dst := code)
    hLayout₁ (h₁x ▸ hx) (h₁y ▸ hy) (h₁z ▸ hz)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let address' := address k base rx ry rz
  have hAddress : 64 ≤ address' := by
    have := hLayout.baseHigh
    dsimp [address', address]
    omega
  have h₂co : s₂.natReg code = s.natReg address' := by
    rw [h₂code, h₁x, h₁y, h₁z]
    exact h₁keep _ (Or.inr hAddress)
  have keep₂ (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) : s₂.natReg q = s.natReg q :=
    (h₂keep q (by dsimp [addr]; omega) (by dsimp [offset]; omega)
      (by dsimp [planeOffset]; omega) (by dsimp [rowOffset]; omega)
      (by dsimp [code]; omega)).trans (h₁keep q hq)
  let s₃ := (RamOp.natAdd next d one).eval k v target s₂
  have hnCode : s₃.natReg code = s.natReg address' := by
    simpa [s₃, RamOp.eval, code, next] using h₂co
  have hnNext : s₃.natReg next = s.natReg d + 1 := by
    simp [s₃, RamOp.eval, keep₂ _ (Or.inl (by decide : d < 32)),
      keep₂ _ (Or.inl (by decide : one < 32)), hOne]
  have keep₃ (q : ℕ) (hq : q < 32 ∨ 64 ≤ q) : s₃.natReg q = s.natReg q := by
    have hne : q ≠ next := by dsimp [next]; omega
    simpa [s₃, RamOp.eval, hne] using keep₂ q hq
  have hRes : s₃.result = s.result := h₂res.trans h₁res
  have hFinish {n : ℕ} {u : State}
      (hBranch : RamExec k v target (.branch (.natLE code next) .skip outputFive) s₃ n u) :
      RamExec k v target queryFourth s (15 + n) u := by
    have hTail := RamExec.seq hLoadCell
      (RamExec.seq (RamExec.op (.natAdd next d one) s₂)
        (RamExec.seq hBranch (.skip u)))
    have h := run_blocks_append (first := [load x lowerX d, load y lowerY d, load z lowerZ d])
      (rest := [loadCell code x y z, op (.natAdd next d one),
        .branch (.natLE code next) .skip outputFive]) hLoads hTail
    have hTime : 6 + (8 + (1 + (n + 0))) = 15 + n := by omega
    rw [hTime] at h
    exact h
  by_cases hmiss : s.natReg address' ≤ s.natReg d + 1
  · have hg : (RamTest.natLE code next).holds s₃ := by
      simpa only [RamTest.holds, hnCode, hnNext] using hmiss
    refine ⟨17, s₃, hFinish (.yes hg (.skip s₃)), by decide, fun q hq _ => keep₃ q hq, ?_, ?_⟩
    · simpa only [SearchSafe, keep₃ _ (Or.inl (by decide : found < 32)), hRes] using hSafe
    · intro hZero
      refine ⟨(keep₃ _ (Or.inl (by decide : found < 32))).symm.trans hZero, ?_⟩
      intro hw
      exact (not_lt_of_ge hmiss) (hBest.exists_gt_iff.mpr hw)
  · have hg : ¬ (RamTest.natLE code next).holds s₃ := by
      simpa only [RamTest.holds, hnCode, hnNext] using hmiss
    have hOne₃ : s₃.natReg one = 1 := (keep₃ one (Or.inl (by decide))).trans hOne
    obtain ⟨u, ho, hov, hokeep, hout⟩ := run_outputFive (k := k) (v := v) (target := target) hOne₃
    refine ⟨28, u, hFinish (.no hg ho), by decide, ?_, ?_, ?_⟩
    · intro q hq hf
      exact (hokeep q hf (by dsimp [e]; omega) (by dsimp [slot]; omega)).trans (keep₃ q hq)
    · intro _
      have hValid := query_accept hab hbc hcd hBest (lt_of_not_ge hmiss)
      simpa only [address', Valid, hout, keep₃ _ (Or.inl (by decide : a < 32)),
        keep₃ _ (Or.inl (by decide : b < 32)), keep₃ _ (Or.inl (by decide : c < 32)),
        keep₃ _ (Or.inl (by decide : d < 32)), hnCode] using hValid
    · omega


def QueryThresholds (k : ℕ) (v : ℕ → Vector) (target : Vector) (s : State) : Prop :=
  ∀ axis p, p < k →
    ThresholdRank k (fun r => v (orderFrom k s axis r) axis)
      (residualValue v target axis s - v p axis) (s.natReg (lowerMemory k axis + p))

theorem QueryThresholds.transport {k : ℕ} {v : ℕ → Vector} {target : Vector} {s u : State}
    (h : QueryThresholds k v target s)
    (keep : ∀ q, q = a ∨ q = b ∨ q = c ∨ 64 ≤ q → u.natReg q = s.natReg q) :
    QueryThresholds k v target u := by
  intro axis p hp
  have hOrder : orderFrom k u = orderFrom k s := by
    funext ax r
    by_cases hr : r < k
    · simp [orderFrom, hr, keep _ (Or.inr (Or.inr (Or.inr (order_addr_before ax hr).1)))]
    · simp [orderFrom, hr]
  have hResidual : residualValue v target axis u = residualValue v target axis s := by
    simp only [residualValue, keep a (Or.inl rfl), keep b (Or.inr (Or.inl rfl)),
      keep c (Or.inr (Or.inr (Or.inl rfl)))]
  have hAddr : 64 ≤ lowerMemory k axis + p := by
    have := lower_mem_ge (k := k) axis
    omega
  rw [hOrder, hResidual, keep _ (Or.inr (Or.inr (Or.inr hAddr)))]
  exact h axis p hp

theorem QueryThresholds.cursor {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (h : QueryThresholds k v target s) (n : ℕ) :
    QueryThresholds k v target {s with natReg := Function.update s.natReg d n} := by
  apply h.transport
  intro q hq
  have hne : q ≠ d := by
    rcases hq with rfl | rfl | rfl | hq
    · decide
    · decide
    · decide
    · dsimp [d]; omega
  simp [hne]

theorem run_query_ready {k : ℕ} {v : ℕ → Vector} {target : Vector} {s : State}
    (hData : SearchData k v s) (hT : QueryThresholds k v target s)
    (hab : s.natReg a < s.natReg b) (hbc : s.natReg b < s.natReg c)
    (hcd : s.natReg c < s.natReg d) (hdk : s.natReg d < k)
    (hSafe : SearchSafe k v target s) :
    ∃ t u, RamExec k v target queryFourth s t u ∧ t ≤ 28 ∧ QueryFrame s u ∧
      SearchSafe k v target u ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ¬ ∃ j, s.natReg d < j ∧ FifthFits k v target (s.natReg a) (s.natReg b) (s.natReg c)
          (s.natReg d) j) := by
  have hlx := lower_reg_eq hData.1 0
  have hly := lower_reg_eq hData.1 1
  have hlz := lower_reg_eq hData.1 2
  change s.natReg lowerX = lowerMemory k 0 at hlx
  change s.natReg lowerY = lowerMemory k 1 at hly
  change s.natReg lowerZ = lowerMemory k 2 at hlz
  have high (j : Fin 3) : 64 ≤ lowerMemory k j := by
    have := lower_mem_ge (k := k) j
    omega
  have hx := hT 0 (s.natReg d) hdk
  have hy := hT 1 (s.natReg d) hdk
  have hz := hT 2 (s.natReg d) hdk
  have hBest := query_best (rank := rankAt k v) (order := orderFrom k s)
    (a := s.natReg a) (b := s.natReg b) (c := s.natReg c) (d := s.natReg d)
    (x := s.natReg (lowerMemory k 0 + s.natReg d))
    (y := s.natReg (lowerMemory k 1 + s.natReg d))
    (z := s.natReg (lowerMemory k 2 + s.natReg d))
    (fun _ _ h => rankAt_bound h)
    (fun axis _ hi => orderFrom_inverse hData.2.1 axis hi)
    (by simpa only [residualValue] using hx)
    (by simpa only [residualValue] using hy)
    (by simpa only [residualValue] using hz)
    (hData.2.2 _ _ _ hx.1 hy.1 hz.1)
  exact run_queryFourth hData.addressLayout (hlx.symm ▸ high 0) (hly.symm ▸ high 1)
    (hlz.symm ▸ high 2) hData.1.one_reg hab hbc hcd hSafe
    (by rw [hlx]) hx.1 (by rw [hly]) hy.1 (by rw [hlz]) hz.1
    (by simpa only [address] using hBest)

end OMA.S_mo_198895.VectorFive

namespace OMA.S_mo_198895.VectorFive

open VectorSearch VectorSweepTrace

private theorem run_prepared_fourths {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {P : State → Prop} (hk : 0 < k)
    (stable : ∀ w u, (∀ q, q < 32 ∨ 64 ≤ q → q ≠ found → q ≠ d → u.natReg q = w.natReg q) →
      P w → P u)
    (query : ∀ w, P w → OuterFrame k w → SearchSafe k v target w →
      w.natReg a < w.natReg b → w.natReg b < w.natReg c →
      w.natReg c < w.natReg d → w.natReg d < k →
      ∃ time u, RamExec k v target queryFourth w time u ∧ time ≤ 28 ∧
        (∀ q, q < 32 ∨ 64 ≤ q → q ≠ found → u.natReg q = w.natReg q) ∧
        SearchSafe k v target u ∧ (u.natReg found = 0 → w.natReg found = 0 ∧
          ¬ ∃ e, w.natReg d < e ∧ FifthFits k v target (w.natReg a) (w.natReg b)
            (w.natReg c) (w.natReg d) e))
    {s : State} (hP : P s) (hFrame : OuterFrame k s) (hSafe : SearchSafe k v target s)
    (hab : s.natReg a < s.natReg b) (hbc : s.natReg b < s.natReg c) :
    ∃ time u, RamExec k v target (up d last (.branch (.natLE d c) .skip queryFourth)) s time u ∧
      time ≤ k * 32 + 2 ∧ P u ∧ OuterFrame k u ∧ SearchSafe k v target u ∧
      u.natReg a = s.natReg a ∧ u.natReg b = s.natReg b ∧ u.natReg c = s.natReg c ∧
      (u.natReg found = 0 → s.natReg found = 0 ∧
        ¬ HeadPossible k v target (s.natReg a) (s.natReg b) (s.natReg c)) := by
  let Q (w : State) := P w ∧ OuterFrame k w ∧
    w.natReg a = s.natReg a ∧ w.natReg b = s.natReg b ∧ w.natReg c = s.natReg c
  let miss n := s.natReg c < n → ¬ ∃ e, n < e ∧
    FifthFits k v target (s.natReg a) (s.natReg b) (s.natReg c) n e
  have keepQ {w u : State}
      (hKeep : ∀ q, q < 32 ∨ 64 ≤ q → q ≠ found → q ≠ d → u.natReg q = w.natReg q)
      (hQ : Q w) : Q u := by
    obtain ⟨hPW, hFW, hA, hB, hC⟩ := hQ
    refine ⟨stable w u hKeep hPW, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (hKeep one (.inl (by decide)) (by decide) (by decide)).trans hFW.1
    · exact (hKeep last (.inl (by decide)) (by decide) (by decide)).trans hFW.2
    · exact (hKeep a (.inl (by decide)) (by decide) (by decide)).trans hA
    · exact (hKeep b (.inl (by decide)) (by decide) (by decide)).trans hB
    · exact (hKeep c (.inl (by decide)) (by decide) (by decide)).trans hC
  have hSet (w : State) (n : ℕ) (hQ : Q w) (hS : SearchSafe k v target w) :
      Q {w with natReg := Function.update w.natReg d n} ∧
        SearchSafe k v target {w with natReg := Function.update w.natReg d n} := by
    have hD (q : ℕ) (hq : q ≠ d) :
        ({w with natReg := Function.update w.natReg d n} : State).natReg q = w.natReg q := by
      exact Function.update_of_ne hq _ _
    refine ⟨keepQ (fun q _ _ hd => hD q hd) hQ, ?_⟩
    intro h
    exact hS (by simpa [hD found (by decide)] using h)
  have step (w : State) (n : ℕ) (hn : n < k) (hd : w.natReg d = n)
      (hLast : w.natReg last = k - 1) (hOne : w.natReg one = 1)
      (hQ : Q w) (hS : SearchSafe k v target w) :
      ∃ cost u, RamExec k v target (.branch (.natLE d c) .skip queryFourth) w cost u ∧
        cost ≤ 29 ∧ u.natReg d = n ∧ u.natReg last = k - 1 ∧ u.natReg one = 1 ∧
        Q u ∧ SearchSafe k v target u ∧ (u.natReg found = 0 → w.natReg found = 0 ∧ miss n) := by
    obtain ⟨hPW, hFW, hA, hB, hC⟩ := hQ
    by_cases h : n ≤ s.natReg c
    · have guard : (RamTest.natLE d c).holds w := by simpa [RamTest.holds, hd, hC] using h
      exact ⟨2, w, .yes guard (.skip w), by decide, hd, hLast, hOne,
        ⟨hPW, hFW, hA, hB, hC⟩, hS, fun hz => ⟨hz, fun hlt => (Nat.not_lt_of_ge h hlt).elim⟩⟩
    · have guard : ¬ (RamTest.natLE d c).holds w := by simpa [RamTest.holds, hd, hC] using h
      obtain ⟨t, u, ht, hCost, hKeep, hSafe', hMiss⟩ := query w hPW hFW hS
        (by rwa [hA, hB]) (by rwa [hB, hC]) (by rw [hC, hd]; omega) (by rwa [hd])
      have hDu := (hKeep d (.inl (by decide)) (by decide)).trans hd
      have hLastu := (hKeep last (.inl (by decide)) (by decide)).trans hLast
      have hOneu := (hKeep one (.inl (by decide)) (by decide)).trans hOne
      refine ⟨1 + t, u, .no guard ht, by omega, hDu, hLastu, hOneu,
        keepQ (fun r hBounds hFlag _ => hKeep r hBounds hFlag) ⟨hPW, hFW, hA, hB, hC⟩, hSafe', ?_⟩
      intro hZero
      have hMiss' := hMiss hZero
      exact ⟨hMiss'.1, fun _ => by simpa [hd, hA, hB, hC] using hMiss'.2⟩
  obtain ⟨t, u, hExec, hTime, hQ, hS, hMiss⟩ := run_fourth_indexed Q (SearchSafe k v target) miss
    hk hFrame.2 hFrame.1 ⟨hP, hFrame, rfl, rfl, rfl⟩ hSafe hSet step
  refine ⟨t, u, hExec, by simpa using hTime, hQ.1, hQ.2.1, hS, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, ?_⟩
  intro h
  obtain ⟨hStart, hAll⟩ := hMiss h
  refine ⟨hStart, ?_⟩
  rintro ⟨D, E, hCD, hDE, hEk, hFit⟩
  exact hAll D (hDE.trans hEk) hCD ⟨E, hDE, hEk, hFit⟩

theorem searchTriple_spec {k : ℕ} {v : ℕ → Vector} {target : Vector} (hk : 0 < k) :
    SearchTripleSpec k v target (SearchData k v) 160 := by
  intro s hData hFrame hSafe hab hbc hck
  obtain ⟨sweepTime, w, hSweep, hSweepFrame, hThresholds, hSweepTime⟩ :=
    run_sweepAxes (target := target) hk hData.1 hData.2.1 (hab.trans (hbc.trans hck))
      (hbc.trans hck) hck
  have wa := hSweepFrame.low (show a < 29 by decide)
  have wb := hSweepFrame.low (show b < 29 by decide)
  have wc := hSweepFrame.low (show c < 29 by decide)
  have wf := hSweepFrame.low (show found < 29 by decide)
  have hWFrame : OuterFrame k w :=
    ⟨(hSweepFrame.low (show one < 29 by decide)).trans hFrame.1,
     (hSweepFrame.low (show last < 29 by decide)).trans hFrame.2⟩
  have hWSafe : SearchSafe k v target w := by
    intro hz
    rw [hSweepFrame.result]
    exact hSafe (by rwa [wf] at hz)
  let P (u : State) := SearchData k v u ∧ QueryThresholds k v target u
  have hWP : P w := by
    refine ⟨hData.afterSweeps hSweepFrame, ?_⟩
    intro axis p hp
    simpa only [hSweepFrame.orderFrom, hSweepFrame.residual v target axis] using hThresholds axis p hp
  have stable (u₀ u₁ : State)
      (keep : ∀ q, q < 32 ∨ 64 ≤ q → q ≠ found → q ≠ d → u₁.natReg q = u₀.natReg q)
      (hp : P u₀) : P u₁ := by
    have heap (q : ℕ) (hq : 64 ≤ q) : u₁.natReg q = u₀.natReg q :=
      keep q (.inr hq) (by dsimp [found]; omega) (by dsimp [d]; omega)
    constructor
    · apply hp.1.transportCore
      intro q hq
      rcases hq with ⟨hq, hneq⟩ | hq
      · exact keep q (.inl (by omega)) hneq (by dsimp [d]; omega)
      · exact heap q hq
    · apply hp.2.transport
      rintro q (rfl | rfl | rfl | hq)
      · exact keep a (.inl (by decide)) (by decide) (by decide)
      · exact keep b (.inl (by decide)) (by decide) (by decide)
      · exact keep c (.inl (by decide)) (by decide) (by decide)
      · exact heap q hq
  obtain ⟨fourthTime, u, hFourth, hFourthTime, hUP, hUFrame, hUSafe, ua, ub, uc, hUMiss⟩ :=
    run_prepared_fourths hk stable
      (fun _ hp _ hsafe h₁ h₂ h₃ h₄ => run_query_ready hp.1 hp.2 h₁ h₂ h₃ h₄ hsafe)
      hWP hWFrame hWSafe (by rwa [wa, wb]) (by rwa [wb, wc])
  refine ⟨sweepTime + fourthTime, u, .seq hSweep hFourth, by omega, hUP.1, hUFrame, hUSafe,
    ua.trans wa, ub.trans wb, uc.trans wc, ?_⟩
  intro hz
  have hr := hUMiss hz
  exact ⟨wf.symm.trans hr.1, by simpa only [wa, wb, wc] using hr.2⟩

end OMA.S_mo_198895.VectorFive

theorem OMA.solution : type_of% @OMA.S_mo_198895.main := by
  exact OMA.S_mo_198895.VectorDispatch.assemble OMA.S_mo_198895.VectorFive.program
    OMA.S_mo_198895.VectorFallback.code 390
    (OMA.S_mo_198895.VectorFastAssemble.fastCorrect
      (fun _ _ _ hk => OMA.S_mo_198895.VectorFive.searchTriple_spec hk))
    OMA.S_mo_198895.VectorFallback.fallbackCorrect
