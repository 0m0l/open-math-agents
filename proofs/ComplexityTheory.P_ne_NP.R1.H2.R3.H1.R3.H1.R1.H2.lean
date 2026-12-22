import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1
import Mathlib

/-!
# Proof of H2 for ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1

A TM2 machine realizing the indexed sampler preprocessing map for a
polynomial-time machine `M`.
-/

namespace OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H2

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

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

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

def EvalsIn {α : Type*} (f : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime f a b m)

lemma evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsIn f a b m₁) (hm : m₁ ≤ m₂) : EvalsIn f a b m₂ :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hm⟩

lemma evalsStep {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsIn f a (some b) 1 := by
  refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
  simpa [flip] using congrArg some h

lemma evalsTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsIn f a (some b) m₁) (h₂ : EvalsIn f b c m₂) :
    EvalsIn f a c (m₁ + m₂) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  refine ⟨?_⟩
  simpa [Nat.add_comm] using EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂

lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

instance instFintypeK (M : FinTM2) : Fintype M.K := M.kFin
instance instDecEqK (M : FinTM2) : DecidableEq M.K := M.kDecidableEq
instance instFintypeLam (M : FinTM2) : Fintype M.Λ := M.ΛFin
instance instFintypeSig (M : FinTM2) : Fintype M.σ := M.σFin

inductive Ctl : Type
  | inp | out | rRev | xFwd | tFwd | work | outRev | cntN | cntT | cntK | cntL
  deriving DecidableEq

instance instFintypeCtl : Fintype Ctl :=
  Fintype.ofList [Ctl.inp, Ctl.out, Ctl.rRev, Ctl.xFwd, Ctl.tFwd, Ctl.work,
    Ctl.outRev, Ctl.cntN, Ctl.cntT, Ctl.cntK, Ctl.cntL]
    (by intro x; cases x <;> simp)

abbrev TK (M : FinTM2) := M.K ⊕ Ctl

abbrev G (M : FinTM2) : TK M → Type
  | Sum.inl k => M.Γ k
  | Sum.inr Ctl.inp => Bool
  | Sum.inr Ctl.out => Bool
  | Sum.inr Ctl.rRev => Bool
  | Sum.inr Ctl.xFwd => Bool
  | Sum.inr Ctl.tFwd => Bool
  | Sum.inr Ctl.work => Bool
  | Sum.inr Ctl.outRev => Bool
  | Sum.inr Ctl.cntN => Unit
  | Sum.inr Ctl.cntT => Unit
  | Sum.inr Ctl.cntK => Unit
  | Sum.inr Ctl.cntL => Unit

inductive Phase : Type
  | parse0 | decodeR | divStep | moveT | xToFwd | countTLoop | restoreT
  | idxLoop | idxClearCnt | idxRestore | revX | prepM | startRunM
  | collectLoop | appendT | appendBit | appendH | cleanMOut | cleanT | cleanL
  | emitOut | done
  deriving DecidableEq

instance instFintypePhase : Fintype Phase :=
  Fintype.ofList [Phase.parse0, Phase.decodeR, Phase.divStep, Phase.moveT, Phase.xToFwd,
    Phase.countTLoop, Phase.restoreT, Phase.idxLoop, Phase.idxClearCnt, Phase.idxRestore,
    Phase.revX, Phase.prepM, Phase.startRunM, Phase.collectLoop, Phase.appendT,
    Phase.appendBit, Phase.appendH, Phase.cleanMOut, Phase.cleanT, Phase.cleanL,
    Phase.emitOut, Phase.done]
    (by intro x; cases x <;> simp)

abbrev Lbl (M : FinTM2) := Phase ⊕ M.Λ

def lblC (M : FinTM2) (p : Phase) : Lbl M := Sum.inl p
def lblM (M : FinTM2) (l : M.Λ) : Lbl M := Sum.inr l

structure St (M : FinTM2) where
  ms : M.σ
  flag : Bool
  sym : Bool
  h : Bool
  bit : Bool

def stEquiv (M : FinTM2) : St M ≃ M.σ × Bool × Bool × Bool × Bool where
  toFun s := (s.ms, s.flag, s.sym, s.h, s.bit)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨a,b,c,d,e⟩; rfl

instance instFintypeSt (M : FinTM2) : Fintype (St M) :=
  Fintype.ofEquiv (M.σ × Bool × Bool × Bool × Bool) (stEquiv M).symm

def initSt (M : FinTM2) : St M :=
  ⟨M.initialState, false, false, false, false⟩

def Pres {M : FinTM2} (a b : St M) : Prop :=
  b.ms = a.ms ∧ b.h = a.h ∧ b.bit = a.bit

lemma Pres_refl {M : FinTM2} (a : St M) : Pres a a :=
  ⟨rfl, rfl, rfl⟩

lemma Pres_trans {M : FinTM2} {a b c : St M} (h1 : Pres a b) (h2 : Pres b c) : Pres a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

lemma Pres_update_flag {M : FinTM2} (a : St M) (f : Bool) : Pres a { a with flag := f } :=
  ⟨rfl, rfl, rfl⟩

lemma Pres_update_sym {M : FinTM2} (a : St M) (b : Bool) : Pres a { a with sym := b } :=
  ⟨rfl, rfl, rfl⟩

lemma Pres_update_flagsym {M : FinTM2} (a : St M) (f b : Bool) :
    Pres a { a with flag := f, sym := b } :=
  ⟨rfl, rfl, rfl⟩

def liftStmt (M : FinTM2) : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (Lbl M) (St M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.ms) (liftStmt M q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => { s with ms := f s.ms o }) (liftStmt M q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => { s with ms := f s.ms o }) (liftStmt M q)
  | .load f q => .load (fun s => { s with ms := f s.ms }) (liftStmt M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.ms) (liftStmt M q₁) (liftStmt M q₂)
  | .goto f => .goto (fun s => lblM M (f s.ms))
  | .halt => .goto (fun _ => lblC M Phase.collectLoop)

structure CS (M : FinTM2) where
  inp : List Bool
  out : List Bool
  rRev : List Bool
  xFwd : List Bool
  tFwd : List Bool
  work : List Bool
  outRev : List Bool
  cntN : List Unit
  cntT : List Unit
  cntK : List Unit
  cntL : List Unit

def emptyCS (M : FinTM2) : CS M where
  inp := []
  out := []
  rRev := []
  xFwd := []
  tFwd := []
  work := []
  outRev := []
  cntN := []
  cntT := []
  cntK := []
  cntL := []

def mix (M : FinTM2) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : TK M, List (G M k)
  | Sum.inl k => S k
  | Sum.inr Ctl.inp => C.inp
  | Sum.inr Ctl.out => C.out
  | Sum.inr Ctl.rRev => C.rRev
  | Sum.inr Ctl.xFwd => C.xFwd
  | Sum.inr Ctl.tFwd => C.tFwd
  | Sum.inr Ctl.work => C.work
  | Sum.inr Ctl.outRev => C.outRev
  | Sum.inr Ctl.cntN => C.cntN
  | Sum.inr Ctl.cntT => C.cntT
  | Sum.inr Ctl.cntK => C.cntK
  | Sum.inr Ctl.cntL => C.cntL

def mkCfg (M : FinTM2) (l : Option (Lbl M)) (v : St M) (C : CS M)
    (S : ∀ k : M.K, List (M.Γ k)) : TM2.Cfg (G M) (Lbl M) (St M) :=
  ⟨l, v, mix M C S⟩

lemma cs_ext {M : FinTM2} {A B : CS M}
    (h1 : A.inp = B.inp) (h2 : A.out = B.out) (h3 : A.rRev = B.rRev)
    (h4 : A.xFwd = B.xFwd) (h5 : A.tFwd = B.tFwd) (h6 : A.work = B.work)
    (h7 : A.outRev = B.outRev) (h8 : A.cntN = B.cntN) (h9 : A.cntT = B.cntT)
    (h10 : A.cntK = B.cntK) (h11 : A.cntL = B.cntL) : A = B := by
  cases A; cases B; simp_all

lemma cfg_ext {M : FinTM2} {c₁ c₂ : TM2.Cfg (G M) (Lbl M) (St M)}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

lemma update_inl (M : FinTM2) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) (k : M.K)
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


def setCtl (M : FinTM2) (C : CS M) : (c : Ctl) → List (G M (Sum.inr c)) → CS M
  | Ctl.inp, v => { C with inp := v }
  | Ctl.out, v => { C with out := v }
  | Ctl.rRev, v => { C with rRev := v }
  | Ctl.xFwd, v => { C with xFwd := v }
  | Ctl.tFwd, v => { C with tFwd := v }
  | Ctl.work, v => { C with work := v }
  | Ctl.outRev, v => { C with outRev := v }
  | Ctl.cntN, v => { C with cntN := v }
  | Ctl.cntT, v => { C with cntT := v }
  | Ctl.cntK, v => { C with cntK := v }
  | Ctl.cntL, v => { C with cntL := v }

lemma update_ctl (M : FinTM2) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) (c : Ctl)
    (v : List (G M (Sum.inr c))) :
    Function.update (mix M C S) (Sum.inr c) v =
      mix M (setCtl M C c v) S := by
  funext k
  cases k with
  | inl k' => simp [mix, Function.update]
  | inr c' => cases c <;> cases c' <;> simp [mix, setCtl, Function.update]

lemma update_update_same {α : Type*} {β : α → Type*} [DecidableEq α]
    (f : ∀ a, β a) (a : α) (b c : β a) :
    Function.update (Function.update f a b) a c = Function.update f a c := by
  funext x
  by_cases h : x = a <;> simp [Function.update, h]

lemma upd_apply {α : Sort*} [DecidableEq α] {β : α → Sort*} (f : (a : α) → β a) (a b : α)
    (v : β a) :
    Function.update f a v b = if h : b = a then h ▸ v else f b := rfl

def ctrlStmt (M : FinTM2) (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    Phase → TM2.Stmt (G M) (Lbl M) (St M)
  | Phase.parse0 =>
    .push (Sum.inr Ctl.cntL) (fun _ => ())
      (.peek (Sum.inr Ctl.inp) (fun s o => { s with flag := o.isSome })
        (.branch (fun s => s.flag)
          (.pop (Sum.inr Ctl.inp) (fun s _ => s)
            (.pop (Sum.inr Ctl.inp) (fun s o => { s with h := o.getD false })
              (.pop (Sum.inr Ctl.inp) (fun s _ => s)
                (.push (Sum.inr Ctl.cntL) (fun _ => ())
                  (.goto (fun _ => lblC M Phase.decodeR))))))
          (.goto (fun _ => lblC M Phase.decodeR))))
  | Phase.decodeR =>
    .peek (Sum.inr Ctl.inp) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.inp) (fun s _ => s)
          (.pop (Sum.inr Ctl.inp) (fun s o => { s with sym := o.getD false })
            (.pop (Sum.inr Ctl.inp) (fun s _ => s)
              (.push (Sum.inr Ctl.rRev) (fun s => s.sym)
                (.push (Sum.inr Ctl.cntN) (fun _ => ())
                  (.push (Sum.inr Ctl.cntL) (fun _ => ())
                    (.goto (fun _ => lblC M Phase.decodeR))))))))
        (.goto (fun _ => lblC M Phase.divStep)))
  | Phase.divStep =>
    .pop (Sum.inr Ctl.cntN) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.cntN) (fun s o => { s with flag := o.isSome })
          (.branch (fun s => s.flag)
            (.push (Sum.inr Ctl.cntT) (fun _ => ())
              (.goto (fun _ => lblC M Phase.divStep)))
            (.push (Sum.inr Ctl.cntT) (fun _ => ())
              (.goto (fun _ => lblC M Phase.moveT)))))
        (.goto (fun _ => lblC M Phase.moveT)))
  | Phase.moveT =>
    .pop (Sum.inr Ctl.cntT) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.rRev) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.tFwd) (fun s => s.sym)
            (.goto (fun _ => lblC M Phase.moveT))))
        (.goto (fun _ => lblC M Phase.xToFwd)))
  | Phase.xToFwd =>
    .peek (Sum.inr Ctl.rRev) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.rRev) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.xFwd) (fun s => s.sym)
            (.goto (fun _ => lblC M Phase.xToFwd))))
        (.goto (fun _ => lblC M Phase.countTLoop)))
  | Phase.countTLoop =>
    .peek (Sum.inr Ctl.tFwd) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.tFwd) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.work) (fun s => s.sym)
            (.branch (fun s => s.sym)
              (.push (Sum.inr Ctl.cntK) (fun _ => ())
                (.goto (fun _ => lblC M Phase.countTLoop)))
              (.goto (fun _ => lblC M Phase.countTLoop)))))
        (.goto (fun _ => lblC M Phase.restoreT)))
  | Phase.restoreT =>
    .peek (Sum.inr Ctl.work) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.work) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.tFwd) (fun s => s.sym)
            (.goto (fun _ => lblC M Phase.restoreT))))
        (.goto (fun _ => lblC M Phase.idxLoop)))
  | Phase.idxLoop =>
    .pop (Sum.inr Ctl.cntK) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.xFwd) (fun s o => { s with flag := o.isSome, sym := o.getD false })
          (.branch (fun s => s.flag)
            (.push (Sum.inr Ctl.work) (fun s => s.sym)
              (.goto (fun _ => lblC M Phase.idxLoop)))
            (.goto (fun _ => lblC M Phase.idxClearCnt))))
        (.peek (Sum.inr Ctl.xFwd) (fun s o => { s with bit := o.getD false })
          (.goto (fun _ => lblC M Phase.idxRestore))))
  | Phase.idxClearCnt =>
    .pop (Sum.inr Ctl.cntK) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.goto (fun _ => lblC M Phase.idxClearCnt))
        (.goto (fun _ => lblC M Phase.idxRestore)))
  | Phase.idxRestore =>
    .peek (Sum.inr Ctl.work) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.work) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.xFwd) (fun s => s.sym)
            (.goto (fun _ => lblC M Phase.idxRestore))))
        (.goto (fun _ => lblC M Phase.revX)))
  | Phase.revX =>
    .peek (Sum.inr Ctl.xFwd) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.xFwd) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.work) (fun s => s.sym)
            (.goto (fun _ => lblC M Phase.revX))))
        (.goto (fun _ => lblC M Phase.prepM)))
  | Phase.prepM =>
    .peek (Sum.inr Ctl.work) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.work) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inl M.k₀) (fun _ => inA.invFun false)
            (.push (Sum.inl M.k₀) (fun s => inA.invFun s.sym)
              (.push (Sum.inl M.k₀) (fun _ => inA.invFun true)
                (.goto (fun _ => lblC M Phase.prepM))))))
        (.goto (fun _ => lblC M Phase.startRunM)))
  | Phase.startRunM =>
    .load (fun s => { s with ms := M.initialState })
      (.goto (fun _ => lblM M M.main))
  | Phase.collectLoop =>
    .peek (Sum.inl M.k₁) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.peek (Sum.inr Ctl.cntL) (fun s o => { s with flag := o.isSome })
          (.branch (fun s => s.flag)
            (.pop (Sum.inr Ctl.cntL) (fun s _ => s)
              (.pop (Sum.inl M.k₁) (fun s _ => s)
                (.pop (Sum.inl M.k₁) (fun s o => { s with sym := (o.map outA).getD false })
                  (.pop (Sum.inl M.k₁) (fun s _ => s)
                    (.push (Sum.inr Ctl.outRev) (fun s => s.sym)
                      (.goto (fun _ => lblC M Phase.collectLoop)))))))
            (.goto (fun _ => lblC M Phase.cleanMOut))))
        (.goto (fun _ => lblC M Phase.appendT)))
  | Phase.appendT =>
    .peek (Sum.inr Ctl.tFwd) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.peek (Sum.inr Ctl.cntL) (fun s o => { s with flag := o.isSome })
          (.branch (fun s => s.flag)
            (.pop (Sum.inr Ctl.cntL) (fun s _ => s)
              (.pop (Sum.inr Ctl.tFwd) (fun s o => { s with sym := o.getD false })
                (.push (Sum.inr Ctl.outRev) (fun s => s.sym)
                  (.goto (fun _ => lblC M Phase.appendT)))))
            (.goto (fun _ => lblC M Phase.cleanMOut))))
        (.goto (fun _ => lblC M Phase.appendBit)))
  | Phase.appendBit =>
    .peek (Sum.inr Ctl.cntL) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.cntL) (fun s _ => s)
          (.push (Sum.inr Ctl.outRev) (fun s => s.bit)
            (.goto (fun _ => lblC M Phase.appendH))))
        (.goto (fun _ => lblC M Phase.cleanMOut)))
  | Phase.appendH =>
    .peek (Sum.inr Ctl.cntL) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.cntL) (fun s _ => s)
          (.push (Sum.inr Ctl.outRev) (fun s => s.h)
            (.goto (fun _ => lblC M Phase.cleanMOut))))
        (.goto (fun _ => lblC M Phase.cleanMOut)))
  | Phase.cleanMOut =>
    .peek (Sum.inl M.k₁) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inl M.k₁) (fun s _ => s)
          (.goto (fun _ => lblC M Phase.cleanMOut)))
        (.goto (fun _ => lblC M Phase.cleanT)))
  | Phase.cleanT =>
    .peek (Sum.inr Ctl.tFwd) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.tFwd) (fun s _ => s)
          (.goto (fun _ => lblC M Phase.cleanT)))
        (.goto (fun _ => lblC M Phase.cleanL)))
  | Phase.cleanL =>
    .peek (Sum.inr Ctl.cntL) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.cntL) (fun s _ => s)
          (.goto (fun _ => lblC M Phase.cleanL)))
        (.goto (fun _ => lblC M Phase.emitOut)))
  | Phase.emitOut =>
    .peek (Sum.inr Ctl.outRev) (fun s o => { s with flag := o.isSome })
      (.branch (fun s => s.flag)
        (.pop (Sum.inr Ctl.outRev) (fun s o => { s with sym := o.getD false })
          (.push (Sum.inr Ctl.out) (fun _ => false)
            (.push (Sum.inr Ctl.out) (fun s => s.sym)
              (.push (Sum.inr Ctl.out) (fun _ => true)
                (.goto (fun _ => lblC M Phase.emitOut))))))
        (.goto (fun _ => lblC M Phase.done)))
  | Phase.done =>
    .load (fun _ => initSt M) .halt

def prog (M : FinTM2) (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    Lbl M → TM2.Stmt (G M) (Lbl M) (St M)
  | Sum.inl p => ctrlStmt M inA outA p
  | Sum.inr l => liftStmt M (M.m l)

def machine (M : FinTM2) (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) : FinTM2 where
  K := TK M
  k₀ := Sum.inr Ctl.inp
  k₁ := Sum.inr Ctl.out
  Γ := G M
  Λ := Lbl M
  main := lblC M Phase.parse0
  σ := St M
  initialState := initSt M
  Γk₀Fin := by change Fintype Bool; infer_instance
  m := prog M inA outA

section PhaseSteps

variable {M : FinTM2} (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)

lemma step_parse0_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hinp : C.inp = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.parse0)) s C S) =
      some (mkCfg M (some (lblC M Phase.decodeR))
        { s with flag := false }
        { C with cntL := () :: C.cntL } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hinp, Function.update,
    update_ctl, setCtl]

lemma step_parse0_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (h : Bool) (rest : List Bool) (hinp : C.inp = true :: h :: false :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.parse0)) s C S) =
      some (mkCfg M (some (lblC M Phase.decodeR))
        { s with flag := true, h := h }
        { C with inp := rest, cntL := () :: () :: C.cntL } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hinp, Function.update,
    update_ctl, setCtl]

lemma step_decodeR_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hinp : C.inp = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.decodeR)) s C S) =
      some (mkCfg M (some (lblC M Phase.divStep))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hinp, Function.update,
    update_ctl, setCtl]

lemma step_decodeR_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hinp : C.inp = true :: b :: false :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.decodeR)) s C S) =
      some (mkCfg M (some (lblC M Phase.decodeR))
        { s with flag := true, sym := b }
        { C with inp := rest, rRev := b :: C.rRev,
                 cntN := () :: C.cntN, cntL := () :: C.cntL } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hinp, Function.update,
    update_ctl, setCtl]

lemma step_divStep_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hcnt : C.cntN = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.divStep)) s C S) =
      some (mkCfg M (some (lblC M Phase.moveT))
        { s with flag := false } { C with cntN := [] } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hcnt, Function.update,
    update_ctl, setCtl]

lemma step_divStep_one (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hcnt : C.cntN = [()]) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.divStep)) s C S) =
      some (mkCfg M (some (lblC M Phase.moveT))
        { s with flag := false }
        { C with cntN := [], cntT := () :: C.cntT } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hcnt, Function.update,
    update_ctl, setCtl]

lemma step_divStep_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (rest : List Unit) (hcnt : C.cntN = () :: () :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.divStep)) s C S) =
      some (mkCfg M (some (lblC M Phase.divStep))
        { s with flag := true }
        { C with cntN := rest, cntT := () :: C.cntT } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hcnt, Function.update,
    update_ctl, setCtl]

lemma step_moveT_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hcnt : C.cntT = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.moveT)) s C S) =
      some (mkCfg M (some (lblC M Phase.xToFwd))
        { s with flag := false } { C with cntT := [] } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hcnt, Function.update,
    update_ctl, setCtl]

lemma step_moveT_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (rest : List Unit) (b : Bool) (rrest : List Bool)
    (hcnt : C.cntT = () :: rest) (hr : C.rRev = b :: rrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.moveT)) s C S) =
      some (mkCfg M (some (lblC M Phase.moveT))
        { s with flag := true, sym := b }
        { C with cntT := rest, rRev := rrest, tFwd := b :: C.tFwd } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hcnt, hr, Function.update,
    update_ctl, setCtl]

lemma step_xToFwd_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hr : C.rRev = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.xToFwd)) s C S) =
      some (mkCfg M (some (lblC M Phase.countTLoop))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hr, Function.update,
    update_ctl, setCtl]

lemma step_xToFwd_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hr : C.rRev = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.xToFwd)) s C S) =
      some (mkCfg M (some (lblC M Phase.xToFwd))
        { s with flag := true, sym := b }
        { C with rRev := rest, xFwd := b :: C.xFwd } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hr, Function.update,
    update_ctl, setCtl]
lemma step_countTLoop_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (ht : C.tFwd = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.countTLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.restoreT))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_countTLoop_true (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (rest : List Bool) (ht : C.tFwd = true :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.countTLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.countTLoop))
        { s with flag := true, sym := true }
        { C with tFwd := rest, work := true :: C.work,
                 cntK := () :: C.cntK } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_countTLoop_false (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (rest : List Bool) (ht : C.tFwd = false :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.countTLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.countTLoop))
        { s with flag := true, sym := false }
        { C with tFwd := rest, work := false :: C.work } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_restoreT_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hw : C.work = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreT)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxLoop))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl]

lemma step_restoreT_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hw : C.work = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.restoreT)) s C S) =
      some (mkCfg M (some (lblC M Phase.restoreT))
        { s with flag := true, sym := b }
        { C with work := rest, tFwd := b :: C.tFwd } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl]

lemma step_idxLoop_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hk : C.cntK = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxRestore))
        { s with flag := false, bit := (C.xFwd.head?).getD false }
        { C with cntK := [] } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hk, Function.update,
    update_ctl, setCtl]

lemma step_idxLoop_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (krest : List Unit) (b : Bool) (xrest : List Bool)
    (hk : C.cntK = () :: krest) (hx : C.xFwd = b :: xrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxLoop))
        { s with flag := true, sym := b }
        { C with cntK := krest, xFwd := xrest, work := b :: C.work } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hk, hx, Function.update,
    update_ctl, setCtl]

lemma step_idxLoop_emptyX (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (krest : List Unit) (hk : C.cntK = () :: krest) (hx : C.xFwd = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxClearCnt))
        { s with flag := false, sym := false }
        { C with cntK := krest, xFwd := [] } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hk, hx, Function.update,
    update_ctl, setCtl]

lemma step_idxClearCnt_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hk : C.cntK = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxClearCnt)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxRestore))
        { s with flag := false } { C with cntK := [] } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hk, Function.update,
    update_ctl, setCtl]

lemma step_idxClearCnt_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (krest : List Unit) (hk : C.cntK = () :: krest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxClearCnt)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxClearCnt))
        { s with flag := true } { C with cntK := krest } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hk, Function.update,
    update_ctl, setCtl]

lemma step_idxRestore_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hw : C.work = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxRestore)) s C S) =
      some (mkCfg M (some (lblC M Phase.revX))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl]

lemma step_idxRestore_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hw : C.work = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.idxRestore)) s C S) =
      some (mkCfg M (some (lblC M Phase.idxRestore))
        { s with flag := true, sym := b }
        { C with work := rest, xFwd := b :: C.xFwd } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl]
lemma step_revX_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hx : C.xFwd = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.revX)) s C S) =
      some (mkCfg M (some (lblC M Phase.prepM))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hx, Function.update,
    update_ctl, setCtl]

lemma step_revX_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hx : C.xFwd = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.revX)) s C S) =
      some (mkCfg M (some (lblC M Phase.revX))
        { s with flag := true, sym := b }
        { C with xFwd := rest, work := b :: C.work } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hx, Function.update,
    update_ctl, setCtl]

lemma step_prepM_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hw : C.work = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.prepM)) s C S) =
      some (mkCfg M (some (lblC M Phase.startRunM))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl]

lemma step_prepM_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hw : C.work = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.prepM)) s C S) =
      some (mkCfg M (some (lblC M Phase.prepM))
        { s with flag := true, sym := b }
        { C with work := rest }
        (Function.update S M.k₀
          (inA.invFun true :: inA.invFun b :: inA.invFun false :: S M.k₀))) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hw, Function.update,
    update_ctl, setCtl, update_inl]

lemma step_startRunM (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.startRunM)) s C S) =
      some (mkCfg M (some (lblM M M.main))
        { s with ms := M.initialState } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, lblM, TM2.step, TM2.stepAux, mix, Function.update]

lemma step_collectLoop_nilM (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hS : S M.k₁ = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.collectLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.appendT))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hS, Function.update,
    update_ctl, setCtl]

lemma step_collectLoop_nilL (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (e : M.Γ M.k₁) (rest : List (M.Γ M.k₁))
    (hS : S M.k₁ = e :: rest) (hL : C.cntL = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.collectLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hS, hL, Function.update,
    update_ctl, setCtl]

lemma step_collectLoop_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (e1 e2 e3 : M.Γ M.k₁) (rest : List (M.Γ M.k₁)) (lrest : List Unit)
    (hS : S M.k₁ = e1 :: e2 :: e3 :: rest) (hL : C.cntL = () :: lrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.collectLoop)) s C S) =
      some (mkCfg M (some (lblC M Phase.collectLoop))
        { s with flag := true, sym := outA e2 }
        { C with cntL := lrest, outRev := outA e2 :: C.outRev }
        (Function.update S M.k₁ rest)) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hS, hL, Function.update,
    update_ctl, setCtl, update_inl]
lemma step_appendT_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (ht : C.tFwd = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendT)) s C S) =
      some (mkCfg M (some (lblC M Phase.appendBit))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_appendT_nilL (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (ht : C.tFwd = b :: rest) (hL : C.cntL = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendT)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, hL, Function.update,
    update_ctl, setCtl]

lemma step_appendT_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (lrest : List Unit)
    (ht : C.tFwd = b :: rest) (hL : C.cntL = () :: lrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendT)) s C S) =
      some (mkCfg M (some (lblC M Phase.appendT))
        { s with flag := true, sym := b }
        { C with tFwd := rest, cntL := lrest, outRev := b :: C.outRev } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, hL, Function.update,
    update_ctl, setCtl]

lemma step_appendBit_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hL : C.cntL = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendBit)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]

lemma step_appendBit_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (lrest : List Unit) (hL : C.cntL = () :: lrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendBit)) s C S) =
      some (mkCfg M (some (lblC M Phase.appendH))
        { s with flag := true }
        { C with cntL := lrest, outRev := s.bit :: C.outRev } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]

lemma step_appendH_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hL : C.cntL = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendH)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]

lemma step_appendH_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (lrest : List Unit) (hL : C.cntL = () :: lrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.appendH)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := true }
        { C with cntL := lrest, outRev := s.h :: C.outRev } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]

lemma step_cleanMOut_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hS : S M.k₁ = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanMOut)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanT))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hS, Function.update,
    update_ctl, setCtl]

lemma step_cleanMOut_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (e : M.Γ M.k₁) (rest : List (M.Γ M.k₁)) (hS : S M.k₁ = e :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanMOut)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanMOut))
        { s with flag := true } C (Function.update S M.k₁ rest)) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hS, Function.update,
    update_ctl, setCtl, update_inl]

lemma step_cleanT_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (ht : C.tFwd = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanT)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanL))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_cleanT_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (ht : C.tFwd = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanT)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanT))
        { s with flag := true } { C with tFwd := rest } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, ht, Function.update,
    update_ctl, setCtl]

lemma step_cleanL_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hL : C.cntL = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanL)) s C S) =
      some (mkCfg M (some (lblC M Phase.emitOut))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]

lemma step_cleanL_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (lrest : List Unit) (hL : C.cntL = () :: lrest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.cleanL)) s C S) =
      some (mkCfg M (some (lblC M Phase.cleanL))
        { s with flag := true } { C with cntL := lrest } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hL, Function.update,
    update_ctl, setCtl]
lemma step_emitOut_nil (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (hO : C.outRev = []) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.emitOut)) s C S) =
      some (mkCfg M (some (lblC M Phase.done))
        { s with flag := false } C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hO, Function.update,
    update_ctl, setCtl]

lemma step_emitOut_cons (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k))
    (b : Bool) (rest : List Bool) (hO : C.outRev = b :: rest) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.emitOut)) s C S) =
      some (mkCfg M (some (lblC M Phase.emitOut))
        { s with flag := true, sym := b }
        { C with outRev := rest, out := true :: b :: false :: C.out } S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix, hO, Function.update,
    update_ctl, setCtl]

lemma step_done (s : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA)
      (mkCfg M (some (lblC M Phase.done)) s C S) =
      some (mkCfg M none (initSt M) C S) := by
  simp [prog, ctrlStmt, mkCfg, lblC, TM2.step, TM2.stepAux, mix]

end PhaseSteps

section EmbedM

variable {M : FinTM2} (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)

def embedM (s : St M) (C : CS M) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (G M) (Lbl M) (St M) where
  l := match c.l with
    | none => some (lblC M Phase.collectLoop)
    | some l => some (lblM M l)
  var := { s with ms := c.var }
  stk := mix M C c.stk

lemma embedM_none (s : St M) (C : CS M) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    embedM s C ⟨none, v, S⟩ =
      mkCfg M (some (lblC M Phase.collectLoop)) { s with ms := v } C S := by
  rfl

lemma stepAux_liftStmt (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : St M)
    (C : CS M) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) { s with ms := v } (mix M C S) =
      embedM s C (TM2.stepAux q v S) := by
  induction q generalizing v s S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, update_inl]
    exact ih v s (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S k).head?) s S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, update_inl]
    exact ih (f v (S k).head?) s (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) s S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v with
    | false => exact ih₂ v s S
    | true => exact ih₁ v s S
  | goto f =>
    simp [liftStmt, TM2.stepAux, embedM, lblM]
  | halt =>
    simp [liftStmt, TM2.stepAux, embedM, lblC]

lemma step_embedM (s : St M) (C : CS M) (l : M.Λ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.step (prog M inA outA) (embedM s C ⟨some l, v, S⟩) =
      some (embedM s C (TM2.stepAux (M.m l) v S)) := by
  simp only [TM2.step, prog, embedM, lblM, Option.some.injEq]
  congr 1
  exact stepAux_liftStmt (M := M) (M.m l) v s C S

lemma simulateM (s : St M) (C : CS M) :
    ∀ (n : ℕ) (cfg1 cfg2 : TM2.Cfg M.Γ M.Λ M.σ),
      (flip Option.bind (TM2.step M.m))^[n] (some cfg1) = some cfg2 →
      EvalsIn (TM2.step (prog M inA outA))
        (embedM s C cfg1) (some (embedM s C cfg2)) n
  | 0, cfg1, cfg2, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨EvalsToInTime.refl _ _⟩
  | n + 1, cfg1, cfg2, h => by
    rw [Function.iterate_succ_apply] at h
    rcases cfg1 with ⟨l, v, S⟩
    cases l with
    | none =>
      have hiter_none : ∀ k : ℕ,
          (flip Option.bind (TM2.step M.m))^[k]
            (none : Option (TM2.Cfg M.Γ M.Λ M.σ)) = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply]
          exact ih
      have h0 : (flip Option.bind (TM2.step M.m))
          (some (⟨none, v, S⟩ : TM2.Cfg M.Γ M.Λ M.σ)) = none := rfl
      rw [h0, hiter_none] at h
      cases h
    | some lab =>
      have hsome : (flip Option.bind (TM2.step M.m))
          (some (⟨some lab, v, S⟩ : TM2.Cfg M.Γ M.Λ M.σ)) =
          some (TM2.stepAux (M.m lab) v S) := rfl
      rw [hsome] at h
      have hstep := step_embedM inA outA s C lab v S
      have h1 : EvalsIn (TM2.step (prog M inA outA))
          (embedM s C ⟨some lab, v, S⟩)
          (some (embedM s C (TM2.stepAux (M.m lab) v S))) 1 :=
        evalsStep hstep
      have hrest := simulateM s C n (TM2.stepAux (M.m lab) v S) cfg2 h
      have htr := evalsTrans h1 hrest
      simpa [Nat.add_comm] using htr

end EmbedM

section Bounds

variable {M : FinTM2}

def stmtPushMax {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushMax q
  | .peek _ _ q => stmtPushMax q
  | .pop _ _ q => stmtPushMax q
  | .load _ q => stmtPushMax q
  | .branch _ q₁ q₂ => max (stmtPushMax q₁) (stmtPushMax q₂)
  | .goto _ => 0
  | .halt => 0

def totalLen (S : ∀ k : M.K, List (M.Γ k)) : ℕ :=
  ∑ k ∈ (Finset.univ : Finset M.K), (S k).length

lemma totalLen_update_add (S : ∀ k : M.K, List (M.Γ k)) (k : M.K)
    (L : List (M.Γ k)) :
    totalLen (Function.update S k L) + (S k).length = totalLen S + L.length := by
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
    totalLen (Function.update S k (a :: S k)) = totalLen S + 1 := by
  have h := totalLen_update_add S k (a :: S k)
  simp [List.length_cons] at h
  omega

lemma totalLen_update_tail_le (S : ∀ k : M.K, List (M.Γ k)) (k : M.K) :
    totalLen (Function.update S k (S k).tail) ≤ totalLen S := by
  have h := totalLen_update_add S k (S k).tail
  have hlen : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

lemma stepAux_totalLen_le (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    totalLen (TM2.stepAux q v S).stk ≤ totalLen S + stmtPushMax q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    have h := ih v (Function.update S k (f v :: S k))
    have hup := totalLen_update_cons S k (f v)
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hup := totalLen_update_tail_le S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushMax]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushMax]
    cases f v with
    | false =>
      exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    | true =>
      exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushMax]
  | halt =>
    simp [TM2.stepAux, stmtPushMax]

def Mpush (M : FinTM2) : ℕ :=
  ∑ l : M.Λ, stmtPushMax (M.m l)

lemma stmtPushMax_le_Mpush (l : M.Λ) : stmtPushMax (M.m l) ≤ Mpush M := by
  unfold Mpush
  exact Finset.single_le_sum (f := fun x : M.Λ => stmtPushMax (M.m x))
    (fun x _ => Nat.zero_le (stmtPushMax (M.m x))) (Finset.mem_univ l)

lemma stepM_totalLen_le (l : M.Λ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    totalLen (TM2.stepAux (M.m l) v S).stk ≤ totalLen S + Mpush M :=
  le_trans (stepAux_totalLen_le (M.m l) v S)
    (Nat.add_le_add_left (stmtPushMax_le_Mpush l) _)

lemma iter_totalLen_le (c : TM2.Cfg M.Γ M.Λ M.σ) :
    ∀ (k : ℕ) (c' : TM2.Cfg M.Γ M.Λ M.σ),
      (flip Option.bind (TM2.step M.m))^[k] (some c) = some c' →
      totalLen c'.stk ≤ totalLen c.stk + k * Mpush M := by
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
      have h2 : totalLen c'.stk ≤ totalLen c1.stk + Mpush M := by
        rcases c1 with ⟨l, v, S⟩
        cases l with
        | none => simp [TM2.step] at hstep
        | some lab =>
          simp only [TM2.step, Option.some.injEq] at hstep
          subst hstep
          exact stepM_totalLen_le lab v S
      calc totalLen c'.stk ≤ totalLen c1.stk + Mpush M := h2
        _ ≤ totalLen c.stk + k * Mpush M + Mpush M := Nat.add_le_add_right h1 _
        _ = totalLen c.stk + (k + 1) * Mpush M := by ring

end Bounds

section RunLemmas

variable {M : FinTM2} (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)

lemma replicate_append_single {α : Type*} (n : ℕ) (a : α) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a :=
  (List.replicate_succ' (n := n) (a := a)).symm

lemma replicate_succ_append {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ (a :: l) = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons a) ih

lemma run_decodeR (r : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ k : M.K, List (M.Γ k)),
      C.inp = bitEncode r →
      ∃ v' : St M, v'.ms = v.ms ∧ v'.h = v.h ∧ v'.bit = v.bit ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.decodeR)) v C S)
          (some (mkCfg M (some (lblC M Phase.divStep)) v'
            { C with inp := [], rRev := r.reverse ++ C.rRev,
                     cntN := List.replicate r.length () ++ C.cntN,
                     cntL := List.replicate r.length () ++ C.cntL } S))
          (r.length + 1) := by
  induction r with
  | nil =>
    intro v C S hinp
    have hstep := step_decodeR_nil (M := M) inA outA v C S (by simpa [bitEncode_list_nil] using hinp)
    refine ⟨{ v with flag := false }, rfl, rfl, rfl, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = { C with inp := [], rRev := ([] : List Bool).reverse ++ C.rRev, cntN := List.replicate ([] : List Bool).length () ++ C.cntN, cntL := List.replicate ([] : List Bool).length () ++ C.cntL } := by
      have hinp0 : C.inp = [] := by simpa [bitEncode_list_nil] using hinp
      apply cs_ext <;> simp [hinp0]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.divStep)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa [bitEncode_list_nil] using h1
  | cons b rest ih =>
    intro v C S hinp
    have hinp' : C.inp = true :: b :: false :: bitEncode rest := by
      rw [bitEncode_list_cons] at hinp
      exact hinp
    have hstep := step_decodeR_cons (M := M) inA outA v C S b (bitEncode rest) hinp'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with inp := bitEncode rest, rRev := b :: C.rRev, cntN := () :: C.cntN, cntL := () :: C.cntL }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hms, hh, hbit, hev⟩
    refine ⟨v2, hms.trans rfl, hh.trans rfl, hbit.trans rfl, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hdest : mkCfg M (some (lblC M Phase.divStep)) v2
        { C1 with inp := [], rRev := rest.reverse ++ C1.rRev,
                  cntN := List.replicate rest.length () ++ C1.cntN,
                  cntL := List.replicate rest.length () ++ C1.cntL } S =
        mkCfg M (some (lblC M Phase.divStep)) v2
          { C with inp := [], rRev := (b :: rest).reverse ++ C.rRev,
                   cntN := List.replicate (b :: rest).length () ++ C.cntN,
                   cntL := List.replicate (b :: rest).length () ++ C.cntL } S := by
      have hC : ({ C1 with inp := [], rRev := rest.reverse ++ C1.rRev, cntN := List.replicate rest.length () ++ C1.cntN, cntL := List.replicate rest.length () ++ C1.cntL } : CS M) =
                ({ C with inp := [], rRev := (b :: rest).reverse ++ C.rRev, cntN := List.replicate (b :: rest).length () ++ C.cntN, cntL := List.replicate (b :: rest).length () ++ C.cntL } : CS M) := by
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc, replicate_succ_append]
      exact congrArg (fun C' => mkCfg M (some (lblC M Phase.divStep)) v2 C' S) hC
    rw [hdest] at hcomb
    have hstepcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp; omega
    rw [← hstepcount]
    exact hcomb

lemma run_divStep (k : ℕ) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntN = List.replicate k () →
      ∃ v' : St M, v'.ms = v.ms ∧ v'.h = v.h ∧ v'.bit = v.bit ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.divStep)) v C S)
          (some (mkCfg M (some (lblC M Phase.moveT)) v'
            { C with cntN := [], cntT := List.replicate ((k + 1) / 2) () ++ C.cntT } S))
          (k / 2 + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v C S hcnt
    match k with
    | 0 =>
      have hstep := step_divStep_nil (M := M) inA outA v C S (by simpa using hcnt)
      have h1 := evalsStep hstep
      refine ⟨{ v with flag := false }, rfl, rfl, rfl, ?_⟩
      have hC : ({ C with cntN := [] } : CS M) = ({ C with cntN := [], cntT := List.replicate ((0 + 1) / 2) () ++ C.cntT } : CS M) := by
        apply cs_ext <;> simp
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.moveT)) { v with flag := false } C' S) hC
      rw [hdest] at h1
      simpa using h1
    | 1 =>
      have hcnt1 : C.cntN = [()] := by simpa using hcnt
      have hstep := step_divStep_one (M := M) inA outA v C S hcnt1
      have h1 := evalsStep hstep
      refine ⟨{ v with flag := false }, rfl, rfl, rfl, ?_⟩
      have hC : ({ C with cntN := [], cntT := () :: C.cntT } : CS M) = ({ C with cntN := [], cntT := List.replicate ((1 + 1) / 2) () ++ C.cntT } : CS M) := by
        apply cs_ext <;> simp
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.moveT)) { v with flag := false } C' S) hC
      rw [hdest] at h1
      simpa using h1
    | k + 2 =>
      have hcnt2 : C.cntN = () :: () :: List.replicate k () := by
        rw [hcnt]
        simp [List.replicate_succ]
      have hstep := step_divStep_cons (M := M) inA outA v C S (List.replicate k ()) hcnt2
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true }
      let C1 : CS M := { C with cntN := List.replicate k (), cntT := () :: C.cntT }
      have h2 := ih k (by omega) v1 C1 S (by simp [C1])
      rcases h2 with ⟨v2, hms, hh, hbit, hev⟩
      refine ⟨v2, hms.trans rfl, hh.trans rfl, hbit.trans rfl, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hk : (k + 1) / 2 + 1 = (k + 2 + 1) / 2 := by omega
      have hrep : List.replicate ((k + 1) / 2) () ++ (() :: C.cntT) =
          List.replicate ((k + 2 + 1) / 2) () ++ C.cntT := by
        rw [replicate_succ_append, hk]
      have hC : ({ C1 with cntN := [], cntT := List.replicate ((k + 1) / 2) () ++ C1.cntT } : CS M) =
                ({ C with cntN := [], cntT := List.replicate ((k + 2 + 1) / 2) () ++ C.cntT } : CS M) := by
        apply cs_ext <;> simp [C1, hrep]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.moveT)) v2 C' S) hC
      rw [hdest] at hcomb
      have hsteps : 1 + (k / 2 + 1) = (k + 2) / 2 + 1 := by omega
      rw [← hsteps]
      exact hcomb
lemma run_moveT (c : List Unit) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntT = c → c.length ≤ C.rRev.length →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.moveT)) v C S)
          (some (mkCfg M (some (lblC M Phase.xToFwd)) v'
            { C with cntT := [], rRev := C.rRev.drop c.length,
                     tFwd := (C.rRev.take c.length).reverse ++ C.tFwd } S))
          (c.length + 1) := by
  induction c with
  | nil =>
    intro v C S hcnt hlen
    have hstep := step_moveT_nil (M := M) inA outA v C S (by simpa using hcnt)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    simpa using h1
  | cons u rest ih =>
    intro v C S hcnt hlen
    cases u
    have hlen_succ : rest.length + 1 ≤ C.rRev.length := by simpa using hlen
    have hrvpos : 0 < C.rRev.length := by omega
    cases hrv : C.rRev with
    | nil => simp [hrv] at hrvpos
    | cons b srcRest =>
      have hcnt' : C.cntT = () :: rest := by simpa using hcnt
      have hstep := step_moveT_cons (M := M) inA outA v C S rest b srcRest hcnt' hrv
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := b }
      let C1 : CS M := { C with cntT := rest, rRev := srcRest, tFwd := b :: C.tFwd }
      have hsrc : rest.length + 1 ≤ srcRest.length + 1 := by simpa [hrv] using hlen_succ
      have hlen1 : rest.length ≤ C1.rRev.length := by
        simp [C1, hrv]
        omega
      have h2 := ih v1 C1 S (by simp [C1]) hlen1
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hC : ({ C1 with cntT := [], rRev := C1.rRev.drop rest.length, tFwd := (C1.rRev.take rest.length).reverse ++ C1.tFwd } : CS M) = ({ C with cntT := [], rRev := C.rRev.drop (rest.length + 1), tFwd := (C.rRev.take (rest.length + 1)).reverse ++ C.tFwd } : CS M) := by
        apply cs_ext <;> simp [C1, hrv, List.take_succ_cons, List.reverse_cons, List.append_assoc]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.xToFwd)) v2 C' S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (rest.length + 1) = rest.length + 1 + 1 := by omega
      rw [hcount] at hcomb
      simpa [List.length_cons, hrv] using hcomb
lemma run_xToFwd (src : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.rRev = src →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.xToFwd)) v C S)
          (some (mkCfg M (some (lblC M Phase.countTLoop)) v'
            { C with rRev := [], xFwd := src.reverse ++ C.xFwd } S))
          (src.length + 1) := by
  induction src with
  | nil =>
    intro v C S hsrc
    have hstep := step_xToFwd_nil (M := M) inA outA v C S (by simpa using hsrc)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with rRev := [], xFwd := ([] : List Bool).reverse ++ C.xFwd } : CS M) := by
      apply cs_ext <;> simp [hsrc]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.countTLoop)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hsrc
    have hsrc' : C.rRev = b :: rest := by simpa using hsrc
    have hstep := step_xToFwd_cons (M := M) inA outA v C S b rest hsrc'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with rRev := rest, xFwd := b :: C.xFwd }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with rRev := [], xFwd := rest.reverse ++ C1.xFwd } : CS M) =
        ({ C with rRev := [], xFwd := (b :: rest).reverse ++ C.xFwd } : CS M) := by
      apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.countTLoop)) v2 C' S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [← hcount]
    exact hcomb
lemma run_countT (tf : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = tf →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.countTLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.restoreT)) v'
            { C with tFwd := [], work := tf.reverse ++ C.work,
                     cntK := List.replicate (tf.count true) () ++ C.cntK } S))
          (tf.length + 1) := by
  induction tf with
  | nil =>
    intro v C S htf
    have hstep := step_countTLoop_nil (M := M) inA outA v C S (by simpa using htf)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with tFwd := [], work := ([] : List Bool).reverse ++ C.work, cntK := List.replicate (([] : List Bool).count true) () ++ C.cntK } : CS M) := by
      apply cs_ext <;> simp [htf]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.restoreT)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S htf
    have htf' : C.tFwd = b :: rest := by simpa using htf
    cases b with
    | false =>
      have hstep := step_countTLoop_false (M := M) inA outA v C S rest htf'
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := false }
      let C1 : CS M := { C with tFwd := rest, work := false :: C.work }
      have h2 := ih v1 C1 S (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true false) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hC : ({ C1 with tFwd := [], work := rest.reverse ++ C1.work, cntK := List.replicate (rest.count true) () ++ C1.cntK } : CS M) =
          ({ C with tFwd := [], work := (false :: rest).reverse ++ C.work, cntK := List.replicate ((false :: rest).count true) () ++ C.cntK } : CS M) := by
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.restoreT)) v2 C' S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (rest.length + 1) = (false :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb
    | true =>
      have hstep := step_countTLoop_true (M := M) inA outA v C S rest htf'
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := true }
      let C1 : CS M := { C with tFwd := rest, work := true :: C.work, cntK := () :: C.cntK }
      have h2 := ih v1 C1 S (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true true) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hrep : List.replicate (rest.count true) () ++ (() :: C.cntK) =
          List.replicate ((true :: rest).count true) () ++ C.cntK := by
        rw [replicate_succ_append]
        congr 1
        simp
      have hC : ({ C1 with tFwd := [], work := rest.reverse ++ C1.work, cntK := List.replicate (rest.count true) () ++ C1.cntK } : CS M) =
          ({ C with tFwd := [], work := (true :: rest).reverse ++ C.work, cntK := List.replicate ((true :: rest).count true) () ++ C.cntK } : CS M) := by
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc, hrep]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.restoreT)) v2 C' S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (rest.length + 1) = (true :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb

lemma run_restoreT (w : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.work = w →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.restoreT)) v C S)
          (some (mkCfg M (some (lblC M Phase.idxLoop)) v'
            { C with work := [], tFwd := w.reverse ++ C.tFwd } S))
          (w.length + 1) := by
  induction w with
  | nil =>
    intro v C S hw
    have hstep := step_restoreT_nil (M := M) inA outA v C S (by simpa using hw)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with work := [], tFwd := ([] : List Bool).reverse ++ C.tFwd } : CS M) := by
      apply cs_ext <;> simp [hw]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxLoop)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hw
    have hw' : C.work = b :: rest := by simpa using hw
    have hstep := step_restoreT_cons (M := M) inA outA v C S b rest hw'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with work := rest, tFwd := b :: C.tFwd }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with work := [], tFwd := rest.reverse ++ C1.tFwd } : CS M) =
        ({ C with work := [], tFwd := (b :: rest).reverse ++ C.tFwd } : CS M) := by
      apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxLoop)) v2 C' S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb
lemma run_idxClearCnt (c : List Unit) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntK = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.idxClearCnt)) v C S)
          (some (mkCfg M (some (lblC M Phase.idxRestore)) v'
            { C with cntK := [] } S))
          (c.length + 1) := by
  induction c with
  | nil =>
    intro v C S hc
    have hstep := step_idxClearCnt_nil (M := M) inA outA v C S (by simpa using hc)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : ({ C with cntK := [] } : CS M) = ({ C with cntK := [] } : CS M) := rfl
    simpa using h1
  | cons u rest ih =>
    intro v C S hc
    cases u
    have hc' : C.cntK = () :: rest := by simpa using hc
    have hstep := step_idxClearCnt_cons (M := M) inA outA v C S rest hc'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true }
    let C1 : CS M := { C with cntK := rest }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flag v true) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with cntK := [] } : CS M) = ({ C with cntK := [] } : CS M) := by
      apply cs_ext <;> simp [C1]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxRestore)) v2 C' S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (() :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb

lemma run_idxRestore (w : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.work = w →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.idxRestore)) v C S)
          (some (mkCfg M (some (lblC M Phase.revX)) v'
            { C with work := [], xFwd := w.reverse ++ C.xFwd } S))
          (w.length + 1) := by
  induction w with
  | nil =>
    intro v C S hw
    have hstep := step_idxRestore_nil (M := M) inA outA v C S (by simpa using hw)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with work := [], xFwd := ([] : List Bool).reverse ++ C.xFwd } : CS M) := by
      apply cs_ext <;> simp [hw]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.revX)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hw
    have hw' : C.work = b :: rest := by simpa using hw
    have hstep := step_idxRestore_cons (M := M) inA outA v C S b rest hw'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with work := rest, xFwd := b :: C.xFwd }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with work := [], xFwd := rest.reverse ++ C1.xFwd } : CS M) =
        ({ C with work := [], xFwd := (b :: rest).reverse ++ C.xFwd } : CS M) := by
      apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.revX)) v2 C' S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb
lemma run_idxLoop_le (k : ℕ) (x : List Bool) (hk : k ≤ x.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntK = List.replicate k () → C.xFwd = x →
      ∃ v' : St M, v'.ms = v.ms ∧ v'.h = v.h ∧
        v'.bit = (x[k]?).getD false ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.idxLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.idxRestore)) v'
            { C with cntK := [], xFwd := x.drop k,
                     work := (x.take k).reverse ++ C.work } S))
          (k + 1) := by
  induction k generalizing x with
  | zero =>
    intro v C S hc hx
    have hc0 : C.cntK = [] := by simpa using hc
    have hstep := step_idxLoop_nil (M := M) inA outA v C S hc0
    have h1 := evalsStep hstep
    refine ⟨{ v with flag := false, bit := (C.xFwd.head?).getD false }, rfl, rfl, ?_, ?_⟩
    · cases x with
      | nil => simp [hx]
      | cons b rest => simp [hx]
    · have hC : ({ C with cntK := [] } : CS M) =
          ({ C with cntK := [], xFwd := x.drop 0, work := (x.take 0).reverse ++ C.work } : CS M) := by
        apply cs_ext <;> simp [hx]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxRestore))
        { v with flag := false, bit := (C.xFwd.head?).getD false } C' S) hC
      rw [hdest] at h1
      simpa using h1
  | succ k ih =>
    intro v C S hc hx
    cases x with
    | nil => simp at hk
    | cons b rest =>
      have hk' : k ≤ rest.length := by simp at hk; omega
      have hc1 : C.cntK = () :: List.replicate k () := by simpa [List.replicate_succ] using hc
      have hx1 : C.xFwd = b :: rest := by simpa using hx
      have hstep := step_idxLoop_cons (M := M) inA outA v C S (List.replicate k ()) b rest hc1 hx1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := b }
      let C1 : CS M := { C with cntK := List.replicate k (), xFwd := rest, work := b :: C.work }
      have h2 := ih rest hk' v1 C1 S (by simp [C1]) (by simp [C1])
      rcases h2 with ⟨v2, hms, hh, hbit, hev⟩
      refine ⟨v2, hms.trans rfl, hh.trans rfl, ?_, ?_⟩
      · simpa [List.getElem?_cons_succ] using hbit
      · have hcomb := evalsTrans h1 hev
        have hC : ({ C1 with cntK := [], xFwd := rest.drop k, work := (rest.take k).reverse ++ C1.work } : CS M) =
            ({ C with cntK := [], xFwd := (b :: rest).drop (k + 1), work := ((b :: rest).take (k + 1)).reverse ++ C.work } : CS M) := by
          apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
        have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxRestore)) v2 C' S) hC
        rw [hdest] at hcomb
        have hcount : 1 + (k + 1) = k + 1 + 1 := by omega
        rw [hcount] at hcomb
        simpa using hcomb
lemma run_idxLoop_gt (k : ℕ) (x : List Bool) (hk : x.length < k) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntK = List.replicate k () → C.xFwd = x →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.idxLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.idxClearCnt)) v'
            { C with cntK := List.replicate (k - x.length - 1) (),
                     xFwd := [], work := x.reverse ++ C.work } S))
          (x.length + 1) := by
  induction x generalizing k with
  | nil =>
    intro v C S hc hx
    cases k with
    | zero => omega
    | succ k' =>
      have hc1 : C.cntK = () :: List.replicate k' () := by
        simpa [List.replicate_succ] using hc
      have hx1 : C.xFwd = [] := by simpa using hx
      have hstep := step_idxLoop_emptyX (M := M) inA outA v C S (List.replicate k' ()) hc1 hx1
      have h1 := evalsStep hstep
      refine ⟨{ v with flag := false, sym := false }, Pres_update_flagsym v false false, ?_⟩
      have hidx : k' + 1 - ([] : List Bool).length - 1 = k' := by simp
      have hC : ({ C with cntK := List.replicate k' (), xFwd := [] } : CS M) =
          ({ C with cntK := List.replicate (k' + 1 - ([] : List Bool).length - 1) (), xFwd := [], work := ([] : List Bool).reverse ++ C.work } : CS M) := by
        rw [hidx]
        apply cs_ext <;> simp
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxClearCnt))
        { v with flag := false, sym := false } C' S) hC
      rw [hdest] at h1
      simpa using h1
  | cons b rest ih =>
    intro v C S hc hx
    cases k with
    | zero => simp at hk
    | succ k' =>
      have hk' : rest.length < k' := by simp at hk; omega
      have hc1 : C.cntK = () :: List.replicate k' () := by
        simpa [List.replicate_succ] using hc
      have hx1 : C.xFwd = b :: rest := by simpa using hx
      have hstep := step_idxLoop_cons (M := M) inA outA v C S (List.replicate k' ()) b rest hc1 hx1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := b }
      let C1 : CS M := { C with cntK := List.replicate k' (), xFwd := rest, work := b :: C.work }
      have h2 := ih k' hk' v1 C1 S (by simp [C1]) (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hki : k' - rest.length - 1 = (k' + 1) - (b :: rest).length - 1 := by
        simp only [List.length_cons]; omega
      have hC : ({ C1 with cntK := List.replicate (k' - rest.length - 1) (), xFwd := [], work := rest.reverse ++ C1.work } : CS M) =
          ({ C with cntK := List.replicate ((k' + 1) - (b :: rest).length - 1) (), xFwd := [], work := (b :: rest).reverse ++ C.work } : CS M) := by
        rw [← hki]
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.idxClearCnt)) v2 C' S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb
lemma run_index (k : ℕ) (x : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntK = List.replicate k () → C.xFwd = x → C.work = [] → v.bit = false →
      ∃ v' : St M, v'.ms = v.ms ∧ v'.h = v.h ∧ v'.bit = (x[k]?).getD false ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.idxLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.revX)) v'
            { C with cntK := [], xFwd := x, work := [] } S))
          (2 * k + 2) := by
  intro v C S hc hx hw hvbit
  by_cases hk : k ≤ x.length
  · have h2 := run_idxLoop_le inA outA k x hk v C S hc hx
    rcases h2 with ⟨v1, hms1, hh1, hbit1, hev1⟩
    let w : List Bool := (x.take k).reverse
    let C1 : CS M := { C with cntK := [], xFwd := x.drop k, work := (x.take k).reverse ++ C.work }
    have hw1 : C1.work = w := by simp [C1, w, hw]
    have h3 := run_idxRestore inA outA w v1 C1 S hw1
    rcases h3 with ⟨v2, hpres2, hev2⟩
    refine ⟨v2, hpres2.1.trans hms1, hpres2.2.1.trans hh1, ?_, ?_⟩
    · exact hpres2.2.2.trans hbit1
    · have hcomb := evalsTrans hev1 hev2
      have hC : ({ C1 with work := [], xFwd := w.reverse ++ C1.xFwd } : CS M) =
          ({ C with cntK := [], xFwd := x, work := [] } : CS M) := by
        apply cs_ext <;> simp [C1, w, List.take_append_drop]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.revX)) v2 C' S) hC
      rw [hdest] at hcomb
      have htake : (x.take k).length = k := by
        rw [List.length_take]
        exact Nat.min_eq_left hk
      have hsteps : (k + 1) + (w.length + 1) = 2 * k + 2 := by
        simp [w, htake]
        omega
      rw [hsteps] at hcomb
      exact hcomb
  · have hgt : x.length < k := by omega
    have h2 := run_idxLoop_gt inA outA k x hgt v C S hc hx
    rcases h2 with ⟨v1, hpres1, hev1⟩
    let c : List Unit := List.replicate (k - x.length - 1) ()
    let C1 : CS M := { C with cntK := List.replicate (k - x.length - 1) (), xFwd := [], work := x.reverse ++ C.work }
    have h3 := run_idxClearCnt inA outA c v1 C1 S (by simp [C1, c])
    rcases h3 with ⟨v2, hpres2, hev2⟩
    let C2 : CS M := { C1 with cntK := [] }
    have hw2 : C2.work = x.reverse := by simp [C2, C1, hw]
    have h4 := run_idxRestore inA outA x.reverse v2 C2 S hw2
    rcases h4 with ⟨v3, hpres3, hev3⟩
    have hpres13 : Pres v v1 := hpres1
    have hpres123 : Pres v v3 := Pres_trans hpres13 (Pres_trans hpres2 hpres3)
    refine ⟨v3, hpres123.1, hpres123.2.1, ?_, ?_⟩
    · have hnone : (x[k]?).getD false = false := by
        rw [List.getElem?_eq_none (by omega : x.length ≤ k)]
        rfl
      rw [hnone]
      exact hpres123.2.2.trans hvbit
    · have hcomb1 := evalsTrans hev1 hev2
      have hcomb2 := evalsTrans hcomb1 hev3
      have hC : ({ C2 with work := [], xFwd := x.reverse.reverse ++ C2.xFwd } : CS M) =
          ({ C with cntK := [], xFwd := x, work := [] } : CS M) := by
        apply cs_ext <;> simp [C2, C1, hw]
      have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.revX)) v3 C' S) hC
      rw [hdest] at hcomb2
      have hclen : c.length = k - x.length - 1 := by simp [c]
      have hbound : ((x.length + 1) + (c.length + 1)) + (x.reverse.length + 1) ≤ 2 * k + 2 := by
        rw [hclen]
        simp only [List.length_reverse]
        omega
      exact evalsMono hcomb2 hbound
def encBlock (inA : M.Γ M.k₀ ≃ Bool) (b : Bool) : List (M.Γ M.k₀) :=
  [inA.invFun true, inA.invFun b, inA.invFun false]

def prepBlocks (inA : M.Γ M.k₀ ≃ Bool) (w : List Bool) : List (M.Γ M.k₀) :=
  ((w.reverse).map (encBlock inA)).flatten

lemma prepBlocks_cons (inA : M.Γ M.k₀ ≃ Bool) (b : Bool) (rest : List Bool) :
    prepBlocks inA (b :: rest) = prepBlocks inA rest ++ encBlock inA b := by
  simp [prepBlocks, List.reverse_cons, List.map_append, List.flatten_append]

lemma prepBlocks_append_single (inA : M.Γ M.k₀ ≃ Bool) (L : List Bool) (b : Bool) :
    prepBlocks inA (L ++ [b]) = encBlock inA b ++ prepBlocks inA L := by
  simp [prepBlocks, encBlock, List.reverse_append, List.map_append, List.flatten_append]

lemma prepBlocks_reverse (inA : M.Γ M.k₀ ≃ Bool) (x : List Bool) :
    prepBlocks inA x.reverse = List.map inA.invFun (bitEncode x) := by
  induction x with
  | nil => simp [prepBlocks, bitEncode_list_nil]
  | cons b rest ih =>
    rw [List.reverse_cons, prepBlocks_append_single, ih, bitEncode_list_cons]
    simp [encBlock]

lemma run_revX (src : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.xFwd = src →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.revX)) v C S)
          (some (mkCfg M (some (lblC M Phase.prepM)) v'
            { C with xFwd := [], work := src.reverse ++ C.work } S))
          (src.length + 1) := by
  induction src with
  | nil =>
    intro v C S hx
    have hstep := step_revX_nil (M := M) inA outA v C S (by simpa using hx)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with xFwd := [], work := ([] : List Bool).reverse ++ C.work } : CS M) := by
      apply cs_ext <;> simp [hx]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.prepM)) { v with flag := false } C' S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hx
    have hx' : C.xFwd = b :: rest := by simpa using hx
    have hstep := step_revX_cons (M := M) inA outA v C S b rest hx'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with xFwd := rest, work := b :: C.work }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with xFwd := [], work := rest.reverse ++ C1.work } : CS M) =
        ({ C with xFwd := [], work := (b :: rest).reverse ++ C.work } : CS M) := by
      apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc]
    have hdest := congrArg (fun C' => mkCfg M (some (lblC M Phase.prepM)) v2 C' S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb

lemma run_prepM (w : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.work = w →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.prepM)) v C S)
          (some (mkCfg M (some (lblC M Phase.startRunM)) v'
            { C with work := [] }
            (Function.update S M.k₀ (prepBlocks inA w ++ S M.k₀))))
          (w.length + 1) := by
  induction w with
  | nil =>
    intro v C S hw
    have hstep := step_prepM_nil (M := M) inA outA v C S (by simpa using hw)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with work := [] } : CS M) := by
      apply cs_ext <;> simp [hw]
    have hS : Function.update S M.k₀ (prepBlocks inA [] ++ S M.k₀) = S := by
      simp [prepBlocks]
    have hend : mkCfg M (some (lblC M Phase.startRunM)) { v with flag := false } C S =
        mkCfg M (some (lblC M Phase.startRunM)) { v with flag := false } { C with work := [] }
          (Function.update S M.k₀ (prepBlocks inA [] ++ S M.k₀)) := by
      rw [hS, ← hC]
    rw [hend] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hw
    have hw' : C.work = b :: rest := by simpa using hw
    have hstep := step_prepM_cons (M := M) inA outA v C S b rest hw'
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with work := rest }
    let S1 : ∀ i : M.K, List (M.Γ i) := Function.update S M.k₀ (encBlock inA b ++ S M.k₀)
    have hstepS : Function.update S M.k₀ (inA.invFun true :: inA.invFun b :: inA.invFun false :: S M.k₀) = S1 := rfl
    rw [hstepS] at h1
    have h2 := ih v1 C1 S1 (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with work := [] } : CS M) = ({ C with work := [] } : CS M) := by
      apply cs_ext <;> simp [C1]
    have hS : Function.update S1 M.k₀ (prepBlocks inA rest ++ S1 M.k₀) =
        Function.update S M.k₀ (prepBlocks inA (b :: rest) ++ S M.k₀) := by
      have hS1 : S1 M.k₀ = encBlock inA b ++ S M.k₀ := by simp [S1]
      rw [hS1]
      have hS1u : S1 = Function.update S M.k₀ (encBlock inA b ++ S M.k₀) := rfl
      rw [hS1u, update_update_same]
      congr 1
      rw [prepBlocks_cons, List.append_assoc]
    rw [hC, hS] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb
lemma run_collect_short (y : List Bool) (c : List Unit) (hy : y.length ≤ c.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      S M.k₁ = List.map outA.invFun (bitEncode y) → C.cntL = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.collectLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.appendT)) v'
            { C with outRev := y.reverse ++ C.outRev,
                     cntL := c.drop y.length } (Function.update S M.k₁ [])))
          (y.length + 1) := by
  induction y generalizing c with
  | nil =>
    intro v C S hS hc
    have hS0 : S M.k₁ = [] := by simpa [bitEncode_list_nil] using hS
    have hstep := step_collectLoop_nilM (M := M) inA outA v C S hS0
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with outRev := ([] : List Bool).reverse ++ C.outRev, cntL := c.drop 0 } : CS M) := by
      apply cs_ext <;> simp [hc]
    have hSupd : S = Function.update S M.k₁ [] := by
      funext k
      by_cases hk : k = M.k₁
      · subst hk
        simp [Function.update, hS0]
      · simp [Function.update, hk]
    have hstep1 : mkCfg M (some (lblC M Phase.appendT)) { v with flag := false } C S =
        mkCfg M (some (lblC M Phase.appendT)) { v with flag := false } C (Function.update S M.k₁ []) :=
      congrArg (fun Y => mkCfg M (some (lblC M Phase.appendT)) { v with flag := false } C Y) hSupd
    have hstep2 : mkCfg M (some (lblC M Phase.appendT)) { v with flag := false } C (Function.update S M.k₁ []) =
        mkCfg M (some (lblC M Phase.appendT)) { v with flag := false }
          { C with outRev := ([] : List Bool).reverse ++ C.outRev, cntL := c.drop 0 }
          (Function.update S M.k₁ []) :=
      congrArg (fun X => mkCfg M (some (lblC M Phase.appendT)) { v with flag := false } X (Function.update S M.k₁ [])) hC
    rw [hstep1.trans hstep2] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hS hc
    cases c with
    | nil => simp at hy
    | cons u crest =>
      cases u
      have hy' : rest.length ≤ crest.length := by
        change rest.length + 1 ≤ crest.length + 1 at hy
        omega
      have hc1 : C.cntL = () :: crest := by simpa using hc
      have hS1 : S M.k₁ = outA.invFun true :: outA.invFun b :: outA.invFun false ::
          List.map outA.invFun (bitEncode rest) := by
        rw [bitEncode_list_cons] at hS
        simpa using hS
      have hstep := step_collectLoop_cons (M := M) inA outA v C S
        (outA.invFun true) (outA.invFun b) (outA.invFun false)
        (List.map outA.invFun (bitEncode rest)) crest hS1 hc1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := outA (outA.invFun b) }
      let C1 : CS M := { C with cntL := crest, outRev := outA (outA.invFun b) :: C.outRev }
      let S1 : ∀ i : M.K, List (M.Γ i) := Function.update S M.k₁ (List.map outA.invFun (bitEncode rest))
      have h2 := ih crest hy' v1 C1 S1 (by simp [S1]) (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true (outA (outA.invFun b))) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hsimp : outA (outA.invFun b) = b := by simp
      have hS1eq : S1 = Function.update S M.k₁ (List.map outA.invFun (bitEncode rest)) := rfl
      have hSupd : Function.update S1 M.k₁ [] = Function.update S M.k₁ [] := by
        rw [hS1eq, update_update_same]
      have hC : ({ C1 with outRev := rest.reverse ++ C1.outRev, cntL := crest.drop rest.length } : CS M) =
          ({ C with outRev := (b :: rest).reverse ++ C.outRev, cntL := (() :: crest).drop (b :: rest).length } : CS M) := by
        apply cs_ext <;> simp [C1, hsimp, List.reverse_cons, List.append_assoc, List.length_cons]
      have hstep1 : mkCfg M (some (lblC M Phase.appendT)) v2
          { C1 with outRev := rest.reverse ++ C1.outRev, cntL := crest.drop rest.length }
          (Function.update S1 M.k₁ []) =
          mkCfg M (some (lblC M Phase.appendT)) v2
            { C1 with outRev := rest.reverse ++ C1.outRev, cntL := crest.drop rest.length }
            (Function.update S M.k₁ []) :=
        congrArg (fun Y => mkCfg M (some (lblC M Phase.appendT)) v2
          { C1 with outRev := rest.reverse ++ C1.outRev, cntL := crest.drop rest.length } Y) hSupd
      have hstep2 : mkCfg M (some (lblC M Phase.appendT)) v2
            { C1 with outRev := rest.reverse ++ C1.outRev, cntL := crest.drop rest.length }
            (Function.update S M.k₁ []) =
          mkCfg M (some (lblC M Phase.appendT)) v2
            { C with outRev := (b :: rest).reverse ++ C.outRev, cntL := (() :: crest).drop (b :: rest).length }
            (Function.update S M.k₁ []) :=
        congrArg (fun X => mkCfg M (some (lblC M Phase.appendT)) v2 X (Function.update S M.k₁ [])) hC
      rw [(hstep1.trans hstep2)] at hcomb
      have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb
lemma run_collect_long (y : List Bool) (c : List Unit) (hy : c.length < y.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      S M.k₁ = List.map outA.invFun (bitEncode y) → C.cntL = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.collectLoop)) v C S)
          (some (mkCfg M (some (lblC M Phase.cleanMOut)) v'
            { C with outRev := (y.take c.length).reverse ++ C.outRev,
                     cntL := [] }
            (Function.update S M.k₁
              (List.map outA.invFun (bitEncode (y.drop c.length))))))
          (c.length + 1) := by
  induction c generalizing y with
  | nil =>
    intro v C S hS hc
    cases y with
    | nil => simp at hy
    | cons b rest =>
      have hc0 : C.cntL = [] := by simpa using hc
      have hS1 : S M.k₁ = outA.invFun true ::
          (outA.invFun b :: outA.invFun false :: List.map outA.invFun (bitEncode rest)) := by
        rw [bitEncode_list_cons] at hS
        simpa using hS
      have hstep := step_collectLoop_nilL (M := M) inA outA v C S
        (outA.invFun true) (outA.invFun b :: outA.invFun false :: List.map outA.invFun (bitEncode rest)) hS1 hc0
      have h1 := evalsStep hstep
      refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
      have hC : C = ({ C with outRev := ((b :: rest).take 0).reverse ++ C.outRev, cntL := [] } : CS M) := by
        apply cs_ext <;> simp [hc0]
      have hS_eq : S = Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop 0))) := by
        simp only [List.drop_zero]
        funext k
        by_cases hk : k = M.k₁
        · subst hk
          simp [Function.update, hS]
        · simp [Function.update, hk]
      have hst1 : mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } C S =
          mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } C
            (Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop 0)))) :=
        congrArg (fun Y => mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } C Y) hS_eq
      have hst2 : mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } C
            (Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop 0)))) =
          mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false }
            { C with outRev := ((b :: rest).take 0).reverse ++ C.outRev, cntL := [] }
            (Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop 0)))) :=
        congrArg (fun X => mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } X
          (Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop 0))))) hC
      rw [hst1.trans hst2] at h1
      simpa using h1
  | cons u crest ih =>
    intro v C S hS hc
    cases u
    cases y with
    | nil => simp at hy
    | cons b rest =>
      have hy' : crest.length < rest.length := by
        change crest.length + 1 < rest.length + 1 at hy
        omega
      have hc1 : C.cntL = () :: crest := by simpa using hc
      have hS1 : S M.k₁ = outA.invFun true :: outA.invFun b :: outA.invFun false ::
          List.map outA.invFun (bitEncode rest) := by
        rw [bitEncode_list_cons] at hS
        simpa using hS
      have hstep := step_collectLoop_cons (M := M) inA outA v C S
        (outA.invFun true) (outA.invFun b) (outA.invFun false)
        (List.map outA.invFun (bitEncode rest)) crest hS1 hc1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := outA (outA.invFun b) }
      let C1 : CS M := { C with cntL := crest, outRev := outA (outA.invFun b) :: C.outRev }
      let S1 : ∀ i : M.K, List (M.Γ i) := Function.update S M.k₁ (List.map outA.invFun (bitEncode rest))
      have h2 := ih rest hy' v1 C1 S1 (by simp [S1]) (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true (outA (outA.invFun b))) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hsimp : outA (outA.invFun b) = b := by simp
      let Sdes : ∀ i : M.K, List (M.Γ i) :=
        Function.update S M.k₁ (List.map outA.invFun (bitEncode ((b :: rest).drop (crest.length + 1))))
      have hSeq : Function.update S M.k₁ (List.map outA.invFun (bitEncode (rest.drop crest.length))) = Sdes := by
        simp [Sdes]
      have hS1eq : S1 = Function.update S M.k₁ (List.map outA.invFun (bitEncode rest)) := rfl
      have hSupd : Function.update S1 M.k₁ (List.map outA.invFun (bitEncode (rest.drop crest.length))) = Sdes := by
        rw [hS1eq, update_update_same]
        exact hSeq
      have hC : ({ C1 with outRev := (rest.take crest.length).reverse ++ C1.outRev, cntL := [] } : CS M) =
          ({ C with outRev := ((b :: rest).take (crest.length + 1)).reverse ++ C.outRev, cntL := [] } : CS M) := by
        apply cs_ext <;> simp [C1, hsimp, List.reverse_cons, List.append_assoc]
      have hst1 : mkCfg M (some (lblC M Phase.cleanMOut)) v2
          { C1 with outRev := (rest.take crest.length).reverse ++ C1.outRev, cntL := [] }
          (Function.update S1 M.k₁ (List.map outA.invFun (bitEncode (rest.drop crest.length)))) =
          mkCfg M (some (lblC M Phase.cleanMOut)) v2
            { C1 with outRev := (rest.take crest.length).reverse ++ C1.outRev, cntL := [] } Sdes :=
        congrArg (fun Y => mkCfg M (some (lblC M Phase.cleanMOut)) v2
          { C1 with outRev := (rest.take crest.length).reverse ++ C1.outRev, cntL := [] } Y) hSupd
      have hst2 : mkCfg M (some (lblC M Phase.cleanMOut)) v2
            { C1 with outRev := (rest.take crest.length).reverse ++ C1.outRev, cntL := [] } Sdes =
          mkCfg M (some (lblC M Phase.cleanMOut)) v2
            { C with outRev := ((b :: rest).take (crest.length + 1)).reverse ++ C.outRev, cntL := [] } Sdes :=
        congrArg (fun X => mkCfg M (some (lblC M Phase.cleanMOut)) v2 X Sdes) hC
      rw [hst1.trans hst2] at hcomb
      have hcount : 1 + (crest.length + 1) = (() :: crest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb
lemma run_appendT_short (t : List Bool) (c : List Unit) (hy : t.length ≤ c.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = t → C.cntL = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.appendT)) v C S)
          (some (mkCfg M (some (lblC M Phase.appendBit)) v'
            { C with tFwd := [], cntL := c.drop t.length,
                     outRev := t.reverse ++ C.outRev } S))
          (t.length + 1) := by
  induction t generalizing c with
  | nil =>
    intro v C S ht hc
    have hstep := step_appendT_nil (M := M) inA outA v C S (by simpa using ht)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with tFwd := [], cntL := c.drop 0, outRev := ([] : List Bool).reverse ++ C.outRev } : CS M) := by
      apply cs_ext <;> simp [ht, hc]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.appendBit)) { v with flag := false } X S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S ht hc
    cases c with
    | nil => simp at hy
    | cons u crest =>
      cases u
      have hy' : rest.length ≤ crest.length := by
        change rest.length + 1 ≤ crest.length + 1 at hy
        omega
      have ht1 : C.tFwd = b :: rest := by simpa using ht
      have hc1 : C.cntL = () :: crest := by simpa using hc
      have hstep := step_appendT_cons (M := M) inA outA v C S b rest crest ht1 hc1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := b }
      let C1 : CS M := { C with tFwd := rest, cntL := crest, outRev := b :: C.outRev }
      have h2 := ih crest hy' v1 C1 S (by simp [C1]) (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hC : ({ C1 with tFwd := [], cntL := crest.drop rest.length, outRev := rest.reverse ++ C1.outRev } : CS M) =
          ({ C with tFwd := [], cntL := (() :: crest).drop (b :: rest).length, outRev := (b :: rest).reverse ++ C.outRev } : CS M) := by
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc, List.length_cons]
      have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.appendBit)) v2 X S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb

lemma run_appendT_long (t : List Bool) (c : List Unit) (hy : c.length < t.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = t → C.cntL = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.appendT)) v C S)
          (some (mkCfg M (some (lblC M Phase.cleanMOut)) v'
            { C with tFwd := t.drop c.length, cntL := [],
                     outRev := (t.take c.length).reverse ++ C.outRev } S))
          (c.length + 1) := by
  induction c generalizing t with
  | nil =>
    intro v C S ht hc
    cases t with
    | nil => simp at hy
    | cons b rest =>
      have hc0 : C.cntL = [] := by simpa using hc
      have ht1 : C.tFwd = b :: rest := by simpa using ht
      have hstep := step_appendT_nilL (M := M) inA outA v C S b rest ht1 hc0
      have h1 := evalsStep hstep
      refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
      have hC : C = ({ C with tFwd := (b :: rest).drop 0, cntL := [], outRev := ((b :: rest).take 0).reverse ++ C.outRev } : CS M) := by
        apply cs_ext <;> simp [ht, hc0]
      have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.cleanMOut)) { v with flag := false } X S) hC
      rw [hdest] at h1
      simpa using h1
  | cons u crest ih =>
    intro v C S ht hc
    cases u
    cases t with
    | nil => simp at hy
    | cons b rest =>
      have hy' : crest.length < rest.length := by
        change crest.length + 1 < rest.length + 1 at hy
        omega
      have ht1 : C.tFwd = b :: rest := by simpa using ht
      have hc1 : C.cntL = () :: crest := by simpa using hc
      have hstep := step_appendT_cons (M := M) inA outA v C S b rest crest ht1 hc1
      have h1 := evalsStep hstep
      let v1 : St M := { v with flag := true, sym := b }
      let C1 : CS M := { C with tFwd := rest, cntL := crest, outRev := b :: C.outRev }
      have h2 := ih rest hy' v1 C1 S (by simp [C1]) (by simp [C1])
      rcases h2 with ⟨v2, hpres2, hev⟩
      refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
      have hcomb := evalsTrans h1 hev
      have hC : ({ C1 with tFwd := rest.drop crest.length, cntL := [], outRev := (rest.take crest.length).reverse ++ C1.outRev } : CS M) =
          ({ C with tFwd := (b :: rest).drop (crest.length + 1), cntL := [], outRev := ((b :: rest).take (crest.length + 1)).reverse ++ C.outRev } : CS M) := by
        apply cs_ext <;> simp [C1, List.reverse_cons, List.append_assoc, List.length_cons]
      have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.cleanMOut)) v2 X S) hC
      rw [hdest] at hcomb
      have hcount : 1 + (crest.length + 1) = (() :: crest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hcount]
      exact hcomb
lemma run_cleanMOut (L : List (M.Γ M.k₁)) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      S M.k₁ = L →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.cleanMOut)) v C S)
          (some (mkCfg M (some (lblC M Phase.cleanT)) v'
            C (Function.update S M.k₁ [])))
          (L.length + 1) := by
  induction L with
  | nil =>
    intro v C S hS
    have hS0 : S M.k₁ = [] := by simpa using hS
    have hstep := step_cleanMOut_nil (M := M) inA outA v C S hS0
    have h1 := evalsStep hstep
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have hSupd : S = Function.update S M.k₁ [] := by
      funext k
      by_cases hk : k = M.k₁
      · subst hk; simp [Function.update, hS0]
      · simp [Function.update, hk]
    have hdest := congrArg (fun Y => mkCfg M (some (lblC M Phase.cleanT)) { v with flag := false } C Y) hSupd
    rw [hdest] at h1
    simpa using h1
  | cons e rest ih =>
    intro v C S hS
    have hS1 : S M.k₁ = e :: rest := by simpa using hS
    have hstep := step_cleanMOut_cons (M := M) inA outA v C S e rest hS1
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true }
    let S1 : ∀ i : M.K, List (M.Γ i) := Function.update S M.k₁ rest
    have h2 := ih v1 C S1 (by simp [S1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flag v true) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hS1eq : S1 = Function.update S M.k₁ rest := rfl
    have hSupd : Function.update S1 M.k₁ [] = Function.update S M.k₁ [] := by
      rw [hS1eq, update_update_same]
    have hdest := congrArg (fun Y => mkCfg M (some (lblC M Phase.cleanT)) v2 C Y) hSupd
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (e :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb
lemma run_cleanT (L : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = L →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.cleanT)) v C S)
          (some (mkCfg M (some (lblC M Phase.cleanL)) v'
            { C with tFwd := [] } S))
          (L.length + 1) := by
  induction L with
  | nil =>
    intro v C S hL
    have hstep := step_cleanT_nil (M := M) inA outA v C S (by simpa using hL)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with tFwd := [] } : CS M) := by
      apply cs_ext <;> simp [hL]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.cleanL)) { v with flag := false } X S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hL
    have hL1 : C.tFwd = b :: rest := by simpa using hL
    have hstep := step_cleanT_cons (M := M) inA outA v C S b rest hL1
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true }
    let C1 : CS M := { C with tFwd := rest }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flag v true) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with tFwd := [] } : CS M) = ({ C with tFwd := [] } : CS M) := by
      apply cs_ext <;> simp [C1]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.cleanL)) v2 X S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb

lemma run_cleanL (c : List Unit) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.cntL = c →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.cleanL)) v C S)
          (some (mkCfg M (some (lblC M Phase.emitOut)) v'
            { C with cntL := [] } S))
          (c.length + 1) := by
  induction c with
  | nil =>
    intro v C S hL
    have hstep := step_cleanL_nil (M := M) inA outA v C S (by simpa using hL)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with cntL := [] } : CS M) := by
      apply cs_ext <;> simp [hL]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.emitOut)) { v with flag := false } X S) hC
    rw [hdest] at h1
    simpa using h1
  | cons u rest ih =>
    intro v C S hL
    cases u
    have hL1 : C.cntL = () :: rest := by simpa using hL
    have hstep := step_cleanL_cons (M := M) inA outA v C S rest hL1
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true }
    let C1 : CS M := { C with cntL := rest }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flag v true) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with cntL := [] } : CS M) = ({ C with cntL := [] } : CS M) := by
      apply cs_ext <;> simp [C1]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.emitOut)) v2 X S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (() :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb
lemma run_emitOut (w : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.outRev = w →
      ∃ v' : St M, Pres v v' ∧
        EvalsIn (TM2.step (prog M inA outA))
          (mkCfg M (some (lblC M Phase.emitOut)) v C S)
          (some (mkCfg M (some (lblC M Phase.done)) v'
            { C with outRev := [], out := bitEncode w.reverse ++ C.out } S))
          (w.length + 1) := by
  induction w with
  | nil =>
    intro v C S hO
    have hstep := step_emitOut_nil (M := M) inA outA v C S (by simpa using hO)
    refine ⟨{ v with flag := false }, Pres_update_flag v false, ?_⟩
    have h1 := evalsStep hstep
    have hC : C = ({ C with outRev := [], out := bitEncode ([] : List Bool).reverse ++ C.out } : CS M) := by
      apply cs_ext <;> simp [hO, bitEncode_list_nil]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.done)) { v with flag := false } X S) hC
    rw [hdest] at h1
    simpa using h1
  | cons b rest ih =>
    intro v C S hO
    have hO1 : C.outRev = b :: rest := by simpa using hO
    have hstep := step_emitOut_cons (M := M) inA outA v C S b rest hO1
    have h1 := evalsStep hstep
    let v1 : St M := { v with flag := true, sym := b }
    let C1 : CS M := { C with outRev := rest, out := true :: b :: false :: C.out }
    have h2 := ih v1 C1 S (by simp [C1])
    rcases h2 with ⟨v2, hpres2, hev⟩
    refine ⟨v2, Pres_trans (Pres_update_flagsym v true b) hpres2, ?_⟩
    have hcomb := evalsTrans h1 hev
    have hC : ({ C1 with outRev := [], out := bitEncode rest.reverse ++ C1.out } : CS M) =
        ({ C with outRev := [], out := bitEncode (b :: rest).reverse ++ C.out } : CS M) := by
      apply cs_ext <;> simp [C1, bitEncode_list_append, bitEncode_list_cons,
        bitEncode_list_nil, List.reverse_cons, List.append_assoc]
    have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.done)) v2 X S) hC
    rw [hdest] at hcomb
    have hcount : 1 + (rest.length + 1) = (b :: rest).length + 1 := by
      simp only [List.length_cons]; omega
    rw [← hcount]
    exact hcomb

lemma run_done (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)) :
    EvalsIn (TM2.step (prog M inA outA))
      (mkCfg M (some (lblC M Phase.done)) v C S)
      (some (mkCfg M none (initSt M) C S)) 1 :=
  evalsStep (step_done (M := M) inA outA v C S)

def finalCS (M : FinTM2) (L : List Bool) : CS M :=
  { emptyCS M with out := L }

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

lemma initList_machine_eq (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (s : List Bool) :
    initList (machine M inA outA) (bitEncode s) =
      mkCfg M (some (lblC M Phase.parse0)) (initSt M)
        { emptyCS M with inp := bitEncode s }
        (fun _ : M.K => ([] : List (M.Γ _))) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl k' =>
      simp [initList, mkCfg, mix, machine, G, Ctl, Function.update]
    | inr c =>
      cases c <;> simp [initList, mkCfg, mix, machine, emptyCS, G, Ctl, Function.update] <;> rfl

lemma final_machine_eq (inA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    (L : List Bool) :
    mkCfg M none (initSt M) (finalCS M L) (fun _ : M.K => ([] : List (M.Γ _))) =
      haltList (machine M inA outA) L := by
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl k' =>
      simp [haltList, mkCfg, mix, machine, G, Ctl, Function.update]
    | inr c =>
      cases c <;> simp [haltList, mkCfg, mix, machine, finalCS, emptyCS, G, Ctl, Function.update] <;> rfl
lemma run_clean_emit (Lm : List (M.Γ M.k₁)) (T : List Bool) (c : List Unit) (w : List Bool) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      S M.k₁ = Lm → C.tFwd = T → C.cntL = c → C.outRev = w →
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.cleanMOut)) v C S)
        (some (mkCfg M none (initSt M)
          { C with tFwd := [], cntL := [], outRev := [],
                   out := bitEncode w.reverse ++ C.out }
          (Function.update S M.k₁ [])))
        (Lm.length + T.length + c.length + w.length + 5) := by
  intro v C S hS hT hc hW
  have h1 := run_cleanMOut inA outA Lm v C S hS
  rcases h1 with ⟨v1, _, hev1⟩
  let S1 : ∀ i : M.K, List (M.Γ i) := Function.update S M.k₁ []
  let C1 : CS M := C
  let C2 : CS M := { C1 with tFwd := [] }
  let C3 : CS M := { C2 with cntL := [] }
  let C4 : CS M := { C3 with outRev := [], out := bitEncode w.reverse ++ C3.out }
  have hT1 : C1.tFwd = T := hT
  have h2 := run_cleanT inA outA T v1 C1 S1 hT1
  rcases h2 with ⟨v2, _, hev2⟩
  have hc2 : C2.cntL = c := by simpa [C1, C2] using hc
  have h3 := run_cleanL inA outA c v2 C2 S1 hc2
  rcases h3 with ⟨v3, _, hev3⟩
  have hW3 : C3.outRev = w := by simpa [C1, C2, C3] using hW
  have h4 := run_emitOut inA outA w v3 C3 S1 hW3
  rcases h4 with ⟨v4, _, hev4⟩
  have h5 := run_done inA outA v4 C4 S1
  have hcomb1 := evalsTrans hev1 hev2
  have hcomb2 := evalsTrans hcomb1 hev3
  have hcomb3 := evalsTrans hcomb2 hev4
  have hcomb4 := evalsTrans hcomb3 h5
  have hC4 : C4 = ({ C with tFwd := [], cntL := [], outRev := [], out := bitEncode w.reverse ++ C.out } : CS M) := by
    apply cs_ext <;> simp [C1, C2, C3, C4]
  have hdest := congrArg (fun X => mkCfg M none (initSt M) X S1) hC4
  rw [hdest] at hcomb4
  have hsteps : (Lm.length + 1) + (T.length + 1) + (c.length + 1) + (w.length + 1) + 1 =
      Lm.length + T.length + c.length + w.length + 5 := by omega
  rw [hsteps] at hcomb4
  exact hcomb4
lemma run_append_done_long (t : List Bool) (c : List Unit) (hlt : c.length < t.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = t → C.cntL = c → S M.k₁ = [] →
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.appendT)) v C S)
        (some (mkCfg M none (initSt M)
          { C with tFwd := [], cntL := [], outRev := [],
                   out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out }
          (Function.update S M.k₁ [])))
        (2 * (t.length + c.length + C.outRev.length) + 10) := by
  intro v C S hT hc hS
  have h1 := run_appendT_long inA outA t c hlt v C S hT hc
  rcases h1 with ⟨v1, _, hev1⟩
  let w : List Bool := (t.take c.length).reverse ++ C.outRev
  let C1 : CS M := { C with tFwd := t.drop c.length, cntL := [], outRev := w }
  have hT1 : C1.tFwd = t.drop c.length := rfl
  have hc1 : C1.cntL = [] := rfl
  have hO1 : C1.outRev = w := rfl
  have h2 := run_clean_emit inA outA [] (t.drop c.length) [] w v1 C1 S hS hT1 hc1 hO1
  have htake : List.take c.length (t ++ [v.bit, v.h]) = t.take c.length := by
    rw [List.take_append_of_le_length (le_of_lt hlt)]
  have hWrev : w.reverse = C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h]) := by
    rw [htake]
    simp [w, List.reverse_append, List.append_assoc]
  have hCfin : ({ C1 with tFwd := [], cntL := [], outRev := [], out := bitEncode w.reverse ++ C1.out } : CS M) =    ({ C with tFwd := [], cntL := [], outRev := [],      out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out } : CS M) := by
    apply cs_ext <;> simp [C1, hWrev]
  have hcomb := evalsTrans hev1 h2
  have hdest := congrArg (fun X => mkCfg M none (initSt M) X (Function.update S M.k₁ [])) hCfin
  rw [hdest] at hcomb
  have hlen_take : (t.take c.length).length = c.length := by
    simp [List.length_take, Nat.min_eq_left (le_of_lt hlt)]
  have hlen_drop : (t.drop c.length).length = t.length - c.length := by simp [List.length_drop]
  have hwlen : w.length = c.length + C.outRev.length := by simp [w, hlen_take]
  have hsteps : (c.length + 1) + (([] : List (M.Γ M.k₁)).length + (t.drop c.length).length +
      ([] : List Unit).length + w.length + 5) ≤ 2 * (t.length + c.length + C.outRev.length) + 10 := by
    simp only [List.length_nil]
    rw [hlen_drop, hwlen]
    omega
  exact evalsMono hcomb hsteps

lemma run_append_done_short (t : List Bool) (c : List Unit) (hle : t.length ≤ c.length) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = t → C.cntL = c → S M.k₁ = [] →
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.appendT)) v C S)
        (some (mkCfg M none (initSt M)
          { C with tFwd := [], cntL := [], outRev := [],
                   out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out }
          (Function.update S M.k₁ [])))
        (2 * (t.length + c.length + C.outRev.length) + 10) := by
  intro v C S hT hc hS
  have h1 := run_appendT_short inA outA t c hle v C S hT hc
  rcases h1 with ⟨v1, hpres1, hev1⟩
  have hb1 : v1.bit = v.bit := hpres1.2.2
  have hh1 : v1.h = v.h := hpres1.2.1
  let c1 : List Unit := c.drop t.length
  let C1 : CS M := { C with tFwd := [], cntL := c1, outRev := t.reverse ++ C.outRev }
  have hO1 : C1.outRev = t.reverse ++ C.outRev := rfl
  cases hc1eq : c1 with
  | nil =>
    have hc1 : C1.cntL = [] := by simp [C1, c1, hc1eq]
    have hstep := step_appendBit_nil (M := M) inA outA v1 C1 S hc1
    have h2 := evalsStep hstep
    let vb : St M := { v1 with flag := false }
    have hdrop0 : (c.drop t.length).length = 0 := by
      have hlen := congrArg List.length hc1eq
      simpa [c1] using hlen
    have hclen : c.length = t.length := by
      rw [List.length_drop] at hdrop0
      omega
    have htake : List.take c.length (t ++ [v.bit, v.h]) = t := by
      rw [hclen, List.take_append_length]
    let w1 : List Bool := C1.outRev
    have hw1 : w1 = t.reverse ++ C.outRev := rfl
    have hwlen : w1.length = t.length + C.outRev.length := by simp [hw1]
    have hclean := run_clean_emit inA outA [] ([] : List Bool) [] w1 vb C1 S hS
      (by simp [C1]) hc1 (by simp [w1])
    have hcomb := evalsTrans (evalsTrans hev1 h2) hclean
    have hWrev : w1.reverse = C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h]) := by
      rw [htake, hw1, List.reverse_append, List.reverse_reverse]
    have hCfin : ({ C1 with tFwd := [], cntL := [], outRev := [],     out := bitEncode w1.reverse ++ C1.out } : CS M) =     ({ C with tFwd := [], cntL := [], outRev := [],     out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out } : CS M) := by
      apply cs_ext <;> simp [C1, hWrev]
    have hdest := congrArg (fun X => mkCfg M none (initSt M) X (Function.update S M.k₁ [])) hCfin
    rw [hdest] at hcomb
    have hsteps : (t.length + 1) + 1 + (([] : List (M.Γ M.k₁)).length + ([] : List Bool).length +
        ([] : List Unit).length + w1.length + 5) ≤ 2 * (t.length + c.length + C.outRev.length) + 10 := by
      simp only [List.length_nil]
      rw [hwlen, hclen]; omega
    exact evalsMono hcomb hsteps
  | cons u crest =>
    cases u
    have hc2 : C1.cntL = () :: crest := by simp [C1, c1, hc1eq]
    have hstepBit := step_appendBit_cons (M := M) inA outA v1 C1 S crest hc2
    have h2 := evalsStep hstepBit
    let vb : St M := { v1 with flag := true }
    let C2 : CS M := { C1 with cntL := crest, outRev := v1.bit :: C1.outRev }
    have hdrop1 : (c.drop t.length).length = 1 + crest.length := by
      rw [show c.drop t.length = c1 from rfl, hc1eq]
      simp [Nat.add_comm]
    cases crest with
    | nil =>
      have hc3 : C2.cntL = [] := by simp [C2]
      have hstepH := step_appendH_nil (M := M) inA outA vb C2 S hc3
      have h3 := evalsStep hstepH
      let vh : St M := { vb with flag := false }
      have hclen : c.length = t.length + 1 := by
        rw [List.length_drop] at hdrop1
        simp only [List.length_nil] at hdrop1
        omega
      have htake : List.take c.length (t ++ [v.bit, v.h]) = t ++ [v.bit] := by
        rw [hclen, List.take_append]
        simp
      let w2 : List Bool := C2.outRev
      have hw2 : w2 = v1.bit :: (t.reverse ++ C.outRev) := by simp [w2, C2, C1]
      have hwlen : w2.length = t.length + 1 + C.outRev.length := by simp [hw2]; omega
      have hclean := run_clean_emit inA outA [] ([] : List Bool) [] w2 vh C2 S hS
        (by simp [C2, C1]) (by simp [C2]) (by simp [w2])
      have hcomb := evalsTrans (evalsTrans (evalsTrans hev1 h2) h3) hclean
      have hWrev : w2.reverse = C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h]) := by
        rw [htake, hw2, List.reverse_cons, List.reverse_append, hb1]
        simp [List.append_assoc]
      have hCfin : ({ C2 with tFwd := [], cntL := [], outRev := [],      out := bitEncode w2.reverse ++ C2.out } : CS M) =      ({ C with tFwd := [], cntL := [], outRev := [],      out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out } : CS M) := by
        apply cs_ext <;> simp [C2, C1, hWrev]
      have hdest := congrArg (fun X => mkCfg M none (initSt M) X (Function.update S M.k₁ [])) hCfin
      rw [hdest] at hcomb
      have hsteps : (t.length + 1) + 1 + 1 + (([] : List (M.Γ M.k₁)).length + ([] : List Bool).length +
          ([] : List Unit).length + w2.length + 5) ≤ 2 * (t.length + c.length + C.outRev.length) + 10 := by
        simp only [List.length_nil]
        rw [hwlen, hclen]; omega
      exact evalsMono hcomb hsteps
    | cons u2 crest2 =>
      cases u2
      have hc3 : C2.cntL = () :: crest2 := by simp [C2]
      have hstepH := step_appendH_cons (M := M) inA outA vb C2 S crest2 hc3
      have h3 := evalsStep hstepH
      let vh : St M := { vb with flag := true }
      let C3 : CS M := { C2 with cntL := crest2, outRev := vb.h :: C2.outRev }
      have hclen_ge : t.length + 2 ≤ c.length := by
        rw [List.length_drop] at hdrop1
        simp only [List.length_cons] at hdrop1
        omega
      have htake : List.take c.length (t ++ [v.bit, v.h]) = t ++ [v.bit, v.h] := by
        apply List.take_of_length_le
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      let w3 : List Bool := C3.outRev
      have hw3 : w3 = v1.h :: v1.bit :: (t.reverse ++ C.outRev) := by simp [w3, C3, C2, C1, vb, List.append_assoc]
      have hwlen : w3.length = t.length + 2 + C.outRev.length := by simp [hw3]; omega
      have hclean := run_clean_emit inA outA [] ([] : List Bool) crest2 w3 vh C3 S hS
        (by simp [C3, C2, C1]) (by simp [C3, C2]) (by simp [w3])
      have hcomb := evalsTrans (evalsTrans (evalsTrans hev1 h2) h3) hclean
      have hWrev : w3.reverse = C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h]) := by
        rw [htake, hw3, List.reverse_cons, List.reverse_cons, List.reverse_append, hh1, hb1]
        simp [List.append_assoc]
      have hCfin : ({ C3 with tFwd := [], cntL := [], outRev := [],      out := bitEncode w3.reverse ++ C3.out } : CS M) =      ({ C with tFwd := [], cntL := [], outRev := [],      out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out } : CS M) := by
        apply cs_ext <;> simp [C3, C2, C1, hWrev]
      have hdest := congrArg (fun X => mkCfg M none (initSt M) X (Function.update S M.k₁ [])) hCfin
      rw [hdest] at hcomb
      have hsteps : (t.length + 1) + 1 + 1 + (([] : List (M.Γ M.k₁)).length + ([] : List Bool).length +
          crest2.length + w3.length + 5) ≤ 2 * (t.length + c.length + C.outRev.length) + 10 := by
        simp only [List.length_nil]
        rw [hwlen]
        have hdl_le : (c.drop t.length).length ≤ c.length := by
          rw [List.length_drop]; exact Nat.sub_le _ _
        have hcrest_le : crest2.length ≤ c.length := by
          simp only [List.length_cons] at hdrop1
          omega
        omega
      exact evalsMono hcomb hsteps

lemma run_append_done (t : List Bool) (c : List Unit) :
    ∀ (v : St M) (C : CS M) (S : ∀ i : M.K, List (M.Γ i)),
      C.tFwd = t → C.cntL = c → S M.k₁ = [] →
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.appendT)) v C S)
        (some (mkCfg M none (initSt M)
          { C with tFwd := [], cntL := [], outRev := [],
                   out := bitEncode (C.outRev.reverse ++ List.take c.length (t ++ [v.bit, v.h])) ++ C.out }
          (Function.update S M.k₁ [])))
        (2 * (t.length + c.length + C.outRev.length) + 10) := by
  intro v C S hT hc hS
  by_cases hle : t.length ≤ c.length
  · exact run_append_done_short inA outA t c hle v C S hT hc hS
  · exact run_append_done_long inA outA t c (by omega) v C S hT hc hS

lemma run_parse (s : List Bool) :
    ∃ v : St M, v.ms = (initSt M).ms ∧ v.h = s.headD false ∧ v.bit = false ∧
      EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M)
          { emptyCS M with inp := bitEncode s }
          (fun _ : M.K => ([] : List (M.Γ _))))
        (some (mkCfg M (some (lblC M Phase.divStep)) v
          { emptyCS M with inp := [], rRev := s.tail.reverse, cntN := List.replicate s.tail.length (), cntL := List.replicate (s.length + 1) () }
          (fun _ : M.K => ([] : List (M.Γ _)))))
        (s.length + 2) := by
  let S0 : ∀ k : M.K, List (M.Γ k) := fun _ => []
  cases s with
  | nil =>
    let C0 : CS M := { emptyCS M with inp := bitEncode ([] : List Bool) }
    have hinp0 : C0.inp = [] := by simp [C0, bitEncode_list_nil]
    have hstep := step_parse0_nil (M := M) inA outA (initSt M) C0 S0 hinp0
    have h1 := evalsStep hstep
    let v0 : St M := { initSt M with flag := false }
    let C1 : CS M := { C0 with cntL := () :: C0.cntL }
    have hstep' : TM2.step (prog M inA outA)
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M) C0 S0) =
        some (mkCfg M (some (lblC M Phase.decodeR)) v0 C1 S0) := hstep
    have hC1inp : C1.inp = bitEncode ([] : List Bool) := by simp [C1, C0]
    have h2 := run_decodeR inA outA [] v0 C1 S0 hC1inp
    rcases h2 with ⟨v2, hms2, hh2, hbit2, hev2⟩
    refine ⟨v2, hms2.trans rfl, ?_, hbit2.trans rfl, ?_⟩
    · simpa [v0, initSt] using hh2
    · have hcomb := evalsTrans h1 hev2
      have hC : ({ C1 with inp := [], rRev := ([] : List Bool).reverse ++ C1.rRev, cntN := List.replicate ([] : List Bool).length () ++ C1.cntN, cntL := List.replicate ([] : List Bool).length () ++ C1.cntL } : CS M) =
          ({ emptyCS M with inp := [], rRev := ([] : List Bool).tail.reverse, cntN := List.replicate ([] : List Bool).tail.length (), cntL := List.replicate (([] : List Bool).length + 1) () } : CS M) := by
        apply cs_ext <;> simp [C1, C0, emptyCS]
      have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.divStep)) v2 X S0) hC
      rw [hdest] at hcomb
      simpa using hcomb
  | cons a rest =>
    let C0 : CS M := { emptyCS M with inp := bitEncode (a :: rest) }
    have hinp0 : C0.inp = true :: a :: false :: bitEncode rest := by
      simp [C0, bitEncode_list_cons]
    have hstep := step_parse0_cons (M := M) inA outA (initSt M) C0 S0 a (bitEncode rest) hinp0
    have h1 := evalsStep hstep
    let v0 : St M := { initSt M with flag := true, h := a }
    let C1 : CS M := { C0 with inp := bitEncode rest, cntL := () :: () :: C0.cntL }
    have hstep' : TM2.step (prog M inA outA)
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M) C0 S0) =
        some (mkCfg M (some (lblC M Phase.decodeR)) v0 C1 S0) := hstep
    have hC1inp : C1.inp = bitEncode rest := by simp [C1]
    have h2 := run_decodeR inA outA rest v0 C1 S0 hC1inp
    rcases h2 with ⟨v2, hms2, hh2, hbit2, hev2⟩
    refine ⟨v2, hms2.trans rfl, ?_, hbit2.trans rfl, ?_⟩
    · simpa [v0] using hh2
    · have hcomb := evalsTrans h1 hev2
      have hrep2 : List.replicate rest.length () ++ [(), ()] = List.replicate (rest.length + 2) () := by
        have hA := replicate_succ_append rest.length () [()]
        have hB := replicate_succ_append (rest.length + 1) () []
        simpa using hA.trans hB
      have hC : ({ C1 with inp := [], rRev := rest.reverse ++ C1.rRev, cntN := List.replicate rest.length () ++ C1.cntN, cntL := List.replicate rest.length () ++ C1.cntL } : CS M) =
          ({ emptyCS M with inp := [], rRev := (a :: rest).tail.reverse, cntN := List.replicate (a :: rest).tail.length (), cntL := List.replicate ((a :: rest).length + 1) () } : CS M) := by
        apply cs_ext <;> simp [C1, C0, emptyCS, List.length_cons, hrep2]
      have hdest := congrArg (fun X => mkCfg M (some (lblC M Phase.divStep)) v2 X S0) hC
      rw [hdest] at hcomb
      have hsteps : 1 + (rest.length + 1) ≤ (a :: rest).length + 2 := by
        simp only [List.length_cons]; omega
      exact evalsMono hcomb hsteps

noncomputable def boundPoly (C D : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (Polynomial.X + 1) ^ D

lemma boundPoly_eval (C D N : ℕ) :
    (boundPoly C D).eval N = C * (N + 1) ^ D := by
  simp [boundPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]

lemma totalLen_initList {M : FinTM2} (L : List (M.Γ M.k₀)) :
    totalLen (initList M L).stk = L.length := by
  rw [initList_stk_gen]
  have h0 : totalLen (fun _ : M.K => ([] : List (M.Γ _))) = 0 := by simp [totalLen]
  have h := totalLen_update_add (fun _ : M.K => ([] : List (M.Γ _))) M.k₀ L
  rw [h0] at h
  simpa using h

lemma totalLen_haltList {M : FinTM2} (L : List (M.Γ M.k₁)) :
    totalLen (haltList M L).stk = L.length := by
  rw [haltList_stk_gen]
  have h0 : totalLen (fun _ : M.K => ([] : List (M.Γ _))) = 0 := by simp [totalLen]
  have h := totalLen_update_add (fun _ : M.K => ([] : List (M.Γ _))) M.k₁ L
  rw [h0] at h
  simpa using h

lemma totalLen_point_le {M : FinTM2} (S : ∀ k : M.K, List (M.Γ k)) (k : M.K) :
    (S k).length ≤ totalLen S := by
  unfold totalLen
  exact Finset.single_le_sum (fun x _ => Nat.zero_le ((S x).length)) (Finset.mem_univ k)

end RunLemmas

end OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H2

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition in
open OMA_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H2 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1.H2 := by
  intro f hf
  change IsPolyTime (fun s : List Bool =>
    let x := s.tail.take (s.tail.length / 2)
    let t := s.tail.drop (s.tail.length / 2)
    (f x ++ t) ++ [(x[t.count true]?).getD false, s.headD false] |>.take (s.length + 1))
  obtain ⟨cF⟩ := hf
  let M : FinTM2 := cF.tm
  let inA : M.Γ M.k₀ ≃ Bool := cF.inputAlphabet
  let outA : M.Γ M.k₁ ≃ Bool := cF.outputAlphabet
  let tf : List Bool → ℕ := fun x => cF.time.eval (bitEncode x).length
  have hM : ∀ x : List Bool, EvalsToInTime (TM2.step M.m)
      (initList M (List.map inA.invFun (bitEncode x)))
      (some (haltList M (List.map outA.invFun (bitEncode (f x))))) (tf x) := by
    intro x
    have h := cF.outputsFun x
    change EvalsToInTime (TM2.step cF.tm.m)
      (initList cF.tm (List.map cF.inputAlphabet.invFun (bitEncode x)))
      (some (haltList cF.tm (List.map cF.outputAlphabet.invFun (bitEncode (f x)))))
      (cF.time.eval (bitEncode x).length) at h
    simpa [M, inA, outA, tf, FinTM2.Cfg] using h
  let d : ℕ := cF.time.natDegree
  let Csum : ℕ := ∑ i ∈ Finset.range (d + 1), cF.time.coeff i
  let Pc : ℕ := Mpush M
  let Cfinal : ℕ := 1000000000 * (Pc + 1) * (Csum + 1)
  let timePoly : Polynomial ℕ := boundPoly Cfinal (d + 5)
  refine ⟨{ tm := machine M inA outA, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool, time := timePoly, outputsFun := ?_ }⟩
  intro s
  dsimp only [machine, G, Ctl]
  have hrefl_inv : (Equiv.refl Bool).invFun = id := by funext b; simp
  rw [hrefl_inv, List.map_id, List.map_id]
  change EvalsToInTime (TM2.step (prog M inA outA))
    (initList (machine M inA outA) (bitEncode s))
    (some (haltList (machine M inA outA)
      (bitEncode ((List.take (s.length + 1))
        ((f (s.tail.take (s.tail.length / 2)) ++ s.tail.drop (s.tail.length / 2)) ++
          [((s.tail.take (s.tail.length / 2))[(s.tail.drop (s.tail.length / 2)).count true]?).getD false,
           s.headD false])))))
    (timePoly.eval (bitEncode s).length)
  let n : ℕ := s.length
  let N : ℕ := (bitEncode s).length
  have hN : N = 3 * n := by simp [N, n, length_bitEncode_list]
  let r : List Bool := s.tail
  let mid : ℕ := r.length / 2
  let x : List Bool := r.take mid
  let t : List Bool := r.drop mid
  let y : List Bool := f x
  let kt : ℕ := t.count true
  let bit : Bool := (x[kt]?).getD false
  let h : Bool := s.headD false
  let target : List Bool := List.take (n + 1) ((y ++ t) ++ [bit, h])
  have hr_le : r.length ≤ n := by
    cases s with
    | nil => simp [r, n]
    | cons a rest => simp [r, n]
  have hmid_le : mid ≤ r.length := by dsimp [mid]; omega
  have hx_len : x.length = mid := by
    dsimp [x]
    rw [List.length_take]
    exact Nat.min_eq_left hmid_le
  have hx_le_n : x.length ≤ n := by omega
  have ht_len : t.length = r.length - mid := by simp [t, List.length_drop]
  have ht_eq : t.length = (r.length + 1) / 2 := by
    rw [ht_len]
    dsimp [mid]
    omega
  have hr_eq : x ++ t = r := by
    dsimp [x, t]
    exact List.take_append_drop mid r
  have hrev : r.reverse = t.reverse ++ x.reverse := by
    rw [← hr_eq, List.reverse_append]
  have hkT_le : kt ≤ t.length := List.count_le_length
  have hbit_le_n : kt ≤ n := by omega
  let Tmax : ℕ := cF.time.eval N
  let B : ℕ := 1000000 * (N + 1) * (Tmax + 1) * (Pc + 1)
  have hB_N10 : 10 * (N + 1) ≤ B := by
    have hBeq : B = (N + 1) * (1000000 * (Tmax + 1) * (Pc + 1)) := by dsimp [B]; ring
    have hprod_pos : 0 < (Tmax + 1) * (Pc + 1) :=
      Nat.mul_pos (Nat.succ_pos Tmax) (Nat.succ_pos Pc)
    have hprod1 : 1 ≤ (Tmax + 1) * (Pc + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hprod_pos)
    have hfac : 10 ≤ 1000000 * (Tmax + 1) * (Pc + 1) := by
      have h1 : 1 ≤ Tmax + 1 := Nat.succ_pos _
      have h2 : 1 ≤ Pc + 1 := Nat.succ_pos _
      calc 10 ≤ 1000000 * 1 * 1 := by norm_num
        _ ≤ 1000000 * (Tmax + 1) * (Pc + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 h1) h2
    rw [hBeq]
    calc 10 * (N + 1) = (N + 1) * 10 := by ring
      _ ≤ (N + 1) * (1000000 * (Tmax + 1) * (Pc + 1)) :=
        Nat.mul_le_mul_left (N + 1) hfac
  have hB_T10 : 10 * (Tmax + 1) ≤ B := by
    have hBeq : B = (Tmax + 1) * (1000000 * (N + 1) * (Pc + 1)) := by dsimp [B]; ring
    have hprod_pos : 0 < (N + 1) * (Pc + 1) :=
      Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos Pc)
    have hprod1 : 1 ≤ (N + 1) * (Pc + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hprod_pos)
    have hfac : 10 ≤ 1000000 * (N + 1) * (Pc + 1) := by
      have h1 : 1 ≤ N + 1 := Nat.succ_pos _
      have h2 : 1 ≤ Pc + 1 := Nat.succ_pos _
      calc 10 ≤ 1000000 * 1 * 1 := by norm_num
        _ ≤ 1000000 * (N + 1) * (Pc + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 h1) h2
    rw [hBeq]
    calc 10 * (Tmax + 1) = (Tmax + 1) * 10 := by ring
      _ ≤ (Tmax + 1) * (1000000 * (N + 1) * (Pc + 1)) :=
        Nat.mul_le_mul_left (Tmax + 1) hfac
  have hB_P10 : 10 * (Pc + 1) ≤ B := by
    have hBeq : B = (Pc + 1) * (1000000 * (N + 1) * (Tmax + 1)) := by dsimp [B]; ring
    have hprod_pos : 0 < (N + 1) * (Tmax + 1) :=
      Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos Tmax)
    have hprod1 : 1 ≤ (N + 1) * (Tmax + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hprod_pos)
    have hfac : 10 ≤ 1000000 * (N + 1) * (Tmax + 1) := by
      have h1 : 1 ≤ N + 1 := Nat.succ_pos _
      have h2 : 1 ≤ Tmax + 1 := Nat.succ_pos _
      calc 10 ≤ 1000000 * 1 * 1 := by norm_num
        _ ≤ 1000000 * (N + 1) * (Tmax + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 h1) h2
    rw [hBeq]
    calc 10 * (Pc + 1) = (Pc + 1) * 10 := by ring
      _ ≤ (Pc + 1) * (1000000 * (N + 1) * (Tmax + 1)) :=
        Nat.mul_le_mul_left (Pc + 1) hfac
  have hB_prod : (Tmax + 1) * (Pc + 1) ≤ B := by
    have hBeq : B = ((Tmax + 1) * (Pc + 1)) * (1000000 * (N + 1)) := by dsimp [B]; ring
    have hpos : 0 < 1000000 * (N + 1) := Nat.mul_pos (by norm_num) (Nat.succ_pos N)
    rw [hBeq]
    exact Nat.le_mul_of_pos_right ((Tmax + 1) * (Pc + 1)) hpos
  have hB_mil : 1000000 ≤ B := by
    have hBeq : B = 1000000 * ((N + 1) * (Tmax + 1) * (Pc + 1)) := by dsimp [B]; ring
    have hpos : 0 < (N + 1) * (Tmax + 1) * (Pc + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos Tmax)) (Nat.succ_pos Pc)
    rw [hBeq]
    exact Nat.le_mul_of_pos_right 1000000 hpos
  have hmidceil_le : (r.length + 1) / 2 ≤ r.length := by omega
  have hx_len_le_N : x.length ≤ N := by omega
  have hbit_index_le : 2 * kt + 2 ≤ B := by
    have : kt ≤ N + 1 := by omega
    omega
  have hBig : 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) ≤ B := by
    have hB_eqab : B = 1000000 * ((N + 1) * ((Tmax + 1) * (Pc + 1))) := by dsimp [B]; ring
    have ha_pos : 0 < N + 1 := Nat.succ_pos N
    have hb_pos : 0 < (Tmax + 1) * (Pc + 1) :=
      Nat.mul_pos (Nat.succ_pos Tmax) (Nat.succ_pos Pc)
    have hle_ab : N + 1 + (Tmax + 1) * (Pc + 1) ≤
        2 * ((N + 1) * ((Tmax + 1) * (Pc + 1))) := by
      have h1 : N + 1 ≤ (N + 1) * ((Tmax + 1) * (Pc + 1)) :=
        Nat.le_mul_of_pos_right (N + 1) hb_pos
      have h2 : (Tmax + 1) * (Pc + 1) ≤ (N + 1) * ((Tmax + 1) * (Pc + 1)) :=
        Nat.le_mul_of_pos_left ((Tmax + 1) * (Pc + 1)) ha_pos
      omega
    rw [hB_eqab]
    calc 100 * (N + 1 + (Tmax + 1) * (Pc + 1))
        ≤ 100 * (2 * ((N + 1) * ((Tmax + 1) * (Pc + 1)))) :=
          Nat.mul_le_mul_left 100 hle_ab
      _ = 200 * ((N + 1) * ((Tmax + 1) * (Pc + 1))) := by ring
      _ ≤ 1000000 * ((N + 1) * ((Tmax + 1) * (Pc + 1))) :=
          Nat.mul_le_mul_right _ (by norm_num)
  have hnN : n ≤ N := by rw [hN]; omega
  have ht_le_n : t.length ≤ n := by rw [ht_len]; omega
  have hprod_le : Tmax * Pc ≤ (Tmax + 1) * (Pc + 1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hTprod_le : Tmax ≤ (Tmax + 1) * (Pc + 1) := by
    have hp : 1 ≤ Pc + 1 := Nat.succ_pos Pc
    calc Tmax ≤ Tmax + 1 := Nat.le_succ Tmax
      _ = (Tmax + 1) * 1 := by ring
      _ ≤ (Tmax + 1) * (Pc + 1) := Nat.mul_le_mul_left _ hp
  have hchain : EvalsIn (TM2.step (prog M inA outA))
      (initList (machine M inA outA) (bitEncode s))
      (some (haltList (machine M inA outA) (bitEncode target)))
      (timePoly.eval N) := by
    let S0 : ∀ i : M.K, List (M.Γ i) := fun _ => []
    let Cp : CS M := { emptyCS M with inp := [], rRev := r.reverse, cntN := List.replicate r.length (), cntL := List.replicate (s.length + 1) () }
    have hp := run_parse (M := M) inA outA s
    rcases hp with ⟨vp, hpms, hph, hpbit, hevp⟩
    have hevp' : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M)
          { emptyCS M with inp := bitEncode s } S0)
        (some (mkCfg M (some (lblC M Phase.divStep)) vp Cp S0)) (n + 2) := by
      simpa [Cp, r, S0, n] using hevp
    have hevpB := evalsMono hevp' (by
      have : n + 2 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        have : n + 2 ≤ 3 * (N + 1) := by omega
        omega
      exact this.trans hBig)
    let cT : ℕ := (r.length + 1) / 2
    let cTlist : List Unit := List.replicate cT ()
    let C1 : CS M := { Cp with cntN := [], cntT := List.replicate cT () ++ Cp.cntT }
    have hdiv := run_divStep (M := M) inA outA r.length vp Cp S0 (by simp [Cp])
    rcases hdiv with ⟨v1, hv1ms, hv1h, hv1bit, hevdiv⟩
    have hpv1 : Pres vp v1 := ⟨hv1ms, hv1h, hv1bit⟩
    have hC1cntT : C1.cntT = cTlist := by simp [C1, Cp, cTlist, emptyCS]
    have hmidceil_le' : (r.length + 1) / 2 ≤ r.length := hmidceil_le
    have hevdivB := evalsMono hevdiv (by
      have hc : r.length / 2 + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        have h1 : r.length / 2 + 1 ≤ r.length + 1 := by omega
        omega
      exact hc.trans hBig)
    let C2 : CS M := { C1 with cntT := [], rRev := C1.rRev.drop cTlist.length, tFwd := (C1.rRev.take cTlist.length).reverse ++ C1.tFwd }
    have hcTlen : cTlist.length ≤ C1.rRev.length := by
      have h1 : cTlist.length = (r.length + 1) / 2 := by simp [cTlist, cT]
      have h2 : C1.rRev.length = r.length := by simp [C1, Cp]
      rw [h1, h2]
      exact hmidceil_le
    have hmv := run_moveT (M := M) inA outA cTlist v1 C1 S0 hC1cntT hcTlen
    rcases hmv with ⟨v2, hpres2, hevmv⟩
    have hpres1_2 : Pres vp v2 := Pres_trans hpv1 hpres2
    have hcTlist_len : cTlist.length = t.length := by
      have h1 : cTlist.length = (r.length + 1) / 2 := by simp [cTlist, cT]
      rw [h1, ← ht_eq]
    have hC1rRev : C1.rRev = r.reverse := by simp [C1, Cp]
    have hC2rRev : C2.rRev = x.reverse := by
      simp [C2, hC1rRev, hrev, hcTlist_len]
    have hC2tFwd : C2.tFwd = t := by
      simp [C2, C1, Cp, emptyCS, hC1rRev, hrev, hcTlist_len]
    have hevmvB := evalsMono hevmv (by
      have h1 : cTlist.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        have : cTlist.length = (r.length + 1) / 2 := by simp [cTlist, cT]
        omega
      exact h1.trans hBig)
    let C3 : CS M := { C2 with rRev := [], xFwd := x.reverse.reverse ++ C2.xFwd }
    have hevxtf := run_xToFwd (M := M) inA outA x.reverse v2 C2 S0 hC2rRev
    rcases hevxtf with ⟨v3, hpres3, hevxtf'⟩
    have hpres1_3 : Pres vp v3 := Pres_trans hpres1_2 hpres3
    have hC3xFwd : C3.xFwd = x := by simp [C3, C2, C1, Cp, emptyCS]
    have hC3tFwd : C3.tFwd = t := by simp [C3, hC2tFwd]
    have hevxtfB := evalsMono hevxtf' (by
      have h1 : x.reverse.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        simp only [List.length_reverse]
        omega
      exact h1.trans hBig)
    let C4 : CS M := { C3 with tFwd := [], work := t.reverse ++ C3.work, cntK := List.replicate (t.count true) () ++ C3.cntK }
    have hevct := run_countT (M := M) inA outA t v3 C3 S0 hC3tFwd
    rcases hevct with ⟨v4, hpres4, hevct'⟩
    have hpres1_4 : Pres vp v4 := Pres_trans hpres1_3 hpres4
    have hC4work : C4.work = t.reverse := by simp [C4, C3, C2, C1, Cp, emptyCS]
    have hC4cntK : C4.cntK = List.replicate kt () := by simp [C4, C3, C2, C1, Cp, emptyCS, kt]
    have hevctB := evalsMono hevct' (by
      have h1 : t.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
      exact h1.trans hBig)
    let C5 : CS M := { C4 with work := [], tFwd := t.reverse.reverse ++ C4.tFwd }
    have hevrt := run_restoreT (M := M) inA outA t.reverse v4 C4 S0 hC4work
    rcases hevrt with ⟨v5, hpres5, hevrt'⟩
    have hpres1_5 : Pres vp v5 := Pres_trans hpres1_4 hpres5
    have hC5tFwd : C5.tFwd = t := by simp [C5, C4, C3, C2, C1, Cp]
    have hC5cntK : C5.cntK = List.replicate kt () := by simp [C5, hC4cntK]
    have hC5xFwd : C5.xFwd = x := by simp [C5, C4, hC3xFwd]
    have hC5work : C5.work = [] := rfl
    have hC5inp : C5.inp = [] := by simp [C5, C4, C3, C2, C1, Cp]
    have hevrtB := evalsMono hevrt' (by
      have h1 : t.reverse.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        simp only [List.length_reverse]
        omega
      exact h1.trans hBig)
    have hv5bit : v5.bit = false := by
      have hb := hpres1_5.2.2
      exact hb.trans hpbit
    have hidx := run_index (M := M) inA outA kt x v5 C5 S0 hC5cntK hC5xFwd hC5work hv5bit
    rcases hidx with ⟨v6, hv6ms, hv6h, hv6bit, hevidx⟩
    have hevidxB := evalsMono hevidx (by
      have h1 : 2 * kt + 2 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
      exact h1.trans hBig)
    let C6 : CS M := { C5 with cntK := [], xFwd := x, work := [] }
    let C7 : CS M := { C6 with xFwd := [], work := x.reverse ++ C6.work }
    have hC6xFwd : C6.xFwd = x := rfl
    have hrvx := run_revX (M := M) inA outA x v6 C6 S0 hC6xFwd
    rcases hrvx with ⟨v7, hpres7, hevrvx⟩
    have hv6h' : v6.h = s.headD false := by
      have h1 : v6.h = v5.h := hv6h
      have h2 : v5.h = vp.h := hpres1_5.2.1
      exact h1.trans (h2.trans hph)
    have hv6bit' : v6.bit = bit := by
      have hb : bit = (x[kt]?).getD false := rfl
      exact hv6bit.trans hb.symm
    have hC7work : C7.work = x.reverse := by simp [C7, C6, C5, C4, C3, C2, C1, Cp]
    have hevrvxB := evalsMono hevrvx (by
      have h1 : x.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
      exact h1.trans hBig)
    let C8 : CS M := { C7 with work := [] }
    let S8 : ∀ i : M.K, List (M.Γ i) :=
      Function.update S0 M.k₀ (prepBlocks inA x.reverse ++ S0 M.k₀)
    have hpr := run_prepM (M := M) inA outA x.reverse v7 C7 S0 hC7work
    rcases hpr with ⟨v8, hpres8, hevpr⟩
    have hC8tFwd : C8.tFwd = t := by simp [C8, C7, C6, C5, C4, C3, hC3tFwd]
    have hC8cntL : C8.cntL = List.replicate (n + 1) () := by
      have h1 : C8.cntL = Cp.cntL := by simp [C8, C7, C6, C5, C4, C3, C2, C1]
      have h2 : Cp.cntL = List.replicate (s.length + 1) () := rfl
      rw [h1, h2]
    have hC8outRev : C8.outRev = [] := by simp [C8, C7, C6, C5, C4, C3, C2, C1, Cp, emptyCS]
    have hC8out : C8.out = [] := by simp [C8, C7, C6, C5, C4, C3, C2, C1, Cp, emptyCS]
    have hC8inp : C8.inp = [] := by simp [C8, C7, C6, C5, C4, C3, C2, C1, Cp, emptyCS]
    have hC8rRev : C8.rRev = [] := by simp [C8, C7, C6, C5, C4, C3]
    have hC8xFwd : C8.xFwd = [] := by simp [C8, C7, C6]
    have hC8work : C8.work = [] := rfl
    have hC8cntN : C8.cntN = [] := by simp [C8, C7, C6, C5, C4, C3, C2, C1, Cp]
    have hC8cntT : C8.cntT = [] := by simp [C8, C7, C6, C5, C4, C3, C2, C1, Cp]
    have hC8cntK : C8.cntK = [] := by simp [C8, C7, C6]
    have hevprB := evalsMono hevpr (by
      have h1 : x.reverse.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        simp only [List.length_reverse]
        omega
      exact h1.trans hBig)
    have hS8eq : S8 = (initList M (List.map inA.invFun (bitEncode x))).stk := by
      rw [initList_stk_gen]
      simp [S8, S0, prepBlocks_reverse]
    have hv8h : v8.h = h := (hpres8.2.1.trans hpres7.2.1).trans hv6h'
    have hv8bit : v8.bit = bit := (hpres8.2.2.trans hpres7.2.2).trans hv6bit'
    let v9 : St M := { v8 with ms := M.initialState }
    have hstart := evalsStep (step_startRunM (M := M) inA outA v8 C8 S8)
    have hstartB := evalsMono hstart (by
      have : 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
      exact this.trans hBig)
    let xinput : List (M.Γ M.k₀) := List.map inA.invFun (bitEncode x)
    have hMx := hM x
    let haltOut : List (M.Γ M.k₁) := List.map outA.invFun (bitEncode y)
    have hsim := simulateM (M := M) inA outA v8 C8 hMx.steps
      (initList M xinput) (haltList M haltOut) hMx.evals_in_steps
    have hstart_eq : mkCfg M (some (lblM M M.main)) v9 C8 S8 =
        embedM v8 C8 (initList M xinput) := by
      apply cfg_ext
      · rfl
      · rfl
      · change mix M C8 S8 = mix M C8 (initList M xinput).stk
        rw [hS8eq]
    rw [← hstart_eq] at hsim
    let Shalt : ∀ i : M.K, List (M.Γ i) := (haltList M haltOut).stk
    have hend_eq : embedM v8 C8 (haltList M haltOut) =
        mkCfg M (some (lblC M Phase.collectLoop)) v9 C8 Shalt := by
      apply cfg_ext
      · rfl
      · rfl
      · rfl
    rw [hend_eq] at hsim
    have hMxle : hMx.steps ≤ Tmax := by
      have h1 : hMx.steps ≤ tf x := hMx.steps_le_m
      have h2 : tf x ≤ Tmax := by
        dsimp [tf, Tmax]
        apply poly_eval_mono cF.time
        rw [length_bitEncode_list, hN]
        omega
      exact h1.trans h2
    have hsimB := evalsMono hsim (by
      have h1 : hMx.steps ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
        have hTle : Tmax ≤ N + 1 + (Tmax + 1) * (Pc + 1) := by omega
        have hTle100 : Tmax ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
        exact hMxle.trans hTle100
      exact h1.trans hBig)
    let cLim : List Unit := List.replicate (n + 1) ()
    have hC8cntL' : C8.cntL = cLim := by simpa [cLim] using hC8cntL
    have hcLim_len : cLim.length = n + 1 := by simp [cLim]
    have hShalt_k1 : Shalt M.k₁ = List.map outA.invFun (bitEncode y) := by
      dsimp [Shalt]
      rw [haltList_stk_gen]
      simp [haltOut]
    have hv9h : v9.h = h := hv8h
    have hv9bit : v9.bit = bit := hv8bit
    have hShalt_ne : ∀ k : M.K, k ≠ M.k₁ → Shalt k = [] := by
      intro k hk
      dsimp [Shalt]
      rw [haltList_stk_gen]
      simp [Function.update, hk]
    have htail : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.collectLoop)) v9 C8 Shalt)
        (some (mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => [])))
        (2 * B) := by
      by_cases hyle : y.length ≤ cLim.length
      · have hcol := run_collect_short (M := M) inA outA y cLim hyle v9 C8 Shalt hShalt_k1 hC8cntL'
        rcases hcol with ⟨v10, hpres10, hevcol⟩
        have hcolB := evalsMono hevcol (by
          have hylen : y.length ≤ n + 1 := by
            have := hyle
            rw [hcLim_len] at this
            exact this
          have h1 : y.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
          exact h1.trans hBig)
        have hv10bit : v10.bit = bit := hpres10.2.2.trans hv9bit
        have hv10h : v10.h = h := hpres10.2.1.trans hv9h
        let C10 : CS M := { C8 with outRev := y.reverse ++ C8.outRev, cntL := cLim.drop y.length }
        let S10 : ∀ i : M.K, List (M.Γ i) := Function.update Shalt M.k₁ []
        have hC10tFwd : C10.tFwd = t := by simp [C10, hC8tFwd]
        have hC10cntL : C10.cntL = cLim.drop y.length := rfl
        have hS10k1 : S10 M.k₁ = [] := by simp [S10]
        have happ := run_append_done (M := M) inA outA t (cLim.drop y.length) v10 C10 S10
          hC10tFwd hC10cntL hS10k1
        have happB := evalsMono happ (by
          have hylen : y.length ≤ n + 1 := by
            have := hyle
            rw [hcLim_len] at this
            exact this
          have hC10outRev : C10.outRev = y.reverse := by simp [C10, hC8outRev]
          have houtlen : C10.outRev.length = y.length := by rw [hC10outRev]; simp
          have hdroplen : (cLim.drop y.length).length ≤ n + 1 := by
            rw [List.length_drop]
            omega
          have h1 : 2 * (t.length + (cLim.drop y.length).length + C10.outRev.length) + 10 ≤
              100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by omega
          exact h1.trans hBig)
        have hfinalbits : bitEncode (C10.outRev.reverse ++ List.take (cLim.drop y.length).length (t ++ [v10.bit, v10.h])) ++ C10.out =
            bitEncode target := by
          have hylen : y.length ≤ n + 1 := by
            have := hyle
            rw [hcLim_len] at this
            exact this
          have hdroplen : (cLim.drop y.length).length = n + 1 - y.length := by
            rw [List.length_drop, hcLim_len]
          have hC10outRev : C10.outRev = y.reverse := by simp [C10, hC8outRev]
          have hC10out : C10.out = [] := by simp [C10, hC8out]
          have htake : List.take (cLim.drop y.length).length (t ++ [v10.bit, v10.h]) =
              List.take (n + 1 - y.length) (t ++ [bit, h]) := by
            rw [hdroplen, hv10bit, hv10h]
          have htarget_take : target = y ++ List.take (n + 1 - y.length) (t ++ [bit, h]) := by
            dsimp [target]
            rw [List.append_assoc]
            have hk : y.length + (n + 1 - y.length) = n + 1 := by omega
            have h := List.take_length_add_append (l₁ := y) (l₂ := t ++ [bit, h]) (i := n + 1 - y.length)
            rw [hk] at h
            exact h
          rw [htarget_take, hC10outRev, List.reverse_reverse, htake, hC10out]
          simp
        have hfb : bitEncode (y ++ List.take (n + 1 - y.length) (t ++ [bit, h])) = bitEncode target := by
          have h1 : C10.outRev.reverse ++ List.take (cLim.drop y.length).length (t ++ [v10.bit, v10.h]) =
              y ++ List.take (n + 1 - y.length) (t ++ [bit, h]) := by
            rw [show C10.outRev = y.reverse from by simp [C10, hC8outRev],
              List.reverse_reverse,
              show (cLim.drop y.length).length = n + 1 - y.length from by rw [List.length_drop, hcLim_len],
              hv10bit, hv10h]
          have h2 : C10.out = [] := by simp [C10, hC8out]
          rw [h1, h2] at hfinalbits
          simpa using hfinalbits
        let Cfin10 : CS M := { C10 with tFwd := [], cntL := [], outRev := [], out := bitEncode (C10.outRev.reverse ++ List.take (cLim.drop y.length).length (t ++ [v10.bit, v10.h])) ++ C10.out }
        have hCfin10 : Cfin10 = finalCS M (bitEncode target) := by
          apply cs_ext <;> simp [Cfin10, finalCS, emptyCS, C10, C8, C7, C6, C5, C4, C3, C2, C1, Cp, hC8inp, hC8rRev, hC8xFwd,
            hC8work, hC8outRev, hC8out, hC8cntN, hC8cntT, hC8cntK, hfb, hcLim_len, hv10bit, hv10h]
        have hSfin10 : Function.update S10 M.k₁ [] = (fun _ : M.K => ([] : List (M.Γ _))) := by
          funext k
          by_cases hk : k = M.k₁
          · subst hk
            simp [Function.update]
          · simp [S10, Function.update, hk, hShalt_ne k hk]
        have hfin_short : mkCfg M none (initSt M) Cfin10 (Function.update S10 M.k₁ []) =
            mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => []) := by
          rw [hCfin10, hSfin10]
        have hexact : mkCfg M none (initSt M) Cfin10 (Function.update S10 M.k₁ []) =
            mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => []) := hfin_short
        rw [hexact] at happB
        have hcomb := evalsTrans hcolB happB
        exact evalsMono hcomb (le_of_eq (Nat.two_mul B).symm)
      · have hlt : cLim.length < y.length := by omega
        have hcol := run_collect_long (M := M) inA outA y cLim hlt v9 C8 Shalt hShalt_k1 hC8cntL'
        rcases hcol with ⟨v10, hpres10, hevcol⟩
        let Lm : List (M.Γ M.k₁) := List.map outA.invFun (bitEncode (y.drop cLim.length))
        let C10 : CS M := { C8 with outRev := (y.take cLim.length).reverse ++ C8.outRev, cntL := [] }
        let S10 : ∀ i : M.K, List (M.Γ i) := Function.update Shalt M.k₁ Lm
        have hcolB := evalsMono hevcol (by
          have h1 : cLim.length + 1 ≤ 100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
            rw [hcLim_len]; omega
          exact h1.trans hBig)
        have hC10tFwd : C10.tFwd = t := by simp [C10, hC8tFwd]
        have hC10cntL : C10.cntL = [] := rfl
        have hC10outRev : C10.outRev = (y.take cLim.length).reverse := by simp [C10, hC8outRev]
        have hC10out : C10.out = [] := by simp [C10, hC8out]
        have hS10k1 : S10 M.k₁ = Lm := by simp [S10]
        have hclean := run_clean_emit (M := M) inA outA Lm t [] (y.take cLim.length).reverse
          v10 C10 S10 hS10k1 hC10tFwd hC10cntL hC10outRev
        have hLm_le : Lm.length ≤ N + Tmax * Pc := by
          have hLm_out : Lm.length ≤ haltOut.length := by
            dsimp [Lm, haltOut]
            rw [List.length_map, List.length_map]
            have hdrop_le : (y.drop cLim.length).length ≤ y.length := by
              rw [List.length_drop]; exact Nat.sub_le _ _
            rw [length_bitEncode_list, length_bitEncode_list]
            omega
          have hHaltTotal : totalLen (haltList M haltOut).stk = haltOut.length :=
            totalLen_haltList haltOut
          have hiter := iter_totalLen_le (M := M) (initList M xinput) hMx.steps
            (haltList M haltOut) hMx.evals_in_steps
          have hinitLen : totalLen (initList M xinput).stk = xinput.length :=
            totalLen_initList xinput
          have hXleN : xinput.length ≤ N := by
            dsimp [xinput]
            rw [List.length_map, length_bitEncode_list, hN]
            omega
          have hstepMul : hMx.steps * Pc ≤ Tmax * Pc := Nat.mul_le_mul_right Pc hMxle
          calc Lm.length ≤ haltOut.length := hLm_out
            _ = totalLen (haltList M haltOut).stk := hHaltTotal.symm
            _ ≤ totalLen (initList M xinput).stk + hMx.steps * Mpush M := hiter
            _ = xinput.length + hMx.steps * Pc := by rw [hinitLen]
            _ ≤ N + Tmax * Pc := Nat.add_le_add hXleN hstepMul
        have hcleanB := evalsMono hclean (by
          have hTakeLen : ((y.take cLim.length).reverse).length = cLim.length := by
            simp [List.length_reverse, List.length_take, Nat.min_eq_left (le_of_lt hlt)]
          have h1 : Lm.length + t.length + ([] : List Unit).length + ((y.take cLim.length).reverse).length + 5 ≤
              100 * (N + 1 + (Tmax + 1) * (Pc + 1)) := by
            rw [hTakeLen]
            simp only [List.length_nil]
            have hL1 : Lm.length ≤ N + (Tmax + 1) * (Pc + 1) :=
              le_trans hLm_le (Nat.add_le_add_left hprod_le N)
            have ht1 : t.length ≤ N := le_trans ht_le_n hnN
            have hc1 : cLim.length ≤ N + 1 := by rw [hcLim_len]; omega
            omega
          exact h1.trans hBig)
        have hfinalbits : bitEncode ((y.take cLim.length).reverse.reverse) ++ C10.out =
            bitEncode target := by
          have htarget_take : target = y.take cLim.length := by
            dsimp [target]
            have hlt' : n + 1 < y.length := by
              have := hlt
              rw [hcLim_len] at this
              exact this
            have htakey : List.take (n + 1) (y ++ (t ++ [bit, h])) = List.take (n + 1) y := by
              rw [List.take_append_of_le_length (le_of_lt hlt')]
            have htarget' : List.take (n + 1) (y ++ t ++ [bit, h]) =
                List.take (n + 1) (y ++ (t ++ [bit, h])) := by rw [List.append_assoc]
            rw [htarget', htakey]
            have : cLim.length = n + 1 := hcLim_len
            rw [← this]
          rw [htarget_take, List.reverse_reverse, hC10out]
          simp
        have hfb : bitEncode (List.take cLim.length y) ++ [] = bitEncode target := by
          simpa [List.reverse_reverse, hC10out] using hfinalbits
        let Cfin10 : CS M := { C10 with tFwd := [], cntL := [], outRev := [], out := bitEncode ((y.take cLim.length).reverse.reverse) ++ C10.out }
        have hCfin10 : Cfin10 = finalCS M (bitEncode target) := by
          apply cs_ext <;> simp [Cfin10, finalCS, emptyCS, C10, C8, C7, C6, C5, C4, C3, C2, C1, Cp, hC8inp, hC8rRev, hC8xFwd,
            hC8work, hC8outRev, hC8out, hC8cntN, hC8cntT, hC8cntK, hfb]
        have hSfin10 : Function.update S10 M.k₁ [] = (fun _ : M.K => ([] : List (M.Γ _))) := by
          funext k
          by_cases hk : k = M.k₁
          · subst hk
            simp [Function.update]
          · simp [S10, Function.update, hk, hShalt_ne k hk]
        have hexact : mkCfg M none (initSt M) Cfin10 (Function.update S10 M.k₁ []) =
            mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => []) := by
          rw [hCfin10, hSfin10]
        rw [hexact] at hcleanB
        have hcomb := evalsTrans hcolB hcleanB
        exact evalsMono hcomb (le_of_eq (Nat.two_mul B).symm)
    have hTmax_le : Tmax ≤ Csum * (N + 1) ^ d := by
      dsimp [Tmax, Csum, d]
      exact poly_eval_coeff_bound cF.time N
    have hpoly : 100 * B ≤ Cfinal * (N + 1) ^ (d + 5) := by
      have hpowpos : 0 < (N + 1) ^ d := pow_pos (Nat.succ_pos N) d
      have hpow1 : 1 ≤ (N + 1) ^ d := by omega
      have hTplus : Tmax + 1 ≤ (Csum + 1) * (N + 1) ^ d := by
        calc Tmax + 1 ≤ Csum * (N + 1) ^ d + 1 := Nat.add_le_add_right hTmax_le 1
          _ ≤ Csum * (N + 1) ^ d + (N + 1) ^ d := Nat.add_le_add_left hpow1 _
          _ = (Csum + 1) * (N + 1) ^ d := by ring
      have hBmono : B ≤ 1000000 * (N + 1) * ((Csum + 1) * (N + 1) ^ d) * (Pc + 1) := by
        dsimp [B]
        exact Nat.mul_le_mul_right (Pc + 1)
          (Nat.mul_le_mul_left (1000000 * (N + 1)) hTplus)
      have hpow_le : (N + 1) ^ (d + 1) ≤ (N + 1) ^ (d + 5) :=
        Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      have hcoef : 100000000 * (Csum + 1) * (Pc + 1) ≤ 1000000000 * (Pc + 1) * (Csum + 1) := by
        have h1 : 100000000 * ((Csum + 1) * (Pc + 1)) ≤ 1000000000 * ((Csum + 1) * (Pc + 1)) :=
          Nat.mul_le_mul_right _ (by norm_num)
        calc 100000000 * (Csum + 1) * (Pc + 1) = 100000000 * ((Csum + 1) * (Pc + 1)) := by ring
          _ ≤ 1000000000 * ((Csum + 1) * (Pc + 1)) := h1
          _ = 1000000000 * (Pc + 1) * (Csum + 1) := by ring
      have hEqMid : 100 * (1000000 * (N + 1) * ((Csum + 1) * (N + 1) ^ d) * (Pc + 1)) =
          (100000000 * (Csum + 1) * (Pc + 1)) * (N + 1) ^ (d + 1) := by
        rw [pow_succ]
        ring
      calc 100 * B ≤ 100 * (1000000 * (N + 1) * ((Csum + 1) * (N + 1) ^ d) * (Pc + 1)) :=
            Nat.mul_le_mul_left 100 hBmono
        _ = (100000000 * (Csum + 1) * (Pc + 1)) * (N + 1) ^ (d + 1) := hEqMid
        _ ≤ (1000000000 * (Pc + 1) * (Csum + 1)) * (N + 1) ^ (d + 5) :=
            Nat.mul_le_mul hcoef hpow_le
        _ = Cfinal * (N + 1) ^ (d + 5) := by dsimp [Cfinal]
    have hc1 := evalsMono (evalsTrans hevpB hevdivB)
      (le_of_eq (by ring : B + B = 2 * B))
    have hc2 := evalsMono (evalsTrans hc1 hevmvB)
      (le_of_eq (by ring : 2 * B + B = 3 * B))
    have hc3 := evalsMono (evalsTrans hc2 hevxtfB)
      (le_of_eq (by ring : 3 * B + B = 4 * B))
    have hc4 := evalsMono (evalsTrans hc3 hevctB)
      (le_of_eq (by ring : 4 * B + B = 5 * B))
    have hc5 := evalsMono (evalsTrans hc4 hevrtB)
      (le_of_eq (by ring : 5 * B + B = 6 * B))
    have hc6 := evalsMono (evalsTrans hc5 hevidxB)
      (le_of_eq (by ring : 6 * B + B = 7 * B))
    have hc7 := evalsMono (evalsTrans hc6 hevrvxB)
      (le_of_eq (by ring : 7 * B + B = 8 * B))
    have hc8 := evalsMono (evalsTrans hc7 hevprB)
      (le_of_eq (by ring : 8 * B + B = 9 * B))
    have hc9 := evalsMono (evalsTrans hc8 hstartB)
      (le_of_eq (by ring : 9 * B + B = 10 * B))
    have hc10 := evalsMono (evalsTrans hc9 hsimB)
      (le_of_eq (by ring : 10 * B + B = 11 * B))
    have hc11 := evalsMono (evalsTrans hc10 htail)
      (le_of_eq (by ring : 11 * B + 2 * B = 13 * B))
    have hcomb100 : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M)
          { emptyCS M with inp := bitEncode s } S0)
        (some (mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => [])))
        (100 * B) :=
      evalsMono hc11 (Nat.mul_le_mul_right B (by norm_num : 13 ≤ 100))
    have hEval : timePoly.eval N = Cfinal * (N + 1) ^ (d + 5) := by
      dsimp [timePoly]
      exact boundPoly_eval Cfinal (d + 5) N
    have hcombPoly : EvalsIn (TM2.step (prog M inA outA))
        (mkCfg M (some (lblC M Phase.parse0)) (initSt M)
          { emptyCS M with inp := bitEncode s } S0)
        (some (mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => [])))
        (timePoly.eval N) := by
      have := evalsMono hcomb100 hpoly
      rwa [show Cfinal * (N + 1) ^ (d + 5) = timePoly.eval N from hEval.symm] at this
    have hinit' : initList (machine M inA outA) (bitEncode s) =
        mkCfg M (some (lblC M Phase.parse0)) (initSt M)
          { emptyCS M with inp := bitEncode s } S0 := by
      simpa [S0] using initList_machine_eq (M := M) inA outA s
    have hfinalcfg : mkCfg M none (initSt M) (finalCS M (bitEncode target)) (fun _ : M.K => []) =
        haltList (machine M inA outA) (bitEncode target) :=
      final_machine_eq (M := M) inA outA (bitEncode target)
    rw [hinit', ← hfinalcfg]
    exact hcombPoly
  exact Classical.choice hchain
