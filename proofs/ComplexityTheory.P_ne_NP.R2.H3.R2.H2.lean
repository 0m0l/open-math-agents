import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2
import Mathlib

/-!
# Proof of H2 for ComplexityTheory.P_ne_NP.R2.H3.R2

We encode NP witnesses as delimited codes and evaluate the reference table at a
given address using a polynomial-time multi-stack TM2 machine wrapping the
verifier machine.
-/

namespace OMA_R2_H3_R2_H2

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2
open Turing.TM2.Stmt StateTransition

@[simp] lemma bitEncode_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := by
  simp [bitEncode, BitstringEncoding.toEncoding, List.map_map]
  rfl

lemma bitEncode_list_eq (l : List Bool) :
    bitEncode l = l.flatMap (fun b => [true, b, false]) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons b t, ih]
    simp [List.flatMap_cons]

lemma length_bitEncode_list (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  rw [bitEncode_list_eq]
  induction l with
  | nil => simp
  | cons b t ih => simp [ih]; omega

lemma bitEncode_pair_list (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  rw [bitEncode_pair_list]
  simp [List.length_append, length_bitEncode_list, length_delimit]
  omega

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

@[simp] lemma bitEncode_nil : bitEncode ([] : List Bool) = [] := by
  rw [bitEncode_list_eq]
  rfl

lemma delimit_cons (b : Bool) (t : List Bool) :
    delimit (b :: t) = true :: b :: delimit t := rfl

lemma delimit_nil : delimit ([] : List Bool) = [false] := rfl

lemma length_delimit' (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit_cons, ih]; omega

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

-- ===== Machine construction =====

instance instFintypeK (P : FinTM2) : Fintype P.K := P.kFin
instance instDecEqK (P : FinTM2) : DecidableEq P.K := P.kDecidableEq
instance instFintypeLam (P : FinTM2) : Fintype P.Λ := P.ΛFin
instance instFintypeSig (P : FinTM2) : Fintype P.σ := P.σFin


inductive AuxK : Type
| inp | out | addr | y | y2 | w | m | cnt | n | rev | tmp
deriving DecidableEq

instance instFintypeAuxK : Fintype AuxK :=
  Fintype.ofList [AuxK.inp, AuxK.out, AuxK.addr, AuxK.y, AuxK.y2,
    AuxK.w, AuxK.m, AuxK.cnt, AuxK.n, AuxK.rev, AuxK.tmp]
    (by intro x; cases x <;> simp)

def aInp : AuxK := AuxK.inp
def aOut : AuxK := AuxK.out
def aAddr : AuxK := AuxK.addr
def aY : AuxK := AuxK.y
def aY2 : AuxK := AuxK.y2
def aW : AuxK := AuxK.w
def aM : AuxK := AuxK.m
def aCnt : AuxK := AuxK.cnt
def aN : AuxK := AuxK.n
def aRev : AuxK := AuxK.rev
def aTmp : AuxK := AuxK.tmp

inductive Phase : Type
| parseYStart | parseYBit | parseW | parseAddr | lenPush | lenCheck
| buildW | pushDelim | buildY | startQ | dDone | pinExtract
| collectRev | revLoop | bitOne | bitZero | doubleLoop | moveTmpToCnt
| checkBudget | dropLoop | readYBit | outFalse | outTrue | outSym
| haltFinal | clear (i : Fin 10)
deriving DecidableEq, Fintype

def phParseYStart : Phase := Phase.parseYStart
def phParseYBit : Phase := Phase.parseYBit
def phParseW : Phase := Phase.parseW
def phParseAddr : Phase := Phase.parseAddr
def phLenPush : Phase := Phase.lenPush
def phLenCheck : Phase := Phase.lenCheck
def phBuildW : Phase := Phase.buildW
def phPushDelim : Phase := Phase.pushDelim
def phBuildY : Phase := Phase.buildY
def phStartQ : Phase := Phase.startQ
def phDdone : Phase := Phase.dDone
def phPinExtract : Phase := Phase.pinExtract
def phCollectRev : Phase := Phase.collectRev
def phRevLoop : Phase := Phase.revLoop
def phBitOne : Phase := Phase.bitOne
def phBitZero : Phase := Phase.bitZero
def phDoubleLoop : Phase := Phase.doubleLoop
def phMoveTmpToCnt : Phase := Phase.moveTmpToCnt
def phCheckBudget : Phase := Phase.checkBudget
def phDropLoop : Phase := Phase.dropLoop
def phReadYBit : Phase := Phase.readYBit
def phOutFalse : Phase := Phase.outFalse
def phOutTrue : Phase := Phase.outTrue
def phOutSym : Phase := Phase.outSym
def phHaltFinal : Phase := Phase.haltFinal

def clearAux (i : Fin 10) : AuxK :=
  if i.val = 0 then AuxK.inp
  else if i.val = 1 then AuxK.addr
  else if i.val = 2 then AuxK.y
  else if i.val = 3 then AuxK.y2
  else if i.val = 4 then AuxK.w
  else if i.val = 5 then AuxK.m
  else if i.val = 6 then AuxK.cnt
  else if i.val = 7 then AuxK.n
  else if i.val = 8 then AuxK.rev
  else AuxK.tmp

def nextClear (i : Fin 10) : Phase :=
  if h : i.val + 1 < 10 then Phase.clear ⟨i.val + 1, h⟩ else Phase.haltFinal

def phClear0 : Phase := Phase.clear ⟨0, by decide⟩

abbrev OurL (ΛP ΛQ : Type) := Phase ⊕ (ΛP ⊕ ΛQ)
abbrev lp {ΛP ΛQ : Type} (p : Phase) : OurL ΛP ΛQ := Sum.inl p
abbrev lpinP {ΛP ΛQ : Type} (l : ΛP) : OurL ΛP ΛQ := Sum.inr (Sum.inl l)
abbrev lblD {ΛP ΛQ : Type} (l : ΛQ) : OurL ΛP ΛQ := Sum.inr (Sum.inr l)

abbrev OurK (KP KQ : Type) := AuxK ⊕ (KP ⊕ KQ)
abbrev embedKPin {KP KQ : Type} (k : KP) : OurK KP KQ := Sum.inr (Sum.inl k)
abbrev embedKQ {KP KQ : Type} (k : KQ) : OurK KP KQ := Sum.inr (Sum.inr k)
abbrev auxK {KP KQ : Type} (a : AuxK) : OurK KP KQ := Sum.inl a

abbrev OurΓ {KP KQ : Type} (ΓP : KP → Type) (ΓQ : KQ → Type) : OurK KP KQ → Type
| Sum.inl _ => Bool
| Sum.inr (Sum.inl k) => ΓP k
| Sum.inr (Sum.inr k) => ΓQ k

structure OurState (σP σQ : Type) where
  flag : Bool
  sym : Bool
  mod3 : Fin 3
  pinv : σP
  dvar : σQ

def stateEquiv (σP σQ : Type) : OurState σP σQ ≃ Bool × Bool × Fin 3 × σP × σQ where
  toFun s := (s.flag, s.sym, s.mod3, s.pinv, s.dvar)
  invFun x := { flag := x.1, sym := x.2.1, mod3 := x.2.2.1, pinv := x.2.2.2.1, dvar := x.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨a,b,c,d,e⟩; rfl

instance instFintypeState (σP σQ : Type) [Fintype σP] [Fintype σQ] :
    Fintype (OurState σP σQ) :=
  Fintype.ofEquiv (Bool × Bool × Fin 3 × σP × σQ) (stateEquiv σP σQ).symm

abbrev OurStmt (P Q : FinTM2) :=
  TM2.Stmt (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)

def embedStmtP (P Q : FinTM2) : TM2.Stmt P.Γ P.Λ P.σ → OurStmt P Q
  | push k f q => push (embedKPin k) (fun s => f s.pinv) (embedStmtP P Q q)
  | peek k f q => peek (embedKPin k) (fun s o => { s with pinv := f s.pinv o }) (embedStmtP P Q q)
  | pop k f q => pop (embedKPin k) (fun s o => { s with pinv := f s.pinv o }) (embedStmtP P Q q)
  | load f q => load (fun s => { s with pinv := f s.pinv }) (embedStmtP P Q q)
  | branch f q1 q2 => branch (fun s => f s.pinv) (embedStmtP P Q q1) (embedStmtP P Q q2)
  | goto f => goto (fun s => lpinP (f s.pinv))
  | halt => goto (fun _ => lp phPinExtract)

def embedStmtQ (P Q : FinTM2) : TM2.Stmt Q.Γ Q.Λ Q.σ → OurStmt P Q
  | push k f q => push (embedKQ k) (fun s => f s.dvar) (embedStmtQ P Q q)
  | peek k f q => peek (embedKQ k) (fun s o => { s with dvar := f s.dvar o }) (embedStmtQ P Q q)
  | pop k f q => pop (embedKQ k) (fun s o => { s with dvar := f s.dvar o }) (embedStmtQ P Q q)
  | load f q => load (fun s => { s with dvar := f s.dvar }) (embedStmtQ P Q q)
  | branch f q1 q2 => branch (fun s => f s.dvar) (embedStmtQ P Q q1) (embedStmtQ P Q q2)
  | goto f => goto (fun s => lblD (f s.dvar))
  | halt => goto (fun _ => lp phDdone)

def initialOurState (P Q : FinTM2) : OurState P.σ Q.σ :=
  { flag := false, sym := false, mod3 := ⟨0, by decide⟩,
    pinv := P.initialState, dvar := Q.initialState }


def phaseStmt (P Q : FinTM2)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)
    (p : Phase) : OurStmt P Q :=
  match p with
  | .parseYStart =>
    pop (auxK aInp)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutFalse))
        (branch (fun s => s.sym)
          (pop (auxK aInp) (fun s _ => s)
            (pop (auxK aInp) (fun s _ => s)
              (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
                (pop (auxK aInp) (fun s _ => s)
                  (pop (auxK aInp) (fun s _ => s)
                    (branch (fun s => s.sym)
                      (goto (fun _ => lp phParseYBit))
                      (goto (fun _ => lp phParseW))))))))
          (goto (fun _ => lp phOutFalse))))
  | .parseYBit =>
    pop (auxK aInp)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutFalse))
        (branch (fun s => s.sym)
          (pop (auxK aInp) (fun s _ => s)
            (pop (auxK aInp) (fun s _ => s)
              (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
                (pop (auxK aInp) (fun s _ => s)
                  (pop (auxK aInp) (fun s _ => s)
                    (push (auxK aY) (fun s => s.sym)
                      (push (auxK aY2) (fun s => s.sym)
                        (push (auxK aCnt) (fun _ => true)
                          (push (auxK aCnt) (fun _ => true)
                            (push (auxK aM) (fun _ => true)
                              (goto (fun _ => lp phParseYStart))))))))))))
          (goto (fun _ => lp phOutFalse))))
  | .parseW =>
    pop (auxK aInp)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutFalse))
        (branch (fun s => s.sym)
          (pop (auxK aInp) (fun s _ => s)
            (pop (auxK aInp) (fun s _ => s)
              (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
                (pop (auxK aInp) (fun s _ => s)
                  (pop (auxK aInp) (fun s _ => s)
                    (push (auxK aW) (fun s => s.sym)
                      (push (auxK aCnt) (fun _ => true)
                        (goto (fun _ => lp phParseW)))))))))
          (goto (fun _ => lp phParseAddr))))
  | .parseAddr =>
    pop (auxK aInp)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phLenPush))
        (branch (fun s => s.sym)
          (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
            (pop (auxK aInp) (fun s _ => s)
              (push (auxK aAddr) (fun s => s.sym)
                (push (auxK aN) (fun _ => true)
                  (goto (fun _ => lp phParseAddr))))))
          (goto (fun _ => lp phOutFalse))))
  | .lenPush =>
    push (auxK aCnt) (fun _ => true)
      (push (auxK aCnt) (fun _ => true)
        (goto (fun _ => lp phLenCheck)))
  | .lenCheck =>
    pop (auxK aCnt) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phBuildW))
        (pop (auxK aN) (fun s o => { s with flag := o.isNone })
          (branch (fun s => s.flag)
            (goto (fun _ => lp phOutFalse))
            (goto (fun _ => lp phLenCheck)))))
  | .buildW =>
    pop (auxK aW)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phPushDelim))
        (push (embedKQ Q.k₀) (fun _ => dIn.invFun false)
          (push (embedKQ Q.k₀) (fun s => dIn.invFun s.sym)
            (push (embedKQ Q.k₀) (fun _ => dIn.invFun true)
              (goto (fun _ => lp phBuildW))))))
  | .pushDelim =>
    push (embedKQ Q.k₀) (fun _ => dIn.invFun false)
      (goto (fun _ => lp phBuildY))
  | .buildY =>
    pop (auxK aY)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phStartQ))
        (push (embedKQ Q.k₀) (fun _ => dIn.invFun false)
          (push (embedKQ Q.k₀) (fun _ => dIn.invFun true)
            (push (embedKQ Q.k₀) (fun s => dIn.invFun s.sym)
              (push (embedKQ Q.k₀) (fun _ => dIn.invFun true)
                (push (embedKQ Q.k₀) (fun _ => dIn.invFun true)
                  (push (embedKQ Q.k₀) (fun _ => dIn.invFun true)
                    (goto (fun _ => lp phBuildY)))))))))
  | .startQ =>
    load (fun s => { s with dvar := Q.initialState })
      (goto (fun _ => lblD Q.main))
  | .dDone =>
    pop (embedKQ Q.k₁)
      (fun s o => { s with sym := match o with | none => false | some e => dOut e })
      (branch (fun s => s.sym)
        (goto (fun _ => lp phCollectRev))
        (goto (fun _ => lp phOutFalse)))
  | .pinExtract => halt
  | .collectRev =>
    pop (auxK aAddr)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phRevLoop))
        (push (auxK aRev) (fun s => ! s.sym)
          (goto (fun _ => lp phCollectRev))))
  | .revLoop =>
    pop (auxK aRev)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCheckBudget))
        (branch (fun s => s.sym)
          (goto (fun _ => lp phBitOne))
          (goto (fun _ => lp phBitZero))))
  | .bitOne =>
    pop (auxK aM) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutFalse))
        (push (auxK aTmp) (fun _ => true)
          (goto (fun _ => lp phDoubleLoop))))
  | .bitZero =>
    goto (fun _ => lp phDoubleLoop)
  | .doubleLoop =>
    pop (auxK aCnt) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phMoveTmpToCnt))
        (pop (auxK aM) (fun s o => { s with flag := o.isNone })
          (branch (fun s => s.flag)
            (goto (fun _ => lp phOutFalse))
            (push (auxK aTmp) (fun _ => true)
              (push (auxK aTmp) (fun _ => true)
                (goto (fun _ => lp phDoubleLoop)))))))
  | .moveTmpToCnt =>
    pop (auxK aTmp) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phRevLoop))
        (push (auxK aCnt) (fun _ => true)
          (goto (fun _ => lp phMoveTmpToCnt))))
  | .checkBudget =>
    pop (auxK aM) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutTrue))
        (goto (fun _ => lp phDropLoop)))
  | .dropLoop =>
    pop (auxK aCnt) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phReadYBit))
        (pop (auxK aY2) (fun s o => { s with flag := o.isNone })
          (branch (fun s => s.flag)
            (goto (fun _ => lp phOutFalse))
            (goto (fun _ => lp phDropLoop)))))
  | .readYBit =>
    pop (auxK aY2)
      (fun s o =>
        match o with
        | none => { s with flag := true }
        | some b => { s with flag := false, sym := b })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phOutFalse))
        (goto (fun _ => lp phOutSym)))
  | .outFalse =>
    push (auxK aOut) (fun _ => false)
      (goto (fun _ => lp phClear0))
  | .outTrue =>
    push (auxK aOut) (fun _ => true)
      (goto (fun _ => lp phClear0))
  | .outSym =>
    push (auxK aOut) (fun s => s.sym)
      (goto (fun _ => lp phClear0))
  | .haltFinal =>
    load (fun _ => initialOurState P Q) halt
  | .clear i =>
    pop (auxK (clearAux i)) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp (nextClear i)))
        (goto (fun _ => lp (.clear i))))

def ourProgram (P Q : FinTM2)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    OurL P.Λ Q.Λ → OurStmt P Q
  | Sum.inl p => phaseStmt P Q pinIn pinOut dIn dOut p
  | Sum.inr (Sum.inl l) => embedStmtP P Q (P.m l)
  | Sum.inr (Sum.inr l) => embedStmtQ P Q (Q.m l)

def buildOurTM (P Q : FinTM2)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) : FinTM2 where
  K := OurK P.K Q.K
  k₀ := auxK aInp
  k₁ := auxK aOut
  Γ := OurΓ P.Γ Q.Γ
  Λ := OurL P.Λ Q.Λ
  main := lp phParseYStart
  σ := OurState P.σ Q.σ
  initialState := initialOurState P Q
  m := ourProgram P Q pinIn pinOut dIn dOut
  Γk₀Fin := by
    change Fintype Bool
    infer_instance

abbrev ourStep (P Q : FinTM2)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    Turing.TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) →
    Option (Turing.TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) :=
    Turing.TM2.step (buildOurTM P Q pinIn pinOut dIn dOut).m

lemma auxK_ne {KP KQ : Type} {a b : AuxK} (h : a ≠ b) :
    auxK (KP := KP) (KQ := KQ) a ≠ auxK b := by
  intro h'
  exact h (Sum.inl.inj h')

section MachineLemmas

variable {P Q : FinTM2}
  (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
  (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)

lemma step_phase (p : Phase) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut) { l := some (lp p), var := s, stk := S } =
      some (TM2.stepAux (phaseStmt P Q pinIn pinOut dIn dOut p) s S) := by
  simp [buildOurTM, ourProgram, FinTM2.step, Turing.TM2.step, lp]
  rfl

lemma step_pin (l : P.Λ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut) { l := some (lpinP (ΛQ := Q.Λ) l), var := s, stk := S } =
      some (TM2.stepAux (embedStmtP P Q (P.m l)) s S) := by
  simp [buildOurTM, ourProgram, FinTM2.step, Turing.TM2.step, lpinP]
  rfl

lemma step_d (lq : Q.Λ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut) { l := some (lblD (ΛP := P.Λ) lq), var := s, stk := S } =
      some (TM2.stepAux (embedStmtQ P Q (Q.m lq)) s S) := by
  simp [buildOurTM, ourProgram, FinTM2.step, Turing.TM2.step, lblD]
  rfl

lemma upd_apply {α : Sort*} [DecidableEq α] {β : α → Sort*} (f : (a : α) → β a) (a b : α)
    (v : β a) :
    Function.update f a v b = if h : b = a then h ▸ v else f b := rfl

def readP (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : ∀ k, List (P.Γ k) :=
  fun k => S (embedKPin k)

def mergeP (Pstk : ∀ k, List (P.Γ k)) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    ∀ k, List (OurΓ P.Γ Q.Γ k)
  | Sum.inl a => S (Sum.inl a)
  | Sum.inr (Sum.inl k) => Pstk k
  | Sum.inr (Sum.inr k) => S (Sum.inr (Sum.inr k))

def readQ (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : ∀ k, List (Q.Γ k) :=
  fun k => S (embedKQ k)

def mergeQ (Qstk : ∀ k, List (Q.Γ k)) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    ∀ k, List (OurΓ P.Γ Q.Γ k)
  | Sum.inl a => S (Sum.inl a)
  | Sum.inr (Sum.inl k) => S (Sum.inr (Sum.inl k))
  | Sum.inr (Sum.inr k) => Qstk k

lemma mergeP_readP (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    mergeP (readP (P := P) (Q := Q) S) S = S := by
  funext k
  cases k with
  | inl a => rfl
  | inr k' => cases k' <;> rfl

lemma mergeQ_readQ (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    mergeQ (readQ (P := P) (Q := Q) S) S = S := by
  funext k
  cases k with
  | inl a => rfl
  | inr k' => cases k' <;> rfl

lemma mergeP_update (Pstk : ∀ k, List (P.Γ k)) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (k : P.K) (val : List (P.Γ k)) :
    mergeP (Function.update Pstk k val) S =
      Function.update (mergeP Pstk S) (embedKPin k) val := by
  funext x
  cases x with
  | inl a => simp [mergeP, upd_apply]
  | inr k' =>
    cases k' with
    | inl kp =>
      by_cases h : kp = k
      · subst h; simp [mergeP, upd_apply]
      · simp [mergeP, upd_apply, embedKPin, h]
    | inr kq => simp [mergeP, upd_apply, embedKPin]

lemma mergeQ_update (Qstk : ∀ k, List (Q.Γ k)) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (k : Q.K) (val : List (Q.Γ k)) :
    mergeQ (Function.update Qstk k val) S =
      Function.update (mergeQ Qstk S) (embedKQ k) val := by
  funext x
  cases x with
  | inl a => simp [mergeQ, upd_apply]
  | inr k' =>
    cases k' with
    | inl kp => simp [mergeQ, upd_apply, embedKQ]
    | inr kq =>
      by_cases h : kq = k
      · subst h; simp [mergeQ, upd_apply]
      · simp [mergeQ, upd_apply, embedKQ, h]

lemma readP_update (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : P.K)
    (val : List (P.Γ k)) :
    readP (P := P) (Q := Q) (Function.update S (embedKPin k) val) =
      Function.update (readP (P := P) (Q := Q) S) k val := by
  funext kp
  by_cases h : kp = k
  · subst h; simp [readP, upd_apply]
  · simp [readP, upd_apply, embedKPin, h]

lemma mergeP_update_P (Pstk : ∀ k, List (P.Γ k))
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : P.K) (val : List (P.Γ k)) :
    mergeP Pstk (Function.update S (embedKPin k) val) = mergeP Pstk S := by
  funext x
  cases x with
  | inl a => simp [mergeP, upd_apply]
  | inr k' =>
    cases k' with
    | inl kp => rfl
    | inr kq => simp [mergeP, upd_apply, embedKPin]

lemma readQ_update (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K)
    (val : List (Q.Γ k)) :
    readQ (P := P) (Q := Q) (Function.update S (embedKQ k) val) =
      Function.update (readQ (P := P) (Q := Q) S) k val := by
  funext kq
  by_cases h : kq = k
  · subst h; simp [readQ, upd_apply]
  · simp [readQ, upd_apply, embedKQ, h]

lemma mergeQ_update_Q (Qstk : ∀ k, List (Q.Γ k))
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K) (val : List (Q.Γ k)) :
    mergeQ Qstk (Function.update S (embedKQ k) val) = mergeQ Qstk S := by
  funext x
  cases x with
  | inl a => simp [mergeQ, upd_apply]
  | inr k' =>
    cases k' with
    | inl kp => simp [mergeQ, upd_apply, embedKQ]
    | inr kq => rfl

lemma embedStmtP_correct (q : TM2.Stmt P.Γ P.Λ P.σ)
    (v : P.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (s : OurState P.σ Q.σ) :
    TM2.stepAux (embedStmtP P Q q) { s with pinv := v } S =
      let c := TM2.stepAux q v (readP (P := P) (Q := Q) S)
      { l := match c.l with
              | some l => some (lpinP (ΛQ := Q.Λ) l)
              | none => some (lp phPinExtract),
        var := { s with pinv := c.var },
        stk := mergeP c.stk S } := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [embedStmtP, TM2.stepAux]
    have h := ih v (Function.update S (embedKPin k) (f v :: S (embedKPin k)))
    rw [h]
    have hread : readP (P := P) (Q := Q)
        (Function.update S (embedKPin k) (f v :: S (embedKPin k))) =
        Function.update (readP (P := P) (Q := Q) S) k (f v :: S (embedKPin k)) :=
      readP_update S k _
    rw [hread]
    simp only [readP, mergeP_update_P]
  | peek k f q ih =>
    simp only [embedStmtP, TM2.stepAux]
    have h := ih (f v (S (embedKPin k)).head?) S
    rw [h]
    rfl
  | pop k f q ih =>
    simp only [embedStmtP, TM2.stepAux]
    have h := ih (f v (S (embedKPin k)).head?)
      (Function.update S (embedKPin k) (S (embedKPin k)).tail)
    rw [h]
    have hread : readP (P := P) (Q := Q)
        (Function.update S (embedKPin k) (S (embedKPin k)).tail) =
        Function.update (readP (P := P) (Q := Q) S) k (S (embedKPin k)).tail :=
      readP_update S k _
    rw [hread]
    simp only [readP, mergeP_update_P]
  | load f q ih =>
    simp only [embedStmtP, TM2.stepAux]
    have h := ih (f v) S
    rw [h]
  | branch f q1 q2 ih1 ih2 =>
    simp only [embedStmtP, TM2.stepAux]
    cases hfv : f v with
    | true =>
      simp only [hfv, cond_true]
      have h := ih1 v S
      rw [h]
    | false =>
      simp only [hfv, cond_false]
      have h := ih2 v S
      rw [h]
  | goto f =>
    simp only [embedStmtP, TM2.stepAux]
    have hm : mergeP (readP (P := P) (Q := Q) S) S = S := mergeP_readP S
    simp [hm]
  | halt =>
    simp only [embedStmtP, TM2.stepAux]
    have hm : mergeP (readP (P := P) (Q := Q) S) S = S := mergeP_readP S
    simp [hm]

lemma embedStmtQ_correct (q : TM2.Stmt Q.Γ Q.Λ Q.σ)
    (v : Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (s : OurState P.σ Q.σ) :
    TM2.stepAux (embedStmtQ P Q q) { s with dvar := v } S =
      let c := TM2.stepAux q v (readQ (P := P) (Q := Q) S)
      { l := match c.l with
              | some l => some (lblD (ΛP := P.Λ) l)
              | none => some (lp phDdone),
        var := { s with dvar := c.var },
        stk := mergeQ c.stk S } := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [embedStmtQ, TM2.stepAux]
    have h := ih v (Function.update S (embedKQ k) (f v :: S (embedKQ k)))
    rw [h]
    have hread : readQ (P := P) (Q := Q)
        (Function.update S (embedKQ k) (f v :: S (embedKQ k))) =
        Function.update (readQ (P := P) (Q := Q) S) k (f v :: S (embedKQ k)) :=
      readQ_update S k _
    rw [hread]
    simp only [readQ, mergeQ_update_Q]
  | peek k f q ih =>
    simp only [embedStmtQ, TM2.stepAux]
    have h := ih (f v (S (embedKQ k)).head?) S
    rw [h]
    rfl
  | pop k f q ih =>
    simp only [embedStmtQ, TM2.stepAux]
    have h := ih (f v (S (embedKQ k)).head?)
      (Function.update S (embedKQ k) (S (embedKQ k)).tail)
    rw [h]
    have hread : readQ (P := P) (Q := Q)
        (Function.update S (embedKQ k) (S (embedKQ k)).tail) =
        Function.update (readQ (P := P) (Q := Q) S) k (S (embedKQ k)).tail :=
      readQ_update S k _
    rw [hread]
    simp only [readQ, mergeQ_update_Q]
  | load f q ih =>
    simp only [embedStmtQ, TM2.stepAux]
    have h := ih (f v) S
    rw [h]
  | branch f q1 q2 ih1 ih2 =>
    simp only [embedStmtQ, TM2.stepAux]
    cases hfv : f v with
    | true =>
      simp only [hfv, cond_true]
      have h := ih1 v S
      rw [h]
    | false =>
      simp only [hfv, cond_false]
      have h := ih2 v S
      rw [h]
  | goto f =>
    simp only [embedStmtQ, TM2.stepAux]
    have hm : mergeQ (readQ (P := P) (Q := Q) S) S = S := mergeQ_readQ S
    simp [hm]
  | halt =>
    simp only [embedStmtQ, TM2.stepAux]
    have hm : mergeQ (readQ (P := P) (Q := Q) S) S = S := mergeQ_readQ S
    simp [hm]

def RestQ (o0 o1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) : Prop :=
  o1.var.flag = o0.var.flag ∧
  o1.var.sym = o0.var.sym ∧
  o1.var.mod3 = o0.var.mod3 ∧
  o1.var.pinv = o0.var.pinv ∧
  (∀ a : AuxK, o1.stk (auxK a) = o0.stk (auxK a)) ∧
  (∀ k : P.K, o1.stk (embedKPin k) = o0.stk (embedKPin k))

lemma RestQ_refl (o : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) :
    RestQ (P := P) (Q := Q) o o := by
  simp [RestQ]

lemma RestQ_trans {o0 o1 o2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    (h1 : RestQ (P := P) (Q := Q) o0 o1) (h2 : RestQ (P := P) (Q := Q) o1 o2) :
    RestQ (P := P) (Q := Q) o0 o2 := by
  rcases h1 with ⟨a1,b1,c1,d1,e1,f1⟩
  rcases h2 with ⟨a2,b2,c2,d2,e2,f2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, a1]
  · rw [b2, b1]
  · rw [c2, c1]
  · rw [d2, d1]
  · intro a; rw [e2 a, e1 a]
  · intro k; rw [f2 k, f1 k]

lemma Qstep_none (c : TM2.Cfg Q.Γ Q.Λ Q.σ) (hl : c.l = none) :
    Q.step c = none := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

lemma Qstep_some (c : TM2.Cfg Q.Γ Q.Λ Q.σ) (l : Q.Λ) (hl : c.l = some l) :
    Q.step c = some (TM2.stepAux (Q.m l) c.var c.stk) := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

def liftLabelQ (l : Option Q.Λ) : Option (OurL P.Λ Q.Λ) :=
  match l with
  | some x => some (lblD (ΛP := P.Λ) x)
  | none => some (lp phDdone)

def SimQ (c : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) : Prop :=
  oc.l = liftLabelQ (P := P) (Q := Q) c.l ∧
  oc.var.dvar = c.var ∧
  (∀ k, oc.stk (embedKQ k) = c.stk k)

lemma simQ_step {c : TM2.Cfg Q.Γ Q.Λ Q.σ}
    {oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    (h : SimQ (P := P) (Q := Q) c oc) (l : Q.Λ) (hcl : c.l = some l) :
    let c' := TM2.stepAux (Q.m l) c.var c.stk
    let oc' : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := liftLabelQ (P := P) (Q := Q) c'.l,
        var := { oc.var with dvar := c'.var },
        stk := mergeQ c'.stk oc.stk }
    (ourStep P Q pinIn pinOut dIn dOut) oc = some oc' ∧ SimQ (P := P) (Q := Q) c' oc' ∧
      RestQ (P := P) (Q := Q) oc oc' := by
  rcases oc with ⟨lbl, var, stk⟩
  rcases h with ⟨hlbl, hvar, hstk⟩
  dsimp only at hlbl hvar hstk
  have hread : readQ (P := P) (Q := Q) stk = c.stk := by
    funext k; exact hstk k
  have hlbl' : lbl = some (lblD (ΛP := P.Λ) l) := by
    rw [hlbl, hcl]; rfl
  subst hlbl'
  have hstep := step_d (P := P) (Q := Q) pinIn pinOut dIn dOut l var stk
  have hcorr := embedStmtQ_correct (P := P) (Q := Q) (Q.m l) var.dvar stk var
  have hself : ({ var with dvar := var.dvar } : OurState P.σ Q.σ) = var := rfl
  rw [hself] at hcorr
  have hcval : TM2.stepAux (Q.m l) var.dvar (readQ (P := P) (Q := Q) stk) =
      TM2.stepAux (Q.m l) c.var c.stk := by
    rw [hread, hvar]
  rw [hcorr, hcval] at hstep
  refine ⟨hstep, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro k; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · intro a; rfl
    · intro k; rfl

lemma simQ_iterate (n : ℕ) :
    ∀ {c : TM2.Cfg Q.Γ Q.Λ Q.σ}
      {oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
      {c' : TM2.Cfg Q.Γ Q.Λ Q.σ},
      SimQ (P := P) (Q := Q) c oc →
      (flip bind Q.step)^[n] (some c) = some c' →
      ∃ oc', (flip bind (ourStep P Q pinIn pinOut dIn dOut))^[n] (some oc) = some oc' ∧
        SimQ (P := P) (Q := Q) c' oc' ∧ RestQ (P := P) (Q := Q) oc oc' := by
  induction n with
  | zero =>
    intro c oc c' hsim hP
    simp only [Function.iterate_zero_apply] at hP
    cases hP
    exact ⟨oc, rfl, hsim, RestQ_refl oc⟩
  | succ n ih =>
    intro c oc c' hsim hP
    rw [Function.iterate_succ_apply] at hP
    cases hl : c.l with
    | none =>
      have hnone : (flip bind Q.step) (some c) = none := by
        simp only [flip, Option.bind_some]
        exact Qstep_none (Q := Q) c hl
      rw [hnone, iterate_none] at hP
      simp at hP
    | some l =>
      let c1 : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m l) c.var c.stk
      have hstepQ : (flip bind Q.step) (some c) = some c1 := by
        simp only [flip, Option.bind_some]
        exact Qstep_some (Q := Q) c l hl
      rw [hstepQ] at hP
      have hstepO := simQ_step (P := P) (Q := Q) pinIn pinOut dIn dOut hsim l hl
      rcases hstepO with ⟨hTMstep, hsim1, hrest1⟩
      let oc1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := liftLabelQ (P := P) (Q := Q) c1.l,
          var := { oc.var with dvar := c1.var },
          stk := mergeQ c1.stk oc.stk }
      have hTMstep' : (ourStep P Q pinIn pinOut dIn dOut) oc = some oc1 := by
        simpa [c1, oc1] using hTMstep
      have hrest1' : RestQ (P := P) (Q := Q) oc oc1 := by
        simpa [c1, oc1] using hrest1
      have hiterO : (flip bind (ourStep P Q pinIn pinOut dIn dOut)) (some oc) = some oc1 := by
        simp only [flip, Option.bind_some]
        exact hTMstep'
      rw [Function.iterate_succ_apply, hiterO]
      rcases ih hsim1 hP with ⟨oc', hoc', hsim', hrest'⟩
      exact ⟨oc', hoc', hsim', RestQ_trans hrest1' hrest'⟩

lemma simQ_evals {c0 : TM2.Cfg Q.Γ Q.Λ Q.σ}
    {oc0 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    {cF : TM2.Cfg Q.Γ Q.Λ Q.σ} {m : ℕ}
    (hsim : SimQ (P := P) (Q := Q) c0 oc0)
    (h : EvalsIn Q.step c0 (some cF) m) :
    ∃ ocF, EvalsIn (ourStep P Q pinIn pinOut dIn dOut) oc0 (some ocF) m ∧
      SimQ (P := P) (Q := Q) cF ocF ∧ RestQ (P := P) (Q := Q) oc0 ocF := by
  rcases h with ⟨e⟩
  rcases simQ_iterate (P := P) (Q := Q) pinIn pinOut dIn dOut e.steps hsim e.evals_in_steps with
    ⟨ocF, hiter, hsimF, hrest⟩
  exact ⟨ocF, ⟨⟨⟨e.steps, hiter⟩, e.steps_le_m⟩⟩, hsimF, hrest⟩

def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q1 q2 => stmtPushCount q1 + stmtPushCount q2
  | .goto _ => 0
  | .halt => 0

lemma update_push_length_le {K : Type} {Γ : K → Type} [DecidableEq K]
    (S : ∀ k, List (Γ k)) (k0 : K) (a : Γ k0) (k : K) :
    ((Function.update S k0 (a :: S k0)) k).length ≤ (S k).length + 1 := by
  by_cases hk : k = k0
  · subst hk
    rw [upd_apply, dif_pos rfl]
    simp
  · rw [upd_apply, dif_neg hk]
    omega

lemma update_tail_length_le {K : Type} {Γ : K → Type} [DecidableEq K]
    (S : ∀ k, List (Γ k)) (k0 : K) (k : K) :
    ((Function.update S k0 (S k0).tail) k).length ≤ (S k).length := by
  by_cases hk : k = k0
  · subst hk
    rw [upd_apply, dif_pos rfl]
    cases S k <;> simp
  · rw [upd_apply, dif_neg hk]

lemma stepAux_stack_length_le {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    have hupd := update_push_length_le S k' (f v) k
    change ((TM2.stepAux q v (Function.update S k' (f v :: S k'))).stk k).length ≤
      (S k).length + (1 + stmtPushCount q)
    omega
  | peek k' f q ih =>
    have h := ih (f v (S k').head?) S
    change ((TM2.stepAux q (f v (S k').head?) S).stk k).length ≤
      (S k).length + stmtPushCount q
    exact h
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have hupd := update_tail_length_le S k' k
    change ((TM2.stepAux q (f v (S k').head?)
      (Function.update S k' (S k').tail)).stk k).length ≤
      (S k).length + stmtPushCount q
    omega
  | load f q ih =>
    have h := ih (f v) S
    change ((TM2.stepAux q (f v) S).stk k).length ≤
      (S k).length + stmtPushCount q
    exact h
  | branch f q1 q2 ih1 ih2 =>
    cases hv : f v with
    | true =>
      simp only [TM2.stepAux, hv, cond_true]
      change ((TM2.stepAux q1 v S).stk k).length ≤
        (S k).length + (stmtPushCount q1 + stmtPushCount q2)
      have h := ih1 v S
      omega
    | false =>
      simp only [TM2.stepAux, hv, cond_false]
      change ((TM2.stepAux q2 v S).stk k).length ≤
        (S k).length + (stmtPushCount q1 + stmtPushCount q2)
      have h := ih2 v S
      omega
  | goto f =>
    simp [TM2.stepAux, stmtPushCount]
  | halt =>
    simp [TM2.stepAux, stmtPushCount]

def pushBound (M : FinTM2) : ℕ :=
  ∑ l : M.Λ, stmtPushCount (M.m l)

lemma stmtPushCount_le_pushBound (M : FinTM2) (l : M.Λ) :
    stmtPushCount (M.m l) ≤ pushBound M := by
  unfold pushBound
  exact Finset.single_le_sum (f := fun l : M.Λ => stmtPushCount (M.m l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

lemma FinTM2.step_eq_none (M : FinTM2) (c : M.Cfg) (hl : c.l = none) :
    M.step c = none := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

lemma FinTM2.step_eq_some (M : FinTM2) (c : M.Cfg) (l : M.Λ) (hl : c.l = some l) :
    M.step c = some (TM2.stepAux (M.m l) c.var c.stk) := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

lemma FinTM2.step_stack_length_le (M : FinTM2) {c c' : M.Cfg}
    (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  cases hl : c.l with
  | none =>
    have hnone := FinTM2.step_eq_none M c hl
    rw [hnone] at h
    simp at h
  | some l =>
    have hsome := FinTM2.step_eq_some M c l hl
    rw [hsome] at h
    cases h
    have hlen := stepAux_stack_length_le (M.m l) c.var c.stk k
    have hbound := stmtPushCount_le_pushBound M l
    omega

lemma FinTM2.iterate_stack_length_le (M : FinTM2) (n : ℕ) :
    ∀ {c cn : M.Cfg},
      (flip bind M.step)^[n] (some c) = some cn →
      ∀ k : M.K, (cn.stk k).length ≤ (c.stk k).length + n * pushBound M := by
  induction n with
  | zero =>
    intro c cn h k
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c cn h k
    rw [Function.iterate_succ_apply] at h
    cases hl : c.l with
    | none =>
      have hnone := FinTM2.step_eq_none M c hl
      have hiter : (flip bind M.step) (some c) = none := by
        change M.step c = none
        exact hnone
      rw [hiter, iterate_none] at h
      simp at h
    | some l =>
      let c1 : M.Cfg := TM2.stepAux (M.m l) c.var c.stk
      have hstep : M.step c = some c1 := FinTM2.step_eq_some M c l hl
      have hiter : (flip bind M.step) (some c) = some c1 := by
        change M.step c = some c1
        exact hstep
      rw [hiter] at h
      have h1 := FinTM2.step_stack_length_le M hstep k
      have h2 := ih h k
      rw [Nat.succ_mul]
      omega

lemma TM2OutputsInTime_stack_length_le (M : FinTM2)
    (input : List (M.Γ M.k₀)) (output : List (M.Γ M.k₁)) (m : ℕ)
    (h : TM2OutputsInTime M input (some output) m) :
    output.length ≤ input.length + m * pushBound M := by
  have hiter := FinTM2.iterate_stack_length_le M h.steps h.evals_in_steps M.k₁
  have hhalt : ((haltList M output).stk M.k₁).length = output.length := by
    simp [haltList]
  have hinit : ((initList M input).stk M.k₁).length ≤ input.length := by
    by_cases hk : M.k₁ = M.k₀
    · rw [hk]
      simp [initList]
    · simp [initList, hk]
  rw [hhalt] at hiter
  have hsteple : h.steps * pushBound M ≤ m * pushBound M :=
    Nat.mul_le_mul_right (pushBound M) h.steps_le_m
  omega

end MachineLemmas

noncomputable def boundPoly (C D : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (Polynomial.X + 1) ^ D

lemma boundPoly_eval (C D N : ℕ) :
    (boundPoly C D).eval N = C * (N + 1) ^ D := by
  simp [boundPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]

@[simp] lemma upd_self_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK)
    (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (auxK a) = v := by
  simp [upd_apply]

lemma upd_aux_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a b : AuxK)
    (h : a ≠ b) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (auxK b) = S (auxK b) := by
  rw [upd_apply, dif_neg]
  exact Ne.symm (auxK_ne (KP := P.K) (KQ := Q.K) h)

lemma upd_aux_self_ne {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK)
    (v : List (OurΓ P.Γ Q.Γ (auxK a))) :
    Function.update S (auxK a) v (auxK a) = v := by
  simp [upd_apply]

@[simp] lemma upd_aux_embedQ {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK)
    (k : Q.K) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (embedKQ k) =
      S (embedKQ k) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedQ_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K)
    (v : List (Q.Γ k)) (a : AuxK) :
    Function.update S (embedKQ k) v (auxK (KP := P.K) (KQ := Q.K) a) =
      S (auxK a) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedQ_self {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K)
    (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKQ k) = v := by
  simp [upd_apply]

lemma upd_embedQ_ne {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k k' : Q.K)
    (h : k' ≠ k) (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKQ k') = S (embedKQ k') := by
  rw [upd_apply, dif_neg]
  intro he
  exact h (Sum.inr.inj (Sum.inr.inj he))

lemma auxK_ne_embedQ {P Q : FinTM2} (a : AuxK) (k : Q.K) :
    auxK (KP := P.K) (KQ := Q.K) a ≠ embedKQ k := by
  intro h
  cases h

lemma embedKQ_ne_aux {P Q : FinTM2} (k : Q.K) (a : AuxK) :
    embedKQ (KP := P.K) k ≠ auxK a :=
  Ne.symm (auxK_ne_embedQ a k)

lemma embedKPin_ne_aux {P Q : FinTM2} (kp : P.K) (a : AuxK) :
    embedKPin (KQ := Q.K) kp ≠ auxK a := by
  intro h
  cases h

lemma embedKPin_ne_embedQ {P Q : FinTM2} (kp : P.K) (k : Q.K) :
    embedKPin (KQ := Q.K) kp ≠ embedKQ (KP := P.K) k := by
  intro h
  cases h

@[simp] lemma upd_embedQ_embedP {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (k : Q.K) (kp : P.K) (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKPin kp) = S (embedKPin kp) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedQ_idem {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (k : Q.K) (v w : List (Q.Γ k)) :
    Function.update (Function.update S (embedKQ k) v) (embedKQ k) w =
      Function.update S (embedKQ k) w := by
  funext x
  by_cases hx : x = embedKQ k
  · subst hx
    simp [upd_apply]
  · simp [upd_apply, hx]

@[simp] lemma upd_aux_embedP {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (kp : P.K) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (embedKPin kp) =
      S (embedKPin kp) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_idem_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK)
    (v w : List Bool) :
    Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v)
      (auxK a) w = Function.update S (auxK a) w := by
  funext k
  by_cases hk : k = auxK (KP := P.K) (KQ := Q.K) a
  · subst hk
    simp [upd_apply]
  · simp [upd_apply, hk]

@[simp] lemma upd_comm_aux_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a b : AuxK) (h : a ≠ b) (v w : List Bool) :
    Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v)
      (auxK b) w =
    Function.update (Function.update S (auxK b) w) (auxK a) v := by
  funext k
  by_cases hka : k = auxK (KP := P.K) (KQ := Q.K) a
  · subst hka
    have hba : auxK (KP := P.K) (KQ := Q.K) a ≠ auxK b := auxK_ne h
    simp [upd_apply, hba]
  · by_cases hkb : k = auxK (KP := P.K) (KQ := Q.K) b
    · subst hkb
      have hab : auxK (KP := P.K) (KQ := Q.K) b ≠ auxK a :=
        auxK_ne (Ne.symm h)
      simp [upd_apply, hka, hab]
    · simp [upd_apply, hka, hkb]

lemma initList_stk_self (M : FinTM2) (l : List (M.Γ M.k₀)) :
    (initList M l).stk M.k₀ = l := by
  dsimp only [initList]
  split_ifs with h
  · cases h
    rfl
  · exact False.elim (h rfl)

lemma initList_stk_ne (M : FinTM2) (l : List (M.Γ M.k₀)) {k : M.K}
    (hk : k ≠ M.k₀) : (initList M l).stk k = [] := by
  simp [initList, hk]

lemma haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) :
    (haltList M l).stk M.k₁ = l := by
  simp [haltList]

lemma haltList_stk_ne (M : FinTM2) (l : List (M.Γ M.k₁)) {k : M.K}
    (hk : k ≠ M.k₁) : (haltList M l).stk k = [] := by
  simp [haltList, hk]


@[simp] lemma upd_aux_read_inp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_inp_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_out_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_addr_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_y2_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_w_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_m_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_cnt_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_n_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_rev_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v (auxK aTmp) = S (auxK aTmp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aInp) = S (auxK aInp) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aOut) = S (auxK aOut) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aAddr) = S (auxK aAddr) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aY) = S (auxK aY) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aY2) = S (auxK aY2) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aW) = S (auxK aW) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aM) = S (auxK aM) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aCnt) = S (auxK aCnt) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aN) = S (auxK aN) := by rw [upd_apply, dif_neg]; intro h; cases h
@[simp] lemma upd_aux_read_tmp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) v (auxK aRev) = S (auxK aRev) := by rw [upd_apply, dif_neg]; intro h; cases h

abbrev setA {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) (v : List Bool) :=
  Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v

@[simp] lemma setA_unfold {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK)
    (v : List Bool) : setA (P := P) (Q := Q) S a v =
      Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v := rfl

@[simp] lemma upd_comm_aux_inp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aOut) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aOut (by decide) v w
@[simp] lemma upd_comm_aux_inp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aAddr) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aAddr (by decide) v w
@[simp] lemma upd_comm_aux_inp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aY) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aY (by decide) v w
@[simp] lemma upd_comm_aux_inp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aY2) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aY2 (by decide) v w
@[simp] lemma upd_comm_aux_inp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aW) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aW (by decide) v w
@[simp] lemma upd_comm_aux_inp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aM (by decide) v w
@[simp] lemma upd_comm_aux_inp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aCnt (by decide) v w
@[simp] lemma upd_comm_aux_inp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aN (by decide) v w
@[simp] lemma upd_comm_aux_inp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aRev (by decide) v w
@[simp] lemma upd_comm_aux_inp_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aInp) v := upd_comm_aux_aux S aInp aTmp (by decide) v w
@[simp] lemma upd_comm_aux_out_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aAddr) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aAddr (by decide) v w
@[simp] lemma upd_comm_aux_out_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aY) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aY (by decide) v w
@[simp] lemma upd_comm_aux_out_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aY2) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aY2 (by decide) v w
@[simp] lemma upd_comm_aux_out_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aW) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aW (by decide) v w
@[simp] lemma upd_comm_aux_out_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aM (by decide) v w
@[simp] lemma upd_comm_aux_out_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aCnt (by decide) v w
@[simp] lemma upd_comm_aux_out_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aN (by decide) v w
@[simp] lemma upd_comm_aux_out_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aRev (by decide) v w
@[simp] lemma upd_comm_aux_out_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aOut) v := upd_comm_aux_aux S aOut aTmp (by decide) v w
@[simp] lemma upd_comm_aux_addr_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aY) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aY (by decide) v w
@[simp] lemma upd_comm_aux_addr_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aY2) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aY2 (by decide) v w
@[simp] lemma upd_comm_aux_addr_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aW) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aW (by decide) v w
@[simp] lemma upd_comm_aux_addr_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aM (by decide) v w
@[simp] lemma upd_comm_aux_addr_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aCnt (by decide) v w
@[simp] lemma upd_comm_aux_addr_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aN (by decide) v w
@[simp] lemma upd_comm_aux_addr_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aRev (by decide) v w
@[simp] lemma upd_comm_aux_addr_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aAddr) v := upd_comm_aux_aux S aAddr aTmp (by decide) v w
@[simp] lemma upd_comm_aux_y_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aY2) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aY2 (by decide) v w
@[simp] lemma upd_comm_aux_y_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aW) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aW (by decide) v w
@[simp] lemma upd_comm_aux_y_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aM (by decide) v w
@[simp] lemma upd_comm_aux_y_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aCnt (by decide) v w
@[simp] lemma upd_comm_aux_y_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aN (by decide) v w
@[simp] lemma upd_comm_aux_y_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aRev (by decide) v w
@[simp] lemma upd_comm_aux_y_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aY) v := upd_comm_aux_aux S aY aTmp (by decide) v w
@[simp] lemma upd_comm_aux_y2_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aW) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aW (by decide) v w
@[simp] lemma upd_comm_aux_y2_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aM (by decide) v w
@[simp] lemma upd_comm_aux_y2_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aCnt (by decide) v w
@[simp] lemma upd_comm_aux_y2_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aN (by decide) v w
@[simp] lemma upd_comm_aux_y2_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aRev (by decide) v w
@[simp] lemma upd_comm_aux_y2_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY2) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aY2) v := upd_comm_aux_aux S aY2 aTmp (by decide) v w
@[simp] lemma upd_comm_aux_w_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v) (auxK (KP := P.K) (KQ := Q.K) aM) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) w) (auxK (KP := P.K) (KQ := Q.K) aW) v := upd_comm_aux_aux S aW aM (by decide) v w
@[simp] lemma upd_comm_aux_w_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aW) v := upd_comm_aux_aux S aW aCnt (by decide) v w
@[simp] lemma upd_comm_aux_w_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aW) v := upd_comm_aux_aux S aW aN (by decide) v w
@[simp] lemma upd_comm_aux_w_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aW) v := upd_comm_aux_aux S aW aRev (by decide) v w
@[simp] lemma upd_comm_aux_w_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aW) v := upd_comm_aux_aux S aW aTmp (by decide) v w
@[simp] lemma upd_comm_aux_m_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v) (auxK (KP := P.K) (KQ := Q.K) aCnt) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) w) (auxK (KP := P.K) (KQ := Q.K) aM) v := upd_comm_aux_aux S aM aCnt (by decide) v w
@[simp] lemma upd_comm_aux_m_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aM) v := upd_comm_aux_aux S aM aN (by decide) v w
@[simp] lemma upd_comm_aux_m_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aM) v := upd_comm_aux_aux S aM aRev (by decide) v w
@[simp] lemma upd_comm_aux_m_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aM) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aM) v := upd_comm_aux_aux S aM aTmp (by decide) v w
@[simp] lemma upd_comm_aux_cnt_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v) (auxK (KP := P.K) (KQ := Q.K) aN) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) w) (auxK (KP := P.K) (KQ := Q.K) aCnt) v := upd_comm_aux_aux S aCnt aN (by decide) v w
@[simp] lemma upd_comm_aux_cnt_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aCnt) v := upd_comm_aux_aux S aCnt aRev (by decide) v w
@[simp] lemma upd_comm_aux_cnt_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aCnt) v := upd_comm_aux_aux S aCnt aTmp (by decide) v w
@[simp] lemma upd_comm_aux_n_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v) (auxK (KP := P.K) (KQ := Q.K) aRev) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) w) (auxK (KP := P.K) (KQ := Q.K) aN) v := upd_comm_aux_aux S aN aRev (by decide) v w
@[simp] lemma upd_comm_aux_n_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aN) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aN) v := upd_comm_aux_aux S aN aTmp (by decide) v w
@[simp] lemma upd_comm_aux_rev_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aRev) v) (auxK (KP := P.K) (KQ := Q.K) aTmp) w = Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) w) (auxK (KP := P.K) (KQ := Q.K) aRev) v := upd_comm_aux_aux S aRev aTmp (by decide) v w

@[simp] lemma upd_comm_auxQ {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (k : Q.K) (v : List Bool) (w : List (Q.Γ k)) :
    Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v)
        (embedKQ k) w =
      Function.update (Function.update S (embedKQ k) w)
        (auxK (KP := P.K) (KQ := Q.K) a) v := by
  funext x
  rcases x with a' | kp | kq
  · by_cases h : a' = a
    · subst h; simp [upd_apply]
    · simp [upd_apply, h, Ne.symm h]
  · simp
  · by_cases h : kq = k
    · subst h; simp [upd_apply]
    · simp [upd_apply, h]

@[simp] lemma upd_comm_Paux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (k : P.K) (v : List Bool) (w : List (P.Γ k)) :
    Function.update (Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v)
        (embedKPin k) w =
      Function.update (Function.update S (embedKPin k) w)
        (auxK (KP := P.K) (KQ := Q.K) a) v := by
  funext x
  rcases x with a' | kp | kq
  · by_cases h : a' = a
    · subst h; simp [upd_apply]
    · simp [upd_apply, h, Ne.symm h]
  · by_cases h : kp = k
    · subst h; simp [upd_apply]
    · simp [upd_apply, h]
  · simp

@[simp] lemma updRes_read_inp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_inp_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aInp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_out_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aOut) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_addr_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aAddr) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aY) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_y2_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aY2) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_w_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aW) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_m_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aM) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_cnt_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aCnt) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_n_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aN) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_rev_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v aTmp = S (auxK aTmp) := Function.update_of_ne (a := aTmp) (a' := aRev) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_inp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aInp = S (auxK aInp) := Function.update_of_ne (a := aInp) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aOut = S (auxK aOut) := Function.update_of_ne (a := aOut) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aAddr = S (auxK aAddr) := Function.update_of_ne (a := aAddr) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aY = S (auxK aY) := Function.update_of_ne (a := aY) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aY2 = S (auxK aY2) := Function.update_of_ne (a := aY2) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aW = S (auxK aW) := Function.update_of_ne (a := aW) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aM = S (auxK aM) := Function.update_of_ne (a := aM) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aCnt = S (auxK aCnt) := Function.update_of_ne (a := aCnt) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aN = S (auxK aN) := Function.update_of_ne (a := aN) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
@[simp] lemma updRes_read_tmp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v : List Bool) : Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp v aRev = S (auxK aRev) := Function.update_of_ne (a := aRev) (a' := aTmp) (by decide) v (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j))
lemma update_update_comm {α β : Type} [DecidableEq α] (f : α → β) {a b : α}
    (hab : a ≠ b) (v w : β) :
    Function.update (Function.update f a v) b w =
      Function.update (Function.update f b w) a v := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    simp [Function.update, hab, Ne.symm hab]
  · by_cases hxb : x = b
    · subst hxb
      simp [Function.update, hxa, Ne.symm hab]
    · simp [Function.update, hxa, hxb]

@[simp] lemma updRes_idem {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) a v) a w = Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) a w := by funext j; by_cases h : j = a <;> simp [Function.update, h]

@[simp] lemma upd_aux_same {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
      (S (auxK (KP := P.K) (KQ := Q.K) a)) = S := by
  funext x
  by_cases h : x = auxK (KP := P.K) (KQ := Q.K) a
  · subst x
    simp [Function.update]
  · simp [Function.update, h]

@[simp] lemma updRes_same {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) :
    Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) a
      (S (auxK (KP := P.K) (KQ := Q.K) a)) =
      (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) := by
  funext j
  by_cases h : j = a
  · subst j
    simp [Function.update]
  · simp [Function.update, h]

@[simp] lemma updRes_comm_inp_out {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aOut w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aAddr w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aY w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aY2 w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aW w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_inp_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aInp v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aInp v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_addr {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aAddr w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aY w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aY2 w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aW w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_out_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aOut v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aOut v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_y {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aY w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aY2 w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aW w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_addr_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aAddr v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aAddr v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_y2 {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aY2 w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aW w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aY v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_w {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aW w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_y2_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aY2 v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aY2 v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_w_m {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v) aM w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM w) aW v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_w_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aW v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_w_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aW v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_w_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aW v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_w_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aW v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aW v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_m_cnt {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v) aCnt w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt w) aM v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_m_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aM v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_m_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aM v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_m_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aM v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aM v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_cnt_n {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v) aN w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN w) aCnt v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_cnt_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aCnt v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_cnt_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aCnt v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aCnt v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_n_rev {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v) aRev w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev w) aN v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_n_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aN v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aN v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w
@[simp] lemma updRes_comm_rev_tmp {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (v w : List Bool) : Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aRev v) aTmp w = Function.update (Function.update (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) aTmp w) aRev v := update_update_comm (fun j : AuxK => S (auxK (KP := P.K) (KQ := Q.K) j)) (by decide) v w




lemma cons_replicate_append_aux {α : Type} (a : α) (n : ℕ) (l : List α) :
    a :: (List.replicate n a ++ l) = List.replicate n a ++ a :: l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

lemma replicate_two_mul_succ_append {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate (2 * (n + 1)) a ++ l =
      List.replicate (2 * n) a ++ a :: a :: l := by
  have h : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  rw [h, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  rw [cons_replicate_append_aux, cons_replicate_append_aux]

section PhaseSteps

variable {P Q : FinTM2}
  (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
  (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)

def codeBlock (b : Bool) : List Bool :=
  [true, true, true, b, true, false]

def codeBlocks (l : List Bool) : List Bool :=
  l.flatMap codeBlock

lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) = codeBlock b ++ delimit (bitEncode t) := by
  rw [bitEncode_cons b t]
  rfl

lemma delimit_bitEncode_eq (l : List Bool) :
    delimit (bitEncode l) = codeBlocks l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [delimit_bitEncode_cons, ih]
    simp [codeBlock, codeBlocks, List.flatMap_cons, List.append_assoc]

lemma step_parseYStart_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update S (auxK aInp) [] } := by
  rw [step_phase]
  simp [phaseStmt, phParseYStart, phOutFalse, TM2.stepAux, h]

lemma step_parseYStart_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S } =
      some { l := some (lp phOutFalse),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseYStart, phOutFalse, TM2.stepAux, h]

lemma step_parseYStart_block_true (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      true :: true :: true :: true :: true :: false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S } =
      some { l := some (lp phParseYBit),
             var := { s with flag := false, sym := true },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseYStart, phParseYBit, phParseW, TM2.stepAux, h]

lemma step_parseYStart_block_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      true :: true :: true :: false :: true :: false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S } =
      some { l := some (lp phParseW),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseYStart, phParseYBit, phParseW, TM2.stepAux, h]

lemma step_parseYBit_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update S (auxK aInp) [] } := by
  rw [step_phase]
  simp [phaseStmt, phParseYBit, phOutFalse, TM2.stepAux, h]

lemma step_parseYBit_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s, stk := S } =
      some { l := some (lp phOutFalse),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseYBit, phOutFalse, TM2.stepAux, h]

lemma step_parseYBit_block (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      true :: true :: true :: b :: true :: false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s, stk := S } =
      some { l := some (lp phParseYStart),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update
                 (Function.update
                   (Function.update
                     (Function.update
                       (Function.update S (auxK aInp) tail)
                       (auxK aY) (b :: S (auxK aY)))
                       (auxK aY2) (b :: S (auxK aY2)))
                     (auxK aCnt) (true :: S (auxK aCnt)))
                   (auxK aCnt) (true :: true :: S (auxK aCnt)))
                 (auxK aM) (true :: S (auxK aM)) } := by
  rw [step_phase]
  simp [phaseStmt, phParseYBit, phParseYStart, TM2.stepAux, h]
  simp only [upd_apply]
  repeat first | rw [dif_pos rfl] | rw [dif_neg (by decide)] | rw [if_pos rfl] | rw [if_neg (by decide)]

lemma step_parseW_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseW), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update S (auxK aInp) [] } := by
  rw [step_phase]
  simp [phaseStmt, phParseW, phOutFalse, TM2.stepAux, h]

lemma step_parseW_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseW), var := s, stk := S } =
      some { l := some (lp phParseAddr),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseW, phParseAddr, TM2.stepAux, h]

lemma step_parseW_block (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      true :: true :: true :: b :: true :: false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseW), var := s, stk := S } =
      some { l := some (lp phParseW),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update
                 (Function.update S (auxK aInp) tail)
                 (auxK aW) (b :: S (auxK aW)))
               (auxK aCnt) (true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp [phaseStmt, phParseW, phParseAddr, TM2.stepAux, h]
  simp only [upd_apply]
  repeat first | rw [dif_pos rfl] | rw [dif_neg (by decide)] | rw [if_pos rfl] | rw [if_neg (by decide)]

lemma step_parseAddr_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseAddr), var := s, stk := S } =
      some { l := some (lp phLenPush), var := { s with flag := true },
             stk := Function.update S (auxK aInp) [] } := by
  rw [step_phase]
  simp [phaseStmt, phParseAddr, phLenPush, TM2.stepAux, h]

lemma step_parseAddr_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseAddr), var := s, stk := S } =
      some { l := some (lp phOutFalse),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aInp) tail } := by
  rw [step_phase]
  simp [phaseStmt, phParseAddr, phOutFalse, TM2.stepAux, h]

lemma step_parseAddr_block (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (tail : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = true :: b :: false :: tail) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseAddr), var := s, stk := S } =
      some { l := some (lp phParseAddr),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update
                 (Function.update S (auxK aInp) tail)
                 (auxK aAddr) (b :: S (auxK aAddr)))
               (auxK aN) (true :: S (auxK aN)) } := by
  rw [step_phase]
  simp [phaseStmt, phParseAddr, phLenPush, TM2.stepAux, h]
  simp only [upd_apply]
  repeat first | rw [dif_pos rfl] | rw [dif_neg (by decide)] | rw [if_pos rfl] | rw [if_neg (by decide)]

lemma step_lenPush (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phLenPush), var := s, stk := S } =
      some { l := some (lp phLenCheck), var := s,
             stk := Function.update S (auxK aCnt)
               (true :: true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp [phaseStmt, phLenPush, phLenCheck, TM2.stepAux]

lemma step_lenCheck_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phLenCheck), var := s, stk := S } =
      some { l := some (lp phBuildW), var := { s with flag := true },
             stk := Function.update S (auxK aCnt) [] } := by
  rw [step_phase]
  simp [phaseStmt, phLenCheck, phBuildW, TM2.stepAux, h]

lemma step_lenCheck_fail (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aN) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phLenCheck), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update
               (Function.update S (auxK aCnt) rest)
               (auxK aN) [] } := by
  rw [step_phase]
  simp [phaseStmt, phLenCheck, phOutFalse, TM2.stepAux, h1, h2]

lemma step_lenCheck_step (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (x : Bool) (rest : List Bool) (y : Bool) (rest2 : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aN) = y :: rest2) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phLenCheck), var := s, stk := S } =
      some { l := some (lp phLenCheck), var := { s with flag := false },
             stk := Function.update
               (Function.update S (auxK aCnt) rest)
               (auxK aN) rest2 } := by
  rw [step_phase]
  simp [phaseStmt, phLenCheck, phOutFalse, TM2.stepAux, h1, h2]

lemma step_buildW_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aW) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildW), var := s, stk := S } =
      some { l := some (lp phPushDelim), var := { s with flag := true },
             stk := Function.update S (auxK aW) [] } := by
  rw [step_phase]
  simp [phaseStmt, phBuildW, phPushDelim, TM2.stepAux, h]

lemma step_buildW_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aW) = b :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildW), var := s, stk := S } =
      some { l := some (lp phBuildW),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update S (auxK aW) rest)
               (embedKQ Q.k₀)
               (dIn.invFun true :: dIn.invFun b :: dIn.invFun false ::
                 S (embedKQ Q.k₀)) } := by
  rw [step_phase]
  simp [phaseStmt, phBuildW, phPushDelim, TM2.stepAux, h]

lemma step_pushDelim (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phPushDelim), var := s, stk := S } =
      some { l := some (lp phBuildY), var := s,
             stk := Function.update S (embedKQ Q.k₀)
               (dIn.invFun false :: S (embedKQ Q.k₀)) } := by
  rw [step_phase]
  simp [phaseStmt, phPushDelim, phBuildY, TM2.stepAux]

lemma step_buildY_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aY) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildY), var := s, stk := S } =
      some { l := some (lp phStartQ), var := { s with flag := true },
             stk := Function.update S (auxK aY) [] } := by
  rw [step_phase]
  simp [phaseStmt, phBuildY, phStartQ, TM2.stepAux, h]

lemma step_buildY_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aY) = b :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildY), var := s, stk := S } =
      some { l := some (lp phBuildY),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update S (auxK aY) rest)
               (embedKQ Q.k₀)
               (dIn.invFun true :: dIn.invFun true :: dIn.invFun true ::
                 dIn.invFun b :: dIn.invFun true :: dIn.invFun false ::
                   S (embedKQ Q.k₀)) } := by
  rw [step_phase]
  simp [phaseStmt, phBuildY, phStartQ, TM2.stepAux, h]

lemma step_startQ (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phStartQ), var := s, stk := S } =
      some { l := some (lblD (ΛP := P.Λ) Q.main),
             var := { s with dvar := Q.initialState }, stk := S } := by
  rw [step_phase]
  simp [phaseStmt, phStartQ, lblD, TM2.stepAux]

lemma step_dDone_none (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (embedKQ (KP := P.K) Q.k₁) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDdone), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with sym := false },
             stk := Function.update S (embedKQ Q.k₁) [] } := by
  rw [step_phase]
  simp [phaseStmt, phDdone, phOutFalse, TM2.stepAux, h]

lemma step_dDone_some_true (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (e : Q.Γ Q.k₁) (rest : List (Q.Γ Q.k₁))
    (h : S (embedKQ (KP := P.K) Q.k₁) = e :: rest) (hd : dOut e = true) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDdone), var := s, stk := S } =
      some { l := some (lp phCollectRev),
             var := { s with sym := true },
             stk := Function.update S (embedKQ Q.k₁) rest } := by
  rw [step_phase]
  simp [phaseStmt, phDdone, phCollectRev, phOutFalse, TM2.stepAux, h, hd]

lemma step_dDone_some_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (e : Q.Γ Q.k₁) (rest : List (Q.Γ Q.k₁))
    (h : S (embedKQ (KP := P.K) Q.k₁) = e :: rest) (hd : dOut e = false) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDdone), var := s, stk := S } =
      some { l := some (lp phOutFalse),
             var := { s with sym := false },
             stk := Function.update S (embedKQ Q.k₁) rest } := by
  rw [step_phase]
  simp [phaseStmt, phDdone, phCollectRev, phOutFalse, TM2.stepAux, h, hd]

lemma step_collectRev_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aAddr) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCollectRev), var := s, stk := S } =
      some { l := some (lp phRevLoop), var := { s with flag := true },
             stk := Function.update S (auxK aAddr) [] } := by
  rw [step_phase]
  simp [phaseStmt, phCollectRev, phRevLoop, TM2.stepAux, h]

lemma step_collectRev_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aAddr) = b :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCollectRev), var := s, stk := S } =
      some { l := some (lp phCollectRev),
             var := { s with flag := false, sym := b },
             stk := Function.update
               (Function.update S (auxK aAddr) rest)
               (auxK aRev) ((! b) :: S (auxK aRev)) } := by
  rw [step_phase]
  simp [phaseStmt, phCollectRev, phRevLoop, TM2.stepAux, h]

lemma step_revLoop_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aRev) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } =
      some { l := some (lp phCheckBudget), var := { s with flag := true },
             stk := Function.update S (auxK aRev) [] } := by
  rw [step_phase]
  simp [phaseStmt, phRevLoop, phCheckBudget, TM2.stepAux, h]

lemma step_revLoop_true (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aRev) = true :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } =
      some { l := some (lp phBitOne),
             var := { s with flag := false, sym := true },
             stk := Function.update S (auxK aRev) rest } := by
  rw [step_phase]
  simp [phaseStmt, phRevLoop, phBitOne, phBitZero, TM2.stepAux, h]

lemma step_revLoop_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aRev) = false :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } =
      some { l := some (lp phBitZero),
             var := { s with flag := false, sym := false },
             stk := Function.update S (auxK aRev) rest } := by
  rw [step_phase]
  simp [phaseStmt, phRevLoop, phBitOne, phBitZero, TM2.stepAux, h]

lemma step_bitOne_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aM) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBitOne), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update S (auxK aM) [] } := by
  rw [step_phase]
  simp [phaseStmt, phBitOne, phOutFalse, TM2.stepAux, h]

lemma step_bitOne_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aM) = x :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBitOne), var := s, stk := S } =
      some { l := some (lp phDoubleLoop), var := { s with flag := false },
             stk := Function.update
               (Function.update S (auxK aM) rest)
               (auxK aTmp) (true :: S (auxK aTmp)) } := by
  rw [step_phase]
  simp [phaseStmt, phBitOne, phOutFalse, TM2.stepAux, h]

lemma step_bitZero (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBitZero), var := s, stk := S } =
      some { l := some (lp phDoubleLoop), var := s, stk := S } := by
  rw [step_phase]
  simp [phaseStmt, phBitZero, phDoubleLoop, TM2.stepAux]

lemma step_doubleLoop_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDoubleLoop), var := s, stk := S } =
      some { l := some (lp phMoveTmpToCnt), var := { s with flag := true },
             stk := Function.update S (auxK aCnt) [] } := by
  rw [step_phase]
  simp [phaseStmt, phDoubleLoop, phMoveTmpToCnt, TM2.stepAux, h]

lemma step_doubleLoop_fail (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aM) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDoubleLoop), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update
               (Function.update S (auxK aCnt) rest)
               (auxK aM) [] } := by
  rw [step_phase]
  simp [phaseStmt, phDoubleLoop, phOutFalse, TM2.stepAux, h1, h2]

lemma step_doubleLoop_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (x : Bool) (rest : List Bool) (y : Bool) (rest2 : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aM) = y :: rest2) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDoubleLoop), var := s, stk := S } =
      some { l := some (lp phDoubleLoop), var := { s with flag := false },
             stk := Function.update
               (Function.update
                 (Function.update S (auxK aCnt) rest)
                 (auxK aM) rest2)
               (auxK aTmp) (true :: true :: S (auxK aTmp)) } := by
  rw [step_phase]
  simp [phaseStmt, phDoubleLoop, phOutFalse, TM2.stepAux, h1, h2]
  simp only [upd_apply]
  repeat first | rw [dif_pos rfl] | rw [dif_neg (by decide)] | rw [if_pos rfl] | rw [if_neg (by decide)]

lemma step_moveTmpToCnt_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phMoveTmpToCnt), var := s, stk := S } =
      some { l := some (lp phRevLoop), var := { s with flag := true },
             stk := Function.update S (auxK aTmp) [] } := by
  rw [step_phase]
  simp [phaseStmt, phMoveTmpToCnt, phRevLoop, TM2.stepAux, h]

lemma step_moveTmpToCnt_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = x :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phMoveTmpToCnt), var := s, stk := S } =
      some { l := some (lp phMoveTmpToCnt), var := { s with flag := false },
             stk := Function.update
               (Function.update S (auxK aTmp) rest)
               (auxK aCnt) (true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp [phaseStmt, phMoveTmpToCnt, phRevLoop, TM2.stepAux, h]

lemma step_checkBudget_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aM) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCheckBudget), var := s, stk := S } =
      some { l := some (lp phOutTrue), var := { s with flag := true },
             stk := Function.update S (auxK aM) [] } := by
  rw [step_phase]
  simp [phaseStmt, phCheckBudget, phOutTrue, TM2.stepAux, h]

lemma step_checkBudget_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aM) = x :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCheckBudget), var := s, stk := S } =
      some { l := some (lp phDropLoop), var := { s with flag := false },
             stk := Function.update S (auxK aM) rest } := by
  rw [step_phase]
  simp [phaseStmt, phCheckBudget, phOutTrue, TM2.stepAux, h]

lemma step_dropLoop_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDropLoop), var := s, stk := S } =
      some { l := some (lp phReadYBit), var := { s with flag := true },
             stk := Function.update S (auxK aCnt) [] } := by
  rw [step_phase]
  simp [phaseStmt, phDropLoop, phReadYBit, TM2.stepAux, h]

lemma step_dropLoop_fail (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aY2) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDropLoop), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update
               (Function.update S (auxK aCnt) rest)
               (auxK aY2) [] } := by
  rw [step_phase]
  simp [phaseStmt, phDropLoop, phOutFalse, TM2.stepAux, h1, h2]

lemma step_dropLoop_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (x : Bool) (rest : List Bool) (y : Bool) (rest2 : List Bool)
    (h1 : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = x :: rest)
    (h2 : S (auxK (KP := P.K) (KQ := Q.K) aY2) = y :: rest2) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDropLoop), var := s, stk := S } =
      some { l := some (lp phDropLoop), var := { s with flag := false },
             stk := Function.update
               (Function.update S (auxK aCnt) rest)
               (auxK aY2) rest2 } := by
  rw [step_phase]
  simp [phaseStmt, phDropLoop, phOutFalse, TM2.stepAux, h1, h2]

lemma step_readYBit_nil (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aY2) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phReadYBit), var := s, stk := S } =
      some { l := some (lp phOutFalse), var := { s with flag := true },
             stk := Function.update S (auxK aY2) [] } := by
  rw [step_phase]
  simp [phaseStmt, phReadYBit, phOutFalse, TM2.stepAux, h]

lemma step_readYBit_cons (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aY2) = b :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phReadYBit), var := s, stk := S } =
      some { l := some (lp phOutSym),
             var := { s with flag := false, sym := b },
             stk := Function.update S (auxK aY2) rest } := by
  rw [step_phase]
  simp [phaseStmt, phReadYBit, phOutFalse, phOutSym, TM2.stepAux, h]

lemma step_outFalse (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutFalse), var := s, stk := S } =
      some { l := some (lp phClear0), var := s,
             stk := Function.update S (auxK aOut)
               (false :: S (auxK aOut)) } := by
  rw [step_phase]
  simp [phaseStmt, phOutFalse, phClear0, TM2.stepAux]

lemma step_outTrue (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutTrue), var := s, stk := S } =
      some { l := some (lp phClear0), var := s,
             stk := Function.update S (auxK aOut)
               (true :: S (auxK aOut)) } := by
  rw [step_phase]
  simp [phaseStmt, phOutTrue, phClear0, TM2.stepAux]

lemma step_outSym (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutSym), var := s, stk := S } =
      some { l := some (lp phClear0), var := s,
             stk := Function.update S (auxK aOut)
               (s.sym :: S (auxK aOut)) } := by
  rw [step_phase]
  simp [phaseStmt, phOutSym, phClear0, TM2.stepAux]

lemma step_haltFinal (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phHaltFinal), var := s, stk := S } =
      some { l := none, var := initialOurState P Q, stk := S } := by
  rw [step_phase]
  simp [phaseStmt, phHaltFinal, TM2.stepAux, initialOurState]

lemma step_clear_nil (i : Fin 10) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) = []) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp (Phase.clear i)), var := s, stk := S } =
      some { l := some (lp (nextClear i)), var := { s with flag := true },
             stk := Function.update S (auxK (clearAux i)) [] } := by
  rw [step_phase]
  simp [phaseStmt, TM2.stepAux, h]

lemma step_clear_cons (i : Fin 10) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (x : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) = x :: rest) :
    (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp (Phase.clear i)), var := s, stk := S } =
      some { l := some (lp (Phase.clear i)), var := { s with flag := false },
             stk := Function.update S (auxK (clearAux i)) rest } := by
  rw [step_phase]
  simp [phaseStmt, TM2.stepAux, h]

lemma codeBlocks_append (l1 l2 : List Bool) :
    codeBlocks (l1 ++ l2) = codeBlocks l1 ++ codeBlocks l2 := by
  simp [codeBlocks, List.flatMap_append]

lemma codeBlocks_cons (b : Bool) (l : List Bool) :
    codeBlocks (b :: l) = codeBlock b ++ codeBlocks l := by
  simp [codeBlocks, List.flatMap_cons]

@[simp] lemma codeBlocks_single (b : Bool) :
    codeBlocks [b] = codeBlock b := by
  simp [codeBlocks]

lemma codeBlocks_pairs_cons (b : Bool) (t : List Bool) :
    codeBlocks (List.flatMap (fun x => [true, x]) (b :: t)) =
      codeBlock true ++ codeBlock b ++
        codeBlocks (List.flatMap (fun x => [true, x]) t) := by
  simp [codeBlocks, List.flatMap_cons]

def lastBit (d : Bool) (l : List Bool) : Bool :=
  l.foldl (fun _ b => b) d

@[simp] lemma lastBit_nil (d : Bool) : lastBit d [] = d := rfl
@[simp] lemma lastBit_cons (d b : Bool) (t : List Bool) :
    lastBit d (b :: t) = lastBit b t := rfl

lemma evals_parseY (y w rest : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlocks (delimit y ++ w) ++ [false] ++ rest) :
    EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseYStart), var := s, stk := S }
      (some { l := some (lp phParseW),
              var := { s with flag := false, sym := false },
              stk := setA (setA (setA (setA (setA S aInp
                (codeBlocks w ++ [false] ++ rest))
                aY (y.reverse ++ S (auxK aY)))
                aY2 (y.reverse ++ S (auxK aY2)))
                aM (List.replicate y.length true ++ S (auxK aM)))
                aCnt (List.replicate (2 * y.length) true ++ S (auxK aCnt)) })
      (2 * y.length + 1) := by
  induction y generalizing s S with
  | nil =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: false :: true :: false ::
          (codeBlocks w ++ [false] ++ rest) := by
      simpa [delimit, codeBlocks, codeBlock, List.append_assoc] using hInp
    have hstep := step_parseYStart_block_false pinIn pinOut dIn dOut s S
      (codeBlocks w ++ [false] ++ rest) hInp'
    have he : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some { l := some (lp phParseW),
                var := { s with flag := false, sym := false },
                stk := setA (setA (setA (setA (setA S aInp
                  (codeBlocks w ++ [false] ++ rest))
                  aY ([] ++ S (auxK aY)))
                  aY2 ([] ++ S (auxK aY2)))
                  aM (List.replicate 0 true ++ S (auxK aM)))
                  aCnt (List.replicate (2 * 0) true ++ S (auxK aCnt)) }) 1 := by
      simpa [setA, Function.update] using evalsStep hstep
    simpa using he
  | cons b t ih =>
    have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: true :: true :: false ::
          (codeBlock b ++ codeBlocks (delimit t ++ w) ++ [false] ++ rest) := by
      have hcb : codeBlocks (delimit (b :: t) ++ w) =
          codeBlock true ++ codeBlock b ++ codeBlocks (delimit t ++ w) := by
        rw [delimit_cons]
        simp [codeBlocks, codeBlock, List.flatMap_cons, List.append_assoc]
      rw [hcb] at hInp
      simpa [codeBlock, List.append_assoc] using hInp
    have hstep1 := step_parseYStart_block_true pinIn pinOut dIn dOut s S
      (codeBlock b ++ codeBlocks (delimit t ++ w) ++ [false] ++ rest) hInp1
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA S aInp (codeBlock b ++ codeBlocks (delimit t ++ w) ++ [false] ++ rest)
    let s1 : OurState P.σ Q.σ := { s with flag := false, sym := true }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some { l := some (lp phParseYBit), var := s1, stk := S1 }) 1 := by
      simpa [S1, s1, setA] using evalsStep hstep1
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: b :: true :: false ::
          (codeBlocks (delimit t ++ w) ++ [false] ++ rest) := by
      simp [S1, setA, codeBlock, List.append_assoc]
    have hstep2 := step_parseYBit_block pinIn pinOut dIn dOut s1 S1 b
      (codeBlocks (delimit t ++ w) ++ [false] ++ rest) hS1inp
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA (setA (setA S1 aInp
        (codeBlocks (delimit t ++ w) ++ [false] ++ rest))
        aY (b :: S1 (auxK aY)))
        aY2 (b :: S1 (auxK aY2)))
        aCnt (true :: true :: S1 (auxK aCnt)))
        aM (true :: S1 (auxK aM))
    let s2 : OurState P.σ Q.σ := { s with flag := false, sym := b }
    have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s1, stk := S1 }
        (some { l := some (lp phParseYStart), var := s2, stk := S2 }) 1 := by
      simpa [S2, s1, s2, setA] using evalsStep hstep2
    have hS2inp : S2 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks (delimit t ++ w) ++ [false] ++ rest := by
      simp [S2, setA]
    have hrec := ih s2 S2 hS2inp
    have hcomp := evalsTrans he1 (evalsTrans he2 hrec)
    have hrev : (b :: t).reverse = t.reverse ++ [b] := (by rw [List.reverse_cons])
    have hstepscount : 1 + (1 + (2 * t.length + 1)) =
        2 * (b :: t).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [hstepscount] at hcomp
    convert hcomp using 2
    simp only [S1, S2, s1, s2, setA, hrev, List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    simp only [TM2.Cfg.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · simp [lastBit]
    · funext k
      simp only [upd_apply]
      by_cases h1 : k = auxK aInp
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h2 : k = auxK aY
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h3 : k = auxK aY2
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h4 : k = auxK aM
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h5 : k = auxK aCnt
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      · repeat first
          | rw [dif_neg h1]
          | rw [dif_neg h2]
          | rw [dif_neg h3]
          | rw [dif_neg h4]
          | rw [dif_neg h5]
          | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]

lemma evals_parseW (w rest : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlocks w ++ [false] ++ rest) :
    EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseW), var := s, stk := S }
      (some { l := some (lp phParseAddr),
              var := { s with flag := false, sym := false },
              stk := setA (setA (setA S aInp rest)
                aW (w.reverse ++ S (auxK aW)))
                aCnt (List.replicate w.length true ++ S (auxK aCnt)) })
      (w.length + 1) := by
  induction w generalizing s S with
  | nil =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: rest := by
      simpa [codeBlocks] using hInp
    have hstep := step_parseW_false pinIn pinOut dIn dOut s S rest hInp'
    have he : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseW), var := s, stk := S }
        (some { l := some (lp phParseAddr),
                var := { s with flag := false, sym := false },
                stk := setA (setA (setA S aInp rest)
                  aW ([] ++ S (auxK aW)))
                  aCnt (List.replicate 0 true ++ S (auxK aCnt)) }) 1 := by
      simpa [setA, Function.update] using evalsStep hstep
    simpa using he
  | cons b t ih =>
    have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: b :: true :: false ::
          (codeBlocks t ++ [false] ++ rest) := by
      simpa [codeBlocks_cons, codeBlock, List.append_assoc] using hInp
    have hstep1 := step_parseW_block pinIn pinOut dIn dOut s S b
      (codeBlocks t ++ [false] ++ rest) hInp1
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA S aInp (codeBlocks t ++ [false] ++ rest))
        aW (b :: S (auxK aW)))
        aCnt (true :: S (auxK aCnt))
    let s1 : OurState P.σ Q.σ := { s with flag := false, sym := b }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseW), var := s, stk := S }
        (some { l := some (lp phParseW), var := s1, stk := S1 }) 1 := by
      simpa [S1, s1, setA] using evalsStep hstep1
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks t ++ [false] ++ rest := by
      simp [S1, setA]
    have hrec := ih s1 S1 hS1inp
    have hcomp := evalsTrans he1 hrec
    have hsteps : 1 + (t.length + 1) = (b :: t).length + 1 := by
      simp
      omega
    rw [hsteps] at hcomp
    have hrev : (b :: t).reverse = t.reverse ++ [b] := (by rw [List.reverse_cons])
    convert hcomp using 2
    simp only [S1, s1, setA, hrev, List.replicate_succ', List.append_assoc]
    simp only [TM2.Cfg.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · simp [lastBit]
    · funext k
      simp only [upd_apply]
      by_cases h1 : k = auxK aInp
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h2 : k = auxK aW
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h3 : k = auxK aCnt
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      · repeat first
          | rw [dif_neg h1]
          | rw [dif_neg h2]
          | rw [dif_neg h3]
          | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]

lemma evals_parseAddr (addr : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode addr) :
    EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseAddr), var := s, stk := S }
      (some { l := some (lp phLenPush),
              var := { s with flag := true, sym := lastBit s.sym addr },
              stk := setA (setA (setA S aInp [])
                aAddr (addr.reverse ++ S (auxK aAddr)))
                aN (List.replicate addr.length true ++ S (auxK aN)) })
      (addr.length + 1) := by
  induction addr generalizing s S with
  | nil =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) = [] := by
      simpa using hInp
    have hstep := step_parseAddr_nil pinIn pinOut dIn dOut s S hInp'
    have he : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseAddr), var := s, stk := S }
        (some { l := some (lp phLenPush),
                var := { s with flag := true, sym := lastBit s.sym [] },
                stk := setA (setA (setA S aInp [])
                  aAddr ([] ++ S (auxK aAddr)))
                  aN (List.replicate 0 true ++ S (auxK aN)) }) 1 := by
      simpa [lastBit, setA, Function.update] using evalsStep hstep
    simpa using he
  | cons b t ih =>
    have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: b :: false :: bitEncode t := by
      simpa [bitEncode_cons] using hInp
    have hstep1 := step_parseAddr_block pinIn pinOut dIn dOut s S b
      (bitEncode t) hInp1
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA S aInp (bitEncode t))
        aAddr (b :: S (auxK aAddr)))
        aN (true :: S (auxK aN))
    let s1 : OurState P.σ Q.σ := { s with flag := false, sym := b }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseAddr), var := s, stk := S }
        (some { l := some (lp phParseAddr), var := s1, stk := S1 }) 1 := by
      simpa [S1, s1, setA] using evalsStep hstep1
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode t := by
      simp [S1, setA]
    have hrec := ih s1 S1 hS1inp
    have hcomp := evalsTrans he1 hrec
    have hsteps : 1 + (t.length + 1) = (b :: t).length + 1 := by
      simp
      omega
    rw [hsteps] at hcomp
    have hrev : (b :: t).reverse = t.reverse ++ [b] := (by rw [List.reverse_cons])
    convert hcomp using 2
    simp only [S1, s1, setA, hrev, lastBit, List.replicate_succ', List.append_assoc]
    simp only [TM2.Cfg.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · simp [lastBit]
    · funext k
      simp only [upd_apply]
      by_cases h1 : k = auxK aInp
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h2 : k = auxK aAddr
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h3 : k = auxK aN
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      · repeat first
          | rw [dif_neg h1]
          | rw [dif_neg h2]
          | rw [dif_neg h3]
          | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]

def pairsList (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b])

@[simp] lemma pairsList_nil : pairsList [] = [] := rfl

lemma pairsList_cons (b : Bool) (t : List Bool) :
    pairsList (b :: t) = true :: b :: pairsList t := rfl

lemma evals_pairsY (b : Bool) (t : List Bool) (tail : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlocks (pairsList (b :: t)) ++ tail) :
    EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseYStart), var := s, stk := S }
      (some { l := some (lp phParseYStart),
              var := { s with flag := false, sym := lastBit s.sym (b :: t) },
              stk := setA (setA (setA (setA (setA S aInp tail)
                aY ((b :: t).reverse ++ S (auxK aY)))
                aY2 ((b :: t).reverse ++ S (auxK aY2)))
                aM (List.replicate (b :: t).length true ++ S (auxK aM)))
                aCnt (List.replicate (2 * (b :: t).length) true ++
                  S (auxK aCnt)) })
      (2 * (b :: t).length) := by
  induction t generalizing b s S with
  | nil =>
    have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: true :: true :: false ::
          (codeBlock b ++ tail) := by
      simpa [pairsList_cons, pairsList_nil, codeBlocks_cons, codeBlocks,
        codeBlock, List.append_assoc, List.flatMap_nil] using hInp
    have hstep1 := step_parseYStart_block_true pinIn pinOut dIn dOut s S
      (codeBlock b ++ tail) hInp1
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA S aInp (codeBlock b ++ tail)
    let s1 : OurState P.σ Q.σ := { s with flag := false, sym := true }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some { l := some (lp phParseYBit), var := s1, stk := S1 }) 1 := by
      simpa [S1, s1, setA] using evalsStep hstep1
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: b :: true :: false :: tail := by
      simp [S1, setA, codeBlock, List.append_assoc]
    have hstep2 := step_parseYBit_block pinIn pinOut dIn dOut s1 S1 b tail hS1inp
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA (setA (setA S1 aInp tail)
        aY (b :: S1 (auxK aY)))
        aY2 (b :: S1 (auxK aY2)))
        aCnt (true :: true :: S1 (auxK aCnt)))
        aM (true :: S1 (auxK aM))
    let s2 : OurState P.σ Q.σ := { s with flag := false, sym := b }
    have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s1, stk := S1 }
        (some { l := some (lp phParseYStart), var := s2, stk := S2 }) 1 := by
      simpa [S2, s1, s2, setA] using evalsStep hstep2
    have hcomp := evalsTrans he1 he2
    have hsteps : 1 + 1 = 2 * (b :: ([] : List Bool)).length := by simp
    rw [hsteps] at hcomp
    have hrev : (b :: ([] : List Bool)).reverse = [b] := rfl
    convert hcomp using 2
    simp only [S1, S2, s1, s2, setA, hrev, List.replicate_succ', List.append_assoc]
    simp only [TM2.Cfg.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · simp [lastBit]
    · funext k
      simp only [upd_apply]
      by_cases h1 : k = auxK aInp
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h2 : k = auxK aY
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h3 : k = auxK aY2
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h4 : k = auxK aM
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h5 : k = auxK aCnt
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      · repeat first
          | rw [dif_neg h1]
          | rw [dif_neg h2]
          | rw [dif_neg h3]
          | rw [dif_neg h4]
          | rw [dif_neg h5]
          | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
  | cons c u ih =>
    have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: true :: true :: false ::
          (codeBlock b ++ codeBlocks (pairsList (c :: u)) ++ tail) := by
      have hcb : codeBlocks (pairsList (b :: c :: u)) =
          codeBlock true ++ codeBlock b ++
            codeBlocks (pairsList (c :: u)) := by
        simpa [pairsList_cons, codeBlocks_cons, List.append_assoc] using
          codeBlocks_pairs_cons b (c :: u)
      rw [hcb] at hInp
      simpa [codeBlock, List.append_assoc] using hInp
    have hstep1 := step_parseYStart_block_true pinIn pinOut dIn dOut s S
      (codeBlock b ++ codeBlocks (pairsList (c :: u)) ++ tail) hInp1
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA S aInp (codeBlock b ++ codeBlocks (pairsList (c :: u)) ++ tail)
    let s1 : OurState P.σ Q.σ := { s with flag := false, sym := true }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some { l := some (lp phParseYBit), var := s1, stk := S1 }) 1 := by
      simpa [S1, s1, setA] using evalsStep hstep1
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: b :: true :: false ::
          (codeBlocks (pairsList (c :: u)) ++ tail) := by
      simp [S1, setA, codeBlock, List.append_assoc]
    have hstep2 := step_parseYBit_block pinIn pinOut dIn dOut s1 S1 b
      (codeBlocks (pairsList (c :: u)) ++ tail) hS1inp
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA (setA (setA S1 aInp
          (codeBlocks (pairsList (c :: u)) ++ tail))
        aY (b :: S1 (auxK aY)))
        aY2 (b :: S1 (auxK aY2)))
        aCnt (true :: true :: S1 (auxK aCnt)))
        aM (true :: S1 (auxK aM))
    let s2 : OurState P.σ Q.σ := { s with flag := false, sym := b }
    have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYBit), var := s1, stk := S1 }
        (some { l := some (lp phParseYStart), var := s2, stk := S2 }) 1 := by
      simpa [S2, s1, s2, setA] using evalsStep hstep2
    have hS2inp : S2 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks (pairsList (c :: u)) ++ tail := by
      simp [S2, setA]
    have hrec := ih c s2 S2 hS2inp
    have hcomp := evalsTrans he1 (evalsTrans he2 hrec)
    have hsteps : 1 + (1 + 2 * (c :: u).length) =
        2 * (b :: c :: u).length := by
      simp only [List.length_cons]
      omega
    rw [hsteps] at hcomp
    have hrev : (b :: c :: u).reverse = (c :: u).reverse ++ [b] :=
      (by rw [List.reverse_cons])
    convert hcomp using 2
    simp only [S1, S2, s1, s2, setA, hrev, List.replicate_succ', List.append_assoc]
    simp only [TM2.Cfg.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · simp [lastBit]
    · funext k
      simp only [upd_apply]
      by_cases h1 : k = auxK aInp
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h2 : k = auxK aY
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h3 : k = auxK aY2
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h4 : k = auxK aM
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      by_cases h5 : k = auxK aCnt
      · subst k
        simp only [upd_apply]
        repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
      · repeat first
          | rw [dif_neg h1]
          | rw [dif_neg h2]
          | rw [dif_neg h3]
          | rw [dif_neg h4]
          | rw [dif_neg h5]
          | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]

def OutInv {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : Prop :=
  S (auxK (KP := P.K) (KQ := Q.K) aOut) = [] ∧
  (∀ kq : Q.K, S (embedKQ (KP := P.K) (KQ := Q.K) kq) = []) ∧
  (∀ kp : P.K, S (embedKPin (KP := P.K) (KQ := Q.K) kp) = [])

lemma OutInv_setA {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) (ha : a ≠ aOut) (hinv : OutInv S) :
    OutInv (setA (P := P) (Q := Q) S a v) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [setA]; rw [upd_aux_aux S a aOut ha v]; exact hinv.1
  · intro kq; dsimp only [setA]; rw [upd_aux_embedQ]; exact hinv.2.1 kq
  · intro kp; dsimp only [setA]; rw [upd_aux_embedP]; exact hinv.2.2 kp

lemma OutInv_update_aux {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) (ha : a ≠ aOut) (hinv : OutInv S) :
    OutInv (Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [upd_aux_aux S a aOut ha v]; exact hinv.1
  · intro kq; rw [upd_aux_embedQ]; exact hinv.2.1 kq
  · intro kp; rw [upd_aux_embedP]; exact hinv.2.2 kp

lemma evals_malformed_codeTrue (rest : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlock true ++ [false] ++ rest)
    (hinv : OutInv S) :
    ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some c) 2 ∧ c.l = some (lp phOutFalse) ∧ OutInv c.stk := by
  have hInp1 : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      true :: true :: true :: true :: true :: false :: (false :: rest) := by
    simpa [codeBlock] using hInp
  have hstep1 := step_parseYStart_block_true pinIn pinOut dIn dOut s S
    (false :: rest) hInp1
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) := setA S aInp (false :: rest)
  let s1 : OurState P.σ Q.σ := { s with flag := false, sym := true }
  have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseYStart), var := s, stk := S }
      (some { l := some (lp phParseYBit), var := s1, stk := S1 }) 1 := by
    simpa [S1, s1, setA] using evalsStep hstep1
  have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: rest := by
    simp [S1, setA]
  have hstep2 := step_parseYBit_false pinIn pinOut dIn dOut s1 S1 rest hS1inp
  let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) := setA S1 aInp rest
  let s2 : OurState P.σ Q.σ := { s1 with flag := false, sym := false }
  have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseYBit), var := s1, stk := S1 }
      (some { l := some (lp phOutFalse), var := s2, stk := S2 }) 1 := by
    simpa [S2, s2, setA] using evalsStep hstep2
  have hcomp := evalsTrans he1 he2
  have hcomp' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phParseYStart), var := s, stk := S }
      (some { l := some (lp phOutFalse), var := s2, stk := S2 }) 2 := by
    simpa using hcomp
  have hinv1 : OutInv S1 := OutInv_setA S aInp (false :: rest) (by decide) hinv
  have hinv2 : OutInv S2 := by
    dsimp only [S2]
    exact OutInv_setA S1 aInp rest (by decide) hinv1
  exact ⟨_, hcomp', rfl, hinv2⟩

lemma evals_malformedA (y rest : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlocks (pairsList y) ++ [false] ++ rest)
    (hinv : OutInv S) :
    ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some c) (2 * y.length + 1) ∧ c.l = some (lp phOutFalse) ∧ OutInv c.stk := by
  cases y with
  | nil =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: rest := by
      simpa [pairsList, codeBlocks] using hInp
    have hstep := step_parseYStart_false pinIn pinOut dIn dOut s S rest hInp'
    have he : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some { l := some (lp phOutFalse),
                var := { s with flag := false, sym := false },
                stk := setA S aInp rest }) 1 := by
      simpa [setA] using evalsStep hstep
    have hinv' : OutInv (setA S aInp rest) := OutInv_setA S aInp rest (by decide) hinv
    exact ⟨_, by simpa using he, rfl, hinv'⟩
  | cons b t =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks (pairsList (b :: t)) ++ ([false] ++ rest) := by
      simpa [List.append_assoc] using hInp
    let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phParseYStart),
        var := { s with flag := false, sym := lastBit s.sym (b :: t) },
        stk := setA (setA (setA (setA (setA S aInp ([false] ++ rest))
          aY ((b :: t).reverse ++ S (auxK aY)))
          aY2 ((b :: t).reverse ++ S (auxK aY2)))
          aM (List.replicate (b :: t).length true ++ S (auxK aM)))
          aCnt (List.replicate (2 * (b :: t).length) true ++
            S (auxK aCnt)) }
    have hp : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some c1) (2 * (b :: t).length) := by
      simpa [c1] using evals_pairsY pinIn pinOut dIn dOut b t ([false] ++ rest) s S hInp'
    have hc1inp : c1.stk (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: rest := by
      simp only [c1, setA]
      simp only [upd_apply]
      repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
    have hstep := step_parseYStart_false pinIn pinOut dIn dOut c1.var c1.stk rest hc1inp
    have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1
        (some { l := some (lp phOutFalse),
                var := { c1.var with flag := false, sym := false },
                stk := setA c1.stk aInp rest }) 1 := by
      simpa [setA] using evalsStep hstep
    have hcomp := evalsTrans hp he2
    have hsteps : 2 * (b :: t).length + 1 = 2 * (b :: t).length + 1 := rfl
    have hc1inv : OutInv c1.stk := by
      dsimp only [c1]
      refine OutInv_setA _ aCnt _ (by decide) ?_
      refine OutInv_setA _ aM _ (by decide) ?_
      refine OutInv_setA _ aY2 _ (by decide) ?_
      refine OutInv_setA _ aY _ (by decide) ?_
      exact OutInv_setA S aInp ([false] ++ rest) (by decide) hinv
    let cF : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phOutFalse),
        var := { c1.var with flag := false, sym := false },
        stk := setA c1.stk aInp rest }
    have hcF : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S } (some cF)
        (2 * (b :: t).length + 1) := by
      simpa [cF, c1] using hcomp
    have hcFinv : OutInv cF.stk := OutInv_setA c1.stk aInp rest (by decide) hc1inv
    exact ⟨cF, hcF, rfl, hcFinv⟩

lemma evals_malformedB (y rest : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      codeBlocks (pairsList y ++ [true]) ++ [false] ++ rest)
    (hinv : OutInv S) :
    ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some c) (2 * y.length + 2) ∧ c.l = some (lp phOutFalse) ∧ OutInv c.stk := by
  cases y with
  | nil =>
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlock true ++ [false] ++ rest := by
      simpa [pairsList, codeBlocks, List.flatMap_nil] using hInp
    rcases evals_malformed_codeTrue pinIn pinOut dIn dOut rest s S hInp' hinv with
      ⟨c, he, hl, hci⟩
    exact ⟨c, by simpa using he, hl, hci⟩
  | cons b t =>
    let tail0 := codeBlock true ++ [false] ++ rest
    have hsplit : codeBlocks (pairsList (b :: t) ++ [true]) ++ [false] ++ rest =
        codeBlocks (pairsList (b :: t)) ++ tail0 := by
      rw [codeBlocks_append]
      simp [tail0, codeBlocks_cons, codeBlocks, List.append_assoc, List.flatMap_nil]
    have hInp' : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks (pairsList (b :: t)) ++ tail0 := by
      simpa [hsplit] using hInp
    let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phParseYStart),
        var := { s with flag := false, sym := lastBit s.sym (b :: t) },
        stk := setA (setA (setA (setA (setA S aInp tail0)
          aY ((b :: t).reverse ++ S (auxK aY)))
          aY2 ((b :: t).reverse ++ S (auxK aY2)))
          aM (List.replicate (b :: t).length true ++ S (auxK aM)))
          aCnt (List.replicate (2 * (b :: t).length) true ++
            S (auxK aCnt)) }
    have hp : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phParseYStart), var := s, stk := S }
        (some c1) (2 * (b :: t).length) := by
      simpa [c1] using evals_pairsY pinIn pinOut dIn dOut b t tail0 s S hInp'
    have hc1inp : c1.stk (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlock true ++ [false] ++ rest := by
      simp only [c1, tail0, setA]
      simp only [upd_apply]
      repeat first | rw [dif_pos rfl] | rw [dif_pos trivial] | rw [dif_neg (by intro h; cases h)] | simp [List.replicate_succ, List.replicate_succ', cons_replicate_append_aux, replicate_two_mul_succ_append]
    have hc1inv : OutInv c1.stk := by
      dsimp only [c1]
      refine OutInv_setA _ aCnt _ (by decide) ?_
      refine OutInv_setA _ aM _ (by decide) ?_
      refine OutInv_setA _ aY2 _ (by decide) ?_
      refine OutInv_setA _ aY _ (by decide) ?_
      exact OutInv_setA S aInp tail0 (by decide) hinv
    rcases evals_malformed_codeTrue pinIn pinOut dIn dOut rest c1.var c1.stk
        hc1inp hc1inv with ⟨c2, he2, hl2, hc2inv⟩
    have hcomp := evalsTrans hp he2
    have hsteps : 2 * (b :: t).length + 2 = 2 * (b :: t).length + 2 := rfl
    exact ⟨c2, by simpa [c1] using hcomp, hl2, hc2inv⟩

lemma delimit_eq_pairsList (l : List Bool) :
    delimit l = pairsList l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp [pairsList, delimit, ih, List.flatMap_cons, List.append_assoc]

lemma undelimit_some_eq : ∀ (code y w : List Bool),
    undelimit code = some (y, w) → code = delimit y ++ w
  | [], y, w, h => by simp [undelimit] at h
  | false :: rest, y, w, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: [], y, w, h => by simp [undelimit] at h
  | true :: b :: rest, y, w, h => by
    cases hr : undelimit rest with
    | none => simp [undelimit, hr] at h
    | some p =>
      rcases p with ⟨py, pw⟩
      simp [undelimit, hr] at h
      rcases h with ⟨rfl, rfl⟩
      have hrest := undelimit_some_eq rest py pw hr
      rw [hrest]
      rfl

lemma undelimit_none_form : ∀ (code : List Bool),
    undelimit code = none →
      (∃ y : List Bool, code = pairsList y) ∨
        (∃ y : List Bool, code = pairsList y ++ [true])
  | [], _ => Or.inl ⟨[], rfl⟩
  | false :: rest, h => by simp [undelimit] at h
  | true :: [], _ => Or.inr ⟨[], rfl⟩
  | true :: b :: rest, h => by
    have h' : undelimit rest = none := by
      cases hr : undelimit rest with
      | none => rfl
      | some p => simpa [undelimit, hr] using h
    rcases undelimit_none_form rest h' with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine Or.inl ⟨b :: y, ?_⟩
      rw [hy, pairsList_cons]
    · refine Or.inr ⟨b :: y, ?_⟩
      rw [hy, pairsList_cons]
      simp [List.append_assoc]

abbrev cond (b : Bool) (x y : ℕ) : ℕ := bif b then x else y

abbrev bitValFold (v : ℕ) (l : List Bool) : ℕ :=
  l.foldl (fun j bit => 2 * j + cond bit 1 0) v

lemma bitValFold_nil (v : ℕ) : bitValFold v [] = v := rfl

lemma bitValFold_cons (v : ℕ) (b : Bool) (t : List Bool) :
    bitValFold v (b :: t) = bitValFold (2 * v + cond b 1 0) t := rfl

lemma bitValFold_lt_aux (v : ℕ) (l : List Bool) :
    bitValFold v l < (v + 1) * 2 ^ l.length := by
  induction l generalizing v with
  | nil => simp [bitValFold]
  | cons b t ih =>
    rw [bitValFold_cons]
    have h1 := ih (2 * v + cond b 1 0)
    have hc : cond b 1 0 ≤ 1 := by cases b <;> simp [cond]
    have hpow : 0 < 2 ^ t.length := Nat.pow_pos (by decide : 0 < 2)
    rw [List.length_cons, Nat.pow_succ]
    nlinarith

lemma bitValFold_lt_two_pow (l : List Bool) :
    bitValFold 0 l < 2 ^ l.length := by
  have h := bitValFold_lt_aux 0 l
  simpa using h

lemma bitValFold_shift (v : ℕ) (l : List Bool) :
    bitValFold v l = v * 2 ^ l.length + bitValFold 0 l := by
  induction l generalizing v with
  | nil => simp [bitValFold]
  | cons b t ih =>
    rw [bitValFold_cons, ih (2 * v + cond b 1 0)]
    have h0 : bitValFold 0 (b :: t) = bitValFold (cond b 1 0) t := by
      rw [bitValFold_cons]
      simp
    rw [h0, ih (cond b 1 0)]
    rw [List.length_cons, Nat.pow_succ]
    ring_nf

lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    calc (m + 1) + 1 = m + 2 := by omega
      _ ≤ 2 * (m + 1) := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ m * 2 := by ring

lemma exists_bits (n K : ℕ) (hK : K < 2 ^ n) :
    ∃ addr : List Bool, addr.length = n ∧ bitValFold 0 addr = K := by
  induction n generalizing K with
  | zero =>
    have hK0 : K = 0 := by omega
    refine ⟨[], rfl, ?_⟩
    simp [bitValFold, hK0]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    by_cases hb : 2 ^ n ≤ K
    · let K' := K - 2 ^ n
      have hK'lt : K' < 2 ^ n := by dsimp [K']; omega
      rcases ih K' hK'lt with ⟨rest, hlen, hval⟩
      refine ⟨true :: rest, by simp [hlen], ?_⟩
      rw [bitValFold_cons, bitValFold_shift, hlen, hval]
      simp [K']
      omega
    · have hKlt : K < 2 ^ n := by omega
      rcases ih K hKlt with ⟨rest, hlen, hval⟩
      refine ⟨false :: rest, by simp [hlen], ?_⟩
      rw [bitValFold_cons]
      have hc : cond false 1 0 = 0 := rfl
      rw [hc, Nat.mul_zero, Nat.zero_add, hval]

abbrev tableOf (y : List Bool) (n : ℕ) : List Bool :=
  (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y

lemma table_length (y : List Bool) (n : ℕ) (hy : y.length + 1 ≤ 2 ^ n) :
    (tableOf y n).length = 2 ^ n := by
  simp [tableOf]
  omega

lemma table_below_marker (y : List Bool) (n : ℕ) (hy : y.length + 1 ≤ 2 ^ n)
    (i : ℕ) (hi : i < 2 ^ n - (y.length + 1)) :
    (tableOf y n)[i]? = some false := by
  set K := 2 ^ n - (y.length + 1)
  have htable : tableOf y n = List.replicate K false ++ (true :: y) := by
    simp [tableOf, List.append_assoc, K]
  rw [htable]
  rw [List.getElem?_append_left (by simp [K]; exact hi)]
  rw [List.getElem?_replicate]
  simp [hi]

lemma table_at_marker (y : List Bool) (n : ℕ) (hy : y.length + 1 ≤ 2 ^ n) :
    (tableOf y n)[2 ^ n - (y.length + 1)]? = some true := by
  set K := 2 ^ n - (y.length + 1)
  have htable : tableOf y n = List.replicate K false ++ (true :: y) := by
    simp [tableOf, List.append_assoc, K]
  rw [htable]
  have hlen : (List.replicate K false).length = K := by simp
  rw [List.getElem?_append_right (by simp [K])]
  simp [K]

lemma table_get_suffix (y : List Bool) (n : ℕ) (hy : y.length + 1 ≤ 2 ^ n)
    (j : ℕ) (hj : j < y.length) :
    (tableOf y n)[(2 ^ n - (y.length + 1)) + 1 + j]? = y[j]? := by
  set K := 2 ^ n - (y.length + 1)
  have htable : tableOf y n = List.replicate K false ++ (true :: y) := by
    simp [tableOf, List.append_assoc, K]
  rw [htable]
  have hlen : (List.replicate K false).length = K := by simp
  have hcond : (List.replicate K false).length ≤ K + 1 + j := by
    simp only [List.length_replicate]
    omega
  rw [List.getElem?_append_right hcond]
  have hsub : K + 1 + j - K = j + 1 := by omega
  rw [hlen, hsub, List.getElem?_cons_succ]

lemma table_lookup (y : List Bool) (n i : ℕ) (hy : y.length + 1 ≤ 2 ^ n)
    (hi : i < 2 ^ n) :
    ((tableOf y n)[i]?).getD false =
      (if 2 ^ n - (i + 1) = y.length then true
       else if 2 ^ n - (i + 1) < y.length then
         (y[y.length - 1 - (2 ^ n - (i + 1))]?).getD false
       else false) := by
  set K := 2 ^ n - (y.length + 1)
  by_cases h1 : i < K
  · have hget := table_below_marker y n hy i h1
    have hne : ¬ (2 ^ n - (i + 1) = y.length) := by omega
    have hgt : ¬ (2 ^ n - (i + 1) < y.length) := by omega
    rw [hget, if_neg hne, if_neg hgt]
    rfl
  · by_cases h2 : i = K
    · subst i
      have hget := table_at_marker y n hy
      have heq : 2 ^ n - (K + 1) = y.length := by dsimp [K]; omega
      rw [hget, if_pos heq]
      rfl
    · have hgtK : K < i := by omega
      have hj : i - (K + 1) < y.length := by omega
      have hget := table_get_suffix y n hy (i - (K + 1)) hj
      have hgetD : ((tableOf y n)[i]?).getD false =
          (y[i - (K + 1)]?).getD false := by
        have hi_eq : i = K + 1 + (i - (K + 1)) := by omega
        calc ((tableOf y n)[i]?).getD false =
            ((tableOf y n)[K + 1 + (i - (K + 1))]?).getD false := by
              conv_lhs => rw [hi_eq]
          _ = (y[i - (K + 1)]?).getD false := by rw [hget]
      have hne : ¬ (2 ^ n - (i + 1) = y.length) := by omega
      have hlt : 2 ^ n - (i + 1) < y.length := by omega
      have hidx2 : y.length - 1 - (2 ^ n - (i + 1)) = i - (K + 1) := by omega
      rw [hgetD, if_neg hne, if_pos hlt, hidx2]

lemma table_inj (y y' : List Bool) (n : ℕ)
    (hy : y.length + 1 ≤ 2 ^ n) (hy' : y'.length + 1 ≤ 2 ^ n)
    (h : tableOf y n = tableOf y' n) : y = y' := by
  set K := 2 ^ n - (y.length + 1)
  set K' := 2 ^ n - (y'.length + 1)
  have hlen_eq : y.length = y'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hKlt : K' < K := by dsimp [K, K']; omega
      have h1 := table_below_marker y n hy K' hKlt
      have h2 := table_at_marker y' n hy'
      have he := congrArg (fun t : List Bool => t[K']?) h
      rw [h1, h2] at he
      simp at he
    · have hKlt : K < K' := by dsimp [K, K']; omega
      have h1 := table_at_marker y n hy
      have h2 := table_below_marker y' n hy' K hKlt
      have he := congrArg (fun t : List Bool => t[K]?) h
      rw [h1, h2] at he
      simp at he
  have hK_eq : K = K' := by dsimp [K, K']; omega
  apply List.ext_getElem?
  intro j
  by_cases hj : j < y.length
  · have hj' : j < y'.length := by omega
    have hidx := table_get_suffix y n hy j hj
    have hidx' := table_get_suffix y' n hy' j hj'
    rw [← hlen_eq] at hidx'
    have he := congrArg (fun t : List Bool => t[2 ^ n - (y.length + 1) + 1 + j]?) h
    rw [hidx, hidx'] at he
    exact he
  · have hj' : ¬ j < y'.length := by omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

def evalTable (y addr : List Bool) : Bool :=
  let v := bitValFold 0 addr
  let t := 2 ^ addr.length - (v + 1)
  if t = y.length then true
  else if t < y.length then (y[y.length - 1 - t]?).getD false
  else false

lemma evalTable_eq_table (y addr : List Bool)
    (hroom : y.length + 1 ≤ 2 ^ addr.length) :
    evalTable y addr = ((tableOf y addr.length)[bitValFold 0 addr]?).getD false := by
  rw [table_lookup y addr.length (bitValFold 0 addr) hroom (bitValFold_lt_two_pow addr)]
  simp only [evalTable]

def codeEval (R : (List Bool × List Bool) → Bool) (p : Polynomial ℕ)
    (c : List Bool × List Bool) : Bool :=
  match undelimit c.1 with
  | none => false
  | some yw =>
    if R (yw.1, yw.2) &&
        decide (yw.2.length + 2 * yw.1.length + 2 ≤ c.2.length) then
      evalTable yw.1 c.2
    else false

lemma le_bitValFold_self (v : ℕ) (l : List Bool) :
    v ≤ bitValFold v l := by
  induction l generalizing v with
  | nil => rfl
  | cons b t ih =>
    have h1 : v ≤ 2 * v + cond b 1 0 := by
      cases b <;> simp [cond] <;> omega
    exact le_trans h1 (ih (2 * v + cond b 1 0))

@[simp] lemma length_codeBlock (b : Bool) : (codeBlock b).length = 6 := rfl

lemma length_codeBlocks (l : List Bool) :
    (codeBlocks l).length = 6 * l.length := by
  induction l with
  | nil => simp [codeBlocks]
  | cons b t ih =>
    rw [codeBlocks_cons, List.length_append, ih]
    simp [length_codeBlock]
    omega

@[simp] lemma length_pairsList (l : List Bool) :
    (pairsList l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [pairsList_cons]
    simp [ih]
    omega

lemma upd_const_self {α : Type} [DecidableEq α] (f : α → List Bool) (a : α)
    (v : List Bool) : Function.update f a v a = v := Function.update_self a v f

lemma upd_const_ne {α : Type} [DecidableEq α] (f : α → List Bool) {a b : α}
    (h : b ≠ a) (v : List Bool) : Function.update f a v b = f b :=
  Function.update_of_ne h v f

lemma updinl_self {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) :
    Function.update S (Sum.inl a) v (Sum.inl a) = v :=
  Function.update_self _ _ _

lemma updinl_ne {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a b : AuxK) (h : a ≠ b) (v : List Bool) :
    Function.update S (Sum.inl a) v (Sum.inl b) = S (Sum.inl b) :=
  upd_aux_aux S a b h v

lemma updinl_right {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) (x : P.K ⊕ Q.K) :
    Function.update S (Sum.inl a) v (Sum.inr x) = S (Sum.inr x) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

lemma nextClear_zero : nextClear (0 : Fin 10) = Phase.clear (1 : Fin 10) := by decide
lemma nextClear_one : nextClear (1 : Fin 10) = Phase.clear (2 : Fin 10) := by decide
lemma nextClear_two : nextClear (2 : Fin 10) = Phase.clear (3 : Fin 10) := by decide
lemma nextClear_three : nextClear (3 : Fin 10) = Phase.clear (4 : Fin 10) := by decide
lemma nextClear_four : nextClear (4 : Fin 10) = Phase.clear (5 : Fin 10) := by decide
lemma nextClear_five : nextClear (5 : Fin 10) = Phase.clear (6 : Fin 10) := by decide
lemma nextClear_six : nextClear (6 : Fin 10) = Phase.clear (7 : Fin 10) := by decide
lemma nextClear_seven : nextClear (7 : Fin 10) = Phase.clear (8 : Fin 10) := by decide
lemma nextClear_eight : nextClear (8 : Fin 10) = Phase.clear (9 : Fin 10) := by decide
lemma nextClear_nine : nextClear (9 : Fin 10) = Phase.haltFinal := by decide

lemma clearAux_zero : clearAux (0 : Fin 10) = aInp := by decide
lemma clearAux_one : clearAux (1 : Fin 10) = aAddr := by decide
lemma clearAux_two : clearAux (2 : Fin 10) = aY := by decide
lemma clearAux_three : clearAux (3 : Fin 10) = aY2 := by decide
lemma clearAux_four : clearAux (4 : Fin 10) = aW := by decide
lemma clearAux_five : clearAux (5 : Fin 10) = aM := by decide
lemma clearAux_six : clearAux (6 : Fin 10) = aCnt := by decide
lemma clearAux_seven : clearAux (7 : Fin 10) = aN := by decide
lemma clearAux_eight : clearAux (8 : Fin 10) = aRev := by decide
lemma clearAux_nine : clearAux (9 : Fin 10) = aTmp := by decide

def auxSum {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : ℕ :=
  (S (auxK (KP := P.K) (KQ := Q.K) aInp)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aAddr)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aY)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aY2)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aW)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aM)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aCnt)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aN)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aRev)).length +
  (S (auxK (KP := P.K) (KQ := Q.K) aTmp)).length

lemma evals_clear_one_aux (i : Fin 10) :
    ∀ (l : List Bool) (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)),
      S (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) = l →
      ∃ m : ℕ, m = l.length + 1 ∧
        EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp (Phase.clear i)), var := s, stk := S }
          (some { l := some (lp (nextClear i)), var := { s with flag := true },
                  stk := Function.update S
                    (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) [] }) m := by
  intro l
  induction l with
  | nil =>
    intro s S hS
    have hstep := step_clear_nil (P := P) (Q := Q) pinIn pinOut dIn dOut i s S hS
    exact ⟨1, rfl, evalsStep hstep⟩
  | cons x xs ih =>
    intro s S hS
    have hstep := step_clear_cons (P := P) (Q := Q) pinIn pinOut dIn dOut i s S x xs hS
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) xs
    have hS1 : S1 (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) = xs := by
      simp [S1, upd_self_aux]
    rcases ih { s with flag := false } S1 hS1 with ⟨m, hm, hev⟩
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp (Phase.clear i)), var := s, stk := S }
        (some { l := some (lp (Phase.clear i)),
                var := { s with flag := false }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep
    have hcomp := evalsTrans he1 hev
    refine ⟨m + 1, by simp [hm], ?_⟩
    simpa [S1, Nat.add_comm] using hcomp

lemma evals_clear_one (i : Fin 10) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    ∃ m : ℕ, m = (S (auxK (KP := P.K) (KQ := Q.K) (clearAux i))).length + 1 ∧
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp (Phase.clear i)), var := s, stk := S }
        (some { l := some (lp (nextClear i)), var := { s with flag := true },
                stk := Function.update S
                  (auxK (KP := P.K) (KQ := Q.K) (clearAux i)) [] }) m := by
  exact evals_clear_one_aux (P := P) (Q := Q) pinIn pinOut dIn dOut i
    (S (auxK (KP := P.K) (KQ := Q.K) (clearAux i))) s S rfl

def clearAllStacks {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    ∀ k, List (OurΓ P.Γ Q.Γ k) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) [])
                    (auxK (KP := P.K) (KQ := Q.K) aAddr) [])
                  (auxK (KP := P.K) (KQ := Q.K) aY) [])
                (auxK (KP := P.K) (KQ := Q.K) aY2) [])
              (auxK (KP := P.K) (KQ := Q.K) aW) [])
            (auxK (KP := P.K) (KQ := Q.K) aM) [])
          (auxK (KP := P.K) (KQ := Q.K) aCnt) [])
        (auxK (KP := P.K) (KQ := Q.K) aN) [])
      (auxK (KP := P.K) (KQ := Q.K) aRev) [])
    (auxK (KP := P.K) (KQ := Q.K) aTmp) []

lemma evals_clear_all (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    ∃ m : ℕ,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phClear0), var := s, stk := S }
        (some { l := some (lp Phase.haltFinal), var := { s with flag := true },
                stk := clearAllStacks (P := P) (Q := Q) S }) m ∧
      m = auxSum (P := P) (Q := Q) S + 10 := by
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S (auxK (KP := P.K) (KQ := Q.K) aInp) []
  let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S1 (auxK (KP := P.K) (KQ := Q.K) aAddr) []
  let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S2 (auxK (KP := P.K) (KQ := Q.K) aY) []
  let S4 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S3 (auxK (KP := P.K) (KQ := Q.K) aY2) []
  let S5 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S4 (auxK (KP := P.K) (KQ := Q.K) aW) []
  let S6 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S5 (auxK (KP := P.K) (KQ := Q.K) aM) []
  let S7 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S6 (auxK (KP := P.K) (KQ := Q.K) aCnt) []
  let S8 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S7 (auxK (KP := P.K) (KQ := Q.K) aN) []
  let S9 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S8 (auxK (KP := P.K) (KQ := Q.K) aRev) []
  let S10 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S9 (auxK (KP := P.K) (KQ := Q.K) aTmp) []
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 0 s S with ⟨m0, hm0, h0⟩
  rw [clearAux_zero] at h0
  have h0' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phClear0), var := s, stk := S }
      (some { l := some (lp (Phase.clear (1 : Fin 10))),
              var := { s with flag := true }, stk := S1 }) m0 := by
    simpa [nextClear_zero, S1, phClear0] using h0
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 1
      { s with flag := true } S1 with ⟨m1, hm1, h1⟩
  rw [clearAux_one] at h1
  have h1' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (1 : Fin 10))),
              var := { s with flag := true }, stk := S1 }
      (some { l := some (lp (Phase.clear (2 : Fin 10))),
              var := { s with flag := true }, stk := S2 }) m1 := by
    simpa [nextClear_one, S2] using h1
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 2
      { s with flag := true } S2 with ⟨m2, hm2, h2⟩
  rw [clearAux_two] at h2
  have h2' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (2 : Fin 10))),
              var := { s with flag := true }, stk := S2 }
      (some { l := some (lp (Phase.clear (3 : Fin 10))),
              var := { s with flag := true }, stk := S3 }) m2 := by
    simpa [nextClear_two, S3] using h2
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 3
      { s with flag := true } S3 with ⟨m3, hm3, h3⟩
  rw [clearAux_three] at h3
  have h3' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (3 : Fin 10))),
              var := { s with flag := true }, stk := S3 }
      (some { l := some (lp (Phase.clear (4 : Fin 10))),
              var := { s with flag := true }, stk := S4 }) m3 := by
    simpa [nextClear_three, S4] using h3
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 4
      { s with flag := true } S4 with ⟨m4, hm4, h4⟩
  rw [clearAux_four] at h4
  have h4' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (4 : Fin 10))),
              var := { s with flag := true }, stk := S4 }
      (some { l := some (lp (Phase.clear (5 : Fin 10))),
              var := { s with flag := true }, stk := S5 }) m4 := by
    simpa [nextClear_four, S5] using h4
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 5
      { s with flag := true } S5 with ⟨m5, hm5, h5⟩
  rw [clearAux_five] at h5
  have h5' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (5 : Fin 10))),
              var := { s with flag := true }, stk := S5 }
      (some { l := some (lp (Phase.clear (6 : Fin 10))),
              var := { s with flag := true }, stk := S6 }) m5 := by
    simpa [nextClear_five, S6] using h5
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 6
      { s with flag := true } S6 with ⟨m6, hm6, h6⟩
  rw [clearAux_six] at h6
  have h6' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (6 : Fin 10))),
              var := { s with flag := true }, stk := S6 }
      (some { l := some (lp (Phase.clear (7 : Fin 10))),
              var := { s with flag := true }, stk := S7 }) m6 := by
    simpa [nextClear_six, S7] using h6
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 7
      { s with flag := true } S7 with ⟨m7, hm7, h7⟩
  rw [clearAux_seven] at h7
  have h7' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (7 : Fin 10))),
              var := { s with flag := true }, stk := S7 }
      (some { l := some (lp (Phase.clear (8 : Fin 10))),
              var := { s with flag := true }, stk := S8 }) m7 := by
    simpa [nextClear_seven, S8] using h7
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 8
      { s with flag := true } S8 with ⟨m8, hm8, h8⟩
  rw [clearAux_eight] at h8
  have h8' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (8 : Fin 10))),
              var := { s with flag := true }, stk := S8 }
      (some { l := some (lp (Phase.clear (9 : Fin 10))),
              var := { s with flag := true }, stk := S9 }) m8 := by
    simpa [nextClear_eight, S9] using h8
  rcases evals_clear_one (P := P) (Q := Q) pinIn pinOut dIn dOut 9
      { s with flag := true } S9 with ⟨m9, hm9, h9⟩
  rw [clearAux_nine] at h9
  have h9' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp (Phase.clear (9 : Fin 10))),
              var := { s with flag := true }, stk := S9 }
      (some { l := some (lp Phase.haltFinal),
              var := { s with flag := true }, stk := S10 }) m9 := by
    simpa [nextClear_nine, S10] using h9
  have hcomp : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      { l := some (lp phClear0), var := s, stk := S }
      (some { l := some (lp Phase.haltFinal),
              var := { s with flag := true }, stk := S10 })
      (m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9) := by
    have a1 := evalsTrans h0' h1'
    have a2 := evalsTrans a1 h2'
    have a3 := evalsTrans a2 h3'
    have a4 := evalsTrans a3 h4'
    have a5 := evalsTrans a4 h5'
    have a6 := evalsTrans a5 h6'
    have a7 := evalsTrans a6 h7'
    have a8 := evalsTrans a7 h8'
    have a9 := evalsTrans a8 h9'
    simpa [Nat.add_assoc] using a9
  have hS10 : S10 = clearAllStacks (P := P) (Q := Q) S := rfl
  refine ⟨m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9, ?_, ?_⟩
  · simpa [hS10] using hcomp
  · have hlen0 : m0 = (S (auxK (KP := P.K) (KQ := Q.K) aInp)).length + 1 := by
      rw [clearAux_zero] at hm0
      exact hm0
    have hlen1 : m1 = (S (auxK (KP := P.K) (KQ := Q.K) aAddr)).length + 1 := by
      rw [clearAux_one] at hm1
      simp [S1] at hm1
      exact hm1
    have hlen2 : m2 = (S (auxK (KP := P.K) (KQ := Q.K) aY)).length + 1 := by
      rw [clearAux_two] at hm2
      simp [S1, S2] at hm2
      exact hm2
    have hlen3 : m3 = (S (auxK (KP := P.K) (KQ := Q.K) aY2)).length + 1 := by
      rw [clearAux_three] at hm3
      simp [S1, S2, S3] at hm3
      exact hm3
    have hlen4 : m4 = (S (auxK (KP := P.K) (KQ := Q.K) aW)).length + 1 := by
      rw [clearAux_four] at hm4
      simp [S1, S2, S3, S4] at hm4
      exact hm4
    have hlen5 : m5 = (S (auxK (KP := P.K) (KQ := Q.K) aM)).length + 1 := by
      rw [clearAux_five] at hm5
      simp [S1, S2, S3, S4, S5] at hm5
      exact hm5
    have hlen6 : m6 = (S (auxK (KP := P.K) (KQ := Q.K) aCnt)).length + 1 := by
      rw [clearAux_six] at hm6
      simp [S1, S2, S3, S4, S5, S6] at hm6
      exact hm6
    have hlen7 : m7 = (S (auxK (KP := P.K) (KQ := Q.K) aN)).length + 1 := by
      rw [clearAux_seven] at hm7
      simp [S1, S2, S3, S4, S5, S6, S7] at hm7
      exact hm7
    have hlen8 : m8 = (S (auxK (KP := P.K) (KQ := Q.K) aRev)).length + 1 := by
      rw [clearAux_eight] at hm8
      simp [S1, S2, S3, S4, S5, S6, S7, S8] at hm8
      exact hm8
    have hlen9 : m9 = (S (auxK (KP := P.K) (KQ := Q.K) aTmp)).length + 1 := by
      rw [clearAux_nine] at hm9
      simp [S1, S2, S3, S4, S5, S6, S7, S8, S9] at hm9
      exact hm9
    simp [auxSum, hlen0, hlen1, hlen2, hlen3, hlen4, hlen5, hlen6, hlen7, hlen8, hlen9]
    omega

lemma final_stacks_eq (res : Bool) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hOut : S (auxK (KP := P.K) (KQ := Q.K) aOut) = [res])
    (hP : ∀ kp : P.K, S (embedKPin kp) = [])
    (hQ : ∀ kq : Q.K, S (embedKQ kq) = []) :
    clearAllStacks (P := P) (Q := Q) S =
      (haltList (buildOurTM P Q pinIn pinOut dIn dOut) [res]).stk := by
  have hOut' : S (Sum.inl AuxK.out) = [res] := by
    simpa [auxK, aOut] using hOut
  have hP' : ∀ kp : P.K, S (Sum.inr (Sum.inl kp)) = [] := by
    intro kp; simpa [embedKPin] using hP kp
  have hQ' : ∀ kq : Q.K, S (Sum.inr (Sum.inr kq)) = [] := by
    intro kq; simpa [embedKQ] using hQ kq
  funext k
  cases k with
  | inl a =>
    cases a <;>
      simp only [clearAllStacks, buildOurTM, auxK,
        aInp, aOut, aAddr, aY, aY2, aW, aM, aCnt, aN, aRev, aTmp]
    all_goals
      repeat (first
        | rw [haltList_stk_self]
        | rw [haltList_stk_ne _ _ (by intro h; simp [buildOurTM, auxK, aOut] at h)]
        | rw [updinl_self]
        | rw [updinl_ne _ _ _ (by decide)]
        | rw [hOut'])
  | inr kq =>
    cases kq with
    | inl kp =>
      simp only [clearAllStacks, buildOurTM, auxK,
        aInp, aOut, aAddr, aY, aY2, aW, aM, aCnt, aN, aRev, aTmp]
      repeat (first
        | rw [haltList_stk_self]
        | rw [haltList_stk_ne _ _ (by intro h; simp [buildOurTM, auxK, aOut] at h)]
        | rw [updinl_right]
        | rw [hP' kp])
    | inr kq =>
      simp only [clearAllStacks, buildOurTM, auxK,
        aInp, aOut, aAddr, aY, aY2, aW, aM, aCnt, aN, aRev, aTmp]
      repeat (first
        | rw [haltList_stk_self]
        | rw [haltList_stk_ne _ _ (by intro h; simp [buildOurTM, auxK, aOut] at h)]
        | rw [updinl_right]
        | rw [hQ' kq])

lemma finish_from_clear0 (res : Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hOut : S (auxK (KP := P.K) (KQ := Q.K) aOut) = [res])
    (hP : ∀ kp : P.K, S (embedKPin kp) = [])
    (hQ : ∀ kq : Q.K, S (embedKQ kq) = []) :
    ∃ cF m,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phClear0), var := s, stk := S } (some cF) m ∧
      m ≤ auxSum (P := P) (Q := Q) S + 11 ∧
      cF = haltList (buildOurTM P Q pinIn pinOut dIn dOut) [res] := by
  rcases evals_clear_all (P := P) (Q := Q) pinIn pinOut dIn dOut s S with ⟨m, hEv, hm⟩
  have hstep := step_haltFinal (P := P) (Q := Q) pinIn pinOut dIn dOut
    { s with flag := true } (clearAllStacks (P := P) (Q := Q) S)
  have hEv2 := evalsTrans hEv (evalsStep hstep)
  have hEq : ({ l := none, var := initialOurState P Q,
                stk := clearAllStacks (P := P) (Q := Q) S } :
      TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) =
      haltList (buildOurTM P Q pinIn pinOut dIn dOut) [res] := by
    simp only [haltList]
    congr
    exact final_stacks_eq (P := P) (Q := Q) pinIn pinOut dIn dOut res S hOut hP hQ
  refine ⟨_, m + 1, ?_, by omega, hEq⟩
  simpa [hEq] using hEv2

lemma finish_from_output_step (phase : Phase) (res : Bool)
    (s s' : OurState P.σ Q.σ)
    (S S' : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hstep : (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phase), var := s, stk := S } =
      some { l := some (lp phClear0), var := s', stk := S' })
    (hOut : S' (auxK (KP := P.K) (KQ := Q.K) aOut) = [res])
    (hP : ∀ kp : P.K, S' (embedKPin kp) = [])
    (hQ : ∀ kq : Q.K, S' (embedKQ kq) = []) :
    ∃ m : ℕ,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phase), var := s, stk := S }
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut) [res])) m ∧
      m ≤ 10 * (auxSum (P := P) (Q := Q) S' + 1) + 2 := by
  rcases finish_from_clear0 (P := P) (Q := Q) pinIn pinOut dIn dOut res s' S'
      hOut hP hQ with ⟨cF, m, hEv, hm, hEq⟩
  have hcomp := evalsTrans (evalsStep hstep) hEv
  rw [hEq] at hcomp
  refine ⟨m + 1, ?_, by omega⟩
  simpa [Nat.add_comm] using hcomp

lemma bitEncode_append (l1 l2 : List Bool) :
    bitEncode (l1 ++ l2) = bitEncode l1 ++ bitEncode l2 := by
  rw [bitEncode_list_eq, bitEncode_list_eq, bitEncode_list_eq]
  simp [List.flatMap_append]

lemma bitEncode_single (b : Bool) :
    bitEncode [b] = [true, b, false] := rfl

lemma evals_buildW (l : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hW : S (auxK (KP := P.K) (KQ := Q.K) aW) = l) :
    ∃ c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildW), var := s, stk := S } (some c) (l.length + 1) ∧
      c.l = some (lp phPushDelim) ∧
      c.var = { s with flag := true, sym := lastBit s.sym l } ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aW) = [] ∧
      c.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
        List.map dIn.invFun (bitEncode l.reverse) ++
          S (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) ∧
      (∀ a : AuxK, a ≠ aW →
        c.stk (auxK (KP := P.K) (KQ := Q.K) a) =
          S (auxK (KP := P.K) (KQ := Q.K) a)) ∧
      (∀ k : Q.K, k ≠ Q.k₀ →
        c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
      (∀ kp : P.K,
        c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp)) := by
  induction l generalizing s S with
  | nil =>
    have hstep := step_buildW_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hW
    refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [lastBit]
    · simp [upd_self_aux]
    · simp [upd_aux_embedQ, hW]
    · intro a ha
      simpa [setA] using upd_aux_aux S aW a (Ne.symm ha) []
    · intro k hk
      simp [upd_aux_embedQ]
    · intro kp
      simp [upd_aux_embedP]
  | cons b t ih =>
    have hstep := step_buildW_cons (P := P) (Q := Q) pinIn pinOut dIn dOut s S b t hW
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) t)
        (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀)
        (dIn.invFun true :: dIn.invFun b :: dIn.invFun false ::
          S (embedKQ Q.k₀))
    have hS1W : S1 (auxK (KP := P.K) (KQ := Q.K) aW) = t := by
      simp [S1, upd_aux_embedQ, upd_self_aux]
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildW), var := s, stk := S }
        (some { l := some (lp phBuildW),
                var := { s with flag := false, sym := b }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep
    rcases ih { s with flag := false, sym := b } S1 hS1W with
      ⟨c, hev, hl, hv, hW0, hQ0, hA, hQ, hP⟩
    have hbit : bitEncode (b :: t).reverse =
        bitEncode t.reverse ++ [true, b, false] := by
      rw [List.reverse_cons, bitEncode_append, bitEncode_single]
    have hcomp := evalsTrans he1 hev
    rw [List.length_cons]
    refine ⟨c, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomp,
      hl, ?_, hW0, ?_, ?_, ?_, ?_⟩
    · simpa [lastBit_cons] using hv
    · rw [hQ0]
      have hS1Q : S1 (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
          dIn.invFun true :: dIn.invFun b :: dIn.invFun false ::
            S (embedKQ Q.k₀) := by
        simp [S1, upd_embedQ_self]
      rw [hS1Q, hbit]
      simp [List.map_append, List.append_assoc]
    · intro a ha
      rw [hA a ha]
      have h1 : S1 (auxK (KP := P.K) (KQ := Q.K) a) =
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) t)
            (auxK a) := by
        simp [S1, upd_embedQ_aux]
      rw [h1, upd_aux_aux S aW a (Ne.symm ha) t]
    · intro k hk
      rw [hQ k hk]
      have h1 : S1 (embedKQ (KP := P.K) (KQ := Q.K) k) =
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) t)
            (embedKQ k) := by
        dsimp only [S1]
        rw [upd_embedQ_ne (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) t)
          Q.k₀ k hk _]
      rw [h1, upd_aux_embedQ]
    · intro kp
      rw [hP kp]
      have h1 : S1 (embedKPin (KQ := Q.K) kp) =
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aW) t)
            (embedKPin kp) := by
        simp [S1, upd_embedQ_aux]
      rw [h1, upd_aux_embedP]

lemma evals_buildY (l : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hY : S (auxK (KP := P.K) (KQ := Q.K) aY) = l) :
    ∃ c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildY), var := s, stk := S } (some c) (l.length + 1) ∧
      c.l = some (lp phStartQ) ∧
      c.var = { s with flag := true, sym := lastBit s.sym l } ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aY) = [] ∧
      c.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
        List.map dIn.invFun (codeBlocks l.reverse) ++
          S (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) ∧
      (∀ k : Q.K, k ≠ Q.k₀ →
        c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
      (∀ kp : P.K,
        c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp)) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = S (auxK aAddr) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = S (auxK aM) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = S (auxK aOut) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = S (auxK aCnt) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = S (auxK aTmp) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = S (auxK aRev) := by
  induction l generalizing s S with
  | nil =>
    have hstep := step_buildY_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hY
    refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [codeBlocks, List.flatMap_nil]
    · simp [lastBit]
    · simp [upd_self_aux]
    · simp [upd_aux_embedQ, hY, codeBlocks, List.flatMap_nil]
    · intro k hk; simp [upd_aux_embedQ]
    · intro kp; simp [upd_aux_embedP]
    · simp [upd_aux_aux S aY aAddr (by decide) []]
    · simp [upd_aux_aux S aY aY2 (by decide) []]
    · simp [upd_aux_aux S aY aM (by decide) []]
    · simp [upd_aux_aux S aY aOut (by decide) []]
    · simp [upd_aux_aux S aY aCnt (by decide) []]
    · simp [upd_aux_aux S aY aTmp (by decide) []]
    · simp [upd_aux_aux S aY aRev (by decide) []]
  | cons b t ih =>
    have hstep := step_buildY_cons (P := P) (Q := Q) pinIn pinOut dIn dOut s S b t hY
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) t)
        (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀)
        (dIn.invFun true :: dIn.invFun true :: dIn.invFun true ::
          dIn.invFun b :: dIn.invFun true :: dIn.invFun false ::
            S (embedKQ Q.k₀))
    have hS1Y : S1 (auxK (KP := P.K) (KQ := Q.K) aY) = t := by
      simp [S1, upd_aux_embedQ, upd_self_aux]
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phBuildY), var := s, stk := S }
        (some { l := some (lp phBuildY),
                var := { s with flag := false, sym := b }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep
    rcases ih { s with flag := false, sym := b } S1 hS1Y with
      ⟨c, hev, hl, hv, hY0, hQ0, hQ, hP, hAddr, hY2, hM, hOut, hCnt, hTmp, hRev⟩
    have hcb : codeBlock b = [true, true, true, b, true, false] := rfl
    have hcb_rev : codeBlocks (b :: t).reverse =
        codeBlocks t.reverse ++ [true, true, true, b, true, false] := by
      rw [List.reverse_cons, codeBlocks_append]
      simp [codeBlocks_single, codeBlock, List.append_assoc]
    have hcomp := evalsTrans he1 hev
    rw [List.length_cons]
    refine ⟨c, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomp,
      hl, ?_, hY0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [lastBit_cons] using hv
    · rw [hQ0]
      have hS1Q : S1 (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
          dIn.invFun true :: dIn.invFun true :: dIn.invFun true ::
            dIn.invFun b :: dIn.invFun true :: dIn.invFun false ::
              S (embedKQ Q.k₀) := by
        simp [S1, upd_embedQ_self]
      rw [hS1Q, hcb_rev]
      simp [List.map_append, List.append_assoc, codeBlock]
    · intro k hk
      rw [hQ k hk]
      have h1 : S1 (embedKQ (KP := P.K) (KQ := Q.K) k) =
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) t)
            (embedKQ k) := by
        dsimp only [S1]
        rw [upd_embedQ_ne (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) t)
          Q.k₀ k hk _]
      rw [h1, upd_aux_embedQ]
    · intro kp
      rw [hP kp]
      have h1 : S1 (embedKPin (KQ := Q.K) kp) =
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aY) t)
            (embedKPin kp) := by
        simp [S1, upd_embedQ_aux]
      rw [h1, upd_aux_embedP]
    · rw [hAddr]; dsimp only [S1]; simp
    · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hM]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hOut]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hCnt]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hTmp]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hRev]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])

lemma evals_lenCheck (A B : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hA : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = A)
    (hB : S (auxK (KP := P.K) (KQ := Q.K) aN) = B) :
    (A.length ≤ B.length →
      ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phLenCheck), var := s, stk := S } (some c) (A.length + 1) ∧
        c.l = some (lp phBuildW) ∧
        c.var = { s with flag := true } ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aN) = B.drop A.length ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aW) = S (auxK aW) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aY) = S (auxK aY) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = S (auxK aM) ∧
        (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
        (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp)) ∧
        (∀ a : AuxK, a ≠ aCnt → a ≠ aN →
          c.stk (auxK (KP := P.K) (KQ := Q.K) a) =
            S (auxK (KP := P.K) (KQ := Q.K) a))) ∧
    (B.length < A.length →
      ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phLenCheck), var := s, stk := S } (some c) (B.length + 1) ∧
        c.l = some (lp phOutFalse) ∧
        c.var = { s with flag := true } ∧
        (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
        (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp)) ∧
        (∀ a : AuxK, a ≠ aCnt → a ≠ aN →
          c.stk (auxK (KP := P.K) (KQ := Q.K) a) =
            S (auxK (KP := P.K) (KQ := Q.K) a))) := by
  induction A generalizing s S B with
  | nil =>
    constructor
    · intro _
      have hstep := step_lenCheck_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hA
      refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp [upd_self_aux]
      · simp [hB]
      · simp [upd_aux_aux S aCnt aW (by decide) []]
      · simp [upd_aux_aux S aCnt aY (by decide) []]
      · simp [upd_aux_aux S aCnt aY2 (by decide) []]
      · simp [upd_aux_aux S aCnt aM (by decide) []]
      · intro k; simp [upd_aux_embedQ]
      · intro kp; simp [upd_aux_embedP]
      · intro a h1 h2
        dsimp only
        rw [upd_aux_aux S aCnt a (Ne.symm h1) []]
    · intro hlen; simp at hlen
  | cons x A' ih =>
    constructor
    · intro hlen
      have hBne : B ≠ [] := by intro h; subst h; simp at hlen
      rcases B with _ | ⟨y, B'⟩
      · contradiction
      have hstep := step_lenCheck_step (P := P) (Q := Q) pinIn pinOut dIn dOut
        s S x A' y B' hA hB
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
          (auxK (KP := P.K) (KQ := Q.K) aN) B'
      have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      have hS1B : S1 (auxK (KP := P.K) (KQ := Q.K) aN) = B' := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phLenCheck), var := s, stk := S }
          (some { l := some (lp phLenCheck),
                  var := { s with flag := false }, stk := S1 }) 1 := by
        simpa [S1] using evalsStep hstep
      have hle' : A'.length ≤ B'.length := by simp at hlen; omega
      rcases (ih B' { s with flag := false } S1 hS1A hS1B).1 hle' with
        ⟨c, hev, hl, hv, hA0, hBdrop, hW, hY, hY2, hM, hQ, hP, hFr⟩
      have hcomp := evalsTrans he1 hev
      refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, ?_, hA0, ?_, ?_, ?_, ?_, ?_, hQ, hP, ?_⟩
      · simpa using hv
      · simpa [List.drop_succ_cons] using hBdrop
      · rw [hW]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · rw [hY]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · rw [hM]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · intro a h1 h2
        rw [hFr a h1 h2]
        dsimp only [S1]
        rw [upd_aux_aux (Function.update S (auxK aCnt) A') aN a (Ne.symm h2) B',
            upd_aux_aux S aCnt a (Ne.symm h1) A']
    · intro hlen
      rcases B with _ | ⟨y, B'⟩
      · have hstep := step_lenCheck_fail (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' hA hB
        refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro k; simp [upd_aux_embedQ]
        · intro kp; simp [upd_aux_embedP]
        · intro a h1 h2
          dsimp only
          rw [upd_aux_aux (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
              aN a (Ne.symm h2) [],
            upd_aux_aux S aCnt a (Ne.symm h1) A']
      · have hstep := step_lenCheck_step (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' y B' hA hB
        let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
          Function.update
            (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
            (auxK (KP := P.K) (KQ := Q.K) aN) B'
        have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
          simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        have hS1B : S1 (auxK (KP := P.K) (KQ := Q.K) aN) = B' := by
          simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            { l := some (lp phLenCheck), var := s, stk := S }
            (some { l := some (lp phLenCheck),
                    var := { s with flag := false }, stk := S1 }) 1 := by
          simpa [S1] using evalsStep hstep
        have hlt' : B'.length < A'.length := by simp at hlen; omega
        rcases (ih B' { s with flag := false } S1 hS1A hS1B).2 hlt' with
          ⟨c, hev, hl, hv, hQ, hP, hFr⟩
        have hcomp := evalsTrans he1 hev
        refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, ?_, ?_, ?_, ?_⟩
        · simpa using hv
        · intro k
          rw [hQ k]
          dsimp only [S1]
          simp [upd_aux_embedQ]
        · intro kp
          rw [hP kp]
          dsimp only [S1]
          simp [upd_aux_embedP]
        · intro a h1 h2
          rw [hFr a h1 h2]
          dsimp only [S1]
          rw [upd_aux_aux (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
              aN a (Ne.symm h2) B',
            upd_aux_aux S aCnt a (Ne.symm h1) A']

lemma evals_doubleLoop (A B T : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hA : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = A)
    (hB : S (auxK (KP := P.K) (KQ := Q.K) aM) = B)
    (hT : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = T) :
    (A.length ≤ B.length →
      ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDoubleLoop), var := s, stk := S } (some c) (A.length + 1) ∧
        c.l = some (lp phMoveTmpToCnt) ∧ c.var = { s with flag := true } ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = B.drop A.length ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) =
          List.replicate (2 * A.length) true ++ T ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = S (auxK aRev) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = S (auxK aOut) ∧
        (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
        (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp))) ∧
    (B.length < A.length →
      ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDoubleLoop), var := s, stk := S } (some c) (B.length + 1) ∧
        c.l = some (lp phOutFalse) ∧ c.var = { s with flag := true } ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = S (auxK aRev) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = S (auxK aOut) ∧
        (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
          S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
        (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
          S (embedKPin (KQ := Q.K) kp))) := by
  induction A generalizing s S B T with
  | nil =>
    constructor
    · intro _
      have hstep := step_doubleLoop_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hA
      refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp [upd_self_aux]
      · simp [hB]
      · simp [hT]
      · simp
      · simp
      · simp
      · intro k; simp [upd_aux_embedQ]
      · intro kp; simp [upd_aux_embedP]
    · intro h; simp at h
  | cons x A' ih =>
    constructor
    · intro hlen
      rcases B with _ | ⟨y, B'⟩
      · simp at hlen
      have hstep := step_doubleLoop_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
        s S x A' y B' hA hB
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update
          (Function.update
            (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
            (auxK (KP := P.K) (KQ := Q.K) aM) B')
          (auxK (KP := P.K) (KQ := Q.K) aTmp) (true :: true :: T)
      have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      have hS1B : S1 (auxK (KP := P.K) (KQ := Q.K) aM) = B' := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      have hS1T : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp) = true :: true :: T := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDoubleLoop), var := s, stk := S }
          (some { l := some (lp phDoubleLoop),
                  var := { s with flag := false }, stk := S1 }) 1 := by
        simpa [S1, hT] using evalsStep hstep
      have hle' : A'.length ≤ B'.length := by simp at hlen; omega
      rcases (ih B' (true :: true :: T) { s with flag := false } S1
        hS1A hS1B hS1T).1 hle' with
        ⟨c, hev, hl, hv, hA0, hBdrop, hTend, hRev, hY2, hOut, hQ, hP⟩
      have hcomp := evalsTrans he1 hev
      refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, ?_, hA0, ?_, ?_, ?_, ?_, ?_, hQ, hP⟩
      · simpa using hv
      · simpa [List.drop_succ_cons] using hBdrop
      · rw [hTend]
        simp [Nat.mul_add, List.replicate_add, List.append_assoc]
      · rw [hRev]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      · rw [hOut]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · intro hlen
      rcases B with _ | ⟨y, B'⟩
      · have hstep := step_doubleLoop_fail (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' hA hB
        refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
          repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
        · simp
          repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
        · simp
          repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
        · intro k; simp [upd_aux_embedQ]
        · intro kp; simp [upd_aux_embedP]
      · have hstep := step_doubleLoop_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' y B' hA hB
        let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
          Function.update
            (Function.update
              (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
              (auxK (KP := P.K) (KQ := Q.K) aM) B')
            (auxK (KP := P.K) (KQ := Q.K) aTmp) (true :: true :: T)
        have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
          simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        have hS1B : S1 (auxK (KP := P.K) (KQ := Q.K) aM) = B' := by
          simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        have hS1T : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp) = true :: true :: T := by
          simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            { l := some (lp phDoubleLoop), var := s, stk := S }
            (some { l := some (lp phDoubleLoop),
                    var := { s with flag := false }, stk := S1 }) 1 := by
          simpa [S1, hT] using evalsStep hstep
        have hlt' : B'.length < A'.length := by simp at hlen; omega
        rcases (ih B' (true :: true :: T) { s with flag := false } S1
          hS1A hS1B hS1T).2 hlt' with
          ⟨c, hev, hl, hv, hRev, hY2, hOut, hQ, hP⟩
        have hcomp := evalsTrans he1 hev
        refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using hv
        · rw [hRev]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        · rw [hOut]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
        · intro k; rw [hQ k]; dsimp only [S1]; simp [upd_aux_embedQ]
        · intro kp; rw [hP kp]; dsimp only [S1]; simp [upd_aux_embedP]

lemma evals_moveTmpToCnt (T : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hT : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = T) :
    ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phMoveTmpToCnt), var := s, stk := S } (some c) (T.length + 1) ∧
      c.l = some (lp phRevLoop) ∧
      c.var = { s with flag := true } ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        List.replicate T.length true ++ S (auxK aCnt) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = S (auxK aM) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = S (auxK aRev) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = S (auxK aOut) ∧
      (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
        S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
      (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
        S (embedKPin (KQ := Q.K) kp)) := by
  induction T generalizing s S with
  | nil =>
    have hstep := step_moveTmpToCnt_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hT
    refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [upd_self_aux]
    · simp [hT]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp [upd_aux_aux S aTmp aRev (by decide) []]
    · simp [upd_aux_aux S aTmp aY2 (by decide) []]
    · simp [upd_aux_aux S aTmp aOut (by decide) []]
    · intro k; simp [upd_aux_embedQ]
    · intro kp; simp [upd_aux_embedP]
  | cons x t ih =>
    have hstep := step_moveTmpToCnt_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
      s S x t hT
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) aTmp) t)
        (auxK (KP := P.K) (KQ := Q.K) aCnt)
        (true :: S (auxK aCnt))
    have hS1T : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp) = t := by
      simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phMoveTmpToCnt), var := s, stk := S }
        (some { l := some (lp phMoveTmpToCnt),
                var := { s with flag := false }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep
    rcases ih { s with flag := false } S1 hS1T with
      ⟨c, hev, hl, hv, hT0, hA, hM, hRev, hY2, hOut, hQ, hP⟩
    have hcomp := evalsTrans he1 hev
    refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, ?_, hT0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hv
    · rw [hA]
      have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          true :: S (auxK aCnt) := by
        simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
      rw [hS1A, List.length_cons, List.replicate_succ']
      simp [List.append_assoc]
    · rw [hM]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hRev]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hOut]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · intro k; rw [hQ k]; dsimp only [S1]; simp [upd_aux_embedQ]
    · intro kp; rw [hP kp]; dsimp only [S1]; simp [upd_aux_embedP]

lemma bitValFold_not_sum (l : List Bool) :
    bitValFold 0 l + bitValFold 0 (l.map Bool.not) = 2 ^ l.length - 1 := by
  induction l with
  | nil => simp [bitValFold]
  | cons b t ih =>
    rw [List.length_cons, Nat.pow_succ]
    have h1 := bitValFold_shift (cond b 1 0) t
    have h2 := bitValFold_shift (cond (!b) 1 0) (t.map Bool.not)
    have hb1 : bitValFold 0 (b :: t) = bitValFold (cond b 1 0) t := by
      rw [bitValFold_cons]
      simp
    have hb2 : bitValFold 0 ((b :: t).map Bool.not) =
        bitValFold (cond (!b) 1 0) (t.map Bool.not) := by
      change bitValFold 0 ((!b) :: (t.map Bool.not)) = _
      rw [bitValFold_cons]
      simp
    rw [hb1, hb2, h1, h2]
    have hpow : 0 < 2 ^ t.length := Nat.pow_pos (by decide : 0 < 2)
    cases b <;> simp [cond] at * <;> omega

lemma bitValFold_not_eq (addr : List Bool) :
    bitValFold 0 (addr.map Bool.not) =
      2 ^ addr.length - (bitValFold 0 addr + 1) := by
  have h := bitValFold_not_sum addr
  have hv := bitValFold_lt_two_pow addr
  omega

lemma drop_replicate_true (n k : ℕ) (h : k ≤ n) :
    (List.replicate n true).drop k = List.replicate (n - k) true := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ, List.drop_succ_cons]
      rw [ih k (by omega)]
      have hcalc : n + 1 - (k + 1) = n - k := by omega
      rw [hcalc]

lemma drop_reverse_head (y : List Bool) (t : ℕ) (ht : t < y.length) :
    ∃ b rest, y.reverse.drop t = b :: rest ∧
      b = y[y.length - 1 - t]'(by omega) := by
  cases hd : y.reverse.drop t with
  | nil =>
    have hle : y.reverse.length ≤ t := List.drop_eq_nil_iff.mp hd
    simp at hle
    omega
  | cons b rest =>
    refine ⟨b, rest, rfl, ?_⟩
    have hb : (b :: rest)[0]? = some b := rfl
    rw [← hd, List.getElem?_drop] at hb
    simp only [Nat.add_zero] at hb
    have hrev := List.getElem?_reverse (l := y) (i := t) (by omega)
    rw [hrev] at hb
    have hidx : y.length - 1 - t < y.length := by omega
    rw [List.getElem?_eq_getElem hidx] at hb
    exact Option.some.inj hb.symm

lemma evals_collectRev_aux (L R : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hAddr : S (auxK (KP := P.K) (KQ := Q.K) aAddr) = L)
    (hRev : S (auxK (KP := P.K) (KQ := Q.K) aRev) = R) :
    ∃ c, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCollectRev), var := s, stk := S } (some c) (L.length + 1) ∧
      c.l = some (lp phRevLoop) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = [] ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = L.reverse.map Bool.not ++ R ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = S (auxK aY2) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = S (auxK aM) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = S (auxK aOut) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = S (auxK aCnt) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = S (auxK aTmp) ∧
      (∀ k : Q.K, c.stk (embedKQ (KP := P.K) (KQ := Q.K) k) =
        S (embedKQ (KP := P.K) (KQ := Q.K) k)) ∧
      (∀ kp : P.K, c.stk (embedKPin (KQ := Q.K) kp) =
        S (embedKPin (KQ := Q.K) kp)) := by
  induction L generalizing s S R with
  | nil =>
    have hstep := step_collectRev_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hAddr
    refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [upd_self_aux]
    · simp [hRev]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp
      repeat first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)]
    · simp [upd_aux_embedQ]
    · simp [upd_aux_embedP]
  | cons b t ih =>
    have hstep := step_collectRev_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
      s S b t hAddr
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) aAddr) t)
        (auxK (KP := P.K) (KQ := Q.K) aRev)
        ((!b) :: S (auxK aRev))
    have hS1Addr : S1 (auxK (KP := P.K) (KQ := Q.K) aAddr) = t := by
      simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    have hS1Rev : S1 (auxK (KP := P.K) (KQ := Q.K) aRev) = [!b] ++ R := by
      simp [S1, hRev] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCollectRev), var := s, stk := S }
        (some { l := some (lp phCollectRev),
                var := { s with flag := false, sym := b }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep
    rcases ih ([!b] ++ R) { s with flag := false, sym := b } S1 hS1Addr hS1Rev with
      ⟨c, hev, hl, hA0, hRev0, hY2, hM, hOut, hCnt0, hTmp0, hQ, hP⟩
    have hmap : t.reverse.map Bool.not ++ ([!b] ++ R) =
        (b :: t).reverse.map Bool.not ++ R := by
      rw [List.reverse_cons, List.map_append]
      simp [List.append_assoc]
    have hcomp := evalsTrans he1 hev
    rw [List.length_cons]
    refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, hA0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRev0, hmap]
    · rw [hY2]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hM]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hOut]; simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hCnt0]
      simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · rw [hTmp0]
      simp [S1] <;> repeat (first | rw [upd_const_self] | rw [upd_const_ne _ (by decide)])
    · intro k; rw [hQ k]; simp [S1, upd_aux_embedQ]
    · intro kp; rw [hP kp]; simp [S1, upd_aux_embedP]

def TableInv (y : List Bool) {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : Prop :=
  S (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse ∧
  S (auxK (KP := P.K) (KQ := Q.K) aOut) = [] ∧
  (∀ kq : Q.K, S (embedKQ (KP := P.K) (KQ := Q.K) kq) = []) ∧
  (∀ kp : P.K, S (embedKPin (KQ := Q.K) kp) = [])

lemma setA_read_ne {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a b : AuxK) (h : a ≠ b) (v : List Bool) :
    setA (P := P) (Q := Q) S a v (auxK b) = S (auxK b) :=
  upd_aux_aux S a b h v

@[simp] lemma setA_read_self {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) :
    setA (P := P) (Q := Q) S a v (auxK a) = v := by
  simp [setA, upd_self_aux]

@[simp] lemma setA_read_embedQ {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) (k : Q.K) :
    setA (P := P) (Q := Q) S a v (embedKQ k) = S (embedKQ k) := by
  simp [setA, upd_aux_embedQ]

@[simp] lemma setA_read_embedP {P Q : FinTM2} (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (a : AuxK) (v : List Bool) (k : P.K) :
    setA (P := P) (Q := Q) S a v (embedKPin k) = S (embedKPin k) := by
  simp [setA, upd_aux_embedP]

lemma evals_double_move_ok (y : List Bool) (A B T : List Bool)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hA : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = A)
    (hB : S (auxK (KP := P.K) (KQ := Q.K) aM) = B)
    (hT : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = T)
    (hinv : TableInv y S) (hle : A.length ≤ B.length) :
    ∃ c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDoubleLoop), var := s, stk := S } (some c)
        (A.length + 1 + ((List.replicate (2 * A.length) true ++ T).length + 1)) ∧
      c.l = some (lp phRevLoop) ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        List.replicate (2 * A.length + T.length) true ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aM) = B.drop A.length ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] ∧
      c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) =
        S (auxK (KP := P.K) (KQ := Q.K) aRev) ∧
      TableInv y c.stk := by
  rcases (evals_doubleLoop (P := P) (Q := Q) pinIn pinOut dIn dOut
    A B T s S hA hB hT).1 hle with
    ⟨c3, hev3, hl3, hv3, hA3, hM3, hT3, hRev3, hY3, hOut3, hQ3, hP3⟩
  have hc3inv : TableInv y c3.stk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hY3, hinv.1]
    · rw [hOut3, hinv.2.1]
    · intro kq; rw [hQ3 kq, hinv.2.2.1 kq]
    · intro kp; rw [hP3 kp, hinv.2.2.2 kp]
  have hc3T : c3.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) =
      List.replicate (2 * A.length) true ++ T := hT3
  rcases evals_moveTmpToCnt (P := P) (Q := Q) pinIn pinOut dIn dOut
    (List.replicate (2 * A.length) true ++ T) c3.var c3.stk hc3T with
    ⟨c4, hev4, hl4, hv4, hT4, hA4, hM4, hRev4, hY4, hOut4, hQ4, hP4⟩
  have hstart : c3 = { l := some (lp phMoveTmpToCnt), var := c3.var, stk := c3.stk } := by
    rcases c3 with ⟨l0, v0, s0⟩
    simp only at hl3
    rw [hl3]
  have hev4' := hev4
  rw [← hstart] at hev4'
  have hcomp := evalsTrans hev3 hev4'
  have hrev : c3.stk (auxK (KP := P.K) (KQ := Q.K) aRev) =
      S (auxK (KP := P.K) (KQ := Q.K) aRev) := hRev3
  refine ⟨c4, ?_, hl4, ?_, ?_, hT4, ?_, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp
  · rw [hA4]
    have hlen : (List.replicate (2 * A.length) true ++ T).length =
        2 * A.length + T.length := by simp
    rw [hlen, hA3]
    congr 1
    rw [List.replicate_add]
    simp
  · rw [hM4, hM3]
  · rw [hRev4, hrev]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hY4, hc3inv.1]
    · rw [hOut4, hc3inv.2.1]
    · intro kq; rw [hQ4 kq, hc3inv.2.2.1 kq]
    · intro kp; rw [hP4 kp, hc3inv.2.2.2 kp]

lemma evals_revLoop_one (b : Bool) (rest : List Bool) (y : List Bool)
    (L M : ℕ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hLM : L + M = y.length)
    (hRev : S (auxK (KP := P.K) (KQ := Q.K) aRev) = b :: rest)
    (hCnt : S (auxK (KP := P.K) (KQ := Q.K) aCnt) =
      List.replicate L true)
    (hM : S (auxK (KP := P.K) (KQ := Q.K) aM) = List.replicate M true)
    (hTmp : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = [])
    (hinv : TableInv y S) :
    (2 * L + cond b 1 0 ≤ y.length →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } (some c) m ∧
        m ≤ 10 * (y.length + 2) ∧
        c.l = some (lp phRevLoop) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = rest ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate (2 * L + cond b 1 0) true ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate (y.length - (2 * L + cond b 1 0)) true ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] ∧
        TableInv y c.stk) ∧
    (y.length < 2 * L + cond b 1 0 →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } (some c) m ∧
        m ≤ 10 * (y.length + 2) ∧
        c.l = some (lp phOutFalse) ∧ TableInv y c.stk) := by
  cases b with
  | true =>
    constructor
    · intro hle
      have hL' : 2 * L + 1 ≤ y.length := by simpa [cond] using hle
      have hMsucc : M = (M - 1) + 1 := by omega
      let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phBitOne), var := { s with flag := false, sym := true },
          stk := setA S aRev rest }
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phRevLoop), var := s, stk := S } (some c1) 1 := by
        apply evalsStep
        simpa [c1] using step_revLoop_true (P := P) (Q := Q) pinIn pinOut dIn dOut s S rest hRev
      have hc1M : c1.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          true :: List.replicate (M - 1) true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aM (by decide) rest, hM]
        calc List.replicate M true = List.replicate ((M - 1) + 1) true :=
              congrArg (fun n => List.replicate n true) hMsucc
          _ = true :: List.replicate (M - 1) true := by rw [List.replicate_succ]
      let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phDoubleLoop),
          var := { c1.var with flag := false },
          stk := setA (setA c1.stk aM (List.replicate (M - 1) true))
            aTmp (true :: c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp)) }
      have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c1 (some c2) 1 := by
        apply evalsStep
        simpa [c2] using step_bitOne_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
          c1.var c1.stk true (List.replicate (M - 1) true) hc1M
      have hc1A : c1.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate L true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aCnt (by decide) rest, hCnt]
      have hc1T : c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aTmp (by decide) rest, hTmp]
      have hc1Inv : TableInv y c1.stk := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [c1]; rw [setA_read_ne S aRev aY2 (by decide) rest]; exact hinv.1
        · dsimp only [c1]; rw [setA_read_ne S aRev aOut (by decide) rest]; exact hinv.2.1
        · intro kq
          dsimp only [c1]
          rw [setA_read_embedQ S aRev rest kq]
          exact hinv.2.2.1 kq
        · intro kp
          dsimp only [c1]
          rw [setA_read_embedP S aRev rest kp]
          exact hinv.2.2.2 kp
      have hc2A : c2.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate L true := by
        dsimp only [c2]
        rw [setA_read_ne (setA c1.stk aM _) aTmp aCnt (by decide) _]
        rw [setA_read_ne c1.stk aM aCnt (by decide) _]
        exact hc1A
      have hc2M : c2.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate (M - 1) true := by
        dsimp only [c2]
        rw [setA_read_ne (setA c1.stk aM _) aTmp aM (by decide) _]
        exact setA_read_self c1.stk aM _
      have hc2T : c2.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [true] := by
        dsimp only [c2]
        rw [setA_read_self, hc1T]
      have hc2Inv : TableInv y c2.stk := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [c2]
          rw [setA_read_ne (setA c1.stk aM _) aTmp aY2 (by decide) _]
          rw [setA_read_ne c1.stk aM aY2 (by decide) _]
          exact hc1Inv.1
        · dsimp only [c2]
          rw [setA_read_ne (setA c1.stk aM _) aTmp aOut (by decide) _]
          rw [setA_read_ne c1.stk aM aOut (by decide) _]
          exact hc1Inv.2.1
        · intro kq
          dsimp only [c2]
          rw [setA_read_embedQ (setA c1.stk aM _) aTmp _ kq]
          rw [setA_read_embedQ c1.stk aM _ kq]
          exact hc1Inv.2.2.1 kq
        · intro kp
          dsimp only [c2]
          rw [setA_read_embedP (setA c1.stk aM _) aTmp _ kp]
          rw [setA_read_embedP c1.stk aM _ kp]
          exact hc1Inv.2.2.2 kp
      have hle2 : L ≤ M - 1 := by omega
      rcases evals_double_move_ok (P := P) (Q := Q) pinIn pinOut dIn dOut y
        (List.replicate L true) (List.replicate (M - 1) true) [true]
        c2.var c2.stk hc2A hc2M hc2T hc2Inv (by simpa using hle2) with
        ⟨c4, hev, hl4, hA4, hM4, hT4, hRev4, hInv4⟩
      have hcomp := evalsTrans he1 (evalsTrans he2 hev)
      have hcomp' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phRevLoop), var := s, stk := S } (some c4) (3 * L + 5) := by
        refine evalsMono hcomp ?_
        simp [List.length_append, List.length_replicate]
        omega
      refine ⟨c4, 3 * L + 5, hcomp', ?_, hl4, ?_, ?_, ?_, hT4, hInv4⟩
      · omega
      · rw [hRev4]
        dsimp only [c2]
        rw [setA_read_ne (setA c1.stk aM _) aTmp aRev (by decide) _]
        rw [setA_read_ne c1.stk aM aRev (by decide) _]
        dsimp only [c1]
        exact setA_read_self S aRev rest
      · simpa [cond] using hA4
      · rw [hM4]
        simp only [List.length_replicate]
        rw [drop_replicate_true (M - 1) L hle2]
        congr 1
        change M - 1 - L = y.length - (2 * L + 1)
        omega
    · intro hgt
      have hMlt : M = 0 ∨ 0 < M := by omega
      rcases hMlt with hM0 | hMpos'
      · subst M
        let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phBitOne), var := { s with flag := false, sym := true },
            stk := setA S aRev rest }
        have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            { l := some (lp phRevLoop), var := s, stk := S } (some c1) 1 := by
          apply evalsStep
          simpa [c1] using step_revLoop_true (P := P) (Q := Q) pinIn pinOut dIn dOut s S rest hRev
        have hc1M : c1.stk (auxK (KP := P.K) (KQ := Q.K) aM) = [] := by
          dsimp only [c1]
          rw [setA_read_ne S aRev aM (by decide) rest, hM]
          simp
        have hc1Inv : TableInv y c1.stk := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [c1]; rw [setA_read_ne S aRev aY2 (by decide) rest]; exact hinv.1
          · dsimp only [c1]; rw [setA_read_ne S aRev aOut (by decide) rest]; exact hinv.2.1
          · intro kq
            dsimp only [c1]
            rw [setA_read_embedQ S aRev rest kq]
            exact hinv.2.2.1 kq
          · intro kp
            dsimp only [c1]
            rw [setA_read_embedP S aRev rest kp]
            exact hinv.2.2.2 kp
        let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phOutFalse), var := { c1.var with flag := true },
            stk := setA c1.stk aM [] }
        have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) 1 := by
          apply evalsStep
          simpa [c2] using step_bitOne_nil (P := P) (Q := Q) pinIn pinOut dIn dOut
            c1.var c1.stk hc1M
        have hc2Inv : TableInv y c2.stk := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [c2]; rw [setA_read_ne c1.stk aM aY2 (by decide) _]; exact hc1Inv.1
          · dsimp only [c2]; rw [setA_read_ne c1.stk aM aOut (by decide) _]; exact hc1Inv.2.1
          · intro kq
            dsimp only [c2]
            rw [setA_read_embedQ c1.stk aM _ kq]
            exact hc1Inv.2.2.1 kq
          · intro kp
            dsimp only [c2]
            rw [setA_read_embedP c1.stk aM _ kp]
            exact hc1Inv.2.2.2 kp
        have hcomp := evalsTrans he1 he2
        refine ⟨c2, 2, ?_, ?_, ?_, hc2Inv⟩
        · simpa using hcomp
        · omega
        · simp [c2]
      · have hMsucc : M = (M - 1) + 1 := by omega
        let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phBitOne), var := { s with flag := false, sym := true },
            stk := setA S aRev rest }
        have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            { l := some (lp phRevLoop), var := s, stk := S } (some c1) 1 := by
          apply evalsStep
          simpa [c1] using step_revLoop_true (P := P) (Q := Q) pinIn pinOut dIn dOut s S rest hRev
        have hc1M : c1.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
            true :: List.replicate (M - 1) true := by
          dsimp only [c1]
          rw [setA_read_ne S aRev aM (by decide) rest, hM]
          calc List.replicate M true = List.replicate ((M - 1) + 1) true :=
                congrArg (fun n => List.replicate n true) hMsucc
            _ = true :: List.replicate (M - 1) true := by rw [List.replicate_succ]
        let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phDoubleLoop),
            var := { c1.var with flag := false },
            stk := setA (setA c1.stk aM (List.replicate (M - 1) true))
              aTmp (true :: c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp)) }
        have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) 1 := by
          apply evalsStep
          simpa [c2] using step_bitOne_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
            c1.var c1.stk true (List.replicate (M - 1) true) hc1M
        have hc1A : c1.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
            List.replicate L true := by
          dsimp only [c1]
          rw [setA_read_ne S aRev aCnt (by decide) rest, hCnt]
        have hc1T : c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
          dsimp only [c1]
          rw [setA_read_ne S aRev aTmp (by decide) rest, hTmp]
        have hc1Inv : TableInv y c1.stk := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [c1]; rw [setA_read_ne S aRev aY2 (by decide) rest]; exact hinv.1
          · dsimp only [c1]; rw [setA_read_ne S aRev aOut (by decide) rest]; exact hinv.2.1
          · intro kq
            dsimp only [c1]
            rw [setA_read_embedQ S aRev rest kq]
            exact hinv.2.2.1 kq
          · intro kp
            dsimp only [c1]
            rw [setA_read_embedP S aRev rest kp]
            exact hinv.2.2.2 kp
        have hc2A : c2.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
            List.replicate L true := by
          dsimp only [c2]
          rw [setA_read_ne (setA c1.stk aM _) aTmp aCnt (by decide) _]
          rw [setA_read_ne c1.stk aM aCnt (by decide) _]
          exact hc1A
        have hc2M : c2.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
            List.replicate (M - 1) true := by
          dsimp only [c2]
          rw [setA_read_ne (setA c1.stk aM _) aTmp aM (by decide) _]
          exact setA_read_self c1.stk aM _
        have hc2T : c2.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [true] := by
          dsimp only [c2]
          rw [setA_read_self, hc1T]
        have hc2Inv : TableInv y c2.stk := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [c2]
            rw [setA_read_ne (setA c1.stk aM _) aTmp aY2 (by decide) _]
            rw [setA_read_ne c1.stk aM aY2 (by decide) _]
            exact hc1Inv.1
          · dsimp only [c2]
            rw [setA_read_ne (setA c1.stk aM _) aTmp aOut (by decide) _]
            rw [setA_read_ne c1.stk aM aOut (by decide) _]
            exact hc1Inv.2.1
          · intro kq
            dsimp only [c2]
            rw [setA_read_embedQ (setA c1.stk aM _) aTmp _ kq]
            rw [setA_read_embedQ c1.stk aM _ kq]
            exact hc1Inv.2.2.1 kq
          · intro kp
            dsimp only [c2]
            rw [setA_read_embedP (setA c1.stk aM _) aTmp _ kp]
            rw [setA_read_embedP c1.stk aM _ kp]
            exact hc1Inv.2.2.2 kp
        have hgt' : y.length < 2 * L + 1 := by simpa [cond] using hgt
        have hMlt : M - 1 < L := by omega
        have hlt : (List.replicate (M - 1) true).length <
            (List.replicate L true).length := by simp; omega
        rcases (evals_doubleLoop (P := P) (Q := Q) pinIn pinOut dIn dOut
          (List.replicate L true) (List.replicate (M - 1) true) [true]
          c2.var c2.stk hc2A hc2M hc2T).2 hlt with
          ⟨c3, hev3, hl3, hv3, hRev3, hY3, hOut3, hQ3, hP3⟩
        have hc3Inv : TableInv y c3.stk := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hY3, hc2Inv.1]
          · rw [hOut3, hc2Inv.2.1]
          · intro kq; rw [hQ3 kq, hc2Inv.2.2.1 kq]
          · intro kp; rw [hP3 kp, hc2Inv.2.2.2 kp]
        have hcomp := evalsTrans he1 (evalsTrans he2 hev3)
        have htot : 1 + (1 + ((List.replicate (M - 1) true).length + 1)) ≤ 3 * L + 5 := by
          simp only [List.length_replicate]
          omega
        have hcomp' := evalsMono hcomp htot
        refine ⟨c3, 3 * L + 5, ?_, ?_, hl3, hc3Inv⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp'
        · omega
  | false =>
    constructor
    · intro hle
      have hL' : 2 * L ≤ y.length := by simpa [cond] using hle
      let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phBitZero), var := { s with flag := false, sym := false },
          stk := setA S aRev rest }
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phRevLoop), var := s, stk := S } (some c1) 1 := by
        apply evalsStep
        simpa [c1] using step_revLoop_false (P := P) (Q := Q) pinIn pinOut dIn dOut s S rest hRev
      have hc1A : c1.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate L true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aCnt (by decide) rest, hCnt]
      have hc1M : c1.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate M true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aM (by decide) rest, hM]
      have hc1T : c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aTmp (by decide) rest, hTmp]
      have hc1Inv : TableInv y c1.stk := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [c1]; rw [setA_read_ne S aRev aY2 (by decide) rest]; exact hinv.1
        · dsimp only [c1]; rw [setA_read_ne S aRev aOut (by decide) rest]; exact hinv.2.1
        · intro kq
          dsimp only [c1]
          rw [setA_read_embedQ S aRev rest kq]
          exact hinv.2.2.1 kq
        · intro kp
          dsimp only [c1]
          rw [setA_read_embedP S aRev rest kp]
          exact hinv.2.2.2 kp
      let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phDoubleLoop), var := c1.var, stk := c1.stk }
      have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) 1 := by
        apply evalsStep
        simpa [c2] using step_bitZero (P := P) (Q := Q) pinIn pinOut dIn dOut c1.var c1.stk
      have hc2A : c2.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate L true := hc1A
      have hc2M : c2.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate M true := hc1M
      have hc2T : c2.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := hc1T
      have hc2Inv : TableInv y c2.stk := hc1Inv
      have hle2 : L ≤ M := by omega
      rcases evals_double_move_ok (P := P) (Q := Q) pinIn pinOut dIn dOut y
        (List.replicate L true) (List.replicate M true) []
        c2.var c2.stk hc2A hc2M hc2T hc2Inv (by simpa using hle2) with
        ⟨c4, hev, hl4, hA4, hM4, hT4, hRev4, hInv4⟩
      have hcomp := evalsTrans he1 (evalsTrans he2 hev)
      have hcomp' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phRevLoop), var := s, stk := S } (some c4) (3 * L + 5) := by
        refine evalsMono hcomp ?_
        simp [List.length_append, List.length_replicate]
        omega
      refine ⟨c4, 3 * L + 5, hcomp', ?_, hl4, ?_, ?_, ?_, hT4, hInv4⟩
      · omega
      · rw [hRev4]
        dsimp only [c2, c1]
        exact setA_read_self S aRev rest
      · simpa [cond] using hA4
      · rw [hM4]
        simp only [List.length_replicate]
        rw [drop_replicate_true M L hle2]
        congr 1
        change M - L = y.length - (2 * L + 0)
        omega
    · intro hgt
      have hL' : y.length < 2 * L := by simpa [cond] using hgt
      let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phBitZero), var := { s with flag := false, sym := false },
          stk := setA S aRev rest }
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phRevLoop), var := s, stk := S } (some c1) 1 := by
        apply evalsStep
        simpa [c1] using step_revLoop_false (P := P) (Q := Q) pinIn pinOut dIn dOut s S rest hRev
      have hc1A : c1.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate L true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aCnt (by decide) rest, hCnt]
      have hc1M : c1.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate M true := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aM (by decide) rest, hM]
      have hc1T : c1.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        dsimp only [c1]
        rw [setA_read_ne S aRev aTmp (by decide) rest, hTmp]
      have hc1Inv : TableInv y c1.stk := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [c1]; rw [setA_read_ne S aRev aY2 (by decide) rest]; exact hinv.1
        · dsimp only [c1]; rw [setA_read_ne S aRev aOut (by decide) rest]; exact hinv.2.1
        · intro kq
          dsimp only [c1]
          rw [setA_read_embedQ S aRev rest kq]
          exact hinv.2.2.1 kq
        · intro kp
          dsimp only [c1]
          rw [setA_read_embedP S aRev rest kp]
          exact hinv.2.2.2 kp
      let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phDoubleLoop), var := c1.var, stk := c1.stk }
      have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) 1 := by
        apply evalsStep
        simpa [c2] using step_bitZero (P := P) (Q := Q) pinIn pinOut dIn dOut c1.var c1.stk
      have hlt : (List.replicate M true).length <
          (List.replicate L true).length := by simp; omega
      rcases (evals_doubleLoop (P := P) (Q := Q) pinIn pinOut dIn dOut
        (List.replicate L true) (List.replicate M true) []
        c2.var c2.stk hc1A hc1M hc1T).2 hlt with
        ⟨c3, hev3, hl3, hv3, hRev3, hY3, hOut3, hQ3, hP3⟩
      have hc3Inv : TableInv y c3.stk := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hY3, hc1Inv.1]
        · rw [hOut3, hc1Inv.2.1]
        · intro kq; rw [hQ3 kq, hc1Inv.2.2.1 kq]
        · intro kp; rw [hP3 kp, hc1Inv.2.2.2 kp]
      have hcomp := evalsTrans he1 (evalsTrans he2 hev3)
      have hL'' : 2 * L > y.length := by simpa [cond] using hgt
      have hMlt : M < L := by omega
      have htot : 1 + (1 + ((List.replicate M true).length + 1)) ≤ 3 * L + 5 := by
        simp only [List.length_replicate]
        omega
      have hcomp' := evalsMono hcomp htot
      refine ⟨c3, 3 * L + 5, ?_, ?_, hl3, hc3Inv⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp'
      · omega


lemma tableInv_out {y : List Bool} {P Q : FinTM2}
    {S : ∀ k, List (OurΓ P.Γ Q.Γ k)} (h : TableInv y S) : OutInv S :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

lemma evalsIn_congr_start {α : Type} {f : α → Option α} {a a' : α} {b : Option α} {m : ℕ}
    (h : a = a') (he : EvalsIn f a' b m) : EvalsIn f a b m := by
  rw [h]; exact he

lemma evals_dropLoop (A C : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hA : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = A)
    (hC : S (auxK (KP := P.K) (KQ := Q.K) aY2) = C)
    (hinv : OutInv S) :
    (A.length ≤ C.length →
      ∃ c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ),
        EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDropLoop), var := s, stk := S } (some c) (A.length + 1) ∧
        c.l = some (lp phReadYBit) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = C.drop A.length ∧
        OutInv c.stk) ∧
    (C.length < A.length →
      ∃ c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ),
        EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDropLoop), var := s, stk := S } (some c) (C.length + 1) ∧
        c.l = some (lp phOutFalse) ∧ OutInv c.stk) := by
  induction A generalizing s S C with
  | nil =>
    constructor
    · intro _
      have hstep := step_dropLoop_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hA
      refine ⟨_, evalsStep hstep, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [upd_self_aux]
      · simp [hC]
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only
          rw [upd_aux_aux S aCnt aOut (by decide) []]; exact hinv.1
        · intro kq; dsimp only; rw [upd_aux_embedQ]; exact hinv.2.1 kq
        · intro kp; dsimp only; rw [upd_aux_embedP]; exact hinv.2.2 kp
    · intro h; simp at h
  | cons x A' ih =>
    constructor
    · intro hlen
      rcases C with _ | ⟨y0, C'⟩
      · simp at hlen
      have hstep := step_dropLoop_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
        s S x A' y0 C' hA hC
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update
          (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
          (auxK (KP := P.K) (KQ := Q.K) aY2) C'
      have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
        dsimp only [S1]
        rw [upd_aux_aux (Function.update S (auxK aCnt) A') aY2 aCnt (by decide) C',
            upd_self_aux]
      have hS1C : S1 (auxK (KP := P.K) (KQ := Q.K) aY2) = C' := by
        dsimp only [S1]
        rw [upd_self_aux]
      have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phDropLoop), var := s, stk := S }
          (some { l := some (lp phDropLoop),
                  var := { s with flag := false }, stk := S1 }) 1 := by
        simpa [S1] using evalsStep hstep
      have hinv1 : OutInv S1 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [S1]
          rw [upd_aux_aux (Function.update S (auxK aCnt) A') aY2 aOut (by decide) C',
              upd_aux_aux S aCnt aOut (by decide) A']
          exact hinv.1
        · intro kq
          dsimp only [S1]
          rw [upd_aux_embedQ, upd_aux_embedQ]
          exact hinv.2.1 kq
        · intro kp
          dsimp only [S1]
          rw [upd_aux_embedP, upd_aux_embedP]
          exact hinv.2.2 kp
      have hle' : A'.length ≤ C'.length := by simp at hlen; omega
      rcases (ih C' { s with flag := false } S1 hS1A hS1C hinv1).1 hle' with
        ⟨c, hev, hl, hA0, hCdrop, hcinv⟩
      have hcomp := evalsTrans he1 hev
      refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, hA0, ?_, hcinv⟩
      simp only [List.length_cons, List.drop_succ_cons]
      exact hCdrop
    · intro hlen
      rcases C with _ | ⟨y0, C'⟩
      · have hstep := step_dropLoop_fail (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' hA hC
        refine ⟨_, evalsStep hstep, ?_, ?_⟩
        · simp
        · refine ⟨?_, ?_, ?_⟩
          · dsimp only
            rw [upd_aux_aux (Function.update S (auxK aCnt) A') aY2 aOut (by decide) [],
                upd_aux_aux S aCnt aOut (by decide) A']
            exact hinv.1
          · intro kq
            dsimp only
            rw [upd_aux_embedQ, upd_aux_embedQ]
            exact hinv.2.1 kq
          · intro kp
            dsimp only
            rw [upd_aux_embedP, upd_aux_embedP]
            exact hinv.2.2 kp
      · have hstep := step_dropLoop_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
          s S x A' y0 C' hA hC
        let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
          Function.update
            (Function.update S (auxK (KP := P.K) (KQ := Q.K) aCnt) A')
            (auxK (KP := P.K) (KQ := Q.K) aY2) C'
        have hS1A : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A' := by
          dsimp only [S1]
          rw [upd_aux_aux (Function.update S (auxK aCnt) A') aY2 aCnt (by decide) C',
              upd_self_aux]
        have hS1C : S1 (auxK (KP := P.K) (KQ := Q.K) aY2) = C' := by
          dsimp only [S1]
          rw [upd_self_aux]
        have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            { l := some (lp phDropLoop), var := s, stk := S }
            (some { l := some (lp phDropLoop),
                    var := { s with flag := false }, stk := S1 }) 1 := by
          simpa [S1] using evalsStep hstep
        have hinv1 : OutInv S1 := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [S1]
            rw [upd_aux_aux (Function.update S (auxK aCnt) A') aY2 aOut (by decide) C',
                upd_aux_aux S aCnt aOut (by decide) A']
            exact hinv.1
          · intro kq
            dsimp only [S1]
            rw [upd_aux_embedQ, upd_aux_embedQ]
            exact hinv.2.1 kq
          · intro kp
            dsimp only [S1]
            rw [upd_aux_embedP, upd_aux_embedP]
            exact hinv.2.2 kp
        have hlt' : C'.length < A'.length := by simp at hlen; omega
        rcases (ih C' { s with flag := false } S1 hS1A hS1C hinv1).2 hlt' with
          ⟨c, hev, hl, hout⟩
        have hcomp := evalsTrans he1 hev
        refine ⟨c, by simpa [Nat.add_comm] using hcomp, hl, hout⟩

lemma evals_finish_false (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (hinv : OutInv S) :
    ∃ m : ℕ,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutFalse), var := s, stk := S }
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut) [false])) m ∧
      m ≤ 10 * (auxSum (P := P) (Q := Q) S + 1) + 2 := by
  have hstep := step_outFalse (P := P) (Q := Q) pinIn pinOut dIn dOut s S
  let S' : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) (false :: S (auxK aOut))
  have hOut : S' (auxK (KP := P.K) (KQ := Q.K) aOut) = [false] := by
    dsimp only [S']; rw [upd_self_aux, hinv.1]
  have hP : ∀ kp : P.K, S' (embedKPin kp) = [] := by
    intro kp; dsimp only [S']; rw [upd_aux_embedP]; exact hinv.2.2 kp
  have hQ : ∀ kq : Q.K, S' (embedKQ kq) = [] := by
    intro kq; dsimp only [S']; rw [upd_aux_embedQ]; exact hinv.2.1 kq
  have h := finish_from_output_step (P := P) (Q := Q) pinIn pinOut dIn dOut
    phOutFalse false s s S S' (by simpa [S'] using hstep) hOut hP hQ
  rcases h with ⟨m, hev, hm⟩
  refine ⟨m, hev, ?_⟩
  have haux : auxSum (P := P) (Q := Q) S' = auxSum (P := P) (Q := Q) S := by
    simp [auxSum, S']
  omega

lemma evals_finish_true (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (hinv : OutInv S) :
    ∃ m : ℕ,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutTrue), var := s, stk := S }
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut) [true])) m ∧
      m ≤ 10 * (auxSum (P := P) (Q := Q) S + 1) + 2 := by
  have hstep := step_outTrue (P := P) (Q := Q) pinIn pinOut dIn dOut s S
  let S' : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) (true :: S (auxK aOut))
  have hOut : S' (auxK (KP := P.K) (KQ := Q.K) aOut) = [true] := by
    dsimp only [S']; rw [upd_self_aux, hinv.1]
  have hP : ∀ kp : P.K, S' (embedKPin kp) = [] := by
    intro kp; dsimp only [S']; rw [upd_aux_embedP]; exact hinv.2.2 kp
  have hQ : ∀ kq : Q.K, S' (embedKQ kq) = [] := by
    intro kq; dsimp only [S']; rw [upd_aux_embedQ]; exact hinv.2.1 kq
  have h := finish_from_output_step (P := P) (Q := Q) pinIn pinOut dIn dOut
    phOutTrue true s s S S' (by simpa [S'] using hstep) hOut hP hQ
  rcases h with ⟨m, hev, hm⟩
  refine ⟨m, hev, ?_⟩
  have haux : auxSum (P := P) (Q := Q) S' = auxSum (P := P) (Q := Q) S := by
    simp [auxSum, S']
  omega

lemma evals_finish_sym (b : Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (hsym : s.sym = b) (hinv : OutInv S) :
    ∃ m : ℕ,
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phOutSym), var := s, stk := S }
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut) [b])) m ∧
      m ≤ 10 * (auxSum (P := P) (Q := Q) S + 1) + 2 := by
  have hstep := step_outSym (P := P) (Q := Q) pinIn pinOut dIn dOut s S
  let S' : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut) (s.sym :: S (auxK aOut))
  have hOut : S' (auxK (KP := P.K) (KQ := Q.K) aOut) = [b] := by
    dsimp only [S']; rw [upd_self_aux, hinv.1, hsym]
  have hP : ∀ kp : P.K, S' (embedKPin kp) = [] := by
    intro kp; dsimp only [S']; rw [upd_aux_embedP]; exact hinv.2.2 kp
  have hQ : ∀ kq : Q.K, S' (embedKQ kq) = [] := by
    intro kq; dsimp only [S']; rw [upd_aux_embedQ]; exact hinv.2.1 kq
  have h := finish_from_output_step (P := P) (Q := Q) pinIn pinOut dIn dOut
    phOutSym b s s S S' (by simpa [S'] using hstep) hOut hP hQ
  rcases h with ⟨m, hev, hm⟩
  refine ⟨m, hev, ?_⟩
  have haux : auxSum (P := P) (Q := Q) S' = auxSum (P := P) (Q := Q) S := by
    simp [auxSum, S']
  omega

lemma evals_revLoop_bits (bits : List Bool) (y : List Bool)
    (L M : ℕ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hLM : L + M = y.length)
    (hRev : S (auxK (KP := P.K) (KQ := Q.K) aRev) = bits)
    (hCnt : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = List.replicate L true)
    (hM : S (auxK (KP := P.K) (KQ := Q.K) aM) = List.replicate M true)
    (hTmp : S (auxK (KP := P.K) (KQ := Q.K) aTmp) = [])
    (hinv : TableInv y S) :
    (bitValFold L bits ≤ y.length →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } (some c) m ∧
        m ≤ 10 * (bits.length + 1) * (y.length + 2) ∧
        c.l = some (lp phCheckBudget) ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate (bitValFold L bits) true ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate (y.length - bitValFold L bits) true ∧
        c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] ∧
        TableInv y c.stk) ∧
    (y.length < bitValFold L bits →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phRevLoop), var := s, stk := S } (some c) m ∧
        m ≤ 10 * (bits.length + 1) * (y.length + 2) ∧
        c.l = some (lp phOutFalse) ∧ TableInv y c.stk) := by
  induction bits generalizing L M s S with
  | nil =>
    constructor
    · intro hle
      have hLle : L ≤ y.length := by simpa [bitValFold] using hle
      have hMeq : M = y.length - L := by omega
      have hstep := step_revLoop_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hRev
      refine ⟨_, 1, evalsStep hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · simp
      · dsimp only; rw [upd_self_aux]
      · dsimp only; rw [upd_aux_aux S aRev aCnt (by decide) [], hCnt]; simp [bitValFold]
      · dsimp only; rw [upd_aux_aux S aRev aM (by decide) [], hM, hMeq]; simp [bitValFold]
      · dsimp only; rw [upd_aux_aux S aRev aTmp (by decide) [], hTmp]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only; rw [upd_aux_aux S aRev aY2 (by decide) []]; exact hinv.1
        · dsimp only; rw [upd_aux_aux S aRev aOut (by decide) []]; exact hinv.2.1
        · intro kq; dsimp only; rw [upd_aux_embedQ]; exact hinv.2.2.1 kq
        · intro kp; dsimp only; rw [upd_aux_embedP]; exact hinv.2.2.2 kp
    · intro hgt
      have hLle : L ≤ y.length := by omega
      simp [bitValFold] at hgt
      omega
  | cons b t ih =>
    let L' := 2 * L + cond b 1 0
    have hbit : bitValFold L (b :: t) = bitValFold L' t := by
      dsimp only [L']; rw [bitValFold_cons]
    have hstepPair := evals_revLoop_one (P := P) (Q := Q) pinIn pinOut dIn dOut
      b t y L M s S hLM hRev hCnt hM hTmp hinv
    constructor
    · intro hle
      have hle' : bitValFold L' t ≤ y.length := by simpa [hbit] using hle
      have hL'le : L' ≤ y.length :=
        le_trans (le_bitValFold_self L' t) hle'
      rcases hstepPair.1 hL'le with
        ⟨c1, m1, he1, hm1, hl1, hRev1, hCnt1, hM1, hTmp1, hinv1⟩
      have hLM1 : L' + (y.length - L') = y.length := by omega
      rcases (ih L' (y.length - L') c1.var c1.stk hLM1 hRev1 hCnt1 hM1 hTmp1 hinv1).1 hle' with
        ⟨c2, m2, he2, hm2, hl2, hRev2, hCnt2, hM2, hTmp2, hinv2⟩
      have hstart : c1 = { l := some (lp phRevLoop), var := c1.var, stk := c1.stk } := by
        rcases c1 with ⟨l0, v0, s0⟩
        simp only at hl1
        rw [hl1]
      have he2' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) m2 :=
        evalsIn_congr_start hstart he2
      have hcomp := evalsTrans he1 he2'
      refine ⟨c2, m1 + m2, ?_, ?_, hl2, hRev2, ?_, ?_, hTmp2, hinv2⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp
      · have hmul : 10 * (y.length + 2) + 10 * (t.length + 1) * (y.length + 2) =
            10 * ((b :: t).length + 1) * (y.length + 2) := by
          rw [List.length_cons]; ring
        nlinarith
      · simpa [hbit] using hCnt2
      · simpa [hbit] using hM2
    · intro hgt
      have hgt' : y.length < bitValFold L' t := by simpa [hbit] using hgt
      by_cases hL'le : L' ≤ y.length
      · rcases hstepPair.1 hL'le with
          ⟨c1, m1, he1, hm1, hl1, hRev1, hCnt1, hM1, hTmp1, hinv1⟩
        have hLM1 : L' + (y.length - L') = y.length := by omega
        rcases (ih L' (y.length - L') c1.var c1.stk hLM1 hRev1 hCnt1 hM1 hTmp1 hinv1).2 hgt' with
          ⟨c2, m2, he2, hm2, hl2, hinv2⟩
        have hstart : c1 = { l := some (lp phRevLoop), var := c1.var, stk := c1.stk } := by
          rcases c1 with ⟨l0, v0, s0⟩
          simp only at hl1
          rw [hl1]
        have he2' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c1 (some c2) m2 :=
          evalsIn_congr_start hstart he2
        have hcomp := evalsTrans he1 he2'
        refine ⟨c2, m1 + m2, ?_, ?_, hl2, hinv2⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp
        · have hmul : 10 * (y.length + 2) + 10 * (t.length + 1) * (y.length + 2) =
              10 * ((b :: t).length + 1) * (y.length + 2) := by
            rw [List.length_cons]; ring
          nlinarith
      · have hL'gt : y.length < L' := by omega
        rcases hstepPair.2 hL'gt with ⟨c1, m1, he1, hm1, hl1, hinv1⟩
        refine ⟨c1, m1, he1, ?_, hl1, hinv1⟩
        have hpos : 1 ≤ (b :: t).length + 1 := by omega
        nlinarith

lemma replicate_pos_succ (n : ℕ) (h : 0 < n) :
    List.replicate n true = true :: List.replicate (n - 1) true := by
  have hn : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn]
  rw [List.replicate_succ]

lemma evals_checkBudget_phase (y addr : List Bool) (t : ℕ)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hrel : t = 2 ^ addr.length - (bitValFold 0 addr + 1))
    (htle : t ≤ y.length)
    (hCnt : S (auxK (KP := P.K) (KQ := Q.K) aCnt) = List.replicate t true)
    (hM : S (auxK (KP := P.K) (KQ := Q.K) aM) = List.replicate (y.length - t) true)
    (hY2 : S (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse)
    (hinv : OutInv S) :
    (t = y.length →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phCheckBudget), var := s, stk := S } (some c) m ∧
        m = 1 ∧ c.l = some (lp phOutTrue) ∧ OutInv c.stk ∧
        evalTable y addr = true) ∧
    (t < y.length →
      ∃ c m, EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          { l := some (lp phCheckBudget), var := s, stk := S } (some c) m ∧
        m ≤ y.length + 3 ∧ c.l = some (lp phOutSym) ∧ OutInv c.stk ∧
        evalTable y addr = c.var.sym) := by
  constructor
  · intro htEq
    have hMempty : S (auxK (KP := P.K) (KQ := Q.K) aM) = [] := by
      rw [hM, show y.length - t = 0 by omega]
      rfl
    have hstep := step_checkBudget_nil (P := P) (Q := Q) pinIn pinOut dIn dOut s S hMempty
    refine ⟨_, 1, evalsStep hstep, rfl, ?_, ?_, ?_⟩
    · simp
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [upd_aux_aux S aM aOut (by decide) []]; exact hinv.1
      · intro kq; dsimp only; rw [upd_aux_embedQ]; exact hinv.2.1 kq
      · intro kp; dsimp only; rw [upd_aux_embedP]; exact hinv.2.2 kp
    · have hrel' : 2 ^ addr.length - (bitValFold 0 addr + 1) = t := hrel.symm
      unfold evalTable
      dsimp only
      rw [hrel', if_pos htEq]
  · intro htlt
    have hMpos : 0 < y.length - t := by omega
    have hMdec : S (auxK (KP := P.K) (KQ := Q.K) aM) =
        true :: List.replicate (y.length - t - 1) true := by
      rw [hM, replicate_pos_succ (y.length - t) hMpos]
    have hstep1 := step_checkBudget_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
      s S true (List.replicate (y.length - t - 1) true) hMdec
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S (auxK (KP := P.K) (KQ := Q.K) aM)
        (List.replicate (y.length - t - 1) true)
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phCheckBudget), var := s, stk := S }
        (some { l := some (lp phDropLoop), var := { s with flag := false }, stk := S1 }) 1 := by
      simpa [S1] using evalsStep hstep1
    have hS1Cnt : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) = List.replicate t true := by
      dsimp only [S1]; rw [upd_aux_aux S aM aCnt (by decide) _]; exact hCnt
    have hS1Y2 : S1 (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
      dsimp only [S1]; rw [upd_aux_aux S aM aY2 (by decide) _]; exact hY2
    have hS1Inv : OutInv S1 := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S1]; rw [upd_aux_aux S aM aOut (by decide) _]; exact hinv.1
      · intro kq; dsimp only [S1]; rw [upd_aux_embedQ]; exact hinv.2.1 kq
      · intro kp; dsimp only [S1]; rw [upd_aux_embedP]; exact hinv.2.2 kp
    have hlen : (List.replicate t true).length ≤ y.reverse.length := by
      simp; omega
    rcases (evals_dropLoop (P := P) (Q := Q) pinIn pinOut dIn dOut
      (List.replicate t true) y.reverse { s with flag := false } S1
      hS1Cnt hS1Y2 hS1Inv).1 hlen with
      ⟨c2, hev2, hl2, hA2, hC2, hinv2⟩
    rcases drop_reverse_head y t htlt with ⟨b, rest, hdrop, hbval⟩
    have hA2empty : c2.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := hA2
    have hC2list : c2.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = b :: rest := by
      rw [show (List.replicate t true).length = t by simp] at hC2
      rw [hC2, hdrop]
    have hc2start : c2 = { l := some (lp phReadYBit), var := c2.var, stk := c2.stk } := by
      rcases c2 with ⟨l0, v0, s0⟩
      simp only at hl2
      rw [hl2]
    have hstep3 := step_readYBit_cons (P := P) (Q := Q) pinIn pinOut dIn dOut
      c2.var c2.stk b rest hC2list
    let c3 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phOutSym), var := { c2.var with flag := false, sym := b },
        stk := setA c2.stk aY2 rest }
    have he3 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c2 (some c3) 1 := by
      rw [hc2start]
      apply evalsStep
      simpa [c3] using hstep3
    have hinv3 : OutInv c3.stk := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [c3]
        rw [setA_read_ne c2.stk aY2 aOut (by decide) rest]
        exact hinv2.1
      · intro kq; dsimp only [c3]; rw [setA_read_embedQ c2.stk aY2 rest kq]; exact hinv2.2.1 kq
      · intro kp; dsimp only [c3]; rw [setA_read_embedP c2.stk aY2 rest kp]; exact hinv2.2.2 kp
    have hev2' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDropLoop), var := { s with flag := false }, stk := S1 }
        (some c2) ((List.replicate t true).length + 1) := hev2
    have hev3' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        { l := some (lp phDropLoop), var := { s with flag := false }, stk := S1 }
        (some c3) ((List.replicate t true).length + 1 + 1) :=
      evalsTrans hev2' he3
    have hcomp := evalsTrans he1 hev3'
    refine ⟨c3, 1 + ((List.replicate t true).length + 1 + 1), ?_, ?_, ?_, hinv3, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomp
    · simp only [List.length_replicate]; omega
    · simp [c3]
    · have hrel' : 2 ^ addr.length - (bitValFold 0 addr + 1) = t := hrel.symm
      have hget : y[y.length - 1 - t]? = some b := by
        rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some hbval.symm
      have hEval : evalTable y addr = (y[y.length - 1 - t]?).getD false := by
        unfold evalTable
        dsimp only
        rw [hrel', if_neg (by omega : ¬ t = y.length), if_pos htlt]
      rw [hEval, hget]
      simp [c3]

lemma auxSum_le_of_evals
    {c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    {code addr : List Bool} {m : ℕ}
    (h : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
      (initList (buildOurTM P Q pinIn pinOut dIn dOut) (bitEncode (code, addr)))
      (some c) m) :
    auxSum (P := P) (Q := Q) c.stk ≤
      10 * ((bitEncode (code, addr)).length +
        m * (pushBound (buildOurTM P Q pinIn pinOut dIn dOut) + 1)) := by
  let M := buildOurTM P Q pinIn pinOut dIn dOut
  let input := bitEncode (code, addr)
  rcases h with ⟨e⟩
  have hiter := FinTM2.iterate_stack_length_le M e.steps e.evals_in_steps
  have hsteple : e.steps ≤ m := e.steps_le_m
  have hlen_one (a : AuxK) :
      (c.stk (auxK (KP := P.K) (KQ := Q.K) a)).length ≤
        input.length + m * pushBound M := by
    have h1 := hiter (auxK (KP := P.K) (KQ := Q.K) a)
    have hinit : ((initList M input).stk (auxK (KP := P.K) (KQ := Q.K) a)).length ≤
        input.length := by
      by_cases ha : a = aInp
      · subst ha
        have hs : (initList M input).stk
            (auxK (KP := P.K) (KQ := Q.K) aInp) = input := by
          dsimp only [M]
          simpa [buildOurTM] using
            initList_stk_self (buildOurTM P Q pinIn pinOut dIn dOut) input
        rw [hs]
        exact le_rfl
      · have hne : auxK (KP := P.K) (KQ := Q.K) a ≠ M.k₀ := by
          dsimp only [M]
          intro h'
          exact ha (Sum.inl.inj h')
        rw [initList_stk_ne M input hne]
        simp
    have hmul : e.steps * pushBound M ≤ m * pushBound M :=
      Nat.mul_le_mul_right (pushBound M) hsteple
    have h1' : (c.stk (auxK (KP := P.K) (KQ := Q.K) a)).length ≤
        ((initList M input).stk (auxK (KP := P.K) (KQ := Q.K) a)).length +
          e.steps * pushBound M := by
      exact h1
    omega
  let L := input.length + m * pushBound M
  have h0 := hlen_one aInp
  have h1 := hlen_one aOut
  have h2 := hlen_one aAddr
  have h3 := hlen_one aY
  have h4 := hlen_one aY2
  have h5 := hlen_one aW
  have h6 := hlen_one aM
  have h7 := hlen_one aCnt
  have h8 := hlen_one aN
  have h9 := hlen_one aRev
  have h10 := hlen_one aTmp
  have hsum : auxSum (P := P) (Q := Q) c.stk ≤ 10 * L := by
    simp only [auxSum]
    change (c.stk (auxK (KP := P.K) (KQ := Q.K) aInp)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aAddr)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aY)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aY2)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aW)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aM)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aCnt)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aN)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aRev)).length +
      (c.stk (auxK (KP := P.K) (KQ := Q.K) aTmp)).length ≤ 10 * L
    omega
  refine le_trans hsum ?_
  have hL : L ≤ input.length + m * (pushBound M + 1) := by
    dsimp only [L]
    have hmul : m * pushBound M ≤ m * (pushBound M + 1) :=
      Nat.mul_le_mul_left m (by omega)
    omega
  have hmul10 := Nat.mul_le_mul_left 10 hL
  simpa only [M, input] using hmul10

lemma total_bound_arith (N B : ℕ) (Rtime : Polynomial ℕ)
    (mpre mfin aux : ℕ)
    (hpre : mpre ≤ Rtime.eval N + 5000 * (N + 1) ^ 4)
    (haux : aux ≤ 10 * (N + mpre * (B + 1)))
    (hfin : mfin ≤ 10 * (aux + 1) + 2) :
    mpre + mfin ≤
      2000 * (B + 1) * Rtime.eval N + 1000000 * (B + 1) * (N + 1) ^ 4 := by
  have hNpow : N + 1 ≤ (N + 1) ^ 4 := by
    have h1 : (N + 1) ^ 1 ≤ (N + 1) ^ 4 :=
      Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by omega : 1 ≤ 4)
    simpa using h1
  have hNle : N ≤ (N + 1) ^ 4 := by omega
  have hB : 1 ≤ B + 1 := by omega
  have hRnonneg : 0 ≤ Rtime.eval N := Nat.zero_le _
  nlinarith

lemma one_le_pow4 (N : ℕ) : N + 1 ≤ (N + 1) ^ 4 := by
  have h1 : (N + 1) ^ 1 ≤ (N + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by omega : 1 ≤ 4)
  simpa using h1

lemma sq_le_pow4 (N : ℕ) : (N + 1) ^ 2 ≤ (N + 1) ^ 4 :=
  Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by omega : 2 ≤ 4)

lemma small_le_pre_bound (N K : ℕ) (Rtime : Polynomial ℕ)
    (hK : K ≤ 500 * (N + 1) ^ 4) :
    K ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 := by
  have hR : 0 ≤ Rtime.eval N := Nat.zero_le _
  have hpow : 0 ≤ (N + 1) ^ 4 := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
lemma evals_codeEval_bound
    (R : (List Bool × List Bool) → Bool) (p Rtime : Polynomial ℕ)
    (hQout : ∀ a : List Bool × List Bool,
      TM2OutputsInTime Q (List.map dIn.invFun (bitEncode a))
        (some (List.map dOut.invFun (bitEncode (R a))))
        (Rtime.eval (bitEncode a).length)) :
    ∃ T : Polynomial ℕ, ∀ (code addr : List Bool),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList (buildOurTM P Q pinIn pinOut dIn dOut) (bitEncode (code, addr)))
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut)
          [codeEval R p (code, addr)]))
        (T.eval (bitEncode (code, addr)).length) := by
  let M := buildOurTM P Q pinIn pinOut dIn dOut
  let B := pushBound M
  let T : Polynomial ℕ :=
    Polynomial.C (2000 * (B + 1)) * Rtime + boundPoly (1000000 * (B + 1)) 4
  refine ⟨T, ?_⟩
  intro code addr
  let N := (bitEncode (code, addr)).length
  let input := bitEncode (code, addr)
  have hT : T.eval N =
      2000 * (B + 1) * Rtime.eval N +
        1000000 * (B + 1) * (N + 1) ^ 4 := by
    simp [T, boundPoly_eval, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hN_eq : N = 6 * code.length + 1 + 3 * addr.length := by
    dsimp only [N]
    rw [length_bitEncode_pair]
  have hN_addr : addr.length ≤ N := by omega
  have hN_code : code.length ≤ N := by omega
  let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    (initList M (bitEncode (code, addr))).stk
  let s0 : OurState P.σ Q.σ := initialOurState P Q
  let cInit : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
    { l := some (lp phParseYStart), var := s0, stk := S0 }
  have hInitEq : cInit = initList M (bitEncode (code, addr)) := by rfl
  have hS0inp : S0 (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode (code, addr) := by
    dsimp only [S0, M]
    simpa [buildOurTM] using
      initList_stk_self (buildOurTM P Q pinIn pinOut dIn dOut) (bitEncode (code, addr))
  have hOut0 : OutInv (P := P) (Q := Q) S0 := by
    refine ⟨?_, ?_, ?_⟩
    · have hne : auxK (KP := P.K) (KQ := Q.K) aOut ≠ M.k₀ := by
        dsimp only [M]
        intro h
        cases Sum.inl.inj h
      dsimp only [S0]
      rw [initList_stk_ne M (bitEncode (code, addr)) hne]
      rfl
    · intro kq
      have hne : embedKQ (KP := P.K) (KQ := Q.K) kq ≠ M.k₀ := by
        dsimp only [M]
        intro h
        exact embedKQ_ne_aux kq aInp h
      dsimp only [S0]
      rw [initList_stk_ne M (bitEncode (code, addr)) hne]
      rfl
    · intro kp
      have hne : embedKPin (KQ := Q.K) kp ≠ M.k₀ := by
        dsimp only [M]
        intro h
        exact embedKPin_ne_aux kp aInp h
      dsimp only [S0]
      rw [initList_stk_ne M (bitEncode (code, addr)) hne]
      rfl
  have hS0_aux : ∀ a : AuxK, a ≠ aInp →
      S0 (auxK (KP := P.K) (KQ := Q.K) a) = [] := by
    intro a ha
    have hne : auxK (KP := P.K) (KQ := Q.K) a ≠ M.k₀ := by
      dsimp only [M]
      intro h'
      exact ha (Sum.inl.inj h')
    dsimp only [S0]
    rw [initList_stk_ne M (bitEncode (code, addr)) hne]
    rfl
  have finish_false_aux : ∀ (c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ))
      (mpre : ℕ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr))) (some c) mpre →
      mpre ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 →
      c.l = some (lp phOutFalse) →
      OutInv (P := P) (Q := Q) c.stk →
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr)))
        (some (haltList M [false])) (T.eval N) := by
    intro c mpre hev hpre hl hinv
    have hc : c = { l := some (lp phOutFalse), var := c.var, stk := c.stk } := by
      rcases c with ⟨l0, v0, st0⟩
      dsimp only at hl
      rw [hl]
    rcases evals_finish_false (P := P) (Q := Q) pinIn pinOut dIn dOut
      c.var c.stk hinv with ⟨mfin, hevfin, hmfin⟩
    have hevfin' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c
        (some (haltList M [false])) mfin := by
      have h := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
        (a' := { l := some (lp phOutFalse), var := c.var, stk := c.stk }) hc hevfin
      simpa only [M] using h
    have haux := auxSum_le_of_evals (P := P) (Q := Q) pinIn pinOut dIn dOut
      (code := code) (addr := addr) (c := c) (m := mpre) hev
    have haux' : auxSum (P := P) (Q := Q) c.stk ≤ 10 * (N + mpre * (B + 1)) := by
      simpa only [N, B, M, input] using haux
    have htot : mpre + mfin ≤ T.eval N := by
      rw [hT]
      exact total_bound_arith N B Rtime mpre mfin
        (auxSum (P := P) (Q := Q) c.stk) hpre haux' hmfin
    have hcomp := evalsTrans hev hevfin'
    exact evalsMono hcomp htot
  have finish_true_aux : ∀ (c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ))
      (mpre : ℕ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr))) (some c) mpre →
      mpre ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 →
      c.l = some (lp phOutTrue) →
      OutInv (P := P) (Q := Q) c.stk →
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr)))
        (some (haltList M [true])) (T.eval N) := by
    intro c mpre hev hpre hl hinv
    have hc : c = { l := some (lp phOutTrue), var := c.var, stk := c.stk } := by
      rcases c with ⟨l0, v0, st0⟩
      dsimp only at hl
      rw [hl]
    rcases evals_finish_true (P := P) (Q := Q) pinIn pinOut dIn dOut
      c.var c.stk hinv with ⟨mfin, hevfin, hmfin⟩
    have hevfin' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c
        (some (haltList M [true])) mfin := by
      have h := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
        (a' := { l := some (lp phOutTrue), var := c.var, stk := c.stk }) hc hevfin
      simpa only [M] using h
    have haux := auxSum_le_of_evals (P := P) (Q := Q) pinIn pinOut dIn dOut
      (code := code) (addr := addr) (c := c) (m := mpre) hev
    have haux' : auxSum (P := P) (Q := Q) c.stk ≤ 10 * (N + mpre * (B + 1)) := by
      simpa only [N, B, M, input] using haux
    have htot : mpre + mfin ≤ T.eval N := by
      rw [hT]
      exact total_bound_arith N B Rtime mpre mfin
        (auxSum (P := P) (Q := Q) c.stk) hpre haux' hmfin
    have hcomp := evalsTrans hev hevfin'
    exact evalsMono hcomp htot
  have finish_sym_aux : ∀ (b : Bool)
      (c : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ))
      (mpre : ℕ),
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr))) (some c) mpre →
      mpre ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 →
      c.l = some (lp phOutSym) → c.var.sym = b →
      OutInv (P := P) (Q := Q) c.stk →
      EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        (initList M (bitEncode (code, addr)))
        (some (haltList M [b])) (T.eval N) := by
    intro b c mpre hev hpre hl hsym hinv
    have hc : c = { l := some (lp phOutSym), var := c.var, stk := c.stk } := by
      rcases c with ⟨l0, v0, st0⟩
      dsimp only at hl
      rw [hl]
    rcases evals_finish_sym (P := P) (Q := Q) pinIn pinOut dIn dOut
      b c.var c.stk hsym hinv with ⟨mfin, hevfin, hmfin⟩
    have hevfin' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut) c
        (some (haltList M [b])) mfin := by
      have h := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
        (a' := { l := some (lp phOutSym), var := c.var, stk := c.stk }) hc hevfin
      simpa only [M] using h
    have haux := auxSum_le_of_evals (P := P) (Q := Q) pinIn pinOut dIn dOut
      (code := code) (addr := addr) (c := c) (m := mpre) hev
    have haux' : auxSum (P := P) (Q := Q) c.stk ≤ 10 * (N + mpre * (B + 1)) := by
      simpa only [N, B, M, input] using haux
    have htot : mpre + mfin ≤ T.eval N := by
      rw [hT]
      exact total_bound_arith N B Rtime mpre mfin
        (auxSum (P := P) (Q := Q) c.stk) hpre haux' hmfin
    have hcomp := evalsTrans hev hevfin'
    exact evalsMono hcomp htot
  cases hU : undelimit code with
  | none =>
    rcases undelimit_none_form code hU with ⟨y, hy⟩ | ⟨y, hy⟩
    · have hInp : S0 (auxK (KP := P.K) (KQ := Q.K) aInp) =
          codeBlocks (pairsList y) ++ [false] ++ bitEncode addr := by
        have h := hS0inp
        rw [hy] at h
        rw [bitEncode_pair_list, delimit_bitEncode_eq] at h
        simpa [List.append_assoc] using h
      have hOuty : OutInv (P := P) (Q := Q) S0 := hOut0
      rcases evals_malformedA (P := P) (Q := Q) pinIn pinOut dIn dOut
          y (bitEncode addr) s0 S0 hInp hOuty with ⟨c, hev, hl, hinv⟩
      have hres : codeEval R p (code, addr) = false := by
        simp [codeEval, hU]
      have hyN : y.length ≤ N := by
        have hc := congrArg List.length hy
        rw [length_pairsList] at hc
        omega
      have hpre : 2 * y.length + 1 ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 := by
        apply small_le_pre_bound
        have hpow := one_le_pow4 N
        have h1 : 2 * y.length + 1 ≤ 2 * (N + 1) := by omega
        have h2 : 2 * (N + 1) ≤ 2 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_left 2 hpow
        have h3 : 2 * (N + 1) ^ 4 ≤ 500 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
        exact h1.trans (h2.trans h3)
      have hdone := finish_false_aux c (2 * y.length + 1) hev hpre hl hinv
      simpa [hres, M, N, input] using hdone
    · have hInp : S0 (auxK (KP := P.K) (KQ := Q.K) aInp) =
          codeBlocks (pairsList y ++ [true]) ++ [false] ++ bitEncode addr := by
        have h := hS0inp
        rw [hy] at h
        rw [bitEncode_pair_list, delimit_bitEncode_eq] at h
        simpa [List.append_assoc] using h
      rcases evals_malformedB (P := P) (Q := Q) pinIn pinOut dIn dOut
          y (bitEncode addr) s0 S0 hInp hOut0 with ⟨c, hev, hl, hinv⟩
      have hres : codeEval R p (code, addr) = false := by
        simp [codeEval, hU]
      have hyN : y.length ≤ N := by
        have hc := congrArg List.length hy
        rw [List.length_append, length_pairsList] at hc
        simp at hc
        omega
      have hpre : 2 * y.length + 2 ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 := by
        apply small_le_pre_bound
        have hpow := one_le_pow4 N
        have h1 : 2 * y.length + 2 ≤ 2 * (N + 1) := by omega
        have h2 : 2 * (N + 1) ≤ 2 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_left 2 hpow
        have h3 : 2 * (N + 1) ^ 4 ≤ 500 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
        exact h1.trans (h2.trans h3)
      have hdone := finish_false_aux c (2 * y.length + 2) hev hpre hl hinv
      simpa [hres, M, N, input] using hdone
  | some yw =>
    rcases yw with ⟨y, w⟩
    have hcode : code = delimit y ++ w := undelimit_some_eq code y w hU
    have hInpY : S0 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks (delimit y ++ w) ++ [false] ++ bitEncode addr := by
      have h := hS0inp
      rw [hcode] at h
      rw [bitEncode_pair_list, delimit_bitEncode_eq] at h
      simpa [List.append_assoc] using h
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA (setA (setA S0 aInp
        (codeBlocks w ++ [false] ++ bitEncode addr))
        aY (y.reverse ++ S0 (auxK aY)))
        aY2 (y.reverse ++ S0 (auxK aY2)))
        aM (List.replicate y.length true ++ S0 (auxK aM)))
        aCnt (List.replicate (2 * y.length) true ++ S0 (auxK aCnt))
    let v1 : OurState P.σ Q.σ := { s0 with flag := false, sym := false }
    let c1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phParseW), var := v1, stk := S1 }
    have he1 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        cInit (some c1) (2 * y.length + 1) := by
      simpa [cInit, c1, S1, v1, s0, S0, M] using
        evals_parseY (P := P) (Q := Q) pinIn pinOut dIn dOut
          y w (bitEncode addr) s0 S0 hInpY
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        codeBlocks w ++ [false] ++ bitEncode addr := by
      simp [S1, setA]
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA S1 aInp (bitEncode addr))
        aW (w.reverse ++ S1 (auxK aW)))
        aCnt (List.replicate w.length true ++ S1 (auxK aCnt))
    let v2 : OurState P.σ Q.σ := { v1 with flag := false, sym := false }
    let c2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phParseAddr), var := v2, stk := S2 }
    have he2 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        c1 (some c2) (w.length + 1) := by
      simpa [c1, c2, S2, v2, v1] using
        evals_parseW (P := P) (Q := Q) pinIn pinOut dIn dOut
          w (bitEncode addr) v1 S1 hS1inp
    have hS2inp : S2 (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode addr := by
      simp [S2, setA]
    let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      setA (setA (setA S2 aInp [])
        aAddr (addr.reverse ++ S2 (auxK aAddr)))
        aN (List.replicate addr.length true ++ S2 (auxK aN))
    let v3 : OurState P.σ Q.σ :=
      { v2 with flag := true, sym := lastBit v2.sym addr }
    let c3 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phLenPush), var := v3, stk := S3 }
    have he3 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        c2 (some c3) (addr.length + 1) := by
      simpa [c2, c3, S3, v3, v2] using
        evals_parseAddr (P := P) (Q := Q) pinIn pinOut dIn dOut
          addr v2 S2 hS2inp
    have hS3cnt : S3 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        List.replicate (w.length + 2 * y.length) true := by
      have h1cnt : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate (2 * y.length) true := by
        dsimp only [S1]
        rw [setA_read_self, hS0_aux aCnt (by decide)]
        simp
      have h2cnt : S2 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
          List.replicate (w.length + 2 * y.length) true := by
        dsimp only [S2]
        rw [setA_read_self, h1cnt, ← List.replicate_add]
      dsimp only [S3]
      rw [setA_read_ne _ aN aCnt (by decide) _,
        setA_read_ne _ aAddr aCnt (by decide) _,
        setA_read_ne _ aInp aCnt (by decide) _]
      exact h2cnt
    have hS3N : S3 (auxK (KP := P.K) (KQ := Q.K) aN) =
        List.replicate addr.length true := by
      have h1N : S1 (auxK (KP := P.K) (KQ := Q.K) aN) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aN (by decide) _,
          setA_read_ne _ aM aN (by decide) _,
          setA_read_ne _ aY2 aN (by decide) _,
          setA_read_ne _ aY aN (by decide) _,
          setA_read_ne _ aInp aN (by decide) _]
        exact hS0_aux aN (by decide)
      have h2N : S2 (auxK (KP := P.K) (KQ := Q.K) aN) = [] := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aN (by decide) _,
          setA_read_ne _ aW aN (by decide) _,
          setA_read_ne _ aInp aN (by decide) _]
        exact h1N
      dsimp only [S3]
      rw [setA_read_self, h2N, List.append_nil]
    have hS3aW : S3 (auxK (KP := P.K) (KQ := Q.K) aW) = w.reverse := by
      have h1W : S1 (auxK (KP := P.K) (KQ := Q.K) aW) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aW (by decide) _,
          setA_read_ne _ aM aW (by decide) _,
          setA_read_ne _ aY2 aW (by decide) _,
          setA_read_ne _ aY aW (by decide) _,
          setA_read_ne _ aInp aW (by decide) _]
        exact hS0_aux aW (by decide)
      have h2W : S2 (auxK (KP := P.K) (KQ := Q.K) aW) = w.reverse := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aW (by decide) _, setA_read_self]
        rw [h1W, List.append_nil]
      dsimp only [S3]
      rw [setA_read_ne _ aN aW (by decide) _,
        setA_read_ne _ aAddr aW (by decide) _,
        setA_read_ne _ aInp aW (by decide) _]
      exact h2W
    have hS3aY : S3 (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
      have h1Y : S1 (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aY (by decide) _,
          setA_read_ne _ aM aY (by decide) _,
          setA_read_ne _ aY2 aY (by decide) _,
          setA_read_self, hS0_aux aY (by decide), List.append_nil]
      have h2Y : S2 (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aY (by decide) _,
          setA_read_ne _ aW aY (by decide) _,
          setA_read_ne _ aInp aY (by decide) _]
        exact h1Y
      dsimp only [S3]
      rw [setA_read_ne _ aN aY (by decide) _,
        setA_read_ne _ aAddr aY (by decide) _,
        setA_read_ne _ aInp aY (by decide) _]
      exact h2Y
    have hS3aY2 : S3 (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
      have h1Y2 : S1 (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aY2 (by decide) _,
          setA_read_ne _ aM aY2 (by decide) _,
          setA_read_self, hS0_aux aY2 (by decide), List.append_nil]
      have h2Y2 : S2 (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aY2 (by decide) _,
          setA_read_ne _ aW aY2 (by decide) _,
          setA_read_ne _ aInp aY2 (by decide) _]
        exact h1Y2
      dsimp only [S3]
      rw [setA_read_ne _ aN aY2 (by decide) _,
        setA_read_ne _ aAddr aY2 (by decide) _,
        setA_read_ne _ aInp aY2 (by decide) _]
      exact h2Y2
    have hS3aM : S3 (auxK (KP := P.K) (KQ := Q.K) aM) =
        List.replicate y.length true := by
      have h1M : S1 (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate y.length true := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aM (by decide) _, setA_read_self,
          hS0_aux aM (by decide), List.append_nil]
      have h2M : S2 (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate y.length true := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aM (by decide) _,
          setA_read_ne _ aW aM (by decide) _,
          setA_read_ne _ aInp aM (by decide) _]
        exact h1M
      dsimp only [S3]
      rw [setA_read_ne _ aN aM (by decide) _,
        setA_read_ne _ aAddr aM (by decide) _,
        setA_read_ne _ aInp aM (by decide) _]
      exact h2M
    have hS3aOut : S3 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
      have h1Out : S1 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aOut (by decide) _,
          setA_read_ne _ aM aOut (by decide) _,
          setA_read_ne _ aY2 aOut (by decide) _,
          setA_read_ne _ aY aOut (by decide) _,
          setA_read_ne _ aInp aOut (by decide) _]
        exact hS0_aux aOut (by decide)
      have h2Out : S2 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aOut (by decide) _,
          setA_read_ne _ aW aOut (by decide) _,
          setA_read_ne _ aInp aOut (by decide) _]
        exact h1Out
      dsimp only [S3]
      rw [setA_read_ne _ aN aOut (by decide) _,
        setA_read_ne _ aAddr aOut (by decide) _,
        setA_read_ne _ aInp aOut (by decide) _]
      exact h2Out
    have hS3aAddr : S3 (auxK (KP := P.K) (KQ := Q.K) aAddr) = addr.reverse := by
      have h1Addr : S1 (auxK (KP := P.K) (KQ := Q.K) aAddr) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aAddr (by decide) _,
          setA_read_ne _ aM aAddr (by decide) _,
          setA_read_ne _ aY2 aAddr (by decide) _,
          setA_read_ne _ aY aAddr (by decide) _,
          setA_read_ne _ aInp aAddr (by decide) _]
        exact hS0_aux aAddr (by decide)
      have h2Addr : S2 (auxK (KP := P.K) (KQ := Q.K) aAddr) = [] := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aAddr (by decide) _,
          setA_read_ne _ aW aAddr (by decide) _,
          setA_read_ne _ aInp aAddr (by decide) _]
        exact h1Addr
      dsimp only [S3]
      rw [setA_read_ne _ aN aAddr (by decide) _, setA_read_self,
        h2Addr, List.append_nil]
    have hS3aRev : S3 (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
      have h1Rev : S1 (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aRev (by decide) _,
          setA_read_ne _ aM aRev (by decide) _,
          setA_read_ne _ aY2 aRev (by decide) _,
          setA_read_ne _ aY aRev (by decide) _,
          setA_read_ne _ aInp aRev (by decide) _]
        exact hS0_aux aRev (by decide)
      have h2Rev : S2 (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aRev (by decide) _,
          setA_read_ne _ aW aRev (by decide) _,
          setA_read_ne _ aInp aRev (by decide) _]
        exact h1Rev
      dsimp only [S3]
      rw [setA_read_ne _ aN aRev (by decide) _,
        setA_read_ne _ aAddr aRev (by decide) _,
        setA_read_ne _ aInp aRev (by decide) _]
      exact h2Rev
    have hS3aTmp : S3 (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
      have h1Tmp : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        dsimp only [S1]
        rw [setA_read_ne _ aCnt aTmp (by decide) _,
          setA_read_ne _ aM aTmp (by decide) _,
          setA_read_ne _ aY2 aTmp (by decide) _,
          setA_read_ne _ aY aTmp (by decide) _,
          setA_read_ne _ aInp aTmp (by decide) _]
        exact hS0_aux aTmp (by decide)
      have h2Tmp : S2 (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        dsimp only [S2]
        rw [setA_read_ne _ aCnt aTmp (by decide) _,
          setA_read_ne _ aW aTmp (by decide) _,
          setA_read_ne _ aInp aTmp (by decide) _]
        exact h1Tmp
      dsimp only [S3]
      rw [setA_read_ne _ aN aTmp (by decide) _,
        setA_read_ne _ aAddr aTmp (by decide) _,
        setA_read_ne _ aInp aTmp (by decide) _]
      exact h2Tmp
    have hInvS1 : OutInv (P := P) (Q := Q) S1 := by
      dsimp only [S1]
      refine OutInv_setA _ aCnt _ (by decide) ?_
      refine OutInv_setA _ aM _ (by decide) ?_
      refine OutInv_setA _ aY2 _ (by decide) ?_
      refine OutInv_setA _ aY _ (by decide) ?_
      exact OutInv_setA _ aInp _ (by decide) hOut0
    have hInvS2 : OutInv (P := P) (Q := Q) S2 := by
      dsimp only [S2]
      refine OutInv_setA _ aCnt _ (by decide) ?_
      refine OutInv_setA _ aW _ (by decide) ?_
      exact OutInv_setA _ aInp _ (by decide) hInvS1
    have hInvS3 : OutInv (P := P) (Q := Q) S3 := by
      dsimp only [S3]
      refine OutInv_setA _ aN _ (by decide) ?_
      refine OutInv_setA _ aAddr _ (by decide) ?_
      exact OutInv_setA _ aInp _ (by decide) hInvS2
    let S4 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S3 (auxK (KP := P.K) (KQ := Q.K) aCnt)
        (true :: true :: S3 (auxK (KP := P.K) (KQ := Q.K) aCnt))
    let c4 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phLenCheck), var := v3, stk := S4 }
    have he4 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        c3 (some c4) 1 := by
      have hstep := step_lenPush (P := P) (Q := Q) pinIn pinOut dIn dOut v3 S3
      have hev := evalsStep (f := ourStep P Q pinIn pinOut dIn dOut)
        (a := { l := some (lp phLenPush), var := v3, stk := S3 }) hstep
      simpa [c3, c4, S4] using hev
    have hS4cnt : c4.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        List.replicate (w.length + 2 * y.length + 2) true := by
      have h := hS3cnt
      dsimp only [c4, S4]
      simp only [upd_aux_self_ne]
      rw [h]
      have hrep : List.replicate (w.length + 2 * y.length + 2) true =
          true :: true :: List.replicate (w.length + 2 * y.length) true := by
        have h1 : w.length + 2 * y.length + 2 =
            (w.length + 2 * y.length) + 1 + 1 := by omega
        rw [h1, List.replicate_succ, List.replicate_succ]
      exact hrep.symm
    have hS4N : c4.stk (auxK (KP := P.K) (KQ := Q.K) aN) =
        List.replicate addr.length true := by
      dsimp only [c4, S4]
      simp only [upd_aux_aux S3 aCnt aN (by decide)]
      exact hS3N
    have hS4aW : c4.stk (auxK (KP := P.K) (KQ := Q.K) aW) = w.reverse := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aW (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aW
    have hS4Y : c4.stk (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aY (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aY
    have hS4Y2 : c4.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aY2 (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aY2
    have hS4M : c4.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
        List.replicate y.length true := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aM (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aM
    have hS4Addr : c4.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = addr.reverse := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aAddr (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aAddr
    have hS4Rev : c4.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aRev (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aRev
    have hS4Tmp : c4.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aTmp (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aTmp
    have hS4Out : c4.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
      dsimp only [c4, S4]
      rw [upd_aux_aux S3 aCnt aOut (by decide) (true :: true :: S3 (auxK aCnt))]
      exact hS3aOut
    have hInvS4 : OutInv (P := P) (Q := Q) c4.stk := by
      dsimp only [c4, S4]
      exact OutInv_update_aux S3 aCnt _ (by decide) hInvS3
    let A : List Bool := List.replicate (w.length + 2 * y.length + 2) true
    let Bn : List Bool := List.replicate addr.length true
    have hA4 : S4 (auxK (KP := P.K) (KQ := Q.K) aCnt) = A := by
      simpa only [A] using hS4cnt
    have hB4 : S4 (auxK (KP := P.K) (KQ := Q.K) aN) = Bn := by
      simpa only [Bn] using hS4N
    have hlen := evals_lenCheck (P := P) (Q := Q) pinIn pinOut dIn dOut
      A Bn v3 S4 hA4 hB4
    have hev1234 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
        cInit (some c4)
        (((2 * y.length + 1) + (w.length + 1)) + (addr.length + 1) + 1) := by
      have h12 := evalsTrans he1 he2
      have h123 := evalsTrans h12 he3
      have h1234 := evalsTrans h123 he4
      simpa [Nat.add_assoc] using h1234
    have hyN : y.length ≤ N := by
      have hc := congrArg List.length hcode
      rw [List.length_append, length_delimit'] at hc
      omega
    have hwN : w.length ≤ N := by
      have hc := congrArg List.length hcode
      rw [List.length_append, length_delimit'] at hc
      omega
    by_cases hle : w.length + 2 * y.length + 2 ≤ addr.length
    ·
      have hS1Q : ∀ k : Q.K, S1 (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k
        simp only [S1, setA_read_embedQ]
        exact hOut0.2.1 k
      have hS1P : ∀ kp : P.K, S1 (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        simp only [S1, setA_read_embedP]
        exact hOut0.2.2 kp
      have hS2Q : ∀ k : Q.K, S2 (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k
        simp only [S2, setA_read_embedQ]
        exact hS1Q k
      have hS2P : ∀ kp : P.K, S2 (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        simp only [S2, setA_read_embedP]
        exact hS1P kp
      have hS3Q : ∀ k : Q.K, S3 (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k
        simp only [S3, setA_read_embedQ]
        exact hS2Q k
      have hS3P : ∀ kp : P.K, S3 (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        simp only [S3, setA_read_embedP]
        exact hS2P kp
      have hS4Q : ∀ k : Q.K, S4 (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k
        dsimp only [S4]
        rw [upd_aux_embedQ]
        exact hS3Q k
      have hS4P : ∀ kp : P.K, S4 (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        dsimp only [S4]
        rw [upd_aux_embedP]
        exact hS3P kp
      have hAle : A.length ≤ Bn.length := by
        simp only [A, Bn, List.length_replicate]
        omega
      rcases hlen.1 hAle with
        ⟨c5, hev5, hl5, hv5, hCnt5, hN5, hW5, hY5, hY25, hM5,
          hQ5, hP5, hFr5⟩
      have hc5W : c5.stk (auxK (KP := P.K) (KQ := Q.K) aW) = w.reverse := by
        rw [hW5]
        exact hS4aW
      have hc5Y : c5.stk (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
        rw [hY5]
        exact hS4Y
      have hc5Y2 : c5.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
        rw [hY25]
        exact hS4Y2
      have hc5M : c5.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate y.length true := by
        rw [hM5]
        exact hS4M
      have hc5Addr : c5.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = addr.reverse := by
        rw [hFr5 aAddr (by decide) (by decide)]
        exact hS4Addr
      have hc5Rev : c5.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
        rw [hFr5 aRev (by decide) (by decide)]
        exact hS4Rev
      have hc5Tmp : c5.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        rw [hFr5 aTmp (by decide) (by decide)]
        exact hS4Tmp
      have hc5Out : c5.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        rw [hFr5 aOut (by decide) (by decide)]
        exact hS4Out
      have hc5Cnt : c5.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := hCnt5
      have hc5Q : ∀ k : Q.K, c5.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k
        rw [hQ5 k]
        exact hS4Q k
      have hc5P : ∀ kp : P.K, c5.stk (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        rw [hP5 kp]
        exact hS4P kp
      let m1234 := (((2 * y.length + 1) + (w.length + 1)) + (addr.length + 1) + 1)
      let m5 := m1234 + (A.length + 1)
      have hev5c : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          (initList M (bitEncode (code, addr))) (some c5) m5 := by
        have h := evalsTrans hev1234 hev5
        have hInit := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
          hInitEq.symm h
        simpa only [m5, m1234] using hInit
      rcases evals_buildW (P := P) (Q := Q) pinIn pinOut dIn dOut
          (w.reverse) c5.var c5.stk hc5W with
        ⟨c6, hev6raw, hl6, hv6, hW6, hQ06raw, hFr6, hQ6, hP6⟩
      have hc5cfg : c5 = { l := some (lp phBuildW), var := c5.var, stk := c5.stk } := by
        rcases c5 with ⟨l0, v0, s0⟩
        dsimp only at hl5
        rw [hl5]
      have hev6 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c5 (some c6) (w.length + 1) := by
        have h := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
          hc5cfg hev6raw
        simpa using h
      have hc6W : c6.stk (auxK (KP := P.K) (KQ := Q.K) aW) = [] := hW6
      have hc6Y : c6.stk (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
        rw [hFr6 aY (by decide)]
        exact hc5Y
      have hc6Y2 : c6.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
        rw [hFr6 aY2 (by decide)]
        exact hc5Y2
      have hc6M : c6.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate y.length true := by
        rw [hFr6 aM (by decide)]
        exact hc5M
      have hc6Addr : c6.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = addr.reverse := by
        rw [hFr6 aAddr (by decide)]
        exact hc5Addr
      have hc6Rev : c6.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
        rw [hFr6 aRev (by decide)]
        exact hc5Rev
      have hc6Tmp : c6.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        rw [hFr6 aTmp (by decide)]
        exact hc5Tmp
      have hc6Out : c6.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        rw [hFr6 aOut (by decide)]
        exact hc5Out
      have hc6Cnt : c6.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
        rw [hFr6 aCnt (by decide)]
        exact hc5Cnt
      have hc6Q0 : c6.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
          List.map dIn.invFun (bitEncode w) := by
        rw [hQ06raw]
        have hq0 := hc5Q Q.k₀
        simp [hq0]
      have hc6Qother : ∀ k : Q.K, k ≠ Q.k₀ →
          c6.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k hk
        rw [hQ6 k hk]
        exact hc5Q k
      have hc6P : ∀ kp : P.K, c6.stk (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        rw [hP6 kp]
        exact hc5P kp
      let S7 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update c6.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀)
          (dIn.invFun false ::
            c6.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀))
      let c7 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lp phBuildY), var := c6.var, stk := S7 }
      have hc6cfg : c6 = { l := some (lp phPushDelim), var := c6.var, stk := c6.stk } := by
        rcases c6 with ⟨l0, v0, s0⟩
        dsimp only at hl6
        rw [hl6]
      have hev7raw : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c6 (some c7) 1 := by
        have hstep := step_pushDelim (P := P) (Q := Q) pinIn pinOut dIn dOut
          c6.var c6.stk
        have h0 := evalsStep (f := ourStep P Q pinIn pinOut dIn dOut)
          (a := { l := some (lp phPushDelim), var := c6.var, stk := c6.stk }) hstep
        have h1 := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
          hc6cfg h0
        simpa [c7, S7] using h1
      have hc7Q0 : c7.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
          dIn.invFun false :: List.map dIn.invFun (bitEncode w) := by
        dsimp only [c7, S7]
        rw [upd_embedQ_self, hc6Q0]
      have hc7Qother : ∀ k : Q.K, k ≠ Q.k₀ →
          c7.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k hk
        dsimp only [c7, S7]
        rw [upd_embedQ_ne c6.stk Q.k₀ k hk
          (dIn.invFun false ::
            c6.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀))]
        exact hc6Qother k hk
      have hc7Aux : ∀ a : AuxK, c7.stk (auxK (KP := P.K) (KQ := Q.K) a) =
          c6.stk (auxK (KP := P.K) (KQ := Q.K) a) := by
        intro a
        dsimp only [c7, S7]
        rw [upd_embedQ_aux]
      have hc7P : ∀ kp : P.K, c7.stk (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        dsimp only [c7, S7]
        rw [upd_embedQ_embedP]
        exact hc6P kp
      have hc7Y : c7.stk (auxK (KP := P.K) (KQ := Q.K) aY) = y.reverse := by
        rw [hc7Aux aY]; exact hc6Y
      rcases evals_buildY (P := P) (Q := Q) pinIn pinOut dIn dOut
          (y.reverse) c7.var c7.stk hc7Y with
        ⟨c8, hev8raw, hl8, hv8, hY8, hQ08raw, hQ8, hP8, hAddr8, hY28,
          hM8, hOut8, hCnt8, hTmp8, hRev8⟩
      have hev8 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c7 (some c8) (y.length + 1) := by
        simpa using hev8raw
      have hc8Q0 : c8.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) =
          List.map dIn.invFun (bitEncode (y, w)) := by
        rw [hQ08raw, hc7Q0]
        have hbit : bitEncode (y, w) = codeBlocks y ++ false :: bitEncode w := by
          rw [bitEncode_pair_list, delimit_bitEncode_eq]
          simp [List.append_assoc]
        rw [hbit, List.map_append]
        simp [List.append_assoc]
      have hc8Qother : ∀ k : Q.K, k ≠ Q.k₀ →
          c8.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k hk
        rw [hQ8 k hk]
        exact hc7Qother k hk
      have hc8P : ∀ kp : P.K, c8.stk (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        rw [hP8 kp]
        exact hc7P kp
      have hc8Addr : c8.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) = addr.reverse := by
        rw [hAddr8, hc7Aux aAddr]
        exact hc6Addr
      have hc8Y2 : c8.stk (auxK (KP := P.K) (KQ := Q.K) aY2) = y.reverse := by
        rw [hY28, hc7Aux aY2]
        exact hc6Y2
      have hc8M : c8.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
          List.replicate y.length true := by
        rw [hM8, hc7Aux aM]
        exact hc6M
      have hc8Out : c8.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        rw [hOut8, hc7Aux aOut]
        exact hc6Out
      have hc8Cnt : c8.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
        rw [hCnt8, hc7Aux aCnt]
        exact hc6Cnt
      have hc8Tmp : c8.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
        rw [hTmp8, hc7Aux aTmp]
        exact hc6Tmp
      have hc8Rev : c8.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
        rw [hRev8, hc7Aux aRev]
        exact hc6Rev
      let c9 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := some (lblD (ΛP := P.Λ) Q.main),
          var := { c8.var with dvar := Q.initialState }, stk := c8.stk }
      have hc8cfg : c8 = { l := some (lp phStartQ), var := c8.var, stk := c8.stk } := by
        rcases c8 with ⟨l0, v0, s0⟩
        dsimp only at hl8
        rw [hl8]
      have hev9raw : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c8 (some c9) 1 := by
        have hstep := step_startQ (P := P) (Q := Q) pinIn pinOut dIn dOut
          c8.var c8.stk
        have h0 := evalsStep (f := ourStep P Q pinIn pinOut dIn dOut)
          (a := { l := some (lp phStartQ), var := c8.var, stk := c8.stk }) hstep
        have h1 := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
          hc8cfg h0
        simpa [c9] using h1
      let Qinput := List.map dIn.invFun (bitEncode (y, w))
      let c0Q : TM2.Cfg Q.Γ Q.Λ Q.σ := initList Q Qinput
      have hsim : SimQ (P := P) (Q := Q) c0Q c9 := by
        refine ⟨?_, ?_, ?_⟩
        · simp [c0Q, c9, initList, liftLabelQ]
        · simp [c0Q, c9, initList]
        · intro k
          by_cases hk : k = Q.k₀
          · subst hk
            have hc0 : c0Q.stk Q.k₀ = Qinput := by
              dsimp only [c0Q]
              exact initList_stk_self Q Qinput
            have hc9 : c9.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) = Qinput := by
              dsimp only [c9, Qinput]
              exact hc8Q0
            rw [hc0, hc9]
          · have hc0 : c0Q.stk k = [] := by
              dsimp only [c0Q]
              exact initList_stk_ne Q Qinput hk
            have hc9 : c9.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
              dsimp only [c9]
              exact hc8Qother k hk
            rw [hc0, hc9]
      have hQev : EvalsIn Q.step (initList Q Qinput)
          (some (haltList Q [dOut.invFun (R (y, w))]))
          (Rtime.eval (bitEncode (y, w)).length) := by
        refine ⟨?_⟩
        have h := hQout (y, w)
        simpa [TM2OutputsInTime, Qinput, bitEncode_bool] using h
      have hlenYW : (bitEncode (y, w)).length ≤ N := by
        rw [length_bitEncode_pair]
        have hc := congrArg List.length hcode
        rw [List.length_append, length_delimit'] at hc
        omega
      have hRtimeLe : Rtime.eval (bitEncode (y, w)).length ≤ Rtime.eval N :=
        poly_eval_mono Rtime hlenYW
      rcases simQ_evals (P := P) (Q := Q) pinIn pinOut dIn dOut hsim hQev with
        ⟨ocF, hevQour, hSimF, hRestF⟩
      let m6 := m5 + (w.length + 1)
      let m7 := m6 + 1
      let m8 := m7 + (y.length + 1)
      let m9 := m8 + 1
      have hevToC9 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          (initList M (bitEncode (code, addr))) (some c9) m9 := by
        have a := evalsTrans hev5c hev6
        have b := evalsTrans a hev7raw
        have c := evalsTrans b hev8
        have d := evalsTrans c hev9raw
        simpa only [m9, m8, m7, m6, m5, Nat.add_assoc] using d
      have hevQourN : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          c9 (some ocF) (Rtime.eval N) := evalsMono hevQour hRtimeLe
      have hevToOCF : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          (initList M (bitEncode (code, addr))) (some ocF)
          (m9 + Rtime.eval N) := by
        have h := evalsTrans hevToC9 hevQourN
        simpa only [Nat.add_assoc] using h
      have hlblF : ocF.l = some (lp phDdone) := by
        simpa [liftLabelQ, haltList] using hSimF.1
      let e := dOut.invFun (R (y, w))
      have hQ1F : ocF.stk (embedKQ (KP := P.K) (KQ := Q.K) Q.k₁) = [e] := by
        have h := hSimF.2.2 Q.k₁
        rw [h]
        simp [haltList, e]
      have hQotherF : ∀ k : Q.K, k ≠ Q.k₁ →
          ocF.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
        intro k hk
        have h := hSimF.2.2 k
        rw [h]
        simp [haltList, hk]
      have hFaux : ∀ a : AuxK, ocF.stk (auxK (KP := P.K) (KQ := Q.K) a) =
          c8.stk (auxK (KP := P.K) (KQ := Q.K) a) := by
        intro a
        rw [hRestF.2.2.2.2.1 a]
      have hFP : ∀ kp : P.K,
          ocF.stk (embedKPin (KQ := Q.K) kp) = [] := by
        intro kp
        rw [hRestF.2.2.2.2.2 kp]
        exact hc8P kp
      have hdOut : dOut e = R (y, w) := by
        dsimp only [e]
        exact dOut.apply_symm_apply (R (y, w))
      have hlinBound : m9 + 1 ≤ 1000 * (N + 1) ^ 4 := by
        have hpow := one_le_pow4 N
        have hA : A.length = w.length + 2 * y.length + 2 := by
          simp only [A, List.length_replicate]
        have hyN' := hyN
        have hwN' := hwN
        have haddrN := hN_addr
        simp only [m9, m8, m7, m6, m5, m1234, hA]
        have hline : ((((2 * y.length + 1) + (w.length + 1)) +
            (addr.length + 1) + 1) + (w.length + 2 * y.length + 2 + 1)) +
            (w.length + 1) + 1 + (y.length + 1) + 1 + 1 ≤
            20 * (N + 1) := by omega
        have h1 : 20 * (N + 1) ≤ 20 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_left 20 hpow
        have h2 : 20 * (N + 1) ^ 4 ≤ 1000 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
        exact hline.trans (h1.trans h2)
      have hp4pos : 1 ≤ (N + 1) ^ 4 := by
        have h := one_le_pow4 N
        have h1 : 1 ≤ N + 1 := by omega
        exact le_trans h1 h
      let mpreOut := m9 + Rtime.eval N + 1 + (addr.length + 1) +
        40 * (N + 1) ^ 4
      have haddrPow : addr.length + 1 ≤ (N + 1) ^ 4 := by
        have h := one_le_pow4 N
        omega
      have hpreOut : mpreOut ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 := by
        have hsum : (m9 + 1) + (addr.length + 1) +
            40 * (N + 1) ^ 4 ≤ 5000 * (N + 1) ^ 4 := by
          have h1 : (m9 + 1) + (addr.length + 1) ≤ 1001 * (N + 1) ^ 4 := by
            calc (m9 + 1) + (addr.length + 1)
                ≤ 1000 * (N + 1) ^ 4 + (N + 1) ^ 4 :=
                  Nat.add_le_add hlinBound haddrPow
              _ = 1001 * (N + 1) ^ 4 := by ring
          calc (m9 + 1) + (addr.length + 1) + 40 * (N + 1) ^ 4
              ≤ 1001 * (N + 1) ^ 4 + 40 * (N + 1) ^ 4 :=
                Nat.add_le_add_right h1 _
            _ = 1041 * (N + 1) ^ 4 := by ring
            _ ≤ 5000 * (N + 1) ^ 4 :=
                Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
        calc mpreOut
            = Rtime.eval N + ((m9 + 1) + (addr.length + 1) +
                40 * (N + 1) ^ 4) := by
              dsimp only [mpreOut]; omega
          _ ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 :=
              Nat.add_le_add_left hsum _
      have hocFcfg : ocF = { l := some (lp phDdone), var := ocF.var, stk := ocF.stk } := by
        rcases ocF with ⟨l0, v0, s0⟩
        dsimp only at hlblF
        rw [hlblF]
      cases hRw : R (y, w) with
      | false =>
        have hdFalse : dOut e = false := by rw [hdOut, hRw]
        have hstepD := step_dDone_some_false (P := P) (Q := Q)
          pinIn pinOut dIn dOut ocF.var ocF.stk e [] hQ1F hdFalse
        let cD : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phOutFalse), var := { ocF.var with sym := false },
            stk := Function.update ocF.stk
              (embedKQ (KP := P.K) (KQ := Q.K) Q.k₁) [] }
        have hevD : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            ocF (some cD) 1 := by
          have h0 := evalsStep (f := ourStep P Q pinIn pinOut dIn dOut)
            (a := { l := some (lp phDdone), var := ocF.var, stk := ocF.stk })
            hstepD
          have h1 := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
            hocFcfg h0
          simpa [cD] using h1
        have hinvD : OutInv (P := P) (Q := Q) cD.stk := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [cD]
            rw [upd_embedQ_aux, hFaux aOut]
            exact hc8Out
          · intro kq
            dsimp only [cD]
            by_cases hk : kq = Q.k₁
            · subst hk
              rw [upd_embedQ_self]
            · rw [upd_embedQ_ne ocF.stk Q.k₁ kq hk []]
              exact hQotherF kq hk
          · intro kp
            dsimp only [cD]
            rw [upd_embedQ_embedP]
            exact hFP kp
        have hevDactual := evalsTrans hevToOCF hevD
        have hevDmono : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            (initList M (bitEncode (code, addr))) (some cD) mpreOut := by
          apply evalsMono hevDactual
          dsimp only [mpreOut]
          omega
        have hcond : (R (y, w) &&
            decide (w.length + 2 * y.length + 2 ≤ addr.length)) = false := by
          simp [hRw]
        have hres : codeEval R p (code, addr) = false := by
          simp [codeEval, hU, hcond]
        have hdone := finish_false_aux cD mpreOut hevDmono hpreOut rfl hinvD
        simpa [hres, M, N, input] using hdone
      | true =>
        have hdTrue : dOut e = true := by rw [hdOut, hRw]
        have hstepD := step_dDone_some_true (P := P) (Q := Q)
          pinIn pinOut dIn dOut ocF.var ocF.stk e [] hQ1F hdTrue
        let c10 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
          { l := some (lp phCollectRev), var := { ocF.var with sym := true },
            stk := Function.update ocF.stk
              (embedKQ (KP := P.K) (KQ := Q.K) Q.k₁) [] }
        have hevD10 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            ocF (some c10) 1 := by
          have h0 := evalsStep (f := ourStep P Q pinIn pinOut dIn dOut)
            (a := { l := some (lp phDdone), var := ocF.var, stk := ocF.stk })
            hstepD
          have h1 := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
            hocFcfg h0
          simpa [c10] using h1
        have hc10Aux : ∀ a : AuxK,
            c10.stk (auxK (KP := P.K) (KQ := Q.K) a) =
              c8.stk (auxK (KP := P.K) (KQ := Q.K) a) := by
          intro a
          dsimp only [c10]
          rw [upd_embedQ_aux]
          exact hFaux a
        have hc10Y2 : c10.stk (auxK (KP := P.K) (KQ := Q.K) aY2) =
            y.reverse := by rw [hc10Aux aY2]; exact hc8Y2
        have hc10M : c10.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
            List.replicate y.length true := by rw [hc10Aux aM]; exact hc8M
        have hc10Out : c10.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
          rw [hc10Aux aOut]; exact hc8Out
        have hc10Cnt : c10.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
          rw [hc10Aux aCnt]; exact hc8Cnt
        have hc10Tmp : c10.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
          rw [hc10Aux aTmp]; exact hc8Tmp
        have hc10Addr : c10.stk (auxK (KP := P.K) (KQ := Q.K) aAddr) =
            addr.reverse := by rw [hc10Aux aAddr]; exact hc8Addr
        have hc10Rev : c10.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = [] := by
          rw [hc10Aux aRev]; exact hc8Rev
        have hc10Q : ∀ k : Q.K,
            c10.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
          intro k
          dsimp only [c10]
          by_cases hk : k = Q.k₁
          · subst hk
            rw [upd_embedQ_self]
          · rw [upd_embedQ_ne ocF.stk Q.k₁ k hk []]
            exact hQotherF k hk
        have hc10P : ∀ kp : P.K,
            c10.stk (embedKPin (KQ := Q.K) kp) = [] := by
          intro kp
          dsimp only [c10]
          rw [upd_embedQ_embedP]
          exact hFP kp
        have hevToC10 := evalsTrans hevToOCF hevD10
        rcases evals_collectRev_aux (P := P) (Q := Q) pinIn pinOut dIn dOut
            addr.reverse [] c10.var c10.stk hc10Addr hc10Rev with
          ⟨c11, hev11raw, hl11, hA11, hRev11, hY211, hM11, hOut11,
            hCnt11, hTmp11, hQ11, hP11⟩
        have hev11 : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
            c10 (some c11) (addr.length + 1) := by
          simpa using hev11raw
        let bits := addr.map Bool.not
        have hbitsLen : bits.length = addr.length := by simp [bits]
        have hc11Rev : c11.stk (auxK (KP := P.K) (KQ := Q.K) aRev) = bits := by
          rw [hRev11]
          simp [bits]
        have hc11Cnt : c11.stk (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
          rw [hCnt11]; exact hc10Cnt
        have hc11Tmp : c11.stk (auxK (KP := P.K) (KQ := Q.K) aTmp) = [] := by
          rw [hTmp11]; exact hc10Tmp
        have hc11Y2 : c11.stk (auxK (KP := P.K) (KQ := Q.K) aY2) =
            y.reverse := by rw [hY211]; exact hc10Y2
        have hc11M : c11.stk (auxK (KP := P.K) (KQ := Q.K) aM) =
            List.replicate y.length true := by rw [hM11]; exact hc10M
        have hc11Out : c11.stk (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
          rw [hOut11]; exact hc10Out
        have hc11Q : ∀ k : Q.K,
            c11.stk (embedKQ (KP := P.K) (KQ := Q.K) k) = [] := by
          intro k; rw [hQ11 k]; exact hc10Q k
        have hc11P : ∀ kp : P.K,
            c11.stk (embedKPin (KQ := Q.K) kp) = [] := by
          intro kp; rw [hP11 kp]; exact hc10P kp
        have hc11Table : TableInv y c11.stk :=
          ⟨hc11Y2, hc11Out, hc11Q, hc11P⟩
        have hevToC11 := evalsTrans hevToC10 hev11
        have hc11cfg : c11 = { l := some (lp phRevLoop), var := c11.var, stk := c11.stk } := by
          rcases c11 with ⟨l0, v0, s0⟩
          dsimp only at hl11
          rw [hl11]
        have hRL := evals_revLoop_bits (P := P) (Q := Q) pinIn pinOut dIn dOut
          bits y 0 y.length c11.var c11.stk (by omega) hc11Rev
          (by simpa using hc11Cnt) (by simpa using hc11M) hc11Tmp hc11Table
        let t := bitValFold 0 bits
        have htRel : t = 2 ^ addr.length - (bitValFold 0 addr + 1) := by
          dsimp only [t, bits]
          exact bitValFold_not_eq addr
        have hmR_le_of : ∀ mR : ℕ,
            mR ≤ 10 * (bits.length + 1) * (y.length + 2) →
              mR ≤ 20 * (N + 1) ^ 4 := by
          intro mR hm
          have haddrSucc : addr.length + 1 ≤ N + 1 := by omega
          have hySucc : y.length + 2 ≤ 2 * (N + 1) := by omega
          have hmul : 10 * (bits.length + 1) * (y.length + 2) ≤
              20 * (N + 1) ^ 2 := by
            rw [hbitsLen]
            calc 10 * (addr.length + 1) * (y.length + 2)
                ≤ 10 * (N + 1) * (2 * (N + 1)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 10 haddrSucc) hySucc
              _ = 20 * (N + 1) ^ 2 := by ring
          exact le_trans hm (le_trans hmul
            (Nat.mul_le_mul_left 20 (sq_le_pow4 N)))
        by_cases htle : t ≤ y.length
        · rcases hRL.1 htle with
            ⟨cR, mR, hevR, hmR, hlR, hRevR, hCntR, hMR, hTmpR, tinvR⟩
          have hmR20 := hmR_le_of mR hmR
          have hevR' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
              c11 (some cR) mR :=
            evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
              hc11cfg hevR
          have hevToR := evalsTrans hevToC11 hevR'
          have hinvR : OutInv (P := P) (Q := Q) cR.stk := tableInv_out tinvR
          have hcRcfg : cR = { l := some (lp phCheckBudget), var := cR.var, stk := cR.stk } := by
            rcases cR with ⟨l0, v0, s0⟩
            dsimp only at hlR
            rw [hlR]
          have hcheck := evals_checkBudget_phase (P := P) (Q := Q)
            pinIn pinOut dIn dOut y addr t cR.var cR.stk htRel htle
            hCntR hMR tinvR.1 hinvR
          by_cases htEq : t = y.length
          · rcases hcheck.1 htEq with
              ⟨cB, mB, hevB, hmB, hlB, hinvB, hevalB⟩
            have hevB' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
                cR (some cB) mB :=
              evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
                hcRcfg hevB
            have hevToB := evalsTrans hevToR hevB'
            have hsumRB : mR + mB ≤ 40 * (N + 1) ^ 4 := by
              rw [hmB]
              have hone : 1 ≤ 20 * (N + 1) ^ 4 := by
                have h := Nat.mul_le_mul_left 20 hp4pos
                omega
              have hle := Nat.add_le_add hmR20 hone
              have hrew : 20 * (N + 1) ^ 4 + 20 * (N + 1) ^ 4 =
                  40 * (N + 1) ^ 4 := by ring
              rw [hrew] at hle
              exact hle
            have hevBmono : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
                (initList M (bitEncode (code, addr))) (some cB) mpreOut := by
              apply evalsMono hevToB
              dsimp only [mpreOut]
              omega
            have hcond : (R (y, w) &&
                decide (w.length + 2 * y.length + 2 ≤ addr.length)) = true := by
              simp [hRw, hle]
            have hres : codeEval R p (code, addr) = true := by
              simp [codeEval, hU, hcond, hevalB]
            have hdone := finish_true_aux cB mpreOut hevBmono hpreOut hlB hinvB
            simpa [hres, M, N, input] using hdone
          · have htlt : t < y.length := lt_of_le_of_ne htle htEq
            rcases hcheck.2 htlt with
              ⟨cB, mB, hevB, hmB, hlB, hinvB, hevalB⟩
            have hevB' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
                cR (some cB) mB :=
              evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
                hcRcfg hevB
            have hmB20 : mB ≤ 20 * (N + 1) ^ 4 := by
              have hy3 : y.length + 3 ≤ 4 * (N + 1) := by omega
              have h1 : mB ≤ 4 * (N + 1) := le_trans hmB hy3
              have h2 : 4 * (N + 1) ≤ 4 * (N + 1) ^ 4 :=
                Nat.mul_le_mul_left 4 (one_le_pow4 N)
              have h3 : 4 * (N + 1) ^ 4 ≤ 20 * (N + 1) ^ 4 :=
                Nat.mul_le_mul_right _ (by omega)
              exact le_trans h1 (le_trans h2 h3)
            have hevToB := evalsTrans hevToR hevB'
            have hsumRB : mR + mB ≤ 40 * (N + 1) ^ 4 := by
              have hle := Nat.add_le_add hmR20 hmB20
              have hrew : 20 * (N + 1) ^ 4 + 20 * (N + 1) ^ 4 =
                  40 * (N + 1) ^ 4 := by ring
              rw [hrew] at hle
              exact hle
            have hevBmono : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
                (initList M (bitEncode (code, addr))) (some cB) mpreOut := by
              apply evalsMono hevToB
              dsimp only [mpreOut]
              omega
            have hcond : (R (y, w) &&
                decide (w.length + 2 * y.length + 2 ≤ addr.length)) = true := by
              simp [hRw, hle]
            have hres : codeEval R p (code, addr) = cB.var.sym := by
              simp [codeEval, hU, hcond, hevalB]
            have hdone := finish_sym_aux cB.var.sym cB mpreOut hevBmono
              hpreOut hlB rfl hinvB
            simpa [hres, M, N, input] using hdone
        · have hgt : y.length < t := by omega
          rcases hRL.2 hgt with
            ⟨cR, mR, hevR, hmR, hlR, tinvR⟩
          have hmR20 := hmR_le_of mR hmR
          have hevR' : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
              c11 (some cR) mR :=
            evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
              hc11cfg hevR
          have hevToR := evalsTrans hevToC11 hevR'
          have hyN' := hyN
          have hpreR : mR ≤ 40 * (N + 1) ^ 4 := by
            calc mR ≤ 20 * (N + 1) ^ 4 := hmR20
              _ ≤ 40 * (N + 1) ^ 4 :=
                Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
          have hevRmono : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
              (initList M (bitEncode (code, addr))) (some cR) mpreOut := by
            apply evalsMono hevToR
            dsimp only [mpreOut]
            omega
          have hinvR : OutInv (P := P) (Q := Q) cR.stk := tableInv_out tinvR
          have hevalFalse : evalTable y addr = false := by
            unfold evalTable
            dsimp only
            rw [← htRel]
            have hne : t ≠ y.length := by omega
            have hnotlt : ¬ t < y.length := by omega
            simp [hne, hnotlt]
          have hcond : (R (y, w) &&
              decide (w.length + 2 * y.length + 2 ≤ addr.length)) = true := by
            simp [hRw, hle]
          have hres : codeEval R p (code, addr) = false := by
            simp [codeEval, hU, hcond, hevalFalse]
          have hdone := finish_false_aux cR mpreOut hevRmono hpreOut hlR hinvR
          simpa [hres, M, N, input] using hdone
    · have hBA : Bn.length < A.length := by
        simp only [A, Bn, List.length_replicate]
        omega
      rcases hlen.2 hBA with ⟨cF, hevF, hlF, hvF, hQF, hPF, hFrF⟩
      have hinvF : OutInv (P := P) (Q := Q) cF.stk := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hFrF aOut (by decide) (by decide)]
          exact hS4Out
        · intro kq
          rw [hQF kq]
          exact hInvS4.2.1 kq
        · intro kp
          rw [hPF kp]
          exact hInvS4.2.2 kp
      let mpreF := ((2 * y.length + 1) + (w.length + 1)) +
        (addr.length + 1) + 1 + (Bn.length + 1)
      have hevToF : EvalsIn (ourStep P Q pinIn pinOut dIn dOut)
          (initList M (bitEncode (code, addr))) (some cF) mpreF := by
        have h := evalsTrans hev1234 hevF
        have hInit := evalsIn_congr_start (f := ourStep P Q pinIn pinOut dIn dOut)
          hInitEq.symm h
        simpa only [mpreF, Bn, Nat.add_assoc] using hInit
      have hpreF : mpreF ≤ Rtime.eval N + 5000 * (N + 1) ^ 4 := by
        apply small_le_pre_bound
        have hpow := one_le_pow4 N
        have hlin : mpreF ≤ 5 * (N + 1) := by
          simp only [mpreF, Bn, List.length_replicate]
          omega
        have h1 : 5 * (N + 1) ≤ 5 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_left 5 hpow
        have h2 : 5 * (N + 1) ^ 4 ≤ 500 * (N + 1) ^ 4 :=
          Nat.mul_le_mul_right ((N + 1) ^ 4) (by omega)
        exact hlin.trans (h1.trans h2)
      have hres : codeEval R p (code, addr) = false := by
        have hcond : (R (y, w) &&
            decide (w.length + 2 * y.length + 2 ≤ addr.length)) = false := by
          simp [hle]
        simp [codeEval, hU, hcond]
      have hdone := finish_false_aux cF mpreF hevToF hpreF hlF hinvF
      simpa [hres, M, N, input] using hdone

lemma h2_room (p : Polynomial ℕ) (m : ℕ) :
    m + 1 ≤ 2 ^ (p + 2 * Polynomial.X + Polynomial.C 2).eval m := by
  have hq : (p + 2 * Polynomial.X + Polynomial.C 2).eval m =
      p.eval m + 2 * m + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [hq]
  have h1 : m + 1 ≤ 2 ^ m := succ_le_two_pow m
  have h2 : m ≤ p.eval m + 2 * m + 2 := by omega
  exact le_trans h1 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2)

lemma tables_eq_of_evalTables (y y' : List Bool) (n : ℕ)
    (hy : y.length + 1 ≤ 2 ^ n) (hy' : y'.length + 1 ≤ 2 ^ n)
    (h : ∀ addr : List Bool, addr.length = n →
      evalTable y' addr =
        (((List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y)[bitValFold 0 addr]?).getD false) :
    (((List.replicate (2 ^ n - (y'.length + 1)) false ++ [true]) ++ y')) =
      (((List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y)) := by
  let t : List Bool :=
    (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
  let t' : List Bool :=
    (List.replicate (2 ^ n - (y'.length + 1)) false ++ [true]) ++ y'
  have hlen_t : t.length = 2 ^ n := table_length y n hy
  have hlen_t' : t'.length = 2 ^ n := table_length y' n hy'
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 ^ n
  · rcases exists_bits n i hi with ⟨addr, haddrlen, hval⟩
    have he := h addr haddrlen
    have hroom' : y'.length + 1 ≤ 2 ^ addr.length := by
      rw [haddrlen]; exact hy'
    have ht' := evalTable_eq_table y' addr hroom'
    have htval : evalTable y' addr = (t'[i]?).getD false := by
      simpa [t', haddrlen, hval] using ht'
    have heqD : (t'[i]?).getD false = (t[i]?).getD false := by
      rw [← htval]
      simpa [t, hval] using he
    have hleft : t'[i]? = some ((t'[i]?).getD false) := by
      rw [List.getElem?_eq_getElem (by rw [hlen_t']; exact hi)]
      rfl
    have hright : t[i]? = some ((t[i]?).getD false) := by
      rw [List.getElem?_eq_getElem (by rw [hlen_t]; exact hi)]
      rfl
    rw [hleft, hright]
    exact congrArg some heqD
  · have hleftnone : t'[i]? = none :=
      List.getElem?_eq_none (by rw [hlen_t']; omega)
    have hrightnone : t[i]? = none :=
      List.getElem?_eq_none (by rw [hlen_t]; omega)
    rw [hleftnone, hrightnone]

lemma h2_correct (L : DecisionProblem) (p : Polynomial ℕ)
    (R : (List Bool × List Bool) → Bool)
    (hLR : ∀ y : List Bool, L y = true ↔
      ∃ w : List Bool, w.length ≤ p.eval y.length ∧ R (y, w) = true) :
    ∀ y : List Bool,
      let n := (p + 2 * Polynomial.X + Polynomial.C 2).eval y.length
      let table := (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
      L y = true ↔ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
        ∀ addr : List Bool, addr.length = n →
          codeEval R p (code, addr) =
            (table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false := by
  intro y
  dsimp only
  set m := y.length
  set n := (p + 2 * Polynomial.X + Polynomial.C 2).eval y.length
  set table : List Bool :=
    (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
  have hq : n = p.eval y.length + 2 * y.length + 2 := by
    dsimp [n]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have hnroom : y.length + 1 ≤ 2 ^ n := by
    simpa [n] using h2_room p y.length
  constructor
  · intro hLy
    rcases (hLR y).mp hLy with ⟨w, hwlen, hRw⟩
    refine ⟨delimit y ++ w, ?_, ?_⟩
    · have hlen : (delimit y ++ w).length = 2 * y.length + 1 + w.length := by
        simp [List.length_append, length_delimit']
      have hlen' : (delimit y ++ w).length ≤ n := by
        rw [hlen]
        omega
      have hpow : n ≤ (n + 1) ^ 4 := by
        have h1 : 1 ≤ (n + 1) ^ 3 := by
          have hpos : 0 < (n + 1) ^ 3 := pow_pos (Nat.succ_pos n) 3
          omega
        calc n ≤ n + 1 := by omega
          _ = (n + 1) * 1 := by ring
          _ ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ h1
          _ = (n + 1) ^ 4 := by ring
      exact le_trans hlen' hpow
    · intro addr haddr
      have hUnd : undelimit (delimit y ++ w) = some (y, w) := by simp
      have hcond : (R (y, w) &&
          decide (w.length + 2 * y.length + 2 ≤ addr.length)) = true := by
        have hle : w.length + 2 * y.length + 2 ≤ addr.length := by
          rw [haddr]
          omega
        simp [hRw, hle]
      have hev : codeEval R p (delimit y ++ w, addr) = evalTable y addr := by
        simp [codeEval, hUnd, hcond]
      rw [hev]
      have hroomaddr : y.length + 1 ≤ 2 ^ addr.length := by
        rw [haddr]
        exact hnroom
      have heq := evalTable_eq_table y addr hroomaddr
      simpa [haddr, n, table] using heq
  · rintro ⟨code, hlen, hcodeEval⟩
    cases hLb : L y with
    | true => rfl
    | false =>
      exfalso
      have hnoW : ∀ w : List Bool, w.length ≤ p.eval y.length →
          R (y, w) = false := by
        intro w hw
        cases hR : R (y, w) with
        | false => rfl
        | true =>
          have hLy : L y = true := (hLR y).mpr ⟨w, hw, hR⟩
          rw [hLb] at hLy
          simp at hLy
      have marker_contra : ∀ addr : List Bool, addr.length = n →
          addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0 =
            2 ^ n - (y.length + 1) →
          codeEval R p (code, addr) = false →
          False := by
        intro addr haddr hval hfalse
        have hget : table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]? =
            some true := by
          rw [hval]
          have hm := table_at_marker y n hnroom
          simpa [table] using hm
        have hc := hcodeEval addr haddr
        rw [hfalse] at hc
        have htab : ((table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false) =
            true := by simp [hget]
        rw [← hc] at htab
        simp at htab
      cases hU : undelimit code with
      | none =>
        have hKlt : 2 ^ n - (y.length + 1) < 2 ^ n := by omega
        rcases exists_bits n (2 ^ n - (y.length + 1)) hKlt with
          ⟨addr, haddrlen, hval⟩
        exact marker_contra addr haddrlen hval (by simp [codeEval, hU])
      | some yw =>
        rcases yw with ⟨y', w'⟩
        have hcode : code = delimit y' ++ w' := undelimit_some_eq code y' w' hU
        by_cases hgood : (R (y', w') &&
            decide (w'.length + 2 * y'.length + 2 ≤ n)) = true
        · have hgood' := hgood
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood'
          rcases hgood' with ⟨hR', hcondle⟩
          have hyne : y' ≠ y := by
            intro hyeq
            rw [hyeq] at hcondle
            have hwf : w'.length ≤ p.eval y.length := by omega
            have hz := hnoW w' hwf
            rw [hyeq] at hR'
            rw [hR'] at hz
            simp at hz
          have hroom_y' : y'.length + 1 ≤ 2 ^ n := by
            exact le_trans (by omega : y'.length + 1 ≤ n + 1) (succ_le_two_pow n)
          have htableeq := tables_eq_of_evalTables y y' n hnroom hroom_y' ?_
          · have hcontra := table_inj y' y n hroom_y' hnroom htableeq
            exact hyne hcontra
          · intro addr haddr
            have hcond0 : (R (y', w') &&
                decide (w'.length + 2 * y'.length + 2 ≤ addr.length)) = true := by
              rw [haddr]
              exact hgood
            have hev : codeEval R p (code, addr) = evalTable y' addr := by
              simp [codeEval, hU, hcond0]
            have hc := hcodeEval addr haddr
            have hgoal : evalTable y' addr =
                (table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false := by
              rw [← hev]
              exact hc
            simpa [bitValFold, table, List.append_assoc] using hgoal
        · have hbad : (R (y', w') &&
              decide (w'.length + 2 * y'.length + 2 ≤ n)) = false := by
            cases hv : (R (y', w') &&
                decide (w'.length + 2 * y'.length + 2 ≤ n)) with
            | false => rfl
            | true => exact absurd hv hgood
          have hKlt : 2 ^ n - (y.length + 1) < 2 ^ n := by omega
          rcases exists_bits n (2 ^ n - (y.length + 1)) hKlt with
            ⟨addr, haddrlen, hval⟩
          have hcondaddr : (R (y', w') &&
              decide (w'.length + 2 * y'.length + 2 ≤ addr.length)) = false := by
            rw [haddrlen]
            exact hbad
          exact marker_contra addr haddrlen hval (by simp [codeEval, hU, hcondaddr])

end PhaseSteps

end OMA_R2_H3_R2_H2

open OMA_R2_H3_R2_H2
open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H2 := by
  classical
  intro L hL
  rcases hL with ⟨p, R, hRpoly, hLR⟩
  let q : Polynomial ℕ := p + 2 * Polynomial.X + Polynomial.C 2
  let eval : (List Bool × List Bool) → Bool := codeEval R p
  refine ⟨q, eval, ?_, ?_, ?_⟩
  · let Qc := Classical.choice hRpoly
    let Q : FinTM2 := Qc.tm
    let dIn : Q.Γ Q.k₀ ≃ Bool := Qc.inputAlphabet
    let dOut : Q.Γ Q.k₁ ≃ Bool := Qc.outputAlphabet
    let Rtime : Polynomial ℕ := Qc.time
    have hQout : ∀ a : List Bool × List Bool,
        TM2OutputsInTime Q (List.map dIn.invFun (bitEncode a))
          (some (List.map dOut.invFun (bitEncode (R a))))
          (Rtime.eval (bitEncode a).length) := by
      intro a
      have h := Qc.outputsFun a
      simpa [Q, dIn, dOut, Rtime, BitstringEncoding.bitEncode] using h
    let P : FinTM2 := idComputer Bool
    let pinIn : P.Γ P.k₀ ≃ Bool := Equiv.refl Bool
    let pinOut : P.Γ P.k₁ ≃ Bool := Equiv.refl Bool
    let M : FinTM2 := buildOurTM P Q pinIn pinOut dIn dOut
    rcases evals_codeEval_bound (P := P) (Q := Q) pinIn pinOut dIn dOut
        R p Rtime hQout with ⟨T, hT⟩
    refine ⟨{
      tm := M
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := ?_ }⟩
    rintro ⟨code, addr⟩
    let e := Classical.choice (hT code addr)
    have hmap : ∀ L : List Bool,
        List.map (Equiv.refl Bool).invFun L = L := by
      intro L
      change List.map id L = L
      induction L with
      | nil => rfl
      | cons b t ih => simp [ih]
    have hInEq : List.map (id : Bool → Bool)
        ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
          (code, addr)) = bitEncode (code, addr) := by
      change List.map (Equiv.refl Bool).invFun (bitEncode (code, addr)) =
        bitEncode (code, addr)
      exact hmap _
    have hOutEq : List.map (id : Bool → Bool)
        ((BitstringEncoding.toEncoding (α := Bool)).encode
          (codeEval R p (code, addr))) = [codeEval R p (code, addr)] := by
      change List.map (Equiv.refl Bool).invFun
        (bitEncode (codeEval R p (code, addr))) = _
      rw [bitEncode_bool]
      exact hmap _
    have hgoal : StateTransition.EvalsToInTime
        (ourStep P Q pinIn pinOut dIn dOut)
        (initList (buildOurTM P Q pinIn pinOut dIn dOut) (bitEncode (code, addr)))
        (some (haltList (buildOurTM P Q pinIn pinOut dIn dOut)
          [codeEval R p (code, addr)]))
        (T.eval (bitEncode (code, addr)).length) := e
    rw [TM2OutputsInTime]
    change StateTransition.EvalsToInTime M.step
      (initList M (List.map id (instProd.encode (code, addr))))
      (Option.map (haltList M)
        (some (List.map id (instBool.encode (codeEval R p (code, addr))))))
      (T.eval (bitEncode (code, addr)).length)
    have hInEqM : (List.map id (instProd.encode (code, addr)) : List (M.Γ M.k₀)) =
        (bitEncode (code, addr) : List (M.Γ M.k₀)) := hInEq
    have hOutEqM :
        (List.map id (instBool.encode (codeEval R p (code, addr))) : List (M.Γ M.k₁)) =
        ([codeEval R p (code, addr)] : List (M.Γ M.k₁)) := hOutEq
    rw [hInEqM, hOutEqM]
    simp only [Option.map_some]
    exact hgoal
  · intro m
    simpa [q] using h2_room p m
  · intro y
    simpa [q, eval, OMA_R2_H3_R2_H2.cond] using h2_correct L p R hLR y
