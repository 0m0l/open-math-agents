import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2
import Mathlib

/-!
# Polynomial-time replay of bounded state transitions for
ComplexityTheory.P_ne_NP.R2.H3.R2.H3
-/

namespace OMA_ComplexityTheory_P_ne_NP_R2_H3_R2_H3

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2
open Turing.TM2.Stmt StateTransition

lemma bitEncode_cons (b : Bool) (t : List Bool) :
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

lemma bitEncode_pair_list {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : α) (w : β) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  rw [bitEncode_pair_list]
  simp [List.length_append, length_bitEncode_list, length_delimit]
  omega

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

lemma length_cast_elem {α β : Type} (h : α = β) (l : List α) :
    (cast (congrArg List h) l).length = l.length := by
  cases h
  rfl

lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_nil : bitEncode ([] : List Bool) = [] := by
  rw [bitEncode_list_eq]
  rfl

lemma delimit_cons (b : Bool) (t : List Bool) :
    delimit (b :: t) = true :: b :: delimit t := rfl

lemma delimit_nil : delimit ([] : List Bool) = [false] := rfl

lemma length_delimit' (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit_cons, ih]; omega

-- ===== Machine construction =====

instance instFintypeK (P : FinTM2) : Fintype P.K := P.kFin
instance instDecEqK (P : FinTM2) : DecidableEq P.K := P.kDecidableEq
instance instFintypeLam (P : FinTM2) : Fintype P.Λ := P.ΛFin
instance instFintypeSig (P : FinTM2) : Fintype P.σ := P.σFin

inductive AuxK : Type
| inp | out | st | bits | tempB | cnt | cap | capNew | deg | tmp1 | tmp2 | tempM
deriving DecidableEq

instance instFintypeAuxK : Fintype AuxK :=
  Fintype.ofList [AuxK.inp, AuxK.out, AuxK.st, AuxK.bits, AuxK.tempB,
    AuxK.cnt, AuxK.cap, AuxK.capNew, AuxK.deg, AuxK.tmp1, AuxK.tmp2, AuxK.tempM]
    (by intro x; cases x <;> simp)

def aInp : AuxK := AuxK.inp
def aOut : AuxK := AuxK.out
def aSt : AuxK := AuxK.st
def aBits : AuxK := AuxK.bits
def aTempB : AuxK := AuxK.tempB
def aCnt : AuxK := AuxK.cnt
def aCap : AuxK := AuxK.cap
def aCapNew : AuxK := AuxK.capNew
def aDeg : AuxK := AuxK.deg
def aTmp1 : AuxK := AuxK.tmp1
def aTmp2 : AuxK := AuxK.tmp2
def aTempM : AuxK := AuxK.tempM

inductive Phase : Type
| parseS | parseSTerm | parseSBlock | parseBits | parseBitsBlock
| bitsMove | setup
| mulStart | capLoop | copyLoad | restoreM | moveNew
| cmpState | cmpCap | cmpRestoreCap | cmpRestoreState
| loopTop | pInit | pBlocks | pStart | pinExtract | pinBit
| qBlocks | qStart | dDone
| abortStart
| clearInp | clearSt | clearBits | clearTempB | clearCnt | clearCap
| clearCapNew | clearDeg | clearTmp1 | clearTmp2 | clearTempM
| emitOut
deriving DecidableEq

instance instFintypePhase : Fintype Phase :=
  Fintype.ofList [Phase.parseS, Phase.parseSTerm, Phase.parseSBlock,
    Phase.parseBits, Phase.parseBitsBlock, Phase.bitsMove, Phase.setup,
    Phase.mulStart, Phase.capLoop, Phase.copyLoad, Phase.restoreM, Phase.moveNew,
    Phase.cmpState, Phase.cmpCap, Phase.cmpRestoreCap, Phase.cmpRestoreState,
    Phase.loopTop, Phase.pInit, Phase.pBlocks, Phase.pStart, Phase.pinExtract,
    Phase.pinBit, Phase.qBlocks, Phase.qStart, Phase.dDone, Phase.abortStart,
    Phase.clearInp, Phase.clearSt, Phase.clearBits, Phase.clearTempB,
    Phase.clearCnt, Phase.clearCap, Phase.clearCapNew, Phase.clearDeg,
    Phase.clearTmp1, Phase.clearTmp2, Phase.clearTempM, Phase.emitOut]
    (by intro x; cases x <;> simp)

def phParseS : Phase := Phase.parseS
def phParseSTerm : Phase := Phase.parseSTerm
def phParseSBlock : Phase := Phase.parseSBlock
def phParseBits : Phase := Phase.parseBits
def phParseBitsBlock : Phase := Phase.parseBitsBlock
def phBitsMove : Phase := Phase.bitsMove
def phSetup : Phase := Phase.setup
def phMulStart : Phase := Phase.mulStart
def phCapLoop : Phase := Phase.capLoop
def phCopyLoad : Phase := Phase.copyLoad
def phRestoreM : Phase := Phase.restoreM
def phMoveNew : Phase := Phase.moveNew
def phCmpState : Phase := Phase.cmpState
def phCmpCap : Phase := Phase.cmpCap
def phCmpRestoreCap : Phase := Phase.cmpRestoreCap
def phCmpRestoreState : Phase := Phase.cmpRestoreState
def phLoopTop : Phase := Phase.loopTop
def phPInit : Phase := Phase.pInit
def phPBlocks : Phase := Phase.pBlocks
def phPStart : Phase := Phase.pStart
def phPinExtract : Phase := Phase.pinExtract
def phPinBit : Phase := Phase.pinBit
def phQBlocks : Phase := Phase.qBlocks
def phQStart : Phase := Phase.qStart
def phDdone : Phase := Phase.dDone
def phAbortStart : Phase := Phase.abortStart
def phClearInp : Phase := Phase.clearInp
def phClearSt : Phase := Phase.clearSt
def phClearBits : Phase := Phase.clearBits
def phClearTempB : Phase := Phase.clearTempB
def phClearCnt : Phase := Phase.clearCnt
def phClearCap : Phase := Phase.clearCap
def phClearCapNew : Phase := Phase.clearCapNew
def phClearDeg : Phase := Phase.clearDeg
def phClearTmp1 : Phase := Phase.clearTmp1
def phClearTmp2 : Phase := Phase.clearTmp2
def phClearTempM : Phase := Phase.clearTempM
def phEmitOut : Phase := Phase.emitOut

abbrev OurL (ΛP ΛQ : Type) := Phase ⊕ (ΛP ⊕ ΛQ)
abbrev lp {ΛP ΛQ : Type} (p : Phase) : OurL ΛP ΛQ := Sum.inl p
abbrev lpinP {ΛP ΛQ : Type} (l : ΛP) : OurL ΛP ΛQ := Sum.inr (Sum.inl l)
abbrev lblD {ΛP ΛQ : Type} (l : ΛQ) : OurL ΛP ΛQ := Sum.inr (Sum.inr l)

abbrev OurK (KP KQ : Type) := AuxK ⊕ (KP ⊕ KQ)
abbrev embedKPin {KP KQ : Type} (k : KP) : OurK KP KQ := Sum.inr (Sum.inl k)
abbrev embedKQ {KP KQ : Type} (k : KQ) : OurK KP KQ := Sum.inr (Sum.inr k)
abbrev auxK {KP KQ : Type} (a : AuxK) : OurK KP KQ := Sum.inl a

lemma auxK_ne {KP KQ : Type} {a b : AuxK} (h : a ≠ b) :
    auxK (KP := KP) (KQ := KQ) a ≠ auxK b := by
  intro h'
  exact h (Sum.inl.inj h')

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

instance instFintypeState (σP σQ : Type) [Fintype σP] [Fintype σQ] : Fintype (OurState σP σQ) :=
  Fintype.ofEquiv (Bool × Bool × Fin 3 × σP × σQ) (stateEquiv σP σQ).symm

def modStep (f : Fin 3) : Fin 3 := ⟨(f.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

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

lemma delimit_bitEncode (x : List Bool) :
    delimit (bitEncode x) =
      x.flatMap (fun b => [true, true, true, b, true, false]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons b t]
    change true :: true :: true :: b :: true :: false :: delimit (bitEncode t) =
      (fun b : Bool => [true, true, true, b, true, false]) b ++
        (t.flatMap (fun b => [true, true, true, b, true, false]) ++ [false])
    rw [ih]
    simp [List.append_assoc]


-- ===== Phase statements =====

def pushAuxTokens (P Q : FinTM2) (a : AuxK) : ℕ → OurStmt P Q → OurStmt P Q
  | 0, q => q
  | n + 1, q =>
    push (auxK (KP := P.K) (KQ := Q.K) a) (fun _ => true)
      (pushAuxTokens P Q a n q)

def phaseStmt (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)
    (p : Phase) : OurStmt P Q :=
  match p with
  | .parseS =>
    peek (auxK aInp)
      (fun s o => { s with flag :=
        (match o with | some false => true | _ => false) })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phParseSTerm))
        (goto (fun _ => lp phParseSBlock)))
  | .parseSTerm =>
    pop (auxK aInp) (fun s _ => s)
      (push (auxK aCnt) (fun _ => true)
        (goto (fun _ => lp phParseBits)))
  | .parseSBlock =>
    pop (auxK aInp) (fun s _ => s)
      (pop (auxK aInp) (fun s _ => s)
        (pop (auxK aInp) (fun s _ => s)
          (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
            (pop (auxK aInp) (fun s _ => s)
              (pop (auxK aInp) (fun s _ => s)
                (push (auxK aSt) (fun s => s.sym)
                  (push (auxK aCnt) (fun _ => true)
                    (push (auxK aCnt) (fun _ => true)
                      (push (auxK aCnt) (fun _ => true)
                        (push (auxK aCnt) (fun _ => true)
                          (push (auxK aCnt) (fun _ => true)
                            (push (auxK aCnt) (fun _ => true)
                              (goto (fun _ => lp phParseS))))))))))))))
  | .parseBits =>
    peek (auxK aInp) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phBitsMove))
        (goto (fun _ => lp phParseBitsBlock)))
  | .parseBitsBlock =>
    pop (auxK aInp) (fun s _ => s)
      (pop (auxK aInp) (fun s o => { s with sym := o.getD false })
        (pop (auxK aInp) (fun s _ => s)
          (push (auxK aTempB) (fun s => s.sym)
            (push (auxK aCnt) (fun _ => true)
              (push (auxK aCnt) (fun _ => true)
                (push (auxK aCnt) (fun _ => true)
                  (goto (fun _ => lp phParseBits))))))))
  | .bitsMove =>
    pop (auxK aTempB)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phSetup))
        (push (auxK aBits) (fun s => s.sym)
          (goto (fun _ => lp phBitsMove))))
  | .setup =>
    load (fun s => { s with flag := false, sym := false })
      (push (auxK aCnt) (fun _ => true)
        (push (auxK aCnt) (fun _ => true)
          (push (auxK aCap) (fun _ => true)
            (pushAuxTokens P Q aDeg D (goto (fun _ => lp phMulStart))))))
  | .mulStart =>
    pop (auxK aDeg) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCmpState))
        (goto (fun _ => lp phCapLoop)))
  | .capLoop =>
    pop (auxK aCap) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phMoveNew))
        (goto (fun _ => lp phCopyLoad)))
  | .copyLoad =>
    pop (auxK aCnt)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phRestoreM))
        (push (auxK aCapNew) (fun s => s.sym)
          (push (auxK aTempM) (fun s => s.sym)
            (goto (fun _ => lp phCopyLoad)))))
  | .restoreM =>
    pop (auxK aTempM)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCapLoop))
        (push (auxK aCnt) (fun s => s.sym)
          (goto (fun _ => lp phRestoreM))))
  | .moveNew =>
    pop (auxK aCapNew)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phMulStart))
        (push (auxK aCap) (fun s => s.sym)
          (goto (fun _ => lp phMoveNew))))
  | .cmpState =>
    pop (auxK aSt)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCmpRestoreCap))
        (push (auxK aTmp1) (fun s => s.sym)
          (goto (fun _ => lp phCmpCap))))
  | .cmpCap =>
    pop (auxK aCap)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phAbortStart))
        (push (auxK aTmp2) (fun s => s.sym)
          (goto (fun _ => lp phCmpState))))
  | .cmpRestoreCap =>
    pop (auxK aTmp2)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCmpRestoreState))
        (push (auxK aCap) (fun s => s.sym)
          (goto (fun _ => lp phCmpRestoreCap))))
  | .cmpRestoreState =>
    pop (auxK aTmp1)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phLoopTop))
        (push (auxK aSt) (fun s => s.sym)
          (goto (fun _ => lp phCmpRestoreState))))
  | .loopTop =>
    pop (auxK aBits)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phQBlocks))
        (goto (fun _ => lp phPInit)))
  | .pInit =>
    push (embedKPin P.k₀) (fun s => pinIn.symm s.sym)
      (push (embedKPin P.k₀) (fun _ => pinIn.symm false)
        (goto (fun _ => lp phPBlocks)))
  | .pBlocks =>
    pop (auxK aSt)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phPStart))
        (push (embedKPin P.k₀) (fun _ => pinIn.symm false)
          (push (embedKPin P.k₀) (fun _ => pinIn.symm true)
            (push (embedKPin P.k₀) (fun s => pinIn.symm s.sym)
              (push (embedKPin P.k₀) (fun _ => pinIn.symm true)
                (push (embedKPin P.k₀) (fun _ => pinIn.symm true)
                  (push (embedKPin P.k₀) (fun _ => pinIn.symm true)
                    (goto (fun _ => lp phPBlocks)))))))))
  | .pStart =>
    load (fun s => { s with pinv := P.initialState })
      (goto (fun _ => lpinP (ΛQ := Q.Λ) P.main))
  | .pinExtract =>
    pop (embedKPin P.k₁) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phCmpState))
        (goto (fun _ => lp phPinBit)))
  | .pinBit =>
    pop (embedKPin P.k₁) (fun s o => { s with sym := (o.map pinOut).getD false })
      (pop (embedKPin P.k₁) (fun s _ => s)
        (push (auxK aSt) (fun s => s.sym)
          (goto (fun _ => lp phPinExtract))))
  | .qBlocks =>
    pop (auxK aSt)
      (fun s o => { s with flag := o.isNone, sym := o.getD false })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phQStart))
        (push (embedKQ Q.k₀) (fun _ => dIn.symm false)
          (push (embedKQ Q.k₀) (fun s => dIn.symm s.sym)
            (push (embedKQ Q.k₀) (fun _ => dIn.symm true)
              (goto (fun _ => lp phQBlocks))))))
  | .qStart =>
    load (fun s => { s with dvar := Q.initialState })
      (goto (fun _ => lblD (ΛP := P.Λ) Q.main))
  | .dDone =>
    pop (embedKQ Q.k₁) (fun s o => { s with sym := (o.map dOut).getD false })
      (goto (fun _ => lp phClearInp))
  | .abortStart =>
    load (fun s => { s with sym := false }) (goto (fun _ => lp phClearInp))
  | .clearInp =>
    pop (auxK aInp) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearSt)) (goto (fun _ => lp phClearInp)))
  | .clearSt =>
    pop (auxK aSt) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearBits)) (goto (fun _ => lp phClearSt)))
  | .clearBits =>
    pop (auxK aBits) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearTempB)) (goto (fun _ => lp phClearBits)))
  | .clearTempB =>
    pop (auxK aTempB) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearCnt)) (goto (fun _ => lp phClearTempB)))
  | .clearCnt =>
    pop (auxK aCnt) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearCap)) (goto (fun _ => lp phClearCnt)))
  | .clearCap =>
    pop (auxK aCap) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearCapNew)) (goto (fun _ => lp phClearCap)))
  | .clearCapNew =>
    pop (auxK aCapNew) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearDeg)) (goto (fun _ => lp phClearCapNew)))
  | .clearDeg =>
    pop (auxK aDeg) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearTmp1)) (goto (fun _ => lp phClearDeg)))
  | .clearTmp1 =>
    pop (auxK aTmp1) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearTmp2)) (goto (fun _ => lp phClearTmp1)))
  | .clearTmp2 =>
    pop (auxK aTmp2) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phClearTempM)) (goto (fun _ => lp phClearTmp2)))
  | .clearTempM =>
    pop (auxK aTempM) (fun s o => { s with flag := o.isNone })
      (branch (fun s => s.flag)
        (goto (fun _ => lp phEmitOut)) (goto (fun _ => lp phClearTempM)))
  | .emitOut =>
    push (auxK aOut) (fun s => s.sym)
      (load (fun _ => initialOurState P Q) halt)

def ourProgram (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    OurL P.Λ Q.Λ → OurStmt P Q
  | Sum.inl p => phaseStmt P Q D pinIn pinOut dIn dOut p
  | Sum.inr (Sum.inl l) => embedStmtP P Q (P.m l)
  | Sum.inr (Sum.inr l) => embedStmtQ P Q (Q.m l)

def buildOurTM (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) : FinTM2 where
  K := OurK P.K Q.K
  k₀ := auxK aInp
  k₁ := auxK aOut
  Γ := OurΓ P.Γ Q.Γ
  Λ := OurL P.Λ Q.Λ
  main := lp phParseS
  σ := OurState P.σ Q.σ
  initialState := initialOurState P Q
  m := ourProgram P Q D pinIn pinOut dIn dOut
  Γk₀Fin := by
    change Fintype Bool
    infer_instance

abbrev ourStep (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    Turing.TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) →
    Option (Turing.TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) :=
  Turing.TM2.step (buildOurTM P Q D pinIn pinOut dIn dOut).m

-- ===== Generic machine lemmas =====

section MachineLemmas

variable {P Q : FinTM2} {D : ℕ}
  (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
  (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)

lemma step_phase (p : Phase) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp p), var := s, stk := S } =
      some (TM2.stepAux (phaseStmt P Q D pinIn pinOut dIn dOut p) s S) := by
  simp [buildOurTM, ourProgram, FinTM2.step, Turing.TM2.step, lp]
  rfl

lemma step_pin (l : P.Λ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lpinP (ΛQ := Q.Λ) l), var := s, stk := S } =
      some (TM2.stepAux (embedStmtP P Q (P.m l)) s S) := by
  simp [buildOurTM, ourProgram, FinTM2.step, Turing.TM2.step, lpinP]
  rfl

lemma step_d (lq : Q.Λ) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lblD (ΛP := P.Λ) lq), var := s, stk := S } =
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

def liftLabelP (l : Option P.Λ) : Option (OurL P.Λ Q.Λ) :=
  match l with
  | some x => some (lpinP (ΛQ := Q.Λ) x)
  | none => some (lp phPinExtract)

def SimP (c : TM2.Cfg P.Γ P.Λ P.σ)
    (oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) : Prop :=
  oc.l = liftLabelP (P := P) (Q := Q) c.l ∧
  oc.var.pinv = c.var ∧
  (∀ k, oc.stk (embedKPin k) = c.stk k)

def RestP (o0 o1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) : Prop :=
  o1.var.flag = o0.var.flag ∧
  o1.var.sym = o0.var.sym ∧
  o1.var.mod3 = o0.var.mod3 ∧
  o1.var.dvar = o0.var.dvar ∧
  (∀ a : AuxK, o1.stk (auxK a) = o0.stk (auxK a)) ∧
  (∀ k : Q.K, o1.stk (embedKQ k) = o0.stk (embedKQ k))

lemma RestP_refl (o : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) :
    RestP (P := P) (Q := Q) o o := by
  simp [RestP]

lemma RestP_trans {o0 o1 o2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    (h1 : RestP (P := P) (Q := Q) o0 o1) (h2 : RestP (P := P) (Q := Q) o1 o2) :
    RestP (P := P) (Q := Q) o0 o2 := by
  rcases h1 with ⟨a1,b1,c1,d1,e1,f1⟩
  rcases h2 with ⟨a2,b2,c2,d2,e2,f2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, a1]
  · rw [b2, b1]
  · rw [c2, c1]
  · rw [d2, d1]
  · intro a; rw [e2 a, e1 a]
  · intro k; rw [f2 k, f1 k]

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

lemma simP_step {c : TM2.Cfg P.Γ P.Λ P.σ}
    {oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    (h : SimP (P := P) (Q := Q) c oc) (l : P.Λ) (hcl : c.l = some l) :
    let c' := TM2.stepAux (P.m l) c.var c.stk
    let oc' : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := liftLabelP (P := P) (Q := Q) c'.l,
        var := { oc.var with pinv := c'.var },
        stk := mergeP c'.stk oc.stk }
    (ourStep P Q D pinIn pinOut dIn dOut) oc = some oc' ∧ SimP (P := P) (Q := Q) c' oc' ∧
      RestP (P := P) (Q := Q) oc oc' := by
  rcases oc with ⟨lbl, var, stk⟩
  rcases h with ⟨hlbl, hvar, hstk⟩
  dsimp only at hlbl hvar hstk
  have hread : readP (P := P) (Q := Q) stk = c.stk := by
    funext k; exact hstk k
  have hlbl' : lbl = some (lpinP (ΛQ := Q.Λ) l) := by
    rw [hlbl, hcl]; rfl
  subst hlbl'
  have hvar' : var.pinv = c.var := hvar
  have hstep := step_pin (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut l var stk
  have hcorr := embedStmtP_correct (P := P) (Q := Q) (P.m l) var.pinv stk var
  have hself : ({ var with pinv := var.pinv } : OurState P.σ Q.σ) = var := rfl
  rw [hself] at hcorr
  have hcval : TM2.stepAux (P.m l) var.pinv (readP (P := P) (Q := Q) stk) =
      TM2.stepAux (P.m l) c.var c.stk := by
    rw [hread, hvar']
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

lemma Pstep_none (c : TM2.Cfg P.Γ P.Λ P.σ) (hl : c.l = none) :
    P.step c = none := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

lemma Pstep_some (c : TM2.Cfg P.Γ P.Λ P.σ) (l : P.Λ) (hl : c.l = some l) :
    P.step c = some (TM2.stepAux (P.m l) c.var c.stk) := by
  cases c with
  | mk cl cv cs =>
    dsimp only at hl
    subst cl
    rfl

lemma simP_iterate (n : ℕ) :
    ∀ {c : TM2.Cfg P.Γ P.Λ P.σ}
      {oc : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
      {c' : TM2.Cfg P.Γ P.Λ P.σ},
      SimP (P := P) (Q := Q) c oc →
      (flip bind P.step)^[n] (some c) = some c' →
      ∃ oc', (flip bind (ourStep P Q D pinIn pinOut dIn dOut))^[n] (some oc) = some oc' ∧
        SimP (P := P) (Q := Q) c' oc' ∧ RestP (P := P) (Q := Q) oc oc' := by
  induction n with
  | zero =>
    intro c oc c' hsim hP
    simp only [Function.iterate_zero_apply] at hP
    cases hP
    exact ⟨oc, rfl, hsim, RestP_refl oc⟩
  | succ n ih =>
    intro c oc c' hsim hP
    rw [Function.iterate_succ_apply] at hP
    cases hl : c.l with
    | none =>
      have hnone : (flip bind P.step) (some c) = none := by
        simp only [flip, Option.bind_some]
        exact Pstep_none (P := P) c hl
      rw [hnone, iterate_none] at hP
      simp at hP
    | some l =>
      let c1 : TM2.Cfg P.Γ P.Λ P.σ := TM2.stepAux (P.m l) c.var c.stk
      have hstepP : (flip bind P.step) (some c) = some c1 := by
        simp only [flip, Option.bind_some]
        exact Pstep_some (P := P) c l hl
      rw [hstepP] at hP
      have hstepO := simP_step (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut hsim l hl
      rcases hstepO with ⟨hTMstep, hsim1, hrest1⟩
      let oc1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := liftLabelP (P := P) (Q := Q) c1.l,
          var := { oc.var with pinv := c1.var },
          stk := mergeP c1.stk oc.stk }
      have hTMstep' : (ourStep P Q D pinIn pinOut dIn dOut) oc = some oc1 := by
        simpa [c1, oc1] using hTMstep
      have hrest1' : RestP (P := P) (Q := Q) oc oc1 := by
        simpa [c1, oc1] using hrest1
      have hiterO : (flip bind (ourStep P Q D pinIn pinOut dIn dOut)) (some oc) = some oc1 := by
        simp only [flip, Option.bind_some]
        exact hTMstep'
      rw [Function.iterate_succ_apply, hiterO]
      rcases ih hsim1 hP with ⟨oc', hoc', hsim', hrest'⟩
      exact ⟨oc', hoc', hsim', RestP_trans hrest1' hrest'⟩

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
    (ourStep P Q D pinIn pinOut dIn dOut) oc = some oc' ∧ SimQ (P := P) (Q := Q) c' oc' ∧
      RestQ (P := P) (Q := Q) oc oc' := by
  rcases oc with ⟨lbl, var, stk⟩
  rcases h with ⟨hlbl, hvar, hstk⟩
  dsimp only at hlbl hvar hstk
  have hread : readQ (P := P) (Q := Q) stk = c.stk := by
    funext k; exact hstk k
  have hlbl' : lbl = some (lblD (ΛP := P.Λ) l) := by
    rw [hlbl, hcl]; rfl
  subst hlbl'
  have hstep := step_d (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut l var stk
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
      ∃ oc', (flip bind (ourStep P Q D pinIn pinOut dIn dOut))^[n] (some oc) = some oc' ∧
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
      have hstepO := simQ_step (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut hsim l hl
      rcases hstepO with ⟨hTMstep, hsim1, hrest1⟩
      let oc1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := liftLabelQ (P := P) (Q := Q) c1.l,
          var := { oc.var with dvar := c1.var },
          stk := mergeQ c1.stk oc.stk }
      have hTMstep' : (ourStep P Q D pinIn pinOut dIn dOut) oc = some oc1 := by
        simpa [c1, oc1] using hTMstep
      have hrest1' : RestQ (P := P) (Q := Q) oc oc1 := by
        simpa [c1, oc1] using hrest1
      have hiterO : (flip bind (ourStep P Q D pinIn pinOut dIn dOut)) (some oc) = some oc1 := by
        simp only [flip, Option.bind_some]
        exact hTMstep'
      rw [Function.iterate_succ_apply, hiterO]
      rcases ih hsim1 hP with ⟨oc', hoc', hsim', hrest'⟩
      exact ⟨oc', hoc', hsim', RestQ_trans hrest1' hrest'⟩

lemma simP_evals {c0 : TM2.Cfg P.Γ P.Λ P.σ}
    {oc0 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    {cF : TM2.Cfg P.Γ P.Λ P.σ} {m : ℕ}
    (hsim : SimP (P := P) (Q := Q) c0 oc0)
    (h : EvalsIn P.step c0 (some cF) m) :
    ∃ ocF, EvalsIn (ourStep P Q D pinIn pinOut dIn dOut) oc0 (some ocF) m ∧
      SimP (P := P) (Q := Q) cF ocF ∧ RestP (P := P) (Q := Q) oc0 ocF := by
  rcases h with ⟨e⟩
  rcases simP_iterate (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut e.steps hsim e.evals_in_steps with
    ⟨ocF, hiter, hsimF, hrest⟩
  exact ⟨ocF, ⟨⟨⟨e.steps, hiter⟩, e.steps_le_m⟩⟩, hsimF, hrest⟩

lemma simQ_evals {c0 : TM2.Cfg Q.Γ Q.Λ Q.σ}
    {oc0 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)}
    {cF : TM2.Cfg Q.Γ Q.Λ Q.σ} {m : ℕ}
    (hsim : SimQ (P := P) (Q := Q) c0 oc0)
    (h : EvalsIn Q.step c0 (some cF) m) :
    ∃ ocF, EvalsIn (ourStep P Q D pinIn pinOut dIn dOut) oc0 (some ocF) m ∧
      SimQ (P := P) (Q := Q) cF ocF ∧ RestQ (P := P) (Q := Q) oc0 ocF := by
  rcases h with ⟨e⟩
  rcases simQ_iterate (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut e.steps hsim e.evals_in_steps with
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
noncomputable def boundPoly2 (C E : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (Polynomial.X + 2) ^ E

lemma boundPoly2_eval (C E N : ℕ) :
    (boundPoly2 C E).eval N = C * (N + 2) ^ E := by
  simp [boundPoly2, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

lemma linear_le_pow6 (M : ℕ) (hM : 3 ≤ M) : 100 * M + 100 ≤ M ^ 6 := by
  have h37 : 3 ^ 7 ≤ M ^ 7 := Nat.pow_le_pow_left hM 7
  norm_num at h37
  have hpow : M ^ 6 = M ^ 5 * M := by
    rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_succ]
  have h35 : 3 ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left hM 5
  norm_num at h35
  have h1 : 243 * M ≤ M ^ 5 * M := Nat.mul_le_mul_right M h35
  have h2 : 100 * M + 100 ≤ 243 * M := by omega
  calc 100 * M + 100 ≤ 243 * M := h2
    _ ≤ M ^ 5 * M := h1
    _ = M ^ 6 := hpow.symm

lemma linear_le_pow8 (M : ℕ) (hM : 3 ≤ M) : 1000 * M + 100 ≤ M ^ 8 := by
  have h37 : 3 ^ 7 ≤ M ^ 7 := Nat.pow_le_pow_left hM 7
  norm_num at h37
  have hpow : M ^ 8 = M ^ 7 * M := by
    rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
  have h1 : 2187 * M ≤ M ^ 7 * M := Nat.mul_le_mul_right M h37
  have h2 : 1000 * M + 100 ≤ 2187 * M := by omega
  calc 1000 * M + 100 ≤ 2187 * M := h2
    _ ≤ M ^ 7 * M := h1
    _ = M ^ 8 := hpow.symm

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

lemma le_cube_of_le_mul (S c x : ℕ) (hS : 10 ≤ S) (hc : c ≤ 100) (hx : x ≤ c * S) :
    x ≤ 1000000 * S ^ 3 := by
  have hS1 : 1 ≤ S := by omega
  have h100 : 100 ≤ S * S := Nat.le_trans (by norm_num) (Nat.mul_le_mul hS hS)
  have hcS : c * S ≤ 100 * S := Nat.mul_le_mul_right S hc
  have hcube : 100 * S ≤ S ^ 3 := by
    calc 100 * S ≤ (S * S) * S := Nat.mul_le_mul_right S h100
      _ = S ^ 3 := by ring
  have hbig : S ^ 3 ≤ 1000000 * S ^ 3 := by omega
  exact le_trans hx (le_trans hcS (le_trans hcube hbig))


lemma le_pow20_absorb (B x : ℕ) (hB : 10 ≤ B) (hx : x ≤ B) :
    x ≤ 1000000 * B ^ 20 := by
  have hB1 : 1 ≤ B := by omega
  have h1 : B ≤ B ^ 20 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 20 := Nat.pow_le_pow_right hB1 (by omega)
  have h2 : B ^ 20 ≤ 1000000 * B ^ 20 := by omega
  exact le_trans hx (le_trans h1 h2)

lemma mul_le_pow20_absorb (B a b : ℕ) (hB : 10 ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    a * b ≤ 1000000 * B ^ 20 := by
  have hB1 : 1 ≤ B := by omega
  have h1 : a * b ≤ B * B := Nat.mul_le_mul ha hb
  have h2 : B * B = B ^ 2 := (pow_two B).symm
  have h3 : B ^ 2 ≤ B ^ 20 := Nat.pow_le_pow_right hB1 (by omega)
  have h4 : B ^ 20 ≤ 1000000 * B ^ 20 := by omega
  calc a * b ≤ B * B := h1
    _ = B ^ 2 := h2
    _ ≤ B ^ 20 := h3
    _ ≤ 1000000 * B ^ 20 := h4

lemma le_cube_absorb (S x : ℕ) (hS : 10 ≤ S) (hx : x ≤ S) :
    x ≤ 1000000 * S ^ 3 := by
  have hS1 : 1 ≤ S := by omega
  have h1 : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by omega)
  have h2 : S ^ 3 ≤ 1000000 * S ^ 3 := by omega
  exact le_trans hx (le_trans h1 h2)

lemma mul_le_cube_absorb (S a b : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    a * b ≤ 1000000 * S ^ 3 := by
  have hS1 : 1 ≤ S := by omega
  have h1 : a * b ≤ S * S := Nat.mul_le_mul ha hb
  have h2 : S * S = S ^ 2 := (pow_two S).symm
  have h3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ hS1
      _ = S ^ 3 := by ring
  have h4 : S ^ 3 ≤ 1000000 * S ^ 3 := by omega
  calc a * b ≤ S * S := h1
    _ = S ^ 2 := h2
    _ ≤ S ^ 3 := h3
    _ ≤ 1000000 * S ^ 3 := h4


def foldLoop (cap : ℕ) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) : ℕ → List Bool → List Bool → Bool
  | 0, st, bs => if st.length ≤ cap ∧ bs = [] then out st else false
  | n + 1, st, bs =>
    if st.length ≤ cap then
      match bs with
      | [] => out st
      | b :: rest => foldLoop cap step out n (step (st, b)) rest
    else false

lemma foldLoop_false_of_len (cap : ℕ) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) (bs : List Bool) (st : List Bool)
    (h : cap < st.length) :
    foldLoop cap step out bs.length st bs = false := by
  cases bs with
  | nil => simp [foldLoop, Nat.not_le.mpr h]
  | cons b rest =>
    have hlen : (b :: rest).length = rest.length + 1 := rfl
    rw [hlen]
    simp [foldLoop, Nat.not_le.mpr h]

lemma foldLoop_nil (cap : ℕ) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) (st : List Bool) (h : st.length ≤ cap) :
    foldLoop cap step out 0 st [] = out st := by
  simp [foldLoop, h]

lemma foldLoop_cons (cap : ℕ) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) (b : Bool) (rest : List Bool)
    (st : List Bool) (h : st.length ≤ cap) :
    foldLoop cap step out (b :: rest).length st (b :: rest) =
      foldLoop cap step out rest.length (step (st, b)) rest := by
  have hlen : (b :: rest).length = rest.length + 1 := rfl
  rw [hlen]
  simp [foldLoop, h]

lemma foldLoop_correct (cap : ℕ) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) (bs : List Bool) (st : List Bool)
    (hb : ∀ pre rest : List Bool, pre ++ rest = bs →
      (pre.foldl (fun st bit => step (st, bit)) st).length ≤ cap) :
    foldLoop cap step out bs.length st bs =
      out (bs.foldl (fun st bit => step (st, bit)) st) := by
  induction bs generalizing st with
  | nil =>
    have hst : st.length ≤ cap := by
      have := hb [] [] rfl
      simpa using this
    simp [foldLoop_nil cap step out st hst]
  | cons b rest ih =>
    have hst : st.length ≤ cap := by
      have := hb [] (b :: rest) rfl
      simpa using this
    rw [foldLoop_cons cap step out b rest st hst]
    have hb' : ∀ pre rest' : List Bool, pre ++ rest' = rest →
        (pre.foldl (fun st bit => step (st, bit)) (step (st, b))).length ≤ cap := by
      intro pre rest' hs
      have h := hb (b :: pre) rest' (by simp [hs])
      simpa [List.foldl_cons] using h
    rw [ih (step (st, b)) hb']
    simp [List.foldl_cons]


end MachineLemmas

section PhaseLemmas

@[simp] lemma upd_self_aux {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (auxK a) = v := by
  simp +decide [upd_apply]

@[simp] lemma upd_aux_aux {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a b : AuxK)
    (h : a ≠ b) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (auxK b) = S (auxK b) := by
  rw [upd_apply, dif_neg]
  exact Ne.symm (auxK_ne (KP := P.K) (KQ := Q.K) h)

@[simp] lemma upd_aux_embedQ {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) (k : Q.K) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (embedKQ k) =
      S (embedKQ k) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedQ_aux {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K) (v : List (Q.Γ k)) (a : AuxK) :
    Function.update S (embedKQ k) v (auxK (KP := P.K) (KQ := Q.K) a) =
      S (auxK a) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedQ_self {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K) (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKQ k) = v := by
  simp +decide [upd_apply]

@[simp] lemma upd_embedQ_ne {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k k' : Q.K)
    (h : k' ≠ k) (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKQ k') = S (embedKQ k') := by
  rw [upd_apply, dif_neg]
  intro he
  cases he
  exact h rfl

@[simp] lemma upd_aux_embedP {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (a : AuxK) (k : P.K) (v : List Bool) :
    Function.update S (auxK (KP := P.K) (KQ := Q.K) a) v (embedKPin k) =
      S (embedKPin k) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedP_aux {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : P.K) (v : List (P.Γ k)) (a : AuxK) :
    Function.update S (embedKPin k) v (auxK (KP := P.K) (KQ := Q.K) a) =
      S (auxK a) := by
  rw [upd_apply, dif_neg]
  intro h
  cases h

@[simp] lemma upd_embedP_self {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : P.K) (v : List (P.Γ k)) :
    Function.update S (embedKPin k) v (embedKPin k) = v := by
  simp +decide [upd_apply]

@[simp] lemma upd_embedP_ne {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k k' : P.K)
    (h : k' ≠ k) (v : List (P.Γ k)) :
    Function.update S (embedKPin k) v (embedKPin k') = S (embedKPin k') := by
  rw [upd_apply, dif_neg]
  intro he
  cases he
  exact h rfl

@[simp] lemma upd_embedP_embedQ {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : P.K) (k' : Q.K)
    (v : List (P.Γ k)) :
    Function.update S (embedKPin k) v (embedKQ k') = S (embedKQ k') := by
  rw [upd_apply, dif_neg]
  intro he
  cases he

@[simp] lemma upd_embedQ_embedP {P Q : FinTM2}
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (k : Q.K) (k' : P.K)
    (v : List (Q.Γ k)) :
    Function.update S (embedKQ k) v (embedKPin k') = S (embedKPin k') := by
  rw [upd_apply, dif_neg]
  intro he
  cases he

lemma upd_idem_gen {α : Type*} [DecidableEq α] {β : α → Sort*}
    (S : ∀ k, β k) (a : α) (v w : β a) :
    Function.update (Function.update S a v) a w = Function.update S a w := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp +decide [upd_apply]
  · simp +decide [upd_apply, hk]

lemma upd_comm_gen {α : Type*} [DecidableEq α] {β : α → Sort*}
    (S : ∀ k, β k) (a b : α) (h : a ≠ b) (v : β a) (w : β b) :
    Function.update (Function.update S a v) b w =
      Function.update (Function.update S b w) a v := by
  funext k
  by_cases hka : k = a
  · subst k
    have hba : b ≠ a := Ne.symm h
    simp +decide [upd_apply, h, hba]
  · by_cases hkb : k = b
    · subst k
      simp +decide [upd_apply, h, hka]
    · simp +decide [upd_apply, hka, hkb]

lemma upd_two_overwrite_gen {α : Type*} [DecidableEq α] {β : α → Sort*}
    (S : ∀ k, β k) (a b : α) (h : a ≠ b)
    (v1 : β a) (v2 : β b) (v3 : β a) (v4 : β b) :
    Function.update (Function.update (Function.update (Function.update S a v1) b v2) a v3) b v4 =
      Function.update (Function.update S a v3) b v4 := by
  have h1 : Function.update (Function.update (Function.update S a v1) b v2) a v3 =
      Function.update (Function.update S a v3) b v2 := by
    rw [upd_comm_gen (Function.update S a v1) b a (Ne.symm h) v2 v3]
    rw [upd_idem_gen S a v1 v3]
  rw [h1, upd_idem_gen (Function.update S a v3) b v2 v4]


lemma cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type}
    {a b : TM2.Cfg Γ Λ σ} (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) :
    a = b := by
  cases a
  cases b
  simp_all

section GenericLoops

variable {P Q : FinTM2} (D : ℕ)
  (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
  (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool)

lemma evals_moveAux
    (ph done : Phase) (src dst : AuxK)
    (hne : auxK (KP := P.K) (KQ := Q.K) src ≠ auxK dst)
    (hnil : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)),
       S (auxK src) = [] →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp done), var := { s with flag := true, sym := false },
              stk := Function.update S (auxK src) [] })
    (hcons : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (t : List Bool),
       S (auxK src) = b :: t →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp ph), var := { s with flag := false, sym := b },
              stk := Function.update (Function.update S (auxK src) t) (auxK dst)
                (b :: S (auxK dst)) })
    (L : List Bool) (E : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hsrc : S (auxK src) = L) (hdst : S (auxK dst) = E) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp ph), var := s, stk := S }
      (some { l := some (lp done), var := { s with flag := true, sym := false },
              stk := Function.update (Function.update S (auxK src) []) (auxK dst)
                (L.reverse ++ E) })
      (L.length + 1) := by
  induction L generalizing s S E with
  | nil =>
    have hstk : Function.update (Function.update S (auxK src) []) (auxK dst) E =
        Function.update S (auxK src) [] := by
      funext x
      by_cases hx : x = auxK dst
      · subst hx
        simp +decide [upd_apply, Ne.symm hne, hdst]
      · rw [upd_apply, dif_neg hx]
    have hstep := hnil s S hsrc
    have hstep' : (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp ph), var := s, stk := S } =
        some { l := some (lp done), var := { s with flag := true, sym := false },
               stk := Function.update (Function.update S (auxK src) []) (auxK dst) E } := by
      rw [hstep, hstk]
    exact evalsMono (evalsStep hstep') (by simp)
  | cons b t ih =>
    have hstep := hcons s S b t hsrc
    let S' : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S (auxK src) t) (auxK dst) (b :: E)
    have hS'src : S' (auxK src) = t := by
      change Function.update (Function.update S (auxK src) t) (auxK dst) (b :: E)
        (auxK src) = t
      rw [upd_apply, dif_neg hne, upd_apply, dif_pos rfl]
    have hS'dst : S' (auxK dst) = b :: E := by
      change Function.update (Function.update S (auxK src) t) (auxK dst) (b :: E)
        (auxK dst) = b :: E
      rw [upd_apply, dif_pos rfl]
    have ih' := ih (b :: E) { s with flag := false, sym := b } S' hS'src hS'dst
    have hstep_eq : Function.update (Function.update S (auxK src) t) (auxK dst)
        (b :: S (auxK dst)) = S' := by
      simp +decide [S', hdst]
    have hstep' : (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp ph), var := s, stk := S } =
        some { l := some (lp ph), var := { s with flag := false, sym := b },
               stk := S' } := by
      rw [hstep, hstep_eq]
    have hfirst := evalsStep hstep'
    have hcomp' := evalsTrans hfirst ih'
    have hstk : Function.update (Function.update S (auxK src) []) (auxK dst)
          ((b :: t).reverse ++ E) =
        Function.update (Function.update S' (auxK src) []) (auxK dst)
          (t.reverse ++ (b :: E)) := by
      have hrev : (b :: t).reverse ++ E = t.reverse ++ (b :: E) := by simp
      rw [hrev]
      funext x
      by_cases hxs : x = auxK src
      · subst hxs; simp +decide [upd_apply]
      · by_cases hxd : x = auxK dst
        · subst hxd; simp +decide [upd_apply]
        · simp +decide [upd_apply, hxs, hxd, S', hne]
    simpa +decide [← hstk, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomp'

lemma step_moveAux_nil
    (ph done : Phase) (src dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp ph)))))
    (hne : src ≠ dst)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true, sym := false },
             stk := Function.update S (auxK src) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) src) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_moveAux_cons
    (ph : Phase) (src dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp ph))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp ph)))))
    (hne : src ≠ dst)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp ph), var := { s with flag := false, sym := b },
             stk := Function.update (Function.update S (auxK src) t) (auxK dst)
               (b :: S (auxK dst)) } := by
  rw [step_phase]
  have hne' : auxK (KP := P.K) (KQ := Q.K) dst ≠ auxK src := by
    intro hc
    exact hne (Sum.inl.inj hc).symm
  simp +decide [hp, TM2.stepAux, h, upd_aux_aux, hne, hne']

lemma step_moveAux_done_nil
    (ph done : Phase) (src dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp ph)))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true, sym := false },
             stk := Function.update S (auxK src) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) src) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_moveAux_self_cons
    (ph done : Phase) (src dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp ph)))))
    (hne : src ≠ dst)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp ph), var := { s with flag := false, sym := b },
             stk := Function.update (Function.update S (auxK src) t) (auxK dst)
               (b :: S (auxK dst)) } := by
  rw [step_phase]
  have hne' : auxK (KP := P.K) (KQ := Q.K) dst ≠ auxK src := by
    intro hc
    exact hne (Sum.inl.inj hc).symm
  simp +decide [hp, TM2.stepAux, h, upd_aux_aux, hne, hne']

lemma evals_clearAux
    (ph done : Phase) (src : AuxK)
    (hnil : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)),
       S (auxK src) = [] →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp done), var := { s with flag := true },
              stk := Function.update S (auxK src) [] })
    (hcons : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (t : List Bool),
       S (auxK src) = b :: t →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp ph), var := { s with flag := false },
              stk := Function.update S (auxK src) t })
    (L : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hsrc : S (auxK src) = L) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp ph), var := s, stk := S }
      (some { l := some (lp done), var := { s with flag := true },
              stk := Function.update S (auxK src) [] })
      (L.length + 1) := by
  induction L generalizing s S with
  | nil =>
    have hstep := hnil s S hsrc
    exact evalsMono (evalsStep hstep) (by simp)
  | cons b t ih =>
    have hstep := hcons s S b t hsrc
    have h1 := evalsStep hstep
    have hS' : (Function.update S (auxK src) t) (auxK src) = t := by
      simp +decide [upd_apply]
    have ih' := ih { s with flag := false } (Function.update S (auxK src) t) hS'
    have hup : Function.update (Function.update S (auxK src) t) (auxK src) [] =
        Function.update S (auxK src) [] := upd_idem_gen S (auxK src) t []
    have hcomp := evalsTrans h1 ih'
    have hcomp' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp ph), var := s, stk := S }
        (some { l := some (lp done), var := { s with flag := true },
                stk := Function.update S (auxK src) [] })
        (1 + (t.length + 1)) := by
      have := hcomp
      rw [hup] at this
      simpa using this
    exact evalsMono hcomp' (by simp only [List.length_cons]; omega)

lemma step_clear_nil
    (ph done : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp ph))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true },
             stk := Function.update S (auxK a) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) a) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_clear_cons
    (ph : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp ph))
          (goto (fun _ => lp ph))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp ph), var := { s with flag := false },
             stk := Function.update S (auxK a) t } := by
  rw [step_phase]
  simp +decide [hp, TM2.stepAux, h, upd_apply]

lemma step_clear_done_nil
    (ph done1 done2 : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp done1))
          (goto (fun _ => lp done2))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done1), var := { s with flag := true },
             stk := Function.update S (auxK a) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) a) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_clear_done_cons
    (ph done : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp ph))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp ph), var := { s with flag := false },
             stk := Function.update S (auxK a) t } := by
  rw [step_phase]
  simp +decide [hp, TM2.stepAux, h, upd_apply]

lemma evals_copyAux
    (ph done : Phase) (src d1 d2 : AuxK)
    (hne1 : auxK (KP := P.K) (KQ := Q.K) src ≠ auxK d1)
    (hne2 : auxK (KP := P.K) (KQ := Q.K) src ≠ auxK d2)
    (hne12 : auxK (KP := P.K) (KQ := Q.K) d1 ≠ auxK d2)
    (hnil : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)),
       S (auxK src) = [] →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp done), var := { s with flag := true, sym := false },
              stk := Function.update S (auxK src) [] })
    (hcons : ∀ (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (b : Bool) (t : List Bool),
       S (auxK src) = b :: t →
       (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
       some { l := some (lp ph), var := { s with flag := false, sym := b },
              stk := Function.update (Function.update (Function.update S (auxK src) t)
                (auxK d1) (b :: S (auxK d1))) (auxK d2) (b :: S (auxK d2)) })
    (L E1 E2 : List Bool) (s : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hsrc : S (auxK src) = L) (hd1 : S (auxK d1) = E1) (hd2 : S (auxK d2) = E2) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp ph), var := s, stk := S }
      (some { l := some (lp done), var := { s with flag := true, sym := false },
              stk := Function.update (Function.update (Function.update S (auxK src) [])
                (auxK d1) (L.reverse ++ E1)) (auxK d2) (L.reverse ++ E2) })
      (L.length + 1) := by
  induction L generalizing s S E1 E2 with
  | nil =>
    have hstk : Function.update (Function.update (Function.update S (auxK src) [])
          (auxK d1) E1) (auxK d2) E2 = Function.update S (auxK src) [] := by
      funext x
      by_cases hx1 : x = auxK d1
      · subst hx1
        rw [upd_apply, dif_neg hne12, upd_apply, dif_pos rfl,
          upd_apply, dif_neg (Ne.symm hne1), ← hd1]
      · by_cases hx2 : x = auxK d2
        · subst hx2
          rw [upd_apply, dif_pos rfl, upd_apply, dif_neg (Ne.symm hne2), ← hd2]
        · rw [upd_apply, dif_neg hx2, upd_apply, dif_neg hx1]
    have hstep := hnil s S hsrc
    have hstep' : (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp ph), var := s, stk := S } =
        some { l := some (lp done), var := { s with flag := true, sym := false },
               stk := Function.update (Function.update (Function.update S (auxK src) [])
                 (auxK d1) E1) (auxK d2) E2 } := by
      rw [hstep, hstk]
    exact evalsMono (evalsStep hstep') (by simp)
  | cons b t ih =>
    have hstep := hcons s S b t hsrc
    let S' : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update (Function.update S (auxK src) t)
        (auxK d1) (b :: E1)) (auxK d2) (b :: E2)
    have hS'src : S' (auxK src) = t := by
      change Function.update (Function.update (Function.update S (auxK src) t)
        (auxK d1) (b :: E1)) (auxK d2) (b :: E2) (auxK src) = t
      rw [upd_apply, dif_neg hne2, upd_apply, dif_neg hne1, upd_apply, dif_pos rfl]
    have hS'd1 : S' (auxK d1) = b :: E1 := by
      change Function.update (Function.update (Function.update S (auxK src) t)
        (auxK d1) (b :: E1)) (auxK d2) (b :: E2) (auxK d1) = b :: E1
      rw [upd_apply, dif_neg hne12, upd_apply, dif_pos rfl]
    have hS'd2 : S' (auxK d2) = b :: E2 := by
      change Function.update (Function.update (Function.update S (auxK src) t)
        (auxK d1) (b :: E1)) (auxK d2) (b :: E2) (auxK d2) = b :: E2
      rw [upd_apply, dif_pos rfl]
    have ih' := ih (b :: E1) (b :: E2) { s with flag := false, sym := b } S' hS'src hS'd1 hS'd2
    have hstep_eq : Function.update (Function.update (Function.update S (auxK src) t)
        (auxK d1) (b :: S (auxK d1))) (auxK d2) (b :: S (auxK d2)) = S' := by
      simp +decide [S', hd1, hd2]
    have hstep' : (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp ph), var := s, stk := S } =
        some { l := some (lp ph), var := { s with flag := false, sym := b }, stk := S' } := by
      rw [hstep, hstep_eq]
    have hfirst := evalsStep hstep'
    have hcomp' := evalsTrans hfirst ih'
    have hstk : Function.update (Function.update (Function.update S (auxK src) [])
          (auxK d1) ((b :: t).reverse ++ E1)) (auxK d2) ((b :: t).reverse ++ E2) =
        Function.update (Function.update (Function.update S' (auxK src) [])
          (auxK d1) (t.reverse ++ (b :: E1))) (auxK d2) (t.reverse ++ (b :: E2)) := by
      have hrev : (b :: t).reverse = t.reverse ++ [b] := by simp
      rw [hrev, List.append_assoc, List.append_assoc]
      funext x
      by_cases hxs : x = auxK src
      · subst hxs
        simp +decide [upd_apply]
      · by_cases hxd1 : x = auxK d1
        · subst hxd1
          simp +decide [upd_apply, hne1, hne12]
        · by_cases hxd2 : x = auxK d2
          · subst hxd2
            simp +decide [upd_apply, hne2]
          · simp +decide [upd_apply, hxs, hxd1, hxd2, S', hne1, hne2, hne12]
    simpa +decide [← hstk, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomp'

lemma step_copyAux_nil
    (ph done : Phase) (src d1 d2 : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK d1) (fun s => s.sym)
            (push (auxK d2) (fun s => s.sym) (goto (fun _ => lp ph))))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true, sym := false },
             stk := Function.update S (auxK src) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) src) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_copyAux_cons
    (ph done : Phase) (src d1 d2 : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK src) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK d1) (fun s => s.sym)
            (push (auxK d2) (fun s => s.sym) (goto (fun _ => lp ph))))))
    (hne1 : src ≠ d1) (hne2 : src ≠ d2) (hne12 : d1 ≠ d2)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) src) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp ph), var := { s with flag := false, sym := b },
             stk := Function.update (Function.update (Function.update S (auxK src) t)
               (auxK d1) (b :: S (auxK d1))) (auxK d2) (b :: S (auxK d2)) } := by
  rw [step_phase]
  have hne1' : auxK (KP := P.K) (KQ := Q.K) src ≠ auxK d1 := auxK_ne hne1
  have hne2' : auxK (KP := P.K) (KQ := Q.K) src ≠ auxK d2 := auxK_ne hne2
  have hne12' : auxK (KP := P.K) (KQ := Q.K) d1 ≠ auxK d2 := auxK_ne hne12
  simp +decide [hp, TM2.stepAux, h, upd_apply, upd_aux_aux, auxK,
    hne1, hne2, hne12, Ne.symm hne1, Ne.symm hne2, Ne.symm hne12,
    hne1', hne2', hne12']


lemma step_auxPopFlag_nil
    (ph done nxt : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp nxt))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true },
             stk := Function.update S (auxK a) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) a) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_auxPopFlag_cons
    (ph done nxt : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp nxt))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp nxt), var := { s with flag := false },
             stk := Function.update S (auxK a) t } := by
  rw [step_phase]
  simp +decide [hp, TM2.stepAux, h, upd_apply]

lemma step_auxPopSym_nil
    (ph done nxt : Phase) (a dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp nxt)))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true, sym := false },
             stk := Function.update S (auxK a) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) a) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_auxPopSym_cons
    (ph done nxt : Phase) (a dst : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (push (auxK dst) (fun s => s.sym) (goto (fun _ => lp nxt)))))
    (hne : a ≠ dst)
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp nxt), var := { s with flag := false, sym := b },
             stk := Function.update (Function.update S (auxK a) t) (auxK dst)
               (b :: S (auxK dst)) } := by
  rw [step_phase]
  have hne' : auxK (KP := P.K) (KQ := Q.K) dst ≠ auxK a := by
    intro hc
    exact hne (Sum.inl.inj hc).symm
  simp +decide [hp, TM2.stepAux, h, upd_aux_aux, hne, hne']

lemma step_auxPopSymNoPush_nil
    (ph done nxt : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp nxt))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp done), var := { s with flag := true, sym := false },
             stk := Function.update S (auxK a) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) a) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [hp, TM2.stepAux, h, hu]

lemma step_auxPopSymNoPush_cons
    (ph done nxt : Phase) (a : AuxK)
    (hp : phaseStmt P Q D pinIn pinOut dIn dOut ph =
      pop (auxK a) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp done))
          (goto (fun _ => lp nxt))))
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (t : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) a) = b :: t) :
    (ourStep P Q D pinIn pinOut dIn dOut) { l := some (lp ph), var := s, stk := S } =
      some { l := some (lp nxt), var := { s with flag := false, sym := b },
             stk := Function.update S (auxK a) t } := by
  rw [step_phase]
  simp +decide [hp, TM2.stepAux, h, upd_apply]


lemma step_parseS_false
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseS), var := s, stk := S } =
      some { l := some (lp phParseSTerm), var := { s with flag := true }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseS, phParseSTerm, TM2.stepAux, h]

lemma step_parseS_true
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = true :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseS), var := s, stk := S } =
      some { l := some (lp phParseSBlock), var := { s with flag := false }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseS, phParseSBlock, TM2.stepAux, h]

lemma step_parseSTerm
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = b :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseSTerm), var := s, stk := S } =
      some { l := some (lp phParseBits), var := s,
             stk := Function.update (Function.update S (auxK aInp) rest)
                      (auxK aCnt) (true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseSTerm, phParseBits, TM2.stepAux, h, upd_apply,
    auxK_ne (by decide : aCnt ≠ aInp), upd_self_aux]

lemma step_parseSBlock
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (x1 x2 x3 b x5 x6 : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      x1 :: x2 :: x3 :: b :: x5 :: x6 :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseSBlock), var := s, stk := S } =
      some { l := some (lp phParseS), var := { s with sym := b },
             stk := Function.update (Function.update (Function.update S
                      (auxK aInp) rest) (auxK aSt) (b :: S (auxK aSt)))
                      (auxK aCnt)
                      (true :: true :: true :: true :: true :: true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseSBlock, phParseS, TM2.stepAux, h, upd_apply,
    auxK_ne (by decide : aSt ≠ aInp),
    auxK_ne (by decide : aCnt ≠ aInp),
    auxK_ne (by decide : aCnt ≠ aSt), upd_self_aux]

lemma step_parseBits_nil
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBits), var := s, stk := S } =
      some { l := some (lp phBitsMove), var := { s with flag := true }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseBits, phBitsMove, TM2.stepAux, h]

lemma step_parseBits_cons
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = b :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBits), var := s, stk := S } =
      some { l := some (lp phParseBitsBlock), var := { s with flag := false }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseBits, phParseBitsBlock, TM2.stepAux, h]

lemma step_parseBitsBlock
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (x1 b x3 : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aInp) = x1 :: b :: x3 :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBitsBlock), var := s, stk := S } =
      some { l := some (lp phParseBits), var := { s with sym := b },
             stk := Function.update (Function.update (Function.update S
                      (auxK aInp) rest) (auxK aTempB) (b :: S (auxK aTempB)))
                      (auxK aCnt)
                      (true :: true :: true :: S (auxK aCnt)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phParseBitsBlock, phParseBits, TM2.stepAux, h, upd_apply,
    auxK_ne (by decide : aTempB ≠ aInp),
    auxK_ne (by decide : aCnt ≠ aInp),
    auxK_ne (by decide : aCnt ≠ aTempB), upd_self_aux]


lemma evals_parseS (s bits : List Bool) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (St Ct : List Bool)
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
      delimit (bitEncode s) ++ bitEncode bits)
    (hSt : S (auxK aSt) = St) (hCnt : S (auxK aCnt) = Ct) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phParseS), var := s0, stk := S }
      (some { l := some (lp phParseBits), var := s',
              stk := Function.update (Function.update (Function.update S
                (auxK aInp) (bitEncode bits))
                (auxK aSt) (s.reverse ++ St))
                (auxK aCnt) (List.replicate (6 * s.length + 1) true ++ Ct) })
      (2 * s.length + 2) := by
  induction s generalizing s0 S St Ct with
  | nil =>
    have hinp : S (auxK (KP := P.K) (KQ := Q.K) aInp) = false :: bitEncode bits := by
      simpa +decide [bitEncode_nil, delimit_nil] using hInp
    have hstep1 := step_parseS_false (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S (bitEncode bits) hinp
    let s1 : OurState P.σ Q.σ := { s0 with flag := true }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseS), var := s0, stk := S }
        (some { l := some (lp phParseSTerm), var := s1, stk := S }) 1 :=
      evalsStep (by simpa +decide [s1] using hstep1)
    have hstep2 := step_parseSTerm (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s1 S false (bitEncode bits) hinp
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S (auxK aInp) (bitEncode bits))
        (auxK aCnt) (true :: S (auxK aCnt))
    have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseSTerm), var := s1, stk := S }
        (some { l := some (lp phParseBits), var := s1, stk := S2 }) 1 :=
      evalsStep (by simpa +decide [S2] using hstep2)
    refine ⟨s1, ?_⟩
    have hcomp := evalsTrans h1 h2
    have hstk : S2 = Function.update (Function.update (Function.update S
        (auxK aInp) (bitEncode bits)) (auxK aSt) (([].reverse : List Bool) ++ St))
        (auxK aCnt) (List.replicate (6 * ([] : List Bool).length + 1) true ++ Ct) := by
      funext k
      cases k with
      | inl a =>
        cases a with
        | inp => simp +decide [S2, upd_apply, auxK, aInp, aSt, aCnt]
        | out => simp +decide [S2, upd_apply, auxK, aOut]
        | st => simpa +decide [S2, upd_apply, auxK, aInp, aSt, aCnt] using hSt
        | bits => simp +decide [S2, upd_apply, auxK, aBits]
        | tempB => simp +decide [S2, upd_apply, auxK, aTempB]
        | cnt => simpa +decide [S2, upd_apply, auxK, aInp, aSt, aCnt]
            using congrArg (fun x : List Bool => true :: x) hCnt
        | cap => simp +decide [S2, upd_apply, auxK, aCap]
        | capNew => simp +decide [S2, upd_apply, auxK, aCapNew]
        | deg => simp +decide [S2, upd_apply, auxK, aDeg]
        | tmp1 => simp +decide [S2, upd_apply, auxK, aTmp1]
        | tmp2 => simp +decide [S2, upd_apply, auxK, aTmp2]
        | tempM => simp +decide [S2, upd_apply, auxK, aTempM]
      | inr k' => simp +decide [S2, upd_apply, auxK]
    rw [← hstk]
    simpa using hcomp
  | cons b t ih =>
    have hdel : delimit (bitEncode (b :: t)) =
        true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := by
      rw [bitEncode_cons b t]
      simp +decide [delimit_cons]
    have hinp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: true :: true :: b :: true :: false ::
          (delimit (bitEncode t) ++ bitEncode bits) := by
      have h := hInp
      rw [hdel] at h
      simpa +decide [List.append_assoc] using h
    have hstep1 := step_parseS_true (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S (true :: true :: b :: true :: false ::
        (delimit (bitEncode t) ++ bitEncode bits)) hinp
    let s1 : OurState P.σ Q.σ := { s0 with flag := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseS), var := s0, stk := S }
        (some { l := some (lp phParseSBlock), var := s1, stk := S }) 1 :=
      evalsStep (by simpa +decide [s1] using hstep1)
    have hstep2 := step_parseSBlock (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s1 S true true true b true false
      (delimit (bitEncode t) ++ bitEncode bits) hinp
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update (Function.update S (auxK aInp)
        (delimit (bitEncode t) ++ bitEncode bits))
        (auxK aSt) (b :: S (auxK aSt)))
        (auxK aCnt)
        (true :: true :: true :: true :: true :: true :: S (auxK aCnt))
    let s2 : OurState P.σ Q.σ := { s1 with sym := b }
    have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseSBlock), var := s1, stk := S }
        (some { l := some (lp phParseS), var := s2, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s2] using hstep2)
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) =
        delimit (bitEncode t) ++ bitEncode bits := by
      simp +decide [S1, upd_apply, auxK, aInp, aSt, aCnt]
    have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = b :: St := by
      simpa +decide [S1, upd_apply, auxK, aInp, aSt, aCnt]
        using congrArg (fun x : List Bool => b :: x) hSt
    have hS1cnt : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        true :: true :: true :: true :: true :: true :: Ct := by
      simpa +decide [S1, upd_apply, auxK, aInp, aSt, aCnt]
        using congrArg (fun x : List Bool =>
          true :: true :: true :: true :: true :: true :: x) hCnt
    obtain ⟨s', hev⟩ := ih s2 S1 (b :: St)
      (true :: true :: true :: true :: true :: true :: Ct)
      hS1inp hS1st hS1cnt
    refine ⟨s', ?_⟩
    have hcomp := evalsTrans h1 (evalsTrans h2 hev)
    have hsteps : 1 + (1 + (2 * t.length + 2)) = 2 * (b :: t).length + 2 := by
      rw [List.length_cons]
      ring
    have hstk : Function.update (Function.update (Function.update S1
          (auxK aInp) (bitEncode bits))
          (auxK aSt) (t.reverse ++ (b :: St)))
          (auxK aCnt)
          (List.replicate (6 * t.length + 1) true ++
            (true :: true :: true :: true :: true :: true :: Ct)) =
        Function.update (Function.update (Function.update S
          (auxK aInp) (bitEncode bits))
          (auxK aSt) ((b :: t).reverse ++ St))
          (auxK aCnt)
          (List.replicate (6 * (b :: t).length + 1) true ++ Ct) := by
      have hrep : List.replicate (6 * t.length + 1) true ++
          (true :: true :: true :: true :: true :: true :: Ct) =
          List.replicate (6 * (b :: t).length + 1) true ++ Ct := by
        have hexp : 6 * (b :: t).length + 1 = (6 * t.length + 1) + 6 := by
          rw [List.length_cons]; ring
        rw [hexp, List.replicate_add]
        simp +decide [List.replicate_add, List.append_assoc]
      funext k
      cases k with
      | inl a =>
        cases a with
        | inp => simp +decide [S1, upd_apply, auxK, aInp]
        | st => simp +decide [S1, upd_apply, auxK, aInp, aSt, aCnt, List.reverse_cons, List.append_assoc]
        | bits => simp +decide [S1, upd_apply, auxK, aBits]
        | tempB => simp +decide [S1, upd_apply, auxK, aTempB]
        | cnt => simp +decide [S1, upd_apply, auxK, aInp, aSt, aCnt, hrep]
        | cap => simp +decide [S1, upd_apply, auxK, aCap]
        | capNew => simp +decide [S1, upd_apply, auxK, aCapNew]
        | deg => simp +decide [S1, upd_apply, auxK, aDeg]
        | tmp1 => simp +decide [S1, upd_apply, auxK, aTmp1]
        | tmp2 => simp +decide [S1, upd_apply, auxK, aTmp2]
        | tempM => simp +decide [S1, upd_apply, auxK, aTempM]
        | out => simp +decide [S1, upd_apply, auxK, aOut]
      | inr k' => cases k' <;> simp +decide [S1, upd_apply, auxK, embedKPin, embedKQ]
    rw [hstk, hsteps] at hcomp
    exact hcomp

lemma evals_parseBits (bits : List Bool) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (St TB Ct : List Bool)
    (hInp : S (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode bits)
    (hTB : S (auxK aTempB) = TB) (hCnt : S (auxK aCnt) = Ct) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phParseBits), var := s0, stk := S }
      (some { l := some (lp phBitsMove), var := s',
              stk := Function.update (Function.update (Function.update S
                (auxK aInp) []) (auxK aTempB) (bits.reverse ++ TB))
                (auxK aCnt) (List.replicate (3 * bits.length) true ++ Ct) })
      (2 * bits.length + 1) := by
  induction bits generalizing s0 S TB Ct with
  | nil =>
    have hinp : S (auxK (KP := P.K) (KQ := Q.K) aInp) = [] := by
      simpa +decide [bitEncode_nil] using hInp
    have hstep := step_parseBits_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S hinp
    refine ⟨{ s0 with flag := true }, ?_⟩
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update (Function.update S (auxK aInp) [])
        (auxK aTempB) (([].reverse : List Bool) ++ TB))
        (auxK aCnt) (List.replicate (3 * ([] : List Bool).length) true ++ Ct)
    have hstk : S2 = S := by
      funext k
      cases k with
      | inl a =>
        cases a with
        | inp => simpa +decide [S2, upd_apply, auxK, aInp, aTempB, aCnt] using hinp
        | out => simp +decide [S2, upd_apply, auxK, aOut]
        | st => simp +decide [S2, upd_apply, auxK, aSt]
        | bits => simp +decide [S2, upd_apply, auxK, aBits]
        | tempB => simpa +decide [S2, upd_apply, auxK, aInp, aTempB, aCnt] using hTB.symm
        | cnt => simpa +decide [S2, upd_apply, auxK, aInp, aTempB, aCnt] using hCnt.symm
        | cap => simp +decide [S2, upd_apply, auxK, aCap]
        | capNew => simp +decide [S2, upd_apply, auxK, aCapNew]
        | deg => simp +decide [S2, upd_apply, auxK, aDeg]
        | tmp1 => simp +decide [S2, upd_apply, auxK, aTmp1]
        | tmp2 => simp +decide [S2, upd_apply, auxK, aTmp2]
        | tempM => simp +decide [S2, upd_apply, auxK, aTempM]
      | inr k' => simp +decide [S2, upd_apply, auxK]
    have hstep' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBits), var := s0, stk := S }
        (some { l := some (lp phBitsMove), var := { s0 with flag := true }, stk := S2 }) 1 := by
      rw [hstk]
      exact evalsStep hstep
    simpa [S2] using hstep'
  | cons b t ih =>
    have hinp : S (auxK (KP := P.K) (KQ := Q.K) aInp) =
        true :: b :: false :: bitEncode t := by
      simpa +decide [bitEncode_cons] using hInp
    have hstep1 := step_parseBits_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S true (b :: false :: bitEncode t) hinp
    let s1 : OurState P.σ Q.σ := { s0 with flag := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBits), var := s0, stk := S }
        (some { l := some (lp phParseBitsBlock), var := s1, stk := S }) 1 :=
      evalsStep (by simpa +decide [s1] using hstep1)
    have hstep2 := step_parseBitsBlock (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s1 S true b false (bitEncode t) hinp
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update (Function.update S (auxK aInp) (bitEncode t))
        (auxK aTempB) (b :: S (auxK aTempB)))
        (auxK aCnt) (true :: true :: true :: S (auxK aCnt))
    let s2 : OurState P.σ Q.σ := { s1 with sym := b }
    have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phParseBitsBlock), var := s1, stk := S }
        (some { l := some (lp phParseBits), var := s2, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s2] using hstep2)
    have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode t := by
      simp +decide [S1, upd_apply, auxK, aInp, aTempB, aCnt]
    have hS1tb : S1 (auxK (KP := P.K) (KQ := Q.K) aTempB) = b :: TB := by
      simpa +decide [S1, upd_apply, auxK, aInp, aTempB, aCnt]
        using congrArg (fun x : List Bool => b :: x) hTB
    have hS1cnt : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        true :: true :: true :: Ct := by
      simpa +decide [S1, upd_apply, auxK, aInp, aTempB, aCnt]
        using congrArg (fun x : List Bool => true :: true :: true :: x) hCnt
    obtain ⟨s', hev⟩ := ih s2 S1 (b :: TB)
      (true :: true :: true :: Ct) hS1inp hS1tb hS1cnt
    refine ⟨s', ?_⟩
    have hcomp := evalsTrans h1 (evalsTrans h2 hev)
    have hsteps : 1 + (1 + (2 * t.length + 1)) = 2 * (b :: t).length + 1 := by
      rw [List.length_cons]
      ring
    have hstk : Function.update (Function.update (Function.update S1
          (auxK aInp) [])
          (auxK aTempB) (t.reverse ++ (b :: TB)))
          (auxK aCnt)
          (List.replicate (3 * t.length) true ++
            (true :: true :: true :: Ct)) =
        Function.update (Function.update (Function.update S
          (auxK aInp) [])
          (auxK aTempB) ((b :: t).reverse ++ TB))
          (auxK aCnt)
          (List.replicate (3 * (b :: t).length) true ++ Ct) := by
      have hrep : List.replicate (3 * t.length) true ++
          (true :: true :: true :: Ct) =
          List.replicate (3 * (b :: t).length) true ++ Ct := by
        have hexp : 3 * (b :: t).length = 3 * t.length + 3 := by
          rw [List.length_cons]; ring
        rw [hexp, List.replicate_add]
        simp +decide [List.append_assoc]
      funext k
      cases k with
      | inl a =>
        cases a with
        | inp => simp +decide [S1, upd_apply, auxK, aInp]
        | st => simp +decide [S1, upd_apply, auxK, aSt]
        | bits => simp +decide [S1, upd_apply, auxK, aBits]
        | tempB => simp +decide [S1, upd_apply, auxK, aInp, aTempB, aCnt, List.reverse_cons, List.append_assoc]
        | cnt => simp +decide [S1, upd_apply, auxK, aInp, aTempB, aCnt, hrep]
        | cap => simp +decide [S1, upd_apply, auxK, aCap]
        | capNew => simp +decide [S1, upd_apply, auxK, aCapNew]
        | deg => simp +decide [S1, upd_apply, auxK, aDeg]
        | tmp1 => simp +decide [S1, upd_apply, auxK, aTmp1]
        | tmp2 => simp +decide [S1, upd_apply, auxK, aTmp2]
        | tempM => simp +decide [S1, upd_apply, auxK, aTempM]
        | out => simp +decide [S1, upd_apply, auxK, aOut]
      | inr k' => cases k' <;> simp +decide [S1, upd_apply, auxK, embedKPin, embedKQ]
    rw [hstk, hsteps] at hcomp
    exact hcomp


def auxState (P Q : FinTM2) (f : AuxK → List Bool) :
    ∀ k, List (OurΓ P.Γ Q.Γ k)
  | Sum.inl a => f a
  | Sum.inr _ => []

def capBuildStacks (P Q : FinTM2) (M D : ℕ) (stRev bits : List Bool) :
    ∀ k, List (OurΓ P.Γ Q.Γ k) :=
  auxState P Q (fun a => match a with
    | AuxK.st => stRev
    | AuxK.bits => bits
    | AuxK.cnt => List.replicate M true
    | AuxK.cap => [true]
    | AuxK.deg => List.replicate D true
    | _ => [])

def loopStacks (P Q : FinTM2) (M capLen : ℕ) (stRev bits : List Bool) :
    ∀ k, List (OurΓ P.Γ Q.Γ k) :=
  auxState P Q (fun a => match a with
    | AuxK.st => stRev
    | AuxK.bits => bits
    | AuxK.cnt => List.replicate M true
    | AuxK.cap => List.replicate capLen true
    | _ => [])

lemma replicate_true_append_one (n : ℕ) :
    List.replicate n true ++ [true] = List.replicate (n + 1) true := by
  change List.replicate n true ++ List.replicate 1 true =
    List.replicate (n + 1) true
  rw [← List.replicate_add]

lemma replicate_true_add (m n : ℕ) :
    List.replicate m true ++ List.replicate n true =
      List.replicate (m + n) true :=
  (List.replicate_add m n true).symm

lemma stepAux_pushAuxTokens {P Q : FinTM2} (a : AuxK) (n : ℕ)
    (q : OurStmt P Q) (v : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    TM2.stepAux (pushAuxTokens P Q a n q) v S =
      TM2.stepAux q v
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
          (List.replicate n true ++ S (auxK a))) := by
  induction n generalizing S with
  | zero =>
    simp [pushAuxTokens, List.replicate_zero]
  | succ n ih =>
    simp only [pushAuxTokens, TM2.stepAux]
    have hval : Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
        (true :: S (auxK a)) (auxK a) = true :: S (auxK a) :=
      upd_self_aux S a (true :: S (auxK a))
    have hpre : List.replicate n true ++ (true :: S (auxK a)) =
        List.replicate (n + 1) true ++ S (auxK a) := by
      rw [show true :: S (auxK a) = [true] ++ S (auxK a) by rfl,
        ← List.append_assoc, replicate_true_append_one]
    have hupd : Function.update
        (Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
          (true :: S (auxK a)))
        (auxK (KP := P.K) (KQ := Q.K) a)
        (List.replicate n true ++ (true :: S (auxK a))) =
        Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
          (List.replicate (n + 1) true ++ S (auxK a)) := by
      rw [hpre, upd_idem_gen]
    rw [ih (Function.update S (auxK (KP := P.K) (KQ := Q.K) a)
      (true :: S (auxK a)))]
    simp only [hval]
    rw [hupd]

lemma step_setup
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phSetup), var := s, stk := S } =
      some { l := some (lp phMulStart),
             var := { s with flag := false, sym := false },
             stk := Function.update (Function.update (Function.update S
                      (auxK aCnt) (true :: true :: S (auxK aCnt)))
                      (auxK aCap) (true :: S (auxK aCap)))
                      (auxK aDeg) (List.replicate D true ++ S (auxK aDeg)) } := by
  rw [step_phase]
  simp only [phaseStmt, phSetup, phMulStart, TM2.stepAux, stepAux_pushAuxTokens]
  simp +decide [upd_apply, auxK, aCnt, aCap, aDeg,
    auxK_ne (by decide : aCnt ≠ aCap),
    auxK_ne (by decide : aCnt ≠ aDeg),
    auxK_ne (by decide : aCap ≠ aDeg)]


lemma reverse_replicate_true (n : ℕ) :
    (List.replicate n true).reverse = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (true :: List.replicate n true).reverse =
      true :: List.replicate n true
    rw [List.reverse_cons, ih, replicate_true_append_one]
    rfl

lemma step_pInit (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPInit), var := s, stk := S } =
      some { l := some (lp phPBlocks), var := s,
             stk := Function.update S (embedKPin P.k₀)
                      (pinIn.symm false :: pinIn.symm s.sym :: S (embedKPin P.k₀)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phPInit, phPBlocks, TM2.stepAux]

lemma step_pStart (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPStart), var := s, stk := S } =
      some { l := some (lpinP (ΛQ := Q.Λ) P.main),
             var := { s with pinv := P.initialState }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phPStart, lpinP, TM2.stepAux]

lemma step_pBlocks_nil
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aSt) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPBlocks), var := s, stk := S } =
      some { l := some (lp phPStart),
             var := { s with flag := true, sym := false },
             stk := Function.update S (auxK aSt) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [phaseStmt, phPBlocks, phPStart, TM2.stepAux, h, hu]

lemma step_pBlocks_cons
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aSt) = b :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPBlocks), var := s, stk := S } =
      some { l := some (lp phPBlocks),
             var := { s with flag := false, sym := b },
             stk := Function.update (Function.update S (auxK aSt) rest)
                      (embedKPin P.k₀)
                      (pinIn.symm true :: pinIn.symm true :: pinIn.symm true ::
                       pinIn.symm b :: pinIn.symm true :: pinIn.symm false ::
                         S (embedKPin P.k₀)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phPBlocks, TM2.stepAux, h, upd_apply, upd_self_aux]

lemma step_pinExtract_nil
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (embedKPin P.k₁) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinExtract), var := s, stk := S } =
      some { l := some (lp phCmpState),
             var := { s with flag := true },
             stk := Function.update S (embedKPin P.k₁) [] } := by
  rw [step_phase]
  have hu : Function.update S (embedKPin P.k₁) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [phaseStmt, phPinExtract, phCmpState, TM2.stepAux, h, hu]

lemma step_pinExtract_cons
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (e : P.Γ P.k₁) (rest : List (P.Γ P.k₁))
    (h : S (embedKPin P.k₁) = e :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinExtract), var := s, stk := S } =
      some { l := some (lp phPinBit),
             var := { s with flag := false },
             stk := Function.update S (embedKPin P.k₁) rest } := by
  rw [step_phase]
  simp +decide [phaseStmt, phPinExtract, phPinBit, TM2.stepAux, h, upd_apply]

lemma step_pinBit
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (e f : P.Γ P.k₁) (rest : List (P.Γ P.k₁))
    (h : S (embedKPin P.k₁) = e :: f :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinBit), var := s, stk := S } =
      some { l := some (lp phPinExtract),
             var := { s with sym := pinOut e },
             stk := Function.update (Function.update S (embedKPin P.k₁) rest)
                      (auxK aSt) (pinOut e :: S (auxK aSt)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phPinBit, phPinExtract, TM2.stepAux, h, upd_apply,
    upd_embedP_aux, upd_aux_embedP, upd_self_aux]

lemma step_qBlocks_nil
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (h : S (auxK (KP := P.K) (KQ := Q.K) aSt) = []) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phQBlocks), var := s, stk := S } =
      some { l := some (lp phQStart),
             var := { s with flag := true, sym := false },
             stk := Function.update S (auxK aSt) [] } := by
  rw [step_phase]
  have hu : Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) [] = S := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp +decide [phaseStmt, phQBlocks, phQStart, TM2.stepAux, h, hu]

lemma step_qBlocks_cons
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (b : Bool) (rest : List Bool)
    (h : S (auxK (KP := P.K) (KQ := Q.K) aSt) = b :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phQBlocks), var := s, stk := S } =
      some { l := some (lp phQBlocks),
             var := { s with flag := false, sym := b },
             stk := Function.update (Function.update S (auxK aSt) rest)
                      (embedKQ Q.k₀)
                      (dIn.symm true :: dIn.symm b :: dIn.symm false ::
                        S (embedKQ Q.k₀)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phQBlocks, TM2.stepAux, h, upd_apply, upd_self_aux]

lemma step_qStart (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phQStart), var := s, stk := S } =
      some { l := some (lblD (ΛP := P.Λ) Q.main),
             var := { s with dvar := Q.initialState }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phQStart, lblD, TM2.stepAux]

lemma step_dDone_cons
    (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (e : Q.Γ Q.k₁) (rest : List (Q.Γ Q.k₁))
    (h : S (embedKQ (KP := P.K) Q.k₁) = e :: rest) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phDdone), var := s, stk := S } =
      some { l := some (lp phClearInp),
             var := { s with sym := dOut e },
             stk := Function.update S (embedKQ Q.k₁) rest } := by
  rw [step_phase]
  simp +decide [phaseStmt, phDdone, phClearInp, TM2.stepAux, h, upd_apply]

lemma step_abortStart (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phAbortStart), var := s, stk := S } =
      some { l := some (lp phClearInp),
             var := { s with sym := false }, stk := S } := by
  rw [step_phase]
  simp +decide [phaseStmt, phAbortStart, phClearInp, TM2.stepAux]

lemma step_emitOut (s : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) :
    (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phEmitOut), var := s, stk := S } =
      some { l := none, var := initialOurState P Q,
             stk := Function.update S (auxK (KP := P.K) (KQ := Q.K) aOut)
                      (s.sym :: S (auxK aOut)) } := by
  rw [step_phase]
  simp +decide [phaseStmt, phEmitOut, initialOurState, TM2.stepAux]


lemma evals_pBlocks (L : List Bool) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (P0 : List (P.Γ P.k₀))
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = L)
    (hP0 : S (embedKPin P.k₀) = P0) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPBlocks), var := s0, stk := S }
      (some { l := some (lp phPStart), var := s',
              stk := Function.update (Function.update S (auxK aSt) [])
                (embedKPin P.k₀)
                (L.reverse.flatMap (fun b =>
                  [pinIn.symm true, pinIn.symm true, pinIn.symm true,
                   pinIn.symm b, pinIn.symm true, pinIn.symm false]) ++ P0) })
      (L.length + 1) := by
  induction L generalizing s0 S P0 with
  | nil =>
    have hstep := step_pBlocks_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S hSt
    refine ⟨{ s0 with flag := true, sym := false }, ?_⟩
    have hstk : Function.update (Function.update S (auxK aSt) [])
        (embedKPin P.k₀)
        ((([] : List Bool).reverse).flatMap (fun b =>
          [pinIn.symm true, pinIn.symm true, pinIn.symm true,
           pinIn.symm b, pinIn.symm true, pinIn.symm false]) ++ P0) =
        Function.update S (auxK aSt) [] := by
      have hupd : Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) [] = S := by
        rw [← hSt]
        exact Function.update_eq_self _ _
      rw [hupd]
      have hQ : Function.update S (embedKPin P.k₀) P0 = S := by
        rw [← hP0]
        exact Function.update_eq_self _ _
      simpa using hQ
    have hstep' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPBlocks), var := s0, stk := S }
        (some { l := some (lp phPStart), var := { s0 with flag := true, sym := false },
                stk := Function.update (Function.update S (auxK aSt) [])
                  (embedKPin P.k₀)
                  ((([] : List Bool).reverse).flatMap (fun b =>
                    [pinIn.symm true, pinIn.symm true, pinIn.symm true,
                     pinIn.symm b, pinIn.symm true, pinIn.symm false]) ++ P0) }) 1 := by
      have hstk' := hstk
      rw [hstk']
      exact evalsStep hstep
    simpa using hstep'
  | cons b t ih =>
    have hstep := step_pBlocks_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S b t hSt
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S (auxK aSt) t) (embedKPin P.k₀)
        (pinIn.symm true :: pinIn.symm true :: pinIn.symm true ::
         pinIn.symm b :: pinIn.symm true :: pinIn.symm false ::
           S (embedKPin P.k₀))
    let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := b }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPBlocks), var := s0, stk := S }
        (some { l := some (lp phPBlocks), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep)
    have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = t := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · rw [upd_apply, dif_pos rfl]
      · intro h
        cases h
    have hS1p0 : S1 (embedKPin P.k₀) =
        (pinIn.symm true :: pinIn.symm true :: pinIn.symm true ::
         pinIn.symm b :: pinIn.symm true :: pinIn.symm false :: []) ++ P0 := by
      dsimp only [S1]
      rw [upd_apply, dif_pos rfl, hP0]
      simp
    obtain ⟨s', hev⟩ := ih s1 S1
      (pinIn.symm true :: pinIn.symm true :: pinIn.symm true ::
       pinIn.symm b :: pinIn.symm true :: pinIn.symm false :: P0)
      hS1st hS1p0
    refine ⟨s', ?_⟩
    have hcomp := evalsTrans h1 hev
    have hstk : Function.update (Function.update S1 (auxK aSt) [])
          (embedKPin P.k₀)
          (t.reverse.flatMap (fun b =>
            [pinIn.symm true, pinIn.symm true, pinIn.symm true,
             pinIn.symm b, pinIn.symm true, pinIn.symm false]) ++
            (pinIn.symm true :: pinIn.symm true :: pinIn.symm true ::
             pinIn.symm b :: pinIn.symm true :: pinIn.symm false :: P0)) =
        Function.update (Function.update S (auxK aSt) [])
          (embedKPin P.k₀)
          ((b :: t).reverse.flatMap (fun b =>
            [pinIn.symm true, pinIn.symm true, pinIn.symm true,
             pinIn.symm b, pinIn.symm true, pinIn.symm false]) ++ P0) := by
      funext k
      cases k with
      | inl a =>
        cases a <;> simp +decide [S1, upd_apply, auxK, aSt]
      | inr kp =>
        cases kp with
        | inl kp' =>
          by_cases hk : kp' = P.k₀
          · subst hk
            simp +decide [S1, upd_apply, List.reverse_cons, List.flatMap_append, hP0]
          · simp +decide [S1, upd_apply, hk, embedKPin]
        | inr kq => simp +decide [S1, upd_apply, embedKQ]
    rw [hstk] at hcomp
    have hlen : 1 + (t.length + 1) = (b :: t).length + 1 := by
      rw [List.length_cons]; omega
    rw [hlen] at hcomp
    exact hcomp

lemma evals_qBlocks (L : List Bool) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (Q0 : List (Q.Γ Q.k₀))
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = L)
    (hQ0 : S (embedKQ Q.k₀) = Q0) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phQBlocks), var := s0, stk := S }
      (some { l := some (lp phQStart), var := s',
              stk := Function.update (Function.update S (auxK aSt) [])
                (embedKQ Q.k₀)
                (L.reverse.flatMap (fun b =>
                  [dIn.symm true, dIn.symm b, dIn.symm false]) ++ Q0) })
      (L.length + 1) := by
  induction L generalizing s0 S Q0 with
  | nil =>
    have hstep := step_qBlocks_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S hSt
    refine ⟨{ s0 with flag := true, sym := false }, ?_⟩
    have hstk : Function.update (Function.update S (auxK aSt) [])
        (embedKQ Q.k₀)
        ((([] : List Bool).reverse).flatMap (fun b =>
          [dIn.symm true, dIn.symm b, dIn.symm false]) ++ Q0) =
        Function.update S (auxK aSt) [] := by
      have hupd : Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) [] = S := by
        rw [← hSt]
        exact Function.update_eq_self _ _
      rw [hupd]
      have hQ : Function.update S (embedKQ Q.k₀) Q0 = S := by
        rw [← hQ0]
        exact Function.update_eq_self _ _
      simpa using hQ
    have hstep' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phQBlocks), var := s0, stk := S }
        (some { l := some (lp phQStart), var := { s0 with flag := true, sym := false },
                stk := Function.update (Function.update S (auxK aSt) [])
                  (embedKQ Q.k₀)
                  ((([] : List Bool).reverse).flatMap (fun b =>
                    [dIn.symm true, dIn.symm b, dIn.symm false]) ++ Q0) }) 1 := by
      have hstk' := hstk
      rw [hstk']
      exact evalsStep hstep
    simpa using hstep'
  | cons b t ih =>
    have hstep := step_qBlocks_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S b t hSt
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S (auxK aSt) t) (embedKQ Q.k₀)
        (dIn.symm true :: dIn.symm b :: dIn.symm false :: S (embedKQ Q.k₀))
    let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := b }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phQBlocks), var := s0, stk := S }
        (some { l := some (lp phQBlocks), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep)
    have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = t := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · rw [upd_apply, dif_pos rfl]
      · intro h
        cases h
    have hS1q0 : S1 (embedKQ (KP := P.K) Q.k₀) =
        (dIn.symm true :: dIn.symm b :: dIn.symm false :: []) ++ Q0 := by
      dsimp only [S1]
      rw [upd_apply, dif_pos rfl, hQ0]
      simp
    obtain ⟨s', hev⟩ := ih s1 S1
      (dIn.symm true :: dIn.symm b :: dIn.symm false :: Q0) hS1st hS1q0
    refine ⟨s', ?_⟩
    have hcomp := evalsTrans h1 hev
    have hstk : Function.update (Function.update S1 (auxK aSt) [])
          (embedKQ Q.k₀)
          (t.reverse.flatMap (fun b =>
            [dIn.symm true, dIn.symm b, dIn.symm false]) ++
            (dIn.symm true :: dIn.symm b :: dIn.symm false :: Q0)) =
        Function.update (Function.update S (auxK aSt) [])
          (embedKQ Q.k₀)
          ((b :: t).reverse.flatMap (fun b =>
            [dIn.symm true, dIn.symm b, dIn.symm false]) ++ Q0) := by
      funext k
      cases k with
      | inl a => cases a <;> simp +decide [S1, upd_apply, auxK, aSt]
      | inr kq =>
        cases kq with
        | inl kp => simp +decide [S1, upd_apply, embedKPin]
        | inr kq' =>
          by_cases hk : kq' = Q.k₀
          · subst hk
            simp +decide [S1, upd_apply, List.reverse_cons, List.flatMap_append, hQ0]
          · simp +decide [S1, upd_apply, hk, embedKQ]
    rw [hstk] at hcomp
    have hlen : 1 + (t.length + 1) = (b :: t).length + 1 := by
      rw [List.length_cons]; omega
    rw [hlen] at hcomp
    exact hcomp


lemma evals_pinExtract (pRes : List Bool) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (St : List Bool)
    (hP1 : S (embedKPin P.k₁) =
      List.map (fun b : Bool => pinOut.symm b) (bitEncode pRes))
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = St) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPinExtract), var := s0, stk := S }
      (some { l := some (lp phCmpState), var := s',
              stk := Function.update (Function.update S (embedKPin P.k₁) [])
                (auxK aSt) (pRes.reverse ++ St) })
      (2 * pRes.length + 1) := by
  induction pRes generalizing s0 S St with
  | nil =>
    have hP1' : S (embedKPin P.k₁) = [] := by
      simpa +decide [bitEncode_nil] using hP1
    have hstep := step_pinExtract_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S hP1'
    refine ⟨{ s0 with flag := true }, ?_⟩
    have hstk : Function.update (Function.update S (embedKPin P.k₁) [])
        (auxK aSt) ((([] : List Bool).reverse) ++ St) =
        Function.update S (embedKPin P.k₁) [] := by
      have hupd : Function.update S (embedKPin P.k₁) [] = S := by
        rw [← hP1']
        exact Function.update_eq_self _ _
      rw [hupd]
      have hupd2 : Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) St = S := by
        rw [← hSt]
        exact Function.update_eq_self _ _
      simpa using hupd2
    have hstep' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinExtract), var := s0, stk := S }
        (some { l := some (lp phCmpState), var := { s0 with flag := true },
                stk := Function.update (Function.update S (embedKPin P.k₁) [])
                  (auxK aSt) ((([] : List Bool).reverse) ++ St) }) 1 := by
      have hstk' := hstk
      rw [hstk']
      exact evalsStep hstep
    simpa using hstep'
  | cons b t ih =>
    have hbit : bitEncode (b :: t) = true :: b :: false :: bitEncode t :=
      bitEncode_cons b t
    have hP1' : S (embedKPin P.k₁) =
        pinOut.symm true :: pinOut.symm b :: pinOut.symm false ::
          List.map (fun b : Bool => pinOut.symm b) (bitEncode t) := by
      rw [hP1, hbit]
      simp +decide [List.map_cons, List.map_append]
    have hstep1 := step_pinExtract_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s0 S (pinOut.symm true)
      (pinOut.symm b :: pinOut.symm false ::
        List.map (fun b : Bool => pinOut.symm b) (bitEncode t)) hP1'
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S (embedKPin P.k₁)
        (pinOut.symm b :: pinOut.symm false ::
          List.map (fun b : Bool => pinOut.symm b) (bitEncode t))
    let s1 : OurState P.σ Q.σ := { s0 with flag := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinExtract), var := s0, stk := S }
        (some { l := some (lp phPinBit), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep1)
    have hS1P1 : S1 (embedKPin P.k₁) =
        pinOut.symm b :: pinOut.symm false ::
          List.map (fun b : Bool => pinOut.symm b) (bitEncode t) := by
      dsimp only [S1]
      rw [upd_apply, dif_pos rfl]
    have hstep2 := step_pinBit (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s1 S1 (pinOut.symm b) (pinOut.symm false)
      (List.map (fun b : Bool => pinOut.symm b) (bitEncode t)) hS1P1
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S1 (embedKPin P.k₁)
        (List.map (fun b : Bool => pinOut.symm b) (bitEncode t)))
        (auxK aSt) ((b :: St))
    let s2 : OurState P.σ Q.σ := { s1 with sym := pinOut (pinOut.symm b) }
    have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phPinBit), var := s1, stk := S1 }
        (some { l := some (lp phPinExtract), var := s2, stk := S2 }) 1 :=
      evalsStep (by
        have hst : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = St := by
          dsimp only [S1]
          rw [upd_apply, dif_neg]
          · exact hSt
          · intro h
            cases h
        have hpin := pinOut.apply_symm_apply b
        simpa +decide [S2, s2, hst, hpin] using hstep2)
    have hS2P1 : S2 (embedKPin P.k₁) =
        List.map (fun b : Bool => pinOut.symm b) (bitEncode t) := by
      dsimp only [S2]
      rw [upd_apply, dif_neg]
      · rw [upd_apply, dif_pos rfl]
      · intro h
        cases h
    have hS2st : S2 (auxK (KP := P.K) (KQ := Q.K) aSt) = b :: St := by
      dsimp only [S2]
      rw [upd_apply, dif_pos rfl]
    obtain ⟨s', hev⟩ := ih s2 S2 (b :: St) hS2P1 hS2st
    refine ⟨s', ?_⟩
    have hcomp := evalsTrans h1 (evalsTrans h2 hev)
    have hsym : s2.sym = b := by
      dsimp only [s2, s1]
      simp
    have hstk : Function.update (Function.update S2 (embedKPin P.k₁) [])
          (auxK aSt) (t.reverse ++ (b :: St)) =
        Function.update (Function.update S (embedKPin P.k₁) [])
          (auxK aSt) ((b :: t).reverse ++ St) := by
      funext k
      cases k with
      | inl a =>
        cases a <;> simp +decide [S2, S1, upd_apply, auxK, aSt]
      | inr kq =>
        cases kq with
        | inl kp =>
          by_cases hk : kp = P.k₁
          · subst hk
            simp +decide [S2, S1, upd_apply, embedKPin]
          · simp +decide [S2, S1, upd_apply, hk, embedKPin]
        | inr kq' => simp +decide [S2, S1, upd_apply, embedKQ]
    rw [hstk] at hcomp
    have hsteps : 1 + (1 + (2 * t.length + 1)) = 2 * (b :: t).length + 1 := by
      rw [List.length_cons]
      ring
    rw [hsteps] at hcomp
    simpa +decide [hsym] using hcomp


lemma phaseStmt_cmpState (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCmpState =
      pop (auxK aSt) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phCmpRestoreCap))
          (push (auxK aTmp1) (fun s => s.sym) (goto (fun _ => lp phCmpCap)))) := by
  rfl

lemma phaseStmt_cmpCap (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCmpCap =
      pop (auxK aCap) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phAbortStart))
          (push (auxK aTmp2) (fun s => s.sym) (goto (fun _ => lp phCmpState)))) := by
  rfl

lemma evals_cmpSuccess (L : List Bool) (c : ℕ) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (U V : List Bool)
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = L)
    (hCap : S (auxK (KP := P.K) (KQ := Q.K) aCap) = List.replicate c true)
    (hT1 : S (auxK (KP := P.K) (KQ := Q.K) aTmp1) = U)
    (hT2 : S (auxK (KP := P.K) (KQ := Q.K) aTmp2) = V)
    (hle : L.length ≤ c) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phCmpState), var := s0, stk := S }
      (some { l := some (lp phLoopTop), var := s',
              stk := Function.update (Function.update (Function.update
                (Function.update S (auxK aSt) (U.reverse ++ L))
                (auxK aCap) (V.reverse ++ List.replicate c true))
                (auxK aTmp1) []) (auxK aTmp2) [] })
      (4 * L.length + U.length + V.length + 3) := by
  induction L generalizing s0 S U V c with
  | nil =>
    have hp := phaseStmt_cmpState (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hstep0 := step_auxPopSym_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut (ph := phCmpState) (done := phCmpRestoreCap)
      (nxt := phCmpCap) (a := aSt) (dst := aTmp1) hp s0 S hSt
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt) []
    let s1 : OurState P.σ Q.σ := { s0 with flag := true, sym := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phCmpState), var := s0, stk := S }
        (some { l := some (lp phCmpRestoreCap), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep0)
    have hpCap := phaseStmt_cmpCap (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hpMove1 : phaseStmt P Q D pinIn pinOut dIn dOut phCmpRestoreCap =
        pop (auxK aTmp2) (fun s o => { s with flag := o.isNone, sym := o.getD false })
          (branch (fun s => s.flag) (goto (fun _ => lp phCmpRestoreState))
            (push (auxK aCap) (fun s => s.sym) (goto (fun _ => lp phCmpRestoreCap)))) := by
      rfl
    have hpMove2 : phaseStmt P Q D pinIn pinOut dIn dOut phCmpRestoreState =
        pop (auxK aTmp1) (fun s o => { s with flag := o.isNone, sym := o.getD false })
          (branch (fun s => s.flag) (goto (fun _ => lp phLoopTop))
            (push (auxK aSt) (fun s => s.sym) (goto (fun _ => lp phCmpRestoreState)))) := by
      rfl
    have hS1cap : S1 (auxK (KP := P.K) (KQ := Q.K) aCap) = List.replicate c true := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · exact hCap
      · intro h; cases h
    have hS1tmp2 : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp2) = V := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · exact hT2
      · intro h; cases h
    have hS1tmp1 : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp1) = U := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · exact hT1
      · intro h; cases h
    have h2 := evals_moveAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
      phCmpRestoreCap phCmpRestoreState aTmp2 aCap
      (auxK_ne (by decide : aTmp2 ≠ aCap))
      (fun s S hs => step_moveAux_done_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCmpRestoreCap phCmpRestoreState
        aTmp2 aCap hpMove1 s S hs)
      (fun s S b t hs => step_moveAux_self_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCmpRestoreCap phCmpRestoreState aTmp2 aCap hpMove1
        (by decide : aTmp2 ≠ aCap) s S b t hs)
      V (List.replicate c true) s1 S1 hS1tmp2 hS1cap
    have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = [] := by
      dsimp only [S1]
      rw [upd_apply, dif_pos rfl]
    have h3 := evals_moveAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
      phCmpRestoreState phLoopTop aTmp1 aSt
      (auxK_ne (by decide : aTmp1 ≠ aSt))
      (fun s S hs => step_moveAux_done_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCmpRestoreState phLoopTop
        aTmp1 aSt hpMove2 s S hs)
      (fun s S b t hs => step_moveAux_self_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCmpRestoreState phLoopTop aTmp1 aSt hpMove2
        (by decide : aTmp1 ≠ aSt) s S b t hs)
      U [] { s1 with flag := true, sym := false }
      (Function.update (Function.update S1 (auxK aTmp2) []) (auxK aCap)
        (V.reverse ++ List.replicate c true))
      (by
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · exact hS1tmp1
          · intro h; cases h
        · intro h; cases h)
      (by
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · exact hS1st
          · intro h; cases h
        · intro h; cases h)
    -- compose; h2 target and h3 start need proof
    have h23_comp := evalsTrans h2 h3
    refine ⟨{ s1 with flag := true, sym := false }, ?_⟩
    have hcomp := evalsTrans h1 h23_comp
    have hstk_final :
        Function.update
          (Function.update
            (Function.update
              (Function.update S1 (auxK (KP := P.K) (KQ := Q.K) aTmp2) [])
              (auxK aCap) (V.reverse ++ List.replicate c true))
            (auxK aTmp1) [])
          (auxK aSt) (U.reverse ++ []) =
        Function.update
          (Function.update
            (Function.update
              (Function.update S (auxK (KP := P.K) (KQ := Q.K) aSt)
                (U.reverse ++ []))
              (auxK aCap) (V.reverse ++ List.replicate c true))
            (auxK aTmp1) [])
          (auxK aTmp2) [] := by
      funext k
      cases k with
      | inl a =>
        cases a <;> simp +decide [S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2]
      | inr kq => simp +decide [S1, upd_apply, auxK]
    rw [hstk_final] at hcomp
    have hsteps : 1 + ((V.length + 1) + (U.length + 1)) =
        4 * ([] : List Bool).length + U.length + V.length + 3 := by
      simp; omega
    rw [hsteps] at hcomp
    exact hcomp
  | cons b t ih =>
    cases c with
    | zero =>
      simp at hle
    | succ c' =>
      have hcap_eq : List.replicate (c' + 1) true =
          true :: List.replicate c' true := by
        rw [List.replicate_succ]
      have hSt' : S (auxK (KP := P.K) (KQ := Q.K) aSt) = b :: t := hSt
      have hCap' : S (auxK (KP := P.K) (KQ := Q.K) aCap) =
          true :: List.replicate c' true := by
        rw [← hcap_eq]
        exact hCap
      have hp := phaseStmt_cmpState (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep1 := step_auxPopSym_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpState) (done := phCmpRestoreCap)
        (nxt := phCmpCap) (a := aSt) (dst := aTmp1) hp
        (by decide : aSt ≠ aTmp1) s0 S b t hSt'
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update (Function.update S (auxK aSt) t) (auxK aTmp1)
          (b :: S (auxK aTmp1))
      let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := b }
      have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpState), var := s0, stk := S }
          (some { l := some (lp phCmpCap), var := s1, stk := S1 }) 1 :=
        evalsStep (by simpa +decide [S1, s1] using hstep1)
      have hS1cap : S1 (auxK (KP := P.K) (KQ := Q.K) aCap) =
          true :: List.replicate c' true := by
        dsimp only [S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · exact hCap'
          · intro h; cases h
        · intro h; cases h
      have hS1tmp2 : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp2) = V := by
        dsimp only [S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · exact hT2
          · intro h; cases h
        · intro h; cases h
      have hpC := phaseStmt_cmpCap (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep2 := step_auxPopSym_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpCap) (done := phAbortStart)
        (nxt := phCmpState) (a := aCap) (dst := aTmp2) hpC
        (by decide : aCap ≠ aTmp2) s1 S1 true (List.replicate c' true) hS1cap
      let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update (Function.update S1 (auxK aCap) (List.replicate c' true))
          (auxK aTmp2) (true :: S1 (auxK aTmp2))
      let s2 : OurState P.σ Q.σ := { s1 with flag := false, sym := true }
      have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpCap), var := s1, stk := S1 }
          (some { l := some (lp phCmpState), var := s2, stk := S2 }) 1 :=
        evalsStep (by simpa +decide [S2, s2] using hstep2)
      have hS2st : S2 (auxK (KP := P.K) (KQ := Q.K) aSt) = t := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2]
      have hS2cap : S2 (auxK (KP := P.K) (KQ := Q.K) aCap) =
          List.replicate c' true := by
        simp +decide [S2, upd_apply, auxK, aTmp2, aCap]
      have hS2tmp1 : S2 (auxK (KP := P.K) (KQ := Q.K) aTmp1) = b :: U := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2]
          using congrArg (fun x : List Bool => b :: x) hT1
      have hS2tmp2 : S2 (auxK (KP := P.K) (KQ := Q.K) aTmp2) = true :: V := by
        simpa +decide [S2, upd_apply, auxK, aCap, aTmp2]
          using congrArg (fun x : List Bool => true :: x) hS1tmp2
      have hle' : t.length ≤ c' := by
        simp at hle; omega
      obtain ⟨s', hev⟩ := ih c' s2 S2 (b :: U) (true :: V)
        hS2st hS2cap hS2tmp1 hS2tmp2 hle'
      refine ⟨s', ?_⟩
      have hcomp := evalsTrans h1 (evalsTrans h2 hev)
      have hstk : Function.update (Function.update (Function.update
            (Function.update S2 (auxK aSt) ((b :: U).reverse ++ t))
            (auxK aCap) ((true :: V).reverse ++ List.replicate c' true))
            (auxK aTmp1) []) (auxK aTmp2) [] =
          Function.update (Function.update (Function.update
            (Function.update S (auxK aSt) (U.reverse ++ (b :: t)))
            (auxK aCap) (V.reverse ++ List.replicate (c' + 1) true))
            (auxK aTmp1) []) (auxK aTmp2) [] := by
        funext k
        cases k with
        | inl a =>
          cases a <;> simp +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2,
            List.reverse_cons, List.append_assoc, List.replicate_succ, hT1, hT2]
        | inr kq => simp +decide [S2, S1, upd_apply, auxK]
      rw [hstk] at hcomp
      have hsteps : 1 + (1 + (4 * t.length + (b :: U).length +
          (true :: V).length + 3)) =
          4 * (b :: t).length + U.length + V.length + 3 := by
        simp only [List.length_cons]
        ring
      rw [hsteps] at hcomp
      exact hcomp


def capStacks (P Q : FinTM2) (st bits : List Bool) (M : ℕ)
    (cap capNew deg : List Bool) : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
  auxState P Q (fun a => match a with
    | AuxK.st => st
    | AuxK.bits => bits
    | AuxK.cnt => List.replicate M true
    | AuxK.cap => cap
    | AuxK.capNew => capNew
    | AuxK.deg => deg
    | _ => [])

lemma phaseStmt_mulStart (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phMulStart =
      pop (auxK aDeg) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phCmpState))
          (goto (fun _ => lp phCapLoop))) := by
  rfl

lemma phaseStmt_capLoop (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCapLoop =
      pop (auxK aCap) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phMoveNew))
          (goto (fun _ => lp phCopyLoad))) := by
  rfl

lemma phaseStmt_copyLoad (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCopyLoad =
      pop (auxK aCnt) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phRestoreM))
          (push (auxK aCapNew) (fun s => s.sym)
            (push (auxK aTempM) (fun s => s.sym)
              (goto (fun _ => lp phCopyLoad))))) := by
  rfl

lemma phaseStmt_restoreM (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phRestoreM =
      pop (auxK aTempM) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phCapLoop))
          (push (auxK aCnt) (fun s => s.sym)
            (goto (fun _ => lp phRestoreM)))) := by
  rfl

lemma phaseStmt_moveNew (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phMoveNew =
      pop (auxK aCapNew) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phMulStart))
          (push (auxK aCap) (fun s => s.sym)
            (goto (fun _ => lp phMoveNew)))) := by
  rfl

lemma phaseStmt_cmpRestoreCap (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCmpRestoreCap =
      pop (auxK aTmp2) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phCmpRestoreState))
          (push (auxK aCap) (fun s => s.sym)
            (goto (fun _ => lp phCmpRestoreCap)))) := by
  rfl

lemma phaseStmt_cmpRestoreState (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phCmpRestoreState =
      pop (auxK aTmp1) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phLoopTop))
          (push (auxK aSt) (fun s => s.sym)
            (goto (fun _ => lp phCmpRestoreState)))) := by
  rfl

lemma phaseStmt_bitsMove (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phBitsMove =
      pop (auxK aTempB) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phSetup))
          (push (auxK aBits) (fun s => s.sym)
            (goto (fun _ => lp phBitsMove)))) := by
  rfl

lemma phaseStmt_loopTop (P Q : FinTM2) (D : ℕ)
    (pinIn : P.Γ P.k₀ ≃ Bool) (pinOut : P.Γ P.k₁ ≃ Bool)
    (dIn : Q.Γ Q.k₀ ≃ Bool) (dOut : Q.Γ Q.k₁ ≃ Bool) :
    phaseStmt P Q D pinIn pinOut dIn dOut phLoopTop =
      pop (auxK aBits) (fun s o => { s with flag := o.isNone, sym := o.getD false })
        (branch (fun s => s.flag) (goto (fun _ => lp phQBlocks))
          (goto (fun _ => lp phPInit))) := by
  rfl


lemma evals_capTokens (m n M : ℕ) (st bits deg : List Bool)
    (s0 : OurState P.σ Q.σ) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phCapLoop), var := s0,
        stk := capStacks P Q st bits M (List.replicate m true)
          (List.replicate n true) deg }
      (some { l := some (lp phCapLoop), var := s',
              stk := capStacks P Q st bits M []
                (List.replicate (n + m * M) true) deg })
      (m * (2 * M + 3)) := by
  induction m generalizing s0 n with
  | zero =>
    refine ⟨s0, ?_⟩
    let C1 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phCapLoop), var := s0,
        stk := capStacks P Q st bits M (List.replicate 0 true)
          (List.replicate n true) deg }
    let C2 : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
      { l := some (lp phCapLoop), var := s0,
        stk := capStacks P Q st bits M []
          (List.replicate (n + 0 * M) true) deg }
    have hcfg : C1 = C2 := by
      apply cfg_ext
      · rfl
      · rfl
      · simp +decide [C1, C2, capStacks, auxState, List.replicate_zero]
    have hzero : 0 * (2 * M + 3) = 0 := by omega
    rw [hzero]
    change EvalsIn (ourStep P Q D pinIn pinOut dIn dOut) C1 (some C2) 0
    rw [hcfg]
    exact ⟨EvalsToInTime.refl (ourStep P Q D pinIn pinOut dIn dOut) _⟩
  | succ m ih =>
    let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      capStacks P Q st bits M (List.replicate (m + 1) true)
        (List.replicate n true) deg
    have hcap0 : S0 (auxK (KP := P.K) (KQ := Q.K) aCap) =
        true :: List.replicate m true := by
      simp +decide [S0, capStacks, auxState, auxK, aCap, List.replicate_succ]
    have hpCap := phaseStmt_capLoop (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hstep0 := step_auxPopFlag_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut (ph := phCapLoop) (done := phMoveNew)
      (nxt := phCopyLoad) (a := aCap) hpCap s0 S0 true
      (List.replicate m true) hcap0
    let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update S0 (auxK aCap) (List.replicate m true)
    let s1 : OurState P.σ Q.σ := { s0 with flag := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phCapLoop), var := s0, stk := S0 }
        (some { l := some (lp phCopyLoad), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep0)
    have hS1src : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
        List.replicate M true := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · simp +decide [S0, capStacks, auxState, auxK, aCnt]
      · intro h; cases h
    have hS1d1 : S1 (auxK (KP := P.K) (KQ := Q.K) aCapNew) =
        List.replicate n true := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · simp +decide [S0, capStacks, auxState, auxK, aCapNew]
      · intro h; cases h
    have hS1d2 : S1 (auxK (KP := P.K) (KQ := Q.K) aTempM) = [] := by
      dsimp only [S1]
      rw [upd_apply, dif_neg]
      · simp +decide [S0, capStacks, auxState, auxK, aTempM]
      · intro h; cases h
    have hpCopy := phaseStmt_copyLoad (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hcopy := evals_copyAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
      phCopyLoad phRestoreM aCnt aCapNew aTempM
      (auxK_ne (by decide : aCnt ≠ aCapNew))
      (auxK_ne (by decide : aCnt ≠ aTempM))
      (auxK_ne (by decide : aCapNew ≠ aTempM))
      (fun s S hs => step_copyAux_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCopyLoad phRestoreM aCnt aCapNew aTempM
        hpCopy s S hs)
      (fun s S b t hs => step_copyAux_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phCopyLoad phRestoreM aCnt aCapNew aTempM hpCopy
        (by decide : aCnt ≠ aCapNew) (by decide : aCnt ≠ aTempM)
        (by decide : aCapNew ≠ aTempM) s S b t hs)
      (List.replicate M true) (List.replicate n true) [] s1 S1
      hS1src hS1d1 hS1d2
    let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update (Function.update S1 (auxK aCnt) [])
        (auxK aCapNew) ((List.replicate M true).reverse ++ List.replicate n true))
        (auxK aTempM) ((List.replicate M true).reverse ++ [])
    let s2 : OurState P.σ Q.σ := { s1 with flag := true, sym := false }
    have hS2tmpM : S2 (auxK (KP := P.K) (KQ := Q.K) aTempM) =
        List.replicate M true := by
      dsimp only [S2]
      rw [upd_apply, dif_pos rfl]
      simp +decide [reverse_replicate_true]
    have hS2cnt : S2 (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
      dsimp only [S2]
      simp +decide [upd_apply]
    have hpRestore := phaseStmt_restoreM (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hrestore := evals_moveAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
      phRestoreM phCapLoop aTempM aCnt
      (auxK_ne (by decide : aTempM ≠ aCnt))
      (fun s S hs => step_moveAux_done_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phRestoreM phCapLoop
        aTempM aCnt hpRestore s S hs)
      (fun s S b t hs => step_moveAux_self_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phRestoreM phCapLoop aTempM aCnt hpRestore
        (by decide : aTempM ≠ aCnt) s S b t hs)
      (List.replicate M true) [] s2 S2 hS2tmpM hS2cnt
    let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
      Function.update (Function.update S2 (auxK aTempM) []) (auxK aCnt)
        (List.replicate M true)
    let s3 : OurState P.σ Q.σ := { s2 with flag := true, sym := false }
    have hS3eq : S3 = capStacks P Q st bits M (List.replicate m true)
        (List.replicate (M + n) true) deg := by
      funext k
      cases k with
      | inl a =>
        cases a <;>
          simp +decide [S3, S2, S1, S0, capStacks, auxState, upd_apply, auxK,
            aCap, aCapNew, aCnt, aTempM, aSt, aBits, aDeg, aTmp1, aTmp2,
            aInp, aOut, aTempB, replicate_true_add, reverse_replicate_true]
      | inr kq => simp +decide [S3, S2, S1, S0, capStacks, auxState, upd_apply, auxK]
    have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phRestoreM), var := s2, stk := S2 }
        (some { l := some (lp phCapLoop), var := s3, stk := S3 })
        (M + 1) := by
      simpa +decide [S3, s3, reverse_replicate_true] using hrestore
    have h3' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phRestoreM), var := s2, stk := S2 }
        (some { l := some (lp phCapLoop), var := s3,
                stk := capStacks P Q st bits M (List.replicate m true)
                  (List.replicate (M + n) true) deg }) (M + 1) := by
      simpa +decide [hS3eq] using h3
    obtain ⟨s4, h4⟩ := ih (M + n) s3
    refine ⟨s4, ?_⟩
    have hcomp := evalsTrans h1 (evalsTrans hcopy (evalsTrans h3' h4))
    have harith : (M + n) + m * M = n + (m + 1) * M := by ring
    rw [harith] at hcomp
    simp only [List.length_replicate] at hcomp
    have hsteps : 1 + ((M + 1) + ((M + 1) + m * (2 * M + 3))) =
        (m + 1) * (2 * M + 3) := by ring
    rw [hsteps] at hcomp
    exact hcomp


lemma capBound_arith (M k d : ℕ) (hM : 3 ≤ M) :
    3 + k * (3 * M + 3) +
      (k * M + 1) * (d + 1) * (3 * M + 3) * (M + 1) ^ (2 * d + 3) ≤
      (k + 1) * (d + 2) * (3 * M + 3) * (M + 1) ^ (2 * (d + 1) + 3) := by
  let C := 3 * M + 3
  let P := (M + 1) ^ (2 * d + 3)
  have hM1 : 1 ≤ M := by omega
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega : 1 ≤ M + 1)
  have hC3 : 3 ≤ C := by dsimp [C]; omega
  have hC1 : 1 ≤ C := by omega
  have hpow : (M + 1) ^ (2 * (d + 1) + 3) = P * (M + 1) ^ 2 := by
    dsimp only [P]
    rw [show 2 * (d + 1) + 3 = (2 * d + 3) + 2 by omega, pow_add]
  rw [hpow]
  let term := (k * M + 1) * (d + 1) * C * P
  let target := (k + 1) * (d + 2) * (3 * M + 3) * P * (M + 1) ^ 2
  have hkM : k * M + 1 ≤ (k + 1) * M := by
    have h : k * M + 1 ≤ k * M + M := by omega
    calc k * M + 1 ≤ k * M + M := h
      _ = (k + 1) * M := by ring
  have hd : d + 1 ≤ d + 2 := by omega
  have hMsq5 : 5 * M ≤ (M + 1) ^ 2 := by
    have h3M : 3 * M ≤ M * M := Nat.mul_le_mul_right M hM
    have hsq : (M + 1) ^ 2 = M * M + 2 * M + 1 := by ring
    rw [hsq]
    omega
  have hcoef1 : (k * M + 1) * (d + 1) ≤ ((k + 1) * M) * (d + 2) :=
    Nat.mul_le_mul hkM hd
  have hcoef2 : 5 * (((k + 1) * M) * (d + 2)) ≤
      (k + 1) * (d + 2) * (M + 1) ^ 2 := by
    have h := Nat.mul_le_mul_left ((k + 1) * (d + 2)) hMsq5
    calc 5 * (((k + 1) * M) * (d + 2))
        = ((k + 1) * (d + 2)) * (5 * M) := by ring
      _ ≤ ((k + 1) * (d + 2)) * ((M + 1) ^ 2) := h
      _ = (k + 1) * (d + 2) * (M + 1) ^ 2 := by ring
  have h5coef : 5 * ((k * M + 1) * (d + 1)) ≤
      (k + 1) * (d + 2) * (M + 1) ^ 2 :=
    le_trans (Nat.mul_le_mul_left 5 hcoef1) hcoef2
  have hterm5 : 5 * term ≤ target := by
    have h := Nat.mul_le_mul_right (C * P) h5coef
    calc 5 * term = 5 * ((k * M + 1) * (d + 1) * C * P) := by dsimp only [term]
      _ = (5 * ((k * M + 1) * (d + 1))) * (C * P) := by ring
      _ ≤ ((k + 1) * (d + 2) * (M + 1) ^ 2) * (C * P) := h
      _ = target := by dsimp only [target, C]; ring
  have hterm_ge_kC : k * C ≤ term := by
    have hk_le : k ≤ k * M + 1 := by
      have h : k * 1 ≤ k * M := Nat.mul_le_mul_left k hM1
      simp only [Nat.mul_one] at h
      omega
    have hd1 : 1 ≤ d + 1 := by omega
    have hdP : 1 ≤ (d + 1) * P := Nat.mul_le_mul hd1 hP1
    have hCeq : k * C ≤ (k * M + 1) * C :=
      Nat.mul_le_mul_right C hk_le
    have h2 : (k * M + 1) * C ≤ ((k * M + 1) * C) * ((d + 1) * P) := by
      have h := Nat.mul_le_mul_left ((k * M + 1) * C) hdP
      simpa using h
    have h3 : ((k * M + 1) * C) * ((d + 1) * P) = term := by
      dsimp only [term]; ring
    exact le_trans (le_trans hCeq h2) (le_of_eq h3)
  have hterm_ge3 : 3 ≤ term := by
    have h1 : 1 ≤ k * M + 1 := by omega
    have hd1 : 1 ≤ d + 1 := by omega
    have hprod1 : 1 ≤ (k * M + 1) * (d + 1) := Nat.mul_le_mul h1 hd1
    have hprod2 : 3 ≤ ((k * M + 1) * (d + 1)) * C := by
      have h := Nat.mul_le_mul hprod1 hC3
      simpa using h
    have hprod3 : 3 ≤ ((k * M + 1) * (d + 1)) * C * P := by
      have h := Nat.mul_le_mul hprod2 hP1
      simpa using h
    dsimp only [term]
    exact hprod3
  have hlow : 3 + k * C ≤ 2 * term := by
    have h := Nat.add_le_add hterm_ge3 hterm_ge_kC
    calc 3 + k * C ≤ term + term := h
      _ = 2 * term := by ring
  have hmain : 3 + k * C + term ≤ target := by
    have h1 : 3 + k * C + term ≤ 2 * term + term :=
      Nat.add_le_add_right hlow term
    have h2 : 2 * term + term = 3 * term := by ring
    have h3 : 3 * term ≤ 5 * term := Nat.mul_le_mul_right term (by omega)
    calc 3 + k * C + term ≤ 2 * term + term := h1
      _ = 3 * term := h2
      _ ≤ 5 * term := h3
      _ ≤ target := hterm5
  have htarget_shape : target =
      ((k + 1) * (d + 2) * (3 * M + 3)) * (P * (M + 1) ^ 2) := by
    dsimp only [target]
    rw [Nat.mul_assoc]
  change 3 + k * (3 * M + 3) +
      (k * M + 1) * (d + 1) * (3 * M + 3) * P ≤
      ((k + 1) * (d + 2) * (3 * M + 3)) * (P * (M + 1) ^ 2)
  rw [← htarget_shape]
  exact hmain

lemma evals_capBuild (d k M : ℕ) (hM : 3 ≤ M) (st bits : List Bool)
    (s0 : OurState P.σ Q.σ) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phMulStart), var := s0,
        stk := capStacks P Q st bits M (List.replicate k true) []
          (List.replicate d true) }
      (some { l := some (lp phCmpState), var := s',
              stk := capStacks P Q st bits M
                (List.replicate (k * M ^ d) true) [] [] })
      ((k + 1) * (d + 1) * (3 * M + 3) * (M + 1) ^ (2 * d + 3)) := by
  induction d generalizing k s0 with
  | zero =>
    let S0 : ∀ j, List (OurΓ P.Γ Q.Γ j) :=
      capStacks P Q st bits M (List.replicate k true) []
        (List.replicate 0 true)
    have hdeg0 : S0 (auxK (KP := P.K) (KQ := Q.K) aDeg) = [] := by
      simp +decide [S0, capStacks, auxState, auxK, aDeg]
    have hp := phaseStmt_mulStart (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hstep := step_auxPopFlag_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut (ph := phMulStart) (done := phCmpState)
      (nxt := phCapLoop) (a := aDeg) hp s0 S0 hdeg0
    let s1 : OurState P.σ Q.σ := { s0 with flag := true }
    have hevals : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMulStart), var := s0, stk := S0 }
        (some { l := some (lp phCmpState), var := s1,
                stk := Function.update S0 (auxK aDeg) [] }) 1 :=
      evalsStep (by simpa +decide [s1] using hstep)
    refine ⟨s1, ?_⟩
    have hS0eq : S0 = capStacks P Q st bits M (List.replicate k true) [] [] := by
      simp +decide [S0, List.replicate_zero]
    have htarget : capStacks P Q st bits M
        (List.replicate (k * M ^ 0) true) [] [] =
        capStacks P Q st bits M (List.replicate k true) [] [] := by
      simp
    have hupd : Function.update S0 (auxK (KP := P.K) (KQ := Q.K) aDeg) [] = S0 := by
      rw [← hdeg0]
      exact Function.update_eq_self _ _
    have hev' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMulStart), var := s0,
          stk := capStacks P Q st bits M (List.replicate k true) [] [] }
        (some { l := some (lp phCmpState), var := s1,
                stk := capStacks P Q st bits M
                  (List.replicate (k * M ^ 0) true) [] [] }) 1 := by
      have h := hevals
      rw [hupd, hS0eq] at h
      simpa +decide [htarget] using h
    apply evalsMono hev'
    have hpos : 1 ≤ (k + 1) * (0 + 1) * (3 * M + 3) * (M + 1) ^ (2 * 0 + 3) := by
      have h1 : 1 ≤ k + 1 := by omega
      have h0 : 1 ≤ 0 + 1 := by omega
      have h2 : 1 ≤ 3 * M + 3 := by omega
      have h3 : 1 ≤ (M + 1) ^ (2 * 0 + 3) := Nat.one_le_pow _ _ (by omega)
      have h12 : 1 ≤ (k + 1) * (0 + 1) := Nat.mul_le_mul h1 h0
      have h123 : 1 ≤ (k + 1) * (0 + 1) * (3 * M + 3) :=
        Nat.mul_le_mul h12 h2
      exact Nat.mul_le_mul h123 h3
    simpa using hpos
  | succ d ih =>
    let S0 : ∀ j, List (OurΓ P.Γ Q.Γ j) :=
      capStacks P Q st bits M (List.replicate k true) []
        (List.replicate (d + 1) true)
    have hdeg0 : S0 (auxK (KP := P.K) (KQ := Q.K) aDeg) =
        true :: List.replicate d true := by
      simp +decide [S0, capStacks, auxState, auxK, aDeg, List.replicate_succ]
    have hp := phaseStmt_mulStart (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hstep := step_auxPopFlag_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut (ph := phMulStart) (done := phCmpState)
      (nxt := phCapLoop) (a := aDeg) hp s0 S0 true
      (List.replicate d true) hdeg0
    let S1 : ∀ j, List (OurΓ P.Γ Q.Γ j) :=
      Function.update S0 (auxK aDeg) (List.replicate d true)
    let s1 : OurState P.σ Q.σ := { s0 with flag := false }
    have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMulStart), var := s0, stk := S0 }
        (some { l := some (lp phCapLoop), var := s1, stk := S1 }) 1 :=
      evalsStep (by simpa +decide [S1, s1] using hstep)
    have hS1eq : S1 = capStacks P Q st bits M (List.replicate k true) []
        (List.replicate d true) := by
      funext j
      cases j with
      | inl a =>
        cases a <;>
          simp +decide [S1, S0, capStacks, auxState, upd_apply, auxK, aDeg,
            List.replicate_succ]
      | inr kq =>
        cases kq <;> simp +decide [S1, S0, capStacks, auxState, upd_apply, auxK,
          embedKPin, embedKQ]
    obtain ⟨s2, htok⟩ := evals_capTokens (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut k 0 M st bits (List.replicate d true) s1
    have htok' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phCapLoop), var := s1, stk := S1 }
        (some { l := some (lp phCapLoop), var := s2,
                stk := capStacks P Q st bits M []
                  (List.replicate (0 + k * M) true)
                  (List.replicate d true) }) (k * (2 * M + 3)) := by
      rw [hS1eq]
      exact htok
    have hpCap := phaseStmt_capLoop (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hcapnil := step_auxPopFlag_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut (ph := phCapLoop) (done := phMoveNew)
      (nxt := phCopyLoad) (a := aCap) hpCap s2
      (capStacks P Q st bits M [] (List.replicate (0 + k * M) true)
        (List.replicate d true))
      (by simp +decide [capStacks, auxState, auxK, aCap])
    let S2 : ∀ j, List (OurΓ P.Γ Q.Γ j) :=
      Function.update (capStacks P Q st bits M [] (List.replicate (0 + k * M) true)
        (List.replicate d true)) (auxK aCap) []
    let s3 : OurState P.σ Q.σ := { s2 with flag := true }
    have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phCapLoop), var := s2,
          stk := capStacks P Q st bits M [] (List.replicate (0 + k * M) true)
            (List.replicate d true) }
        (some { l := some (lp phMoveNew), var := s3, stk := S2 }) 1 :=
      evalsStep (by simpa +decide [S2, s3] using hcapnil)
    have hpMove := phaseStmt_moveNew (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut
    have hS2src : S2 (auxK (KP := P.K) (KQ := Q.K) aCapNew) =
        List.replicate (k * M) true := by
      dsimp only [S2]
      rw [upd_apply, dif_neg]
      · simp +decide [capStacks, auxState, auxK, aCapNew, Nat.zero_add]
      · intro h; cases h
    have hS2dst : S2 (auxK (KP := P.K) (KQ := Q.K) aCap) = [] := by
      dsimp only [S2]
      rw [upd_apply, dif_pos rfl]
    have hmove := evals_moveAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
      phMoveNew phMulStart aCapNew aCap
      (auxK_ne (by decide : aCapNew ≠ aCap))
      (fun s S hs => step_moveAux_done_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phMoveNew phMulStart
        aCapNew aCap hpMove s S hs)
      (fun s S b t hs => step_moveAux_self_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut phMoveNew phMulStart aCapNew aCap hpMove
        (by decide : aCapNew ≠ aCap) s S b t hs)
      (List.replicate (k * M) true) [] s3 S2 hS2src hS2dst
    let S3 : ∀ j, List (OurΓ P.Γ Q.Γ j) := Function.update S2 (auxK aCapNew) []
    let S4 : ∀ j, List (OurΓ P.Γ Q.Γ j) :=
      Function.update S3 (auxK aCap)
        ((List.replicate (k * M) true).reverse ++ [])
    let s4 : OurState P.σ Q.σ := { s3 with flag := true, sym := false }
    have hS4eq : S4 = capStacks P Q st bits M (List.replicate (k * M) true) []
        (List.replicate d true) := by
      funext j
      cases j with
      | inl a =>
        cases a <;>
          simp +decide [S4, S3, S2, capStacks, auxState, upd_apply, auxK,
            aCap, aCapNew, aDeg, reverse_replicate_true, Nat.zero_add]
      | inr kq => simp +decide [S4, S3, S2, capStacks, auxState, upd_apply, auxK]
    have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMoveNew), var := s3, stk := S2 }
        (some { l := some (lp phMulStart), var := s4, stk := S4 })
        (k * M + 1) := by
      simpa +decide [S4, s4] using hmove
    have h3' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMoveNew), var := s3, stk := S2 }
        (some { l := some (lp phMulStart), var := s4,
                stk := capStacks P Q st bits M (List.replicate (k * M) true) []
                  (List.replicate d true) }) (k * M + 1) := by
      simpa +decide [hS4eq] using h3
    obtain ⟨s5, h4⟩ := ih (k * M) s4
    have h4' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMulStart), var := s4,
          stk := capStacks P Q st bits M (List.replicate (k * M) true) []
            (List.replicate d true) }
        (some { l := some (lp phCmpState), var := s5,
                stk := capStacks P Q st bits M
                  (List.replicate ((k * M) * M ^ d) true) [] [] })
        ((k * M + 1) * (d + 1) * (3 * M + 3) * (M + 1) ^ (2 * d + 3)) :=
      by simpa using h4
    refine ⟨s5, ?_⟩
    have hcomp := evalsTrans h1 (evalsTrans htok' (evalsTrans h2 (evalsTrans h3' h4')))
    have hstkfin : capStacks P Q st bits M
          (List.replicate ((k * M) * M ^ d) true) [] [] =
        capStacks P Q st bits M (List.replicate (k * M ^ (d + 1)) true) [] [] := by
      have harith : (k * M) * M ^ d = k * M ^ (d + 1) := by
        rw [pow_succ]
        ring
      rw [harith]
    rw [hstkfin] at hcomp
    apply evalsMono hcomp
    have hsteps : 1 + ((k * (2 * M + 3)) + (1 + ((k * M + 1) +
        ((k * M + 1) * (d + 1) * (3 * M + 3) * (M + 1) ^ (2 * d + 3))))) =
        3 + k * (3 * M + 3) +
          (k * M + 1) * (d + 1) * (3 * M + 3) * (M + 1) ^ (2 * d + 3) := by
      ring
    rw [hsteps]
    exact capBound_arith M k d hM


lemma map_symm_bitEncode {X : Type} (pin : X ≃ Bool) (l : List Bool) :
    List.map (fun b : Bool => pin.symm b) (bitEncode l) =
      l.flatMap (fun b => [pin.symm true, pin.symm b, pin.symm false]) := by
  rw [bitEncode_list_eq]
  simp +decide [List.map_flatMap, List.map_append]

lemma map_symm_delimit {X : Type} (pin : X ≃ Bool) (l : List Bool) :
    List.map (fun b : Bool => pin.symm b) (delimit (bitEncode l)) =
      l.flatMap (fun b =>
        [pin.symm true, pin.symm true, pin.symm true, pin.symm b,
         pin.symm true, pin.symm false]) ++ [pin.symm false] := by
  rw [delimit_bitEncode]
  simp +decide [List.map_flatMap, List.map_append]

lemma map_symm_pair {X : Type} (pin : X ≃ Bool) (st : List Bool) (bit : Bool) :
    List.map (fun b : Bool => pin.symm b) (bitEncode (st, bit)) =
      st.flatMap (fun b =>
        [pin.symm true, pin.symm true, pin.symm true, pin.symm b,
         pin.symm true, pin.symm false]) ++ [pin.symm false, pin.symm bit] := by
  rw [bitEncode_pair_list, bitEncode_bool, List.map_append, map_symm_delimit]
  simp +decide [List.append_assoc]

lemma evals_buildP (st : List Bool) (bit : Bool)
    (s0 : OurState P.σ Q.σ) (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hsym : s0.sym = bit)
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse)
    (hP0 : S (embedKPin P.k₀) = []) :
    ∃ (s' : OurState P.σ Q.σ), EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPInit), var := s0, stk := S }
      (some { l := some (lpinP (ΛQ := Q.Λ) P.main),
              var := { s' with pinv := P.initialState },
              stk := Function.update (Function.update S (auxK aSt) [])
                (embedKPin P.k₀)
                (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) })
      (st.length + 3) := by
  have hstep1 := step_pInit (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s0 S
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S (embedKPin P.k₀)
      (pinIn.symm false :: pinIn.symm s0.sym :: S (embedKPin P.k₀))
  have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPInit), var := s0, stk := S }
      (some { l := some (lp phPBlocks), var := s0, stk := S1 }) 1 :=
    evalsStep (by simpa +decide [S1] using hstep1)
  have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · exact hSt
    · intro h; cases h
  have hS1p0 : S1 (embedKPin P.k₀) =
      pinIn.symm false :: pinIn.symm bit :: [] := by
    dsimp only [S1]
    rw [upd_apply, dif_pos rfl, hP0, hsym]
  obtain ⟨s2, h2⟩ := evals_pBlocks (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut st.reverse s0 S1
    (pinIn.symm false :: pinIn.symm bit :: []) hS1st hS1p0
  have hmap : st.flatMap (fun b =>
      [pinIn.symm true, pinIn.symm true, pinIn.symm true, pinIn.symm b,
       pinIn.symm true, pinIn.symm false]) ++
      [pinIn.symm false, pinIn.symm bit] =
      List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit)) :=
    (map_symm_pair pinIn st bit).symm
  have h2' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPBlocks), var := s0, stk := S1 }
      (some { l := some (lp phPStart), var := s2,
              stk := Function.update (Function.update S1 (auxK aSt) [])
                (embedKPin P.k₀)
                (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) })
      (st.reverse.length + 1) := by
    have h := h2
    simp only [List.reverse_reverse] at h
    rw [hmap] at h
    exact h
  refine ⟨s2, ?_⟩
  have hstep3 := step_pStart (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s2
    (Function.update (Function.update S1 (auxK aSt) [])
      (embedKPin P.k₀)
      (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))))
  have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPStart), var := s2,
        stk := Function.update (Function.update S1 (auxK aSt) [])
          (embedKPin P.k₀)
          (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) }
      (some { l := some (lpinP (ΛQ := Q.Λ) P.main),
              var := { s2 with pinv := P.initialState },
              stk := Function.update (Function.update S1 (auxK aSt) [])
                (embedKPin P.k₀)
                (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) }) 1 :=
    evalsStep (by
      simpa using hstep3)
  have hcomp := evalsTrans h1 (evalsTrans h2' h3)
  have hstk : Function.update (Function.update S1 (auxK aSt) [])
        (embedKPin P.k₀)
        (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) =
      Function.update (Function.update S (auxK aSt) [])
        (embedKPin P.k₀)
        (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))) := by
    funext k
    cases k with
    | inl a =>
      cases a <;>
        simp +decide [S1, upd_apply, auxK, aSt]
    | inr kp =>
      cases kp with
      | inl kp' =>
        by_cases hk : kp' = P.k₀
        · subst hk
          simp +decide [S1, upd_apply, embedKPin]
        · simp +decide [S1, upd_apply, hk, embedKPin]
      | inr kq => simp +decide [S1, upd_apply, embedKQ]
  rw [hstk] at hcomp
  have hsteps : 1 + ((st.reverse.length + 1) + 1) = st.length + 3 := by
    rw [List.length_reverse]; omega
  rw [hsteps] at hcomp
  exact hcomp


lemma simP_init (input : List (P.Γ P.k₀))
    (s : OurState P.σ Q.σ) (S : ∀ j, List (OurΓ P.Γ Q.Γ j))
    (hpinv : s.pinv = P.initialState)
    (h0 : S (embedKPin P.k₀) = input)
    (hother : ∀ kp : P.K, kp ≠ P.k₀ → S (embedKPin kp) = []) :
    SimP (P := P) (Q := Q) (initList P input)
      { l := some (lpinP (ΛQ := Q.Λ) P.main), var := s, stk := S } := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa +decide [initList] using hpinv
  · intro kp
    by_cases hk : kp = P.k₀
    · subst hk
      simpa +decide [initList] using h0
    · simp +decide [initList, hk, hother kp hk]

lemma simQ_init (input : List (Q.Γ Q.k₀))
    (s : OurState P.σ Q.σ) (S : ∀ j, List (OurΓ P.Γ Q.Γ j))
    (hdvar : s.dvar = Q.initialState)
    (h0 : S (embedKQ (KP := P.K) Q.k₀) = input)
    (hother : ∀ kq : Q.K, kq ≠ Q.k₀ → S (embedKQ kq) = []) :
    SimQ (P := P) (Q := Q) (initList Q input)
      { l := some (lblD (ΛP := P.Λ) Q.main), var := s, stk := S } := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa +decide [initList] using hdvar
  · intro kq
    by_cases hk : kq = Q.k₀
    · subst hk
      simpa +decide [initList] using h0
    · simp +decide [initList, hk, hother kq hk]


lemma evals_iteration (M capLen : ℕ) (st rest : List Bool) (bit : Bool)
    (pRes : List Bool) (s0 : OurState P.σ Q.σ) (mP : ℕ)
    (hPev : EvalsIn P.step
      (initList P (List.map (fun b : Bool => pinIn.symm b)
        (bitEncode (st, bit))))
      (some (haltList P (List.map (fun b : Bool => pinOut.symm b)
        (bitEncode pRes))))
      mP)
    (hle : pRes.length ≤ capLen) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0,
        stk := loopStacks P Q M capLen st.reverse (bit :: rest) }
      (some { l := some (lp phLoopTop), var := s',
              stk := loopStacks P Q M capLen pRes.reverse rest })
      (mP + st.length + 6 * pRes.length + 8) := by
  let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    loopStacks P Q M capLen st.reverse (bit :: rest)
  have hbits0 : S0 (auxK (KP := P.K) (KQ := Q.K) aBits) = bit :: rest := by
    simp +decide [S0, loopStacks, auxState, auxK, aBits]
  have hst0 : S0 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    simp +decide [S0, loopStacks, auxState, auxK, aSt]
  have hpLoop := phaseStmt_loopTop (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut
  have hstep1 := step_auxPopSymNoPush_cons (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut (ph := phLoopTop) (done := phQBlocks)
    (nxt := phPInit) (a := aBits) hpLoop s0 S0 bit rest hbits0
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S0 (auxK aBits) rest
  let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := bit }
  have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0, stk := S0 }
      (some { l := some (lp phPInit), var := s1, stk := S1 }) 1 :=
    evalsStep (by simpa +decide [S1, s1] using hstep1)
  have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · exact hst0
    · intro h; cases h
  have hS1p0 : S1 (embedKPin P.k₀) = [] := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · simp +decide [S0, loopStacks, auxState, auxK]
    · intro h; cases h
  obtain ⟨s2, h2⟩ := evals_buildP (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut st bit s1 S1 (by simp +decide [s1]) hS1st hS1p0
  let inputP : List (P.Γ P.k₀) :=
    List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))
  let Sbuild : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update S1 (auxK aSt) [])
      (embedKPin P.k₀) inputP
  let sB : OurState P.σ Q.σ := { s2 with pinv := P.initialState }
  have h2' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPInit), var := s1, stk := S1 }
      (some { l := some (lpinP (ΛQ := Q.Λ) P.main),
              var := sB, stk := Sbuild })
      (st.length + 3) := by
    simpa +decide [inputP, Sbuild, sB] using h2
  have hSBk0 : Sbuild (embedKPin P.k₀) = inputP := by
    simp +decide [Sbuild, upd_apply]
  have hSBother : ∀ kp : P.K, kp ≠ P.k₀ →
      Sbuild (embedKPin kp) = [] := by
    intro kp hk
    dsimp only [Sbuild]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · simp +decide [S1, S0, loopStacks, auxState, auxK]
      · intro h; cases h
    · intro h; exact hk (Sum.inl.inj (Sum.inr.inj h))
  have hsim0 : SimP (P := P) (Q := Q) (initList P inputP)
      { l := some (lpinP (ΛQ := Q.Λ) P.main), var := sB, stk := Sbuild } :=
    simP_init (P := P) (Q := Q) inputP sB Sbuild (by rfl) hSBk0 hSBother
  obtain ⟨ocF, hPsimEv, hsimF, hrestF⟩ :=
    simP_evals (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut hsim0 hPev
  rcases ocF with ⟨lblF, varF, stkF⟩
  rcases hsimF with ⟨hFlab, hFvar, hFstk⟩
  rcases hrestF with ⟨hrFlag, hrSym, hrMod, hrDvar, hrAux, hrQ⟩
  dsimp only at hFlab hFvar hFstk hrFlag hrSym hrMod hrDvar hrAux hrQ
  have hFl : lblF = some (lp phPinExtract) := by
    have h1 : lblF = liftLabelP (P := P) (Q := Q) none := hFlab
    simpa +decide [liftLabelP] using h1
  have hFk1 : stkF (embedKPin P.k₁) =
      List.map (fun b : Bool => pinOut.symm b) (bitEncode pRes) := by
    rw [hFstk P.k₁]
    simp +decide [haltList]
  have hFother : ∀ kp : P.K, kp ≠ P.k₁ →
      stkF (embedKPin kp) = [] := by
    intro kp hk
    rw [hFstk kp]
    simp +decide [haltList, hk]
  have hFaux : ∀ a : AuxK,
      stkF (auxK (KP := P.K) (KQ := Q.K) a) = Sbuild (auxK a) := by
    intro a
    rw [hrAux a]
  have hFq : ∀ kq : Q.K, stkF (embedKQ (KP := P.K) kq) = [] := by
    intro kq
    rw [hrQ kq]
    simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK]
  let ocF' : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
    { l := some (lp phPinExtract), var := varF, stk := stkF }
  have hPsimEv' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lpinP (ΛQ := Q.Λ) P.main), var := sB, stk := Sbuild }
      (some ocF') mP := by
    have h := hPsimEv
    have hcfg : ({ l := lblF, var := varF, stk := stkF } :
        TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) = ocF' := by
      apply cfg_ext
      · simp +decide [ocF', hFl]
      · rfl
      · rfl
    rw [hcfg] at h
    exact h
  have hFst0 : stkF (auxK (KP := P.K) (KQ := Q.K) aSt) = [] := by
    rw [hFaux aSt]
    simp +decide [Sbuild, upd_apply]
  obtain ⟨s3, hpin⟩ := evals_pinExtract (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut pRes varF stkF [] hFk1 hFst0
  let S_pin : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update stkF (embedKPin P.k₁) [])
      (auxK aSt) (pRes.reverse ++ [])
  have hpin' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      ocF' (some { l := some (lp phCmpState), var := s3, stk := S_pin })
      (2 * pRes.length + 1) := by
    simpa +decide [ocF', S_pin] using hpin
  have hSpinst : S_pin (auxK (KP := P.K) (KQ := Q.K) aSt) = pRes.reverse := by
    dsimp only [S_pin]
    rw [upd_apply, dif_pos rfl]
    simp
  have hSpincap : S_pin (auxK (KP := P.K) (KQ := Q.K) aCap) =
      List.replicate capLen true := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aCap]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aCap]
      · intro h; cases h
    · intro h; cases h
  have hSpint1 : S_pin (auxK (KP := P.K) (KQ := Q.K) aTmp1) = [] := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aTmp1]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aTmp1]
      · intro h; cases h
    · intro h; cases h
  have hSpint2 : S_pin (auxK (KP := P.K) (KQ := Q.K) aTmp2) = [] := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aTmp2]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aTmp2]
      · intro h; cases h
    · intro h; cases h
  have hle' : pRes.reverse.length ≤ capLen := by
    rw [List.length_reverse]; exact hle
  obtain ⟨s4, hcmp⟩ := evals_cmpSuccess (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut pRes.reverse capLen s3 S_pin [] [] 
    hSpinst hSpincap hSpint1 hSpint2 hle'
  refine ⟨s4, ?_⟩
  have hcomp := evalsTrans h1 (evalsTrans h2' (evalsTrans hPsimEv'
    (evalsTrans hpin' hcmp)))
  have hstkfin : Function.update (Function.update (Function.update
        (Function.update S_pin (auxK aSt) (([].reverse) ++ pRes.reverse))
        (auxK aCap) (([].reverse) ++ List.replicate capLen true))
        (auxK aTmp1) []) (auxK aTmp2) [] =
      loopStacks P Q M capLen pRes.reverse rest := by
    funext k
    cases k with
    | inl a =>
      cases a <;>
        simp +decide [S_pin, Sbuild, S1, S0, loopStacks, auxState, upd_apply, auxK,
          aSt, aBits, aCnt, aCap, aTmp1, aTmp2, aInp, aOut, aTempB,
          aCapNew, aDeg, aTempM, hFaux]
    | inr kq =>
      cases kq with
      | inl kp =>
        by_cases hk : kp = P.k₁
        · subst hk
          simp +decide [S_pin, upd_apply, Sbuild, embedKPin, loopStacks, auxState]
        · simp +decide [S_pin, upd_apply, Sbuild, S1, S0, loopStacks, auxState,
            embedKPin, hk, hFaux, hFother kp hk]
      | inr kq' => simp +decide [S_pin, upd_apply, Sbuild, embedKQ, loopStacks, auxState,
          hFq]
  rw [hstkfin] at hcomp
  simp only [List.length_reverse, List.length_nil, Nat.add_zero] at hcomp
  have hsteps : 1 + ((st.length + 3) + (mP + ((2 * pRes.length + 1) +
      (4 * pRes.length + 3)))) = mP + st.length + 6 * pRes.length + 8 := by ring
  rw [hsteps] at hcomp
  exact hcomp


def clearedStacks (P Q : FinTM2)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : ∀ k, List (OurΓ P.Γ Q.Γ k)
  | Sum.inl _ => []
  | Sum.inr k' => S (Sum.inr k')

def auxSize (P Q : FinTM2)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) : ℕ :=
  (S (auxK (KP := P.K) (KQ := Q.K) aInp)).length +
  (S (auxK aSt)).length + (S (auxK aBits)).length +
  (S (auxK aTempB)).length + (S (auxK aCnt)).length +
  (S (auxK aCap)).length + (S (auxK aCapNew)).length +
  (S (auxK aDeg)).length + (S (auxK aTmp1)).length +
  (S (auxK aTmp2)).length + (S (auxK aTempM)).length

lemma evals_cleanup (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hOut : S (auxK (KP := P.K) (KQ := Q.K) aOut) = []) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phClearInp), var := s0, stk := S }
      (some { l := some (lp phEmitOut),
              var := { s0 with flag := true },
              stk := clearedStacks P Q S })
      (auxSize P Q S + 11) := by
  have hpInp : phaseStmt P Q D pinIn pinOut dIn dOut phClearInp =
      pop (auxK aInp) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearSt))
          (goto (fun _ => lp phClearInp))) := by rfl
  have hpSt : phaseStmt P Q D pinIn pinOut dIn dOut phClearSt =
      pop (auxK aSt) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearBits))
          (goto (fun _ => lp phClearSt))) := by rfl
  have hpBits : phaseStmt P Q D pinIn pinOut dIn dOut phClearBits =
      pop (auxK aBits) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearTempB))
          (goto (fun _ => lp phClearBits))) := by rfl
  have hpTempB : phaseStmt P Q D pinIn pinOut dIn dOut phClearTempB =
      pop (auxK aTempB) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearCnt))
          (goto (fun _ => lp phClearTempB))) := by rfl
  have hpCnt : phaseStmt P Q D pinIn pinOut dIn dOut phClearCnt =
      pop (auxK aCnt) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearCap))
          (goto (fun _ => lp phClearCnt))) := by rfl
  have hpCap : phaseStmt P Q D pinIn pinOut dIn dOut phClearCap =
      pop (auxK aCap) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearCapNew))
          (goto (fun _ => lp phClearCap))) := by rfl
  have hpCapNew : phaseStmt P Q D pinIn pinOut dIn dOut phClearCapNew =
      pop (auxK aCapNew) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearDeg))
          (goto (fun _ => lp phClearCapNew))) := by rfl
  have hpDeg : phaseStmt P Q D pinIn pinOut dIn dOut phClearDeg =
      pop (auxK aDeg) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearTmp1))
          (goto (fun _ => lp phClearDeg))) := by rfl
  have hpTmp1 : phaseStmt P Q D pinIn pinOut dIn dOut phClearTmp1 =
      pop (auxK aTmp1) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearTmp2))
          (goto (fun _ => lp phClearTmp1))) := by rfl
  have hpTmp2 : phaseStmt P Q D pinIn pinOut dIn dOut phClearTmp2 =
      pop (auxK aTmp2) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phClearTempM))
          (goto (fun _ => lp phClearTmp2))) := by rfl
  have hpTempM : phaseStmt P Q D pinIn pinOut dIn dOut phClearTempM =
      pop (auxK aTempM) (fun s o => { s with flag := o.isNone })
        (branch (fun s => s.flag) (goto (fun _ => lp phEmitOut))
          (goto (fun _ => lp phClearTempM))) := by rfl
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S (auxK aInp) []
  let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S1 (auxK aSt) []
  let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S2 (auxK aBits) []
  let S4 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S3 (auxK aTempB) []
  let S5 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S4 (auxK aCnt) []
  let S6 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S5 (auxK aCap) []
  let S7 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S6 (auxK aCapNew) []
  let S8 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S7 (auxK aDeg) []
  let S9 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S8 (auxK aTmp1) []
  let S10 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S9 (auxK aTmp2) []
  let S11 : ∀ k, List (OurΓ P.Γ Q.Γ k) := Function.update S10 (auxK aTempM) []
  have e1 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearInp phClearSt aInp
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearInp phClearSt phClearInp aInp hpInp s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearInp phClearSt aInp hpInp s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aInp)) s0 S rfl
  have e2 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearSt phClearBits aSt
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearSt phClearBits phClearSt aSt hpSt s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearSt phClearBits aSt hpSt s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aSt)) { s0 with flag := true } S1
    (by simp +decide [S1, upd_apply])
  have e3 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearBits phClearTempB aBits
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearBits phClearTempB phClearBits aBits hpBits s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearBits phClearTempB aBits hpBits s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aBits)) { s0 with flag := true } S2
    (by simp +decide [S2, S1, upd_apply])
  have e4 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearTempB phClearCnt aTempB
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTempB phClearCnt phClearTempB aTempB hpTempB s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTempB phClearCnt aTempB hpTempB s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aTempB)) { s0 with flag := true } S3
    (by simp +decide [S3, S2, S1, upd_apply])
  have e5 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearCnt phClearCap aCnt
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCnt phClearCap phClearCnt aCnt hpCnt s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCnt phClearCap aCnt hpCnt s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aCnt)) { s0 with flag := true } S4
    (by simp +decide [S4, S3, S2, S1, upd_apply])
  have e6 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearCap phClearCapNew aCap
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCap phClearCapNew phClearCap aCap hpCap s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCap phClearCapNew aCap hpCap s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aCap)) { s0 with flag := true } S5
    (by simp +decide [S5, S4, S3, S2, S1, upd_apply])
  have e7 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearCapNew phClearDeg aCapNew
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCapNew phClearDeg phClearCapNew aCapNew hpCapNew s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearCapNew phClearDeg aCapNew hpCapNew s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aCapNew)) { s0 with flag := true } S6
    (by simp +decide [S6, S5, S4, S3, S2, S1, upd_apply])
  have e8 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearDeg phClearTmp1 aDeg
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearDeg phClearTmp1 phClearDeg aDeg hpDeg s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearDeg phClearTmp1 aDeg hpDeg s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aDeg)) { s0 with flag := true } S7
    (by simp +decide [S7, S6, S5, S4, S3, S2, S1, upd_apply])
  have e9 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearTmp1 phClearTmp2 aTmp1
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTmp1 phClearTmp2 phClearTmp1 aTmp1 hpTmp1 s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTmp1 phClearTmp2 aTmp1 hpTmp1 s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aTmp1)) { s0 with flag := true } S8
    (by simp +decide [S8, S7, S6, S5, S4, S3, S2, S1, upd_apply])
  have e10 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearTmp2 phClearTempM aTmp2
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTmp2 phClearTempM phClearTmp2 aTmp2 hpTmp2 s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTmp2 phClearTempM aTmp2 hpTmp2 s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aTmp2)) { s0 with flag := true } S9
    (by simp +decide [S9, S8, S7, S6, S5, S4, S3, S2, S1, upd_apply])
  have e11 := evals_clearAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phClearTempM phEmitOut aTempM
    (fun s S hs => step_clear_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTempM phEmitOut phClearTempM aTempM hpTempM s S hs)
    (fun s S b t hs => step_clear_done_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phClearTempM phEmitOut aTempM hpTempM s S b t hs)
    (S (auxK (KP := P.K) (KQ := Q.K) aTempM)) { s0 with flag := true } S10
    (by simp +decide [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, upd_apply])
  have hcomp := evalsTrans e1 (evalsTrans e2 (evalsTrans e3 (evalsTrans e4
    (evalsTrans e5 (evalsTrans e6 (evalsTrans e7 (evalsTrans e8
    (evalsTrans e9 (evalsTrans e10 e11)))))))))
  have hstk : Function.update S10 (auxK (KP := P.K) (KQ := Q.K) aTempM) [] =
      clearedStacks P Q S := by
    change S11 = clearedStacks P Q S
    funext k
    cases k with
    | inl a =>
      cases a <;>
        first
        | (simpa +decide [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
            clearedStacks, upd_apply, auxK, aOut] using hOut)
        | simp +decide [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
            clearedStacks, upd_apply, auxK]
    | inr k' => simp +decide [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
        clearedStacks, upd_apply, auxK]
  have hsteps : (S (auxK (KP := P.K) (KQ := Q.K) aInp)).length + 1 +
      ((S (auxK aSt)).length + 1 +
      ((S (auxK aBits)).length + 1 +
      ((S (auxK aTempB)).length + 1 +
      ((S (auxK aCnt)).length + 1 +
      ((S (auxK aCap)).length + 1 +
      ((S (auxK aCapNew)).length + 1 +
      ((S (auxK aDeg)).length + 1 +
      ((S (auxK aTmp1)).length + 1 +
      ((S (auxK aTmp2)).length + 1 +
      ((S (auxK aTempM)).length + 1)))))))))) = auxSize P Q S + 11 := by
    simp +decide [auxSize]
    ring
  rw [hstk] at hcomp
  rw [← hsteps]
  simpa using hcomp


lemma initList_stk_k0 (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk M.k₀ = s := by
  simp [initList]

lemma haltList_stk_k1 (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma final_stk_eq_of_empty (S : ∀ k, List (OurΓ P.Γ Q.Γ k))
    (hP : ∀ kp : P.K, S (embedKPin kp) = [])
    (hQ : ∀ kq : Q.K, S (embedKQ kq) = [])
    (result : Bool) :
    Function.update (clearedStacks P Q S)
        (auxK (KP := P.K) (KQ := Q.K) aOut)
        (result :: clearedStacks P Q S (auxK aOut)) =
      (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode result)).stk := by
  funext k
  cases k with
  | inl a =>
    cases a with
    | out =>
      change Function.update (clearedStacks P Q S)
          (auxK (KP := P.K) (KQ := Q.K) aOut)
          (result :: clearedStacks P Q S (auxK aOut))
          (auxK (KP := P.K) (KQ := Q.K) aOut) =
        (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
          (bitEncode result)).stk (auxK (KP := P.K) (KQ := Q.K) aOut)
      have hL : Function.update (clearedStacks P Q S)
          (auxK (KP := P.K) (KQ := Q.K) aOut)
          (result :: clearedStacks P Q S (auxK aOut))
          (auxK (KP := P.K) (KQ := Q.K) aOut) = [result] := by
        rw [upd_apply, dif_pos rfl]
        simp +decide [clearedStacks]
      have hR : (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
          (bitEncode result)).stk (auxK (KP := P.K) (KQ := Q.K) aOut) =
          [result] := by
        have hbit : bitEncode result = [result] := bitEncode_bool result
        rw [hbit]
        exact haltList_stk_k1 (buildOurTM P Q D pinIn pinOut dIn dOut) [result]
      rw [hL, hR]
    | inp => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | st => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | bits => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | tempB => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | cnt => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | cap => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | capNew => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | deg => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | tmp1 => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | tmp2 => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
    | tempM => simp +decide [clearedStacks, haltList, buildOurTM, bitEncode_bool, upd_apply, auxK]
  | inr k' =>
    cases k' with
    | inl kp =>
      simp +decide [clearedStacks, haltList, buildOurTM, upd_apply, embedKPin, hP kp]
    | inr kq =>
      simp +decide [clearedStacks, haltList, buildOurTM, upd_apply, embedKQ, hQ kq]

lemma evals_cmpFail (L : List Bool) (c : ℕ) (s0 : OurState P.σ Q.σ)
    (S : ∀ k, List (OurΓ P.Γ Q.Γ k)) (U V : List Bool)
    (hSt : S (auxK (KP := P.K) (KQ := Q.K) aSt) = L)
    (hCap : S (auxK (KP := P.K) (KQ := Q.K) aCap) = List.replicate c true)
    (hT1 : S (auxK (KP := P.K) (KQ := Q.K) aTmp1) = U)
    (hT2 : S (auxK (KP := P.K) (KQ := Q.K) aTmp2) = V)
    (hP : ∀ kp : P.K, S (embedKPin kp) = [])
    (hQ : ∀ kq : Q.K, S (embedKQ kq) = [])
    (hOut : S (auxK (KP := P.K) (KQ := Q.K) aOut) = [])
    (hgt : c < L.length) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phCmpState), var := s0, stk := S }
      (some (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode false)))
      (2 * c + 4 + auxSize P Q S + 11) := by
  induction L generalizing c s0 S U V with
  | nil => simp at hgt
  | cons b t ih =>
    cases c with
    | zero =>
      have hpSt := phaseStmt_cmpState (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep1 := step_auxPopSym_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpState) (done := phCmpRestoreCap)
        (nxt := phCmpCap) (a := aSt) (dst := aTmp1) hpSt
        (by decide : aSt ≠ aTmp1) s0 S b t (by simpa using hSt)
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update (Function.update S (auxK aSt) t) (auxK aTmp1)
          (b :: U)
      let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := b }
      have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpState), var := s0, stk := S }
          (some { l := some (lp phCmpCap), var := s1, stk := S1 }) 1 :=
        evalsStep (by
          have hT1' : S (auxK aTmp1) = U := hT1
          simpa +decide [S1, s1, hT1'] using hstep1)
      have hS1cap : S1 (auxK (KP := P.K) (KQ := Q.K) aCap) = [] := by
        dsimp only [S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · simpa using hCap
          · intro h; cases h
        · intro h; cases h
      have hpCap := phaseStmt_cmpCap (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep2 := step_auxPopSym_nil (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpCap) (done := phAbortStart)
        (nxt := phCmpState) (a := aCap) (dst := aTmp2) hpCap s1 S1 hS1cap
      let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update S1 (auxK aCap) []
      let s2 : OurState P.σ Q.σ := { s1 with flag := true, sym := false }
      have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpCap), var := s1, stk := S1 }
          (some { l := some (lp phAbortStart), var := s2, stk := S2 }) 1 :=
        evalsStep (by simpa +decide [S2, s2] using hstep2)
      have hstep3 := step_abortStart (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut s2 S2
      let s3 : OurState P.σ Q.σ := { s2 with sym := false }
      have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phAbortStart), var := s2, stk := S2 }
          (some { l := some (lp phClearInp), var := s3, stk := S2 }) 1 :=
        evalsStep (by simpa +decide [s3] using hstep3)
      have hS2out : S2 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap] using hOut
      have hclean := evals_cleanup (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut s3 S2 hS2out
      have hS2cap : S2 (auxK (KP := P.K) (KQ := Q.K) aCap) = [] := by
        dsimp only [S2]
        rw [upd_apply, dif_pos rfl]
      have hS2P : ∀ kp : P.K, S2 (embedKPin kp) = [] := by
        intro kp
        dsimp only [S2, S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · rw [upd_apply, dif_neg]
            · exact hP kp
            · intro h; cases h
          · intro h; cases h
        · intro h; cases h
      have hS2Q : ∀ kq : Q.K, S2 (embedKQ kq) = [] := by
        intro kq
        dsimp only [S2, S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · rw [upd_apply, dif_neg]
            · exact hQ kq
            · intro h; cases h
          · intro h; cases h
        · intro h; cases h
      have hclean' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phClearInp), var := s3, stk := S2 }
          (some { l := some (lp phEmitOut),
                  var := { s3 with flag := true },
                  stk := clearedStacks P Q S2 })
          (auxSize P Q S2 + 11) := hclean
      have hstep4 := step_emitOut (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut { s3 with flag := true } (clearedStacks P Q S2)
      let finalCfg : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
        { l := none, var := initialOurState P Q,
          stk := Function.update (clearedStacks P Q S2)
            (auxK (KP := P.K) (KQ := Q.K) aOut)
            (false :: clearedStacks P Q S2 (auxK aOut)) }
      have h4 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phEmitOut), var := { s3 with flag := true },
            stk := clearedStacks P Q S2 }
          (some finalCfg) 1 := by
        have hsym : ({ s3 with flag := true } : OurState P.σ Q.σ).sym = false := by
          dsimp only [s3, s2, s1]
        have hstep4' := hstep4
        rw [hsym] at hstep4'
        exact evalsStep (by simpa +decide [finalCfg] using hstep4')
      have hfinalCfg : finalCfg =
          haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
            (bitEncode false) := by
        have hst : Function.update (clearedStacks P Q S2)
            (auxK (KP := P.K) (KQ := Q.K) aOut)
            (false :: clearedStacks P Q S2 (auxK aOut)) =
            (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
              (bitEncode false)).stk :=
          final_stk_eq_of_empty (P := P) (Q := Q) (D := D)
            pinIn pinOut dIn dOut S2 hS2P hS2Q false
        apply cfg_ext
        · rfl
        · rfl
        · exact hst
      have hcomp := evalsTrans h1 (evalsTrans h2 (evalsTrans h3
        (evalsTrans hclean' h4)))
      rw [hfinalCfg] at hcomp
      have haux : auxSize P Q S2 = auxSize P Q S := by
        dsimp only [auxSize]
        rw [hSt, hT1, hCap]
        simp +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2,
          List.length_cons, List.length_nil, List.replicate_zero,
          List.length_replicate] <;> omega
      rw [haux] at hcomp
      have hsteps : 1 + (1 + (1 + ((auxSize P Q S + 11) + 1))) =
          2 * 0 + 4 + auxSize P Q S + 11 := by
        omega
      rw [hsteps] at hcomp
      exact hcomp
    | succ c' =>
      have hpSt := phaseStmt_cmpState (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep1 := step_auxPopSym_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpState) (done := phCmpRestoreCap)
        (nxt := phCmpCap) (a := aSt) (dst := aTmp1) hpSt
        (by decide : aSt ≠ aTmp1) s0 S b t (by simpa using hSt)
      let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update (Function.update S (auxK aSt) t) (auxK aTmp1)
          (b :: U)
      let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := b }
      have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpState), var := s0, stk := S }
          (some { l := some (lp phCmpCap), var := s1, stk := S1 }) 1 :=
        evalsStep (by
          have hT1' : S (auxK aTmp1) = U := hT1
          simpa +decide [S1, s1, hT1'] using hstep1)
      have hS1cap : S1 (auxK (KP := P.K) (KQ := Q.K) aCap) =
          true :: List.replicate c' true := by
        dsimp only [S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · rw [← List.replicate_succ]
            exact hCap
          · intro h; cases h
        · intro h; cases h
      have hS1tmp2 : S1 (auxK (KP := P.K) (KQ := Q.K) aTmp2) = V := by
        dsimp only [S1]
        rw [upd_apply, dif_neg]
        · rw [upd_apply, dif_neg]
          · exact hT2
          · intro h; cases h
        · intro h; cases h
      have hpCap := phaseStmt_cmpCap (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut
      have hstep2 := step_auxPopSym_cons (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut (ph := phCmpCap) (done := phAbortStart)
        (nxt := phCmpState) (a := aCap) (dst := aTmp2) hpCap
        (by decide : aCap ≠ aTmp2) s1 S1 true (List.replicate c' true) hS1cap
      let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
        Function.update (Function.update S1 (auxK aCap) (List.replicate c' true))
          (auxK aTmp2) (true :: V)
      let s2 : OurState P.σ Q.σ := { s1 with flag := false, sym := true }
      have h2 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phCmpCap), var := s1, stk := S1 }
          (some { l := some (lp phCmpState), var := s2, stk := S2 }) 1 :=
        evalsStep (by
          have hT2' : S1 (auxK aTmp2) = V := hS1tmp2
          simpa +decide [S2, s2, hT2'] using hstep2)
      have hS2st : S2 (auxK (KP := P.K) (KQ := Q.K) aSt) = t := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2]
      have hS2cap : S2 (auxK (KP := P.K) (KQ := Q.K) aCap) =
          List.replicate c' true := by
        simp +decide [S2, upd_apply, auxK, aTmp2, aCap]
      have hS2tmp1 : S2 (auxK (KP := P.K) (KQ := Q.K) aTmp1) = b :: U := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2]
          using congrArg (fun x : List Bool => b :: x) hT1
      have hS2tmp2 : S2 (auxK (KP := P.K) (KQ := Q.K) aTmp2) = true :: V := by
        simpa +decide [S2, upd_apply, auxK, aCap, aTmp2]
          using congrArg (fun x : List Bool => true :: x) hS1tmp2
      have hS2P : ∀ kp : P.K, S2 (embedKPin kp) = [] := by
        intro kp
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2] using hP kp
      have hS2Q : ∀ kq : Q.K, S2 (embedKQ kq) = [] := by
        intro kq
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2] using hQ kq
      have hS2out : S2 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
        simpa +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2] using hOut
      have hgt' : c' < t.length := by
        simp at hgt; omega
      have hih := ih c' s2 S2 (b :: U) (true :: V)
        hS2st hS2cap hS2tmp1 hS2tmp2 hS2P hS2Q hS2out hgt' 
      have hcomp := evalsTrans h1 (evalsTrans h2 hih)
      have haux : auxSize P Q S2 = auxSize P Q S := by
        dsimp only [auxSize]
        rw [hSt, hT1, hT2, hCap]
        simp +decide [S2, S1, upd_apply, auxK, aSt, aCap, aTmp1, aTmp2,
          List.length_cons, List.replicate_succ, List.length_replicate] <;> omega
      rw [haux] at hcomp
      have hsteps : 1 + (1 + (2 * c' + 4 + auxSize P Q S + 11)) =
          2 * (c' + 1) + 4 + auxSize P Q S + 11 := by ring
      rw [hsteps] at hcomp
      exact hcomp


lemma auxSize_loopStacks_empty (M capLen : ℕ) :
    auxSize P Q (loopStacks P Q M capLen [] []) = M + capLen := by
  simp +decide [auxSize, loopStacks, auxState, auxK, aInp, aSt, aBits, aTempB,
    aCnt, aCap, aCapNew, aDeg, aTmp1, aTmp2, aTempM]

lemma evals_finishQ (M capLen : ℕ) (st : List Bool) (outRes : Bool)
    (s0 : OurState P.σ Q.σ) (mQ : ℕ)
    (hQev : EvalsIn Q.step
      (initList Q (List.map (fun b : Bool => dIn.symm b) (bitEncode st)))
      (some (haltList Q (List.map (fun b : Bool => dOut.symm b)
        (bitEncode outRes))))
      mQ) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0,
        stk := loopStacks P Q M capLen st.reverse [] }
      (some (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode outRes)))
      (mQ + st.length + M + capLen + 16) := by
  let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    loopStacks P Q M capLen st.reverse []
  have hbits0 : S0 (auxK (KP := P.K) (KQ := Q.K) aBits) = [] := by
    simp +decide [S0, loopStacks, auxState, auxK, aBits]
  have hpLoop := phaseStmt_loopTop (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut
  have hstep1 := step_auxPopSymNoPush_nil (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut (ph := phLoopTop) (done := phQBlocks)
    (nxt := phPInit) (a := aBits) hpLoop s0 S0 hbits0
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S0 (auxK aBits) []
  let s1 : OurState P.σ Q.σ := { s0 with flag := true, sym := false }
  have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0, stk := S0 }
      (some { l := some (lp phQBlocks), var := s1, stk := S1 }) 1 :=
    evalsStep (by simpa +decide [S1, s1] using hstep1)
  have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · simp +decide [S0, loopStacks, auxState, auxK, aSt]
    · intro h; cases h
  have hS1q0 : S1 (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) = [] := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · simp +decide [S0, loopStacks, auxState, auxK]
    · intro h; cases h
  obtain ⟨s2, h2⟩ := evals_qBlocks (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut st.reverse s1 S1 [] hS1st hS1q0
  let inputQ : List (Q.Γ Q.k₀) :=
    List.map (fun b : Bool => dIn.symm b) (bitEncode st)
  let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update S1 (auxK aSt) [])
      (embedKQ Q.k₀) inputQ
  have h2' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phQBlocks), var := s1, stk := S1 }
      (some { l := some (lp phQStart), var := s2, stk := S2 })
      (st.length + 1) := by
    have h := h2
    have hmap : st.flatMap (fun b : Bool =>
        [dIn.symm true, dIn.symm b, dIn.symm false]) =
        List.map (fun b : Bool => dIn.symm b) (bitEncode st) :=
      (map_symm_bitEncode dIn st).symm
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
    have hcfg : ({ l := some (lp phQStart), var := s2, stk := Function.update (Function.update S1 (auxK aSt) []) (embedKQ Q.k₀) (st.flatMap (fun b : Bool => [dIn.symm true, dIn.symm b, dIn.symm false])) } :
        TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) =
        { l := some (lp phQStart), var := s2, stk := S2 } := by
      apply cfg_ext
      · rfl
      · rfl
      · simp +decide [S2, inputQ, hmap]
    rw [hcfg] at h
    exact h
  have hstep3 := step_qStart (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s2 S2
  let s3 : OurState P.σ Q.σ := { s2 with dvar := Q.initialState }
  have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phQStart), var := s2, stk := S2 }
      (some { l := some (lblD (ΛP := P.Λ) Q.main), var := s3, stk := S2 }) 1 :=
    evalsStep (by simpa +decide [s3] using hstep3)
  have hS2q0 : S2 (embedKQ (KP := P.K) (KQ := Q.K) Q.k₀) = inputQ := by
    simp +decide [S2, upd_apply]
  have hS2qother : ∀ kq : Q.K, kq ≠ Q.k₀ → S2 (embedKQ kq) = [] := by
    intro kq hk
    dsimp only [S2]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · simp +decide [S1, S0, loopStacks, auxState, auxK]
      · intro h; cases h
    · intro h; exact hk (Sum.inr.inj (Sum.inr.inj h))
  have hsim0 : SimQ (P := P) (Q := Q) (initList Q inputQ)
      { l := some (lblD (ΛP := P.Λ) Q.main), var := s3, stk := S2 } :=
    simQ_init (P := P) (Q := Q) inputQ s3 S2 (by rfl) hS2q0 hS2qother
  obtain ⟨ocF, hQsimEv, hsimF, hrestF⟩ :=
    simQ_evals (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut hsim0 hQev
  rcases ocF with ⟨lblF, varF, stkF⟩
  rcases hsimF with ⟨hFlab, hFvar, hFstk⟩
  rcases hrestF with ⟨hrFlag, hrSym, hrMod, hrPinv, hrAux, hrP⟩
  dsimp only at hFlab hFvar hFstk hrFlag hrSym hrMod hrPinv hrAux hrP
  have hFl : lblF = some (lp phDdone) := by
    have h1 : lblF = liftLabelQ (P := P) (Q := Q) none := hFlab
    simpa +decide [liftLabelQ] using h1
  have hFk1 : stkF (embedKQ (KP := P.K) Q.k₁) = [dOut.symm outRes] := by
    rw [hFstk Q.k₁]
    simp +decide [haltList, bitEncode_bool]
  have hFother : ∀ kq : Q.K, kq ≠ Q.k₁ →
      stkF (embedKQ kq) = [] := by
    intro kq hk
    rw [hFstk kq]
    simp +decide [haltList, hk]
  have hFp : ∀ kp : P.K, stkF (embedKPin kp) = [] := by
    intro kp
    rw [hrP kp]
    simp +decide [S2, S1, S0, loopStacks, auxState, auxK]
  have hFaux : ∀ a : AuxK,
      stkF (auxK (KP := P.K) (KQ := Q.K) a) = S2 (auxK a) := by
    intro a
    rw [hrAux a]
  let ocF' : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
    { l := some (lp phDdone), var := varF, stk := stkF }
  have hQsimEv' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lblD (ΛP := P.Λ) Q.main), var := s3, stk := S2 }
      (some ocF') mQ := by
    have h := hQsimEv
    have hcfg : ({ l := lblF, var := varF, stk := stkF } :
        TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) = ocF' := by
      apply cfg_ext
      · simp +decide [ocF', hFl]
      · rfl
      · rfl
    rw [hcfg] at h
    exact h
  have hstep4 := step_dDone_cons (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut varF stkF (dOut.symm outRes) [] hFk1
  let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update stkF (embedKQ Q.k₁) []
  let s4 : OurState P.σ Q.σ := { varF with sym := dOut (dOut.symm outRes) }
  have h4 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      ocF' (some { l := some (lp phClearInp), var := s4, stk := S3 }) 1 :=
    evalsStep (by simpa +decide [ocF', S3, s4] using hstep4)
  have hS3eq : S3 = loopStacks P Q M capLen [] [] := by
    funext k
    cases k with
    | inl a =>
      cases a <;>
        simp +decide [S3, hFaux, S2, S1, S0, loopStacks, auxState, upd_apply, auxK,
          aSt, aBits, aCnt, aCap, aCapNew, aDeg, aTmp1, aTmp2, aTempM,
          aInp, aOut, aTempB]
    | inr kq =>
      cases kq with
      | inl kp => simp +decide [S3, hFp kp, loopStacks, auxState, upd_apply, embedKPin]
      | inr kq' =>
        by_cases hk : kq' = Q.k₁
        · subst hk
          simp +decide [S3, upd_apply, embedKQ, loopStacks, auxState]
        · simp +decide [S3, hFother kq' hk, loopStacks, auxState, upd_apply, embedKQ, hk]
  have hS3P : ∀ kp : P.K, S3 (embedKPin kp) = [] := by
    intro kp
    dsimp only [S3]
    rw [upd_apply, dif_neg]
    · rw [hFp kp]
    · intro h; cases h
  have hS3Q : ∀ kq : Q.K, S3 (embedKQ kq) = [] := by
    intro kq
    dsimp only [S3]
    rw [upd_apply]
    by_cases hk : kq = Q.k₁
    · subst hk
      simp
    · rw [dif_neg]
      · rw [hFother kq hk]
      · intro h
        exact hk (Sum.inr.inj (Sum.inr.inj h))
  have hS3out : S3 (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
    rw [hS3eq]
    simp +decide [loopStacks, auxState, auxK, aOut]
  have hclean := evals_cleanup (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s4 S3 hS3out
  have hclean' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phClearInp), var := s4, stk := S3 }
      (some { l := some (lp phEmitOut), var := { s4 with flag := true },
              stk := clearedStacks P Q S3 })
      (auxSize P Q S3 + 11) := hclean
  have hstep5 := step_emitOut (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut { s4 with flag := true } (clearedStacks P Q S3)
  let finalCfg : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
    { l := none, var := initialOurState P Q,
      stk := Function.update (clearedStacks P Q S3)
        (auxK (KP := P.K) (KQ := Q.K) aOut)
        (outRes :: clearedStacks P Q S3 (auxK aOut)) }
  have hsym : s4.sym = outRes := by
    dsimp only [s4]
    simp
  have h5 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phEmitOut), var := { s4 with flag := true },
        stk := clearedStacks P Q S3 }
      (some finalCfg) 1 := by
    exact evalsStep (by simpa [finalCfg, hsym] using hstep5)
  have hfinalCfg : finalCfg =
      haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode outRes) := by
    have hst : Function.update (clearedStacks P Q S3)
        (auxK (KP := P.K) (KQ := Q.K) aOut)
        (outRes :: clearedStacks P Q S3 (auxK aOut)) =
        (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
          (bitEncode outRes)).stk :=
      final_stk_eq_of_empty (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut S3 hS3P hS3Q outRes
    apply cfg_ext
    · rfl
    · rfl
    · exact hst
  have hcomp := evalsTrans h1 (evalsTrans h2' (evalsTrans h3
    (evalsTrans hQsimEv' (evalsTrans h4 (evalsTrans hclean' h5)))))
  rw [hfinalCfg] at hcomp
  have hS3size : auxSize P Q S3 = M + capLen := by
    rw [hS3eq]
    exact auxSize_loopStacks_empty (P := P) (Q := Q) M capLen
  rw [hS3size] at hcomp
  have hsteps : 1 + ((st.length + 1) + (1 + (mQ + (1 + ((M + capLen + 11) + 1))))) =
      mQ + st.length + M + capLen + 16 := by ring
  rw [hsteps] at hcomp
  exact hcomp


def initStacks (P Q : FinTM2) (L : List Bool) :
    ∀ k, List (OurΓ P.Γ Q.Γ k) :=
  auxState P Q (fun a => match a with
    | AuxK.inp => L
    | _ => [])

lemma initList_buildOurTM_stk (L : List Bool) :
    (initList (buildOurTM P Q D pinIn pinOut dIn dOut) L).stk =
      initStacks P Q L := by
  funext k
  cases k with
  | inl a =>
    cases a with
    | inp =>
      let M := buildOurTM P Q D pinIn pinOut dIn dOut
      change (initList M L).stk M.k₀ = L
      exact initList_stk_k0 M L
    | out => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | st => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | bits => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | tempB => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | cnt => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | cap => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | capNew => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | deg => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | tmp1 => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | tmp2 => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
    | tempM => simp +decide [initList, buildOurTM, initStacks, auxState, auxK, aInp]
  | inr k' =>
    cases k' <;>
      simp +decide [initList, buildOurTM, initStacks, auxState, auxK, embedKPin, embedKQ]

lemma evals_parseToMul (s bits : List Bool) :
    ∃ s', EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phParseS), var := initialOurState P Q,
        stk := initStacks P Q (bitEncode (s, bits)) }
      (some { l := some (lp phMulStart), var := s',
              stk := capBuildStacks P Q
                ((bitEncode (s, bits)).length + 2) D s.reverse bits })
      (2 * s.length + 3 * bits.length + 5) := by
  let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    initStacks P Q (bitEncode (s, bits))
  have hInp0 : S0 (auxK (KP := P.K) (KQ := Q.K) aInp) =
      delimit (bitEncode s) ++ bitEncode bits := by
    simp +decide [S0, initStacks, auxState, auxK, aInp, bitEncode_pair_list]
  have hSt0 : S0 (auxK (KP := P.K) (KQ := Q.K) aSt) = [] := by
    simp +decide [S0, initStacks, auxState, auxK, aSt]
  have hCnt0 : S0 (auxK (KP := P.K) (KQ := Q.K) aCnt) = [] := by
    simp +decide [S0, initStacks, auxState, auxK, aCnt]
  obtain ⟨s1, h1⟩ := evals_parseS (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s bits (initialOurState P Q) S0 [] [] hInp0 hSt0 hCnt0
  have h1' := h1
  simp only [List.append_nil] at h1'
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update (Function.update S0 (auxK aInp)
      (bitEncode bits)) (auxK aSt) s.reverse)
      (auxK aCnt) (List.replicate (6 * s.length + 1) true)
  have hS1inp : S1 (auxK (KP := P.K) (KQ := Q.K) aInp) = bitEncode bits := by
    simp +decide [S1, upd_apply]
  have hS1tb : S1 (auxK (KP := P.K) (KQ := Q.K) aTempB) = [] := by
    simp +decide [S1, S0, initStacks, auxState, upd_apply, auxK, aTempB]
  have hS1cnt : S1 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
      List.replicate (6 * s.length + 1) true := by
    simp +decide [S1, upd_apply, auxK, aCnt]
  have h1'' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phParseS), var := initialOurState P Q, stk := S0 }
      (some { l := some (lp phParseBits), var := s1, stk := S1 })
      (2 * s.length + 2) := by
    simpa +decide [S1] using h1'
  obtain ⟨s2, h2⟩ := evals_parseBits (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut bits s1 S1 s.reverse [] 
    (List.replicate (6 * s.length + 1) true)
    hS1inp hS1tb hS1cnt
  have h2' := h2
  simp only [List.append_nil] at h2'
  let S2 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update (Function.update S1 (auxK aInp) [])
      (auxK aTempB) bits.reverse)
      (auxK aCnt) (List.replicate (3 * bits.length) true ++
        List.replicate (6 * s.length + 1) true)
  have hS2tb : S2 (auxK (KP := P.K) (KQ := Q.K) aTempB) = bits.reverse := by
    simp +decide [S2, upd_apply]
  have hS2bits : S2 (auxK (KP := P.K) (KQ := Q.K) aBits) = [] := by
    simp +decide [S2, S1, S0, initStacks, auxState, upd_apply, auxK, aBits]
  have hpMove := phaseStmt_bitsMove (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut
  have hmv := evals_moveAux (P := P) (Q := Q) D pinIn pinOut dIn dOut
    phBitsMove phSetup aTempB aBits
    (auxK_ne (by decide : aTempB ≠ aBits))
    (fun st S hs => step_moveAux_done_nil (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phBitsMove phSetup
      aTempB aBits hpMove st S hs)
    (fun st S b t hs => step_moveAux_self_cons (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut phBitsMove phSetup aTempB aBits hpMove
      (by decide : aTempB ≠ aBits) st S b t hs)
    bits.reverse [] s2 S2 hS2tb hS2bits
  let S3 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update S2 (auxK aTempB) [])
      (auxK aBits) ((bits.reverse).reverse ++ [])
  let s3 : OurState P.σ Q.σ := { s2 with flag := true, sym := false }
  have h3 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phBitsMove), var := s2, stk := S2 }
      (some { l := some (lp phSetup), var := s3, stk := S3 })
      (bits.length + 1) := by
    simpa +decide [S3, s3] using hmv
  have hstep4 := step_setup (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut s3 S3
  let S4 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update (Function.update S3 (auxK aCnt)
      (true :: true :: S3 (auxK aCnt)))
      (auxK aCap) (true :: S3 (auxK aCap)))
      (auxK aDeg) (List.replicate D true ++ S3 (auxK aDeg))
  let s4 : OurState P.σ Q.σ := { s3 with flag := false, sym := false }
  have h4 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phSetup), var := s3, stk := S3 }
      (some { l := some (lp phMulStart), var := s4, stk := S4 }) 1 :=
    evalsStep (by simpa +decide [S4, s4] using hstep4)
  refine ⟨s4, ?_⟩
  have hcomp := evalsTrans h1'' (evalsTrans h2' (evalsTrans h3 h4))
  have hM_len : (bitEncode (s, bits)).length =
      6 * s.length + 1 + 3 * bits.length := by
    rw [bitEncode_pair_list]
    simp [List.length_append, length_delimit', length_bitEncode_list]
    omega
  have hS3cnt : S3 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
      List.replicate (3 * bits.length) true ++
        List.replicate (6 * s.length + 1) true := by
    dsimp only [S3, S2]
    simp +decide [upd_apply, auxK, aCnt]
  have hrepCnt : true :: true :: S3 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
      List.replicate ((bitEncode (s, bits)).length + 2) true := by
    rw [hS3cnt, hM_len]
    let K := 3 * bits.length + (6 * s.length + 1)
    have h1 : List.replicate (3 * bits.length) true ++
        List.replicate (6 * s.length + 1) true =
        List.replicate K true := replicate_true_add _ _
    rw [h1]
    have h2 : true :: true :: List.replicate K true =
        List.replicate (2 + K) true := by
      change List.replicate 2 true ++ List.replicate K true =
        List.replicate (2 + K) true
      exact replicate_true_add 2 K
    have hidx : 2 + K = 6 * s.length + 1 + 3 * bits.length + 2 := by
      dsimp only [K]; omega
    rw [h2, hidx]
  have hstk : S4 = capBuildStacks P Q
      ((bitEncode (s, bits)).length + 2) D s.reverse bits := by
    funext k
    cases k with
    | inl a =>
      cases a with
      | inp => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aInp]
      | out => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aOut]
      | st => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aSt]
      | bits => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aBits]
      | tempB => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aTempB]
      | cnt =>
        have hL : S4 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
            List.replicate ((bitEncode (s, bits)).length + 2) true := by
          have h1 : S4 (auxK (KP := P.K) (KQ := Q.K) aCnt) =
              true :: true :: S3 (auxK (KP := P.K) (KQ := Q.K) aCnt) := by
            simp +decide [S4, upd_apply, auxK, aCnt, aCap, aDeg]
          rw [h1]
          exact hrepCnt
        simpa [capBuildStacks, auxState, auxK, aCnt] using hL
      | cap => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aCap]
      | capNew => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aCapNew]
      | deg => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aDeg]
      | tmp1 => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aTmp1]
      | tmp2 => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aTmp2]
      | tempM => simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState, upd_apply, auxK, aTempM]
    | inr k' =>
      cases k' <;>
        simp +decide [S4, S3, S2, S1, S0, capBuildStacks, initStacks, auxState,
          upd_apply, auxK, embedKPin, embedKQ]
  rw [hstk] at hcomp
  have hsteps : 2 * s.length + 2 + (2 * bits.length + 1 +
      ((bits.length + 1) + 1)) = 2 * s.length + 3 * bits.length + 5 := by
    omega
  rw [hsteps] at hcomp
  exact hcomp


lemma evals_iteration_fail (M capLen : ℕ) (st rest : List Bool) (bit : Bool)
    (pRes : List Bool) (s0 : OurState P.σ Q.σ) (mP : ℕ)
    (hPev : EvalsIn P.step
      (initList P (List.map (fun b : Bool => pinIn.symm b)
        (bitEncode (st, bit))))
      (some (haltList P (List.map (fun b : Bool => pinOut.symm b)
        (bitEncode pRes))))
      mP)
    (hgt : capLen < pRes.length) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0,
        stk := loopStacks P Q M capLen st.reverse (bit :: rest) }
      (some (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode false)))
      (mP + st.length + 3 * pRes.length + rest.length + M + 3 * capLen + 20) := by
  let S0 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    loopStacks P Q M capLen st.reverse (bit :: rest)
  have hbits0 : S0 (auxK (KP := P.K) (KQ := Q.K) aBits) = bit :: rest := by
    simp +decide [S0, loopStacks, auxState, auxK, aBits]
  have hst0 : S0 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    simp +decide [S0, loopStacks, auxState, auxK, aSt]
  have hpLoop := phaseStmt_loopTop (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut
  have hstep1 := step_auxPopSymNoPush_cons (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut (ph := phLoopTop) (done := phQBlocks)
    (nxt := phPInit) (a := aBits) hpLoop s0 S0 bit rest hbits0
  let S1 : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update S0 (auxK aBits) rest
  let s1 : OurState P.σ Q.σ := { s0 with flag := false, sym := bit }
  have h1 : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0, stk := S0 }
      (some { l := some (lp phPInit), var := s1, stk := S1 }) 1 :=
    evalsStep (by simpa +decide [S1, s1] using hstep1)
  have hS1st : S1 (auxK (KP := P.K) (KQ := Q.K) aSt) = st.reverse := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · exact hst0
    · intro h; cases h
  have hS1p0 : S1 (embedKPin P.k₀) = [] := by
    dsimp only [S1]
    rw [upd_apply, dif_neg]
    · simp +decide [S0, loopStacks, auxState, auxK]
    · intro h; cases h
  obtain ⟨s2, h2⟩ := evals_buildP (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut st bit s1 S1 (by simp +decide [s1]) hS1st hS1p0
  let inputP : List (P.Γ P.k₀) :=
    List.map (fun b : Bool => pinIn.symm b) (bitEncode (st, bit))
  let Sbuild : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update S1 (auxK aSt) [])
      (embedKPin P.k₀) inputP
  let sB : OurState P.σ Q.σ := { s2 with pinv := P.initialState }
  have h2' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phPInit), var := s1, stk := S1 }
      (some { l := some (lpinP (ΛQ := Q.Λ) P.main),
              var := sB, stk := Sbuild })
      (st.length + 3) := by
    simpa +decide [inputP, Sbuild, sB] using h2
  have hSBk0 : Sbuild (embedKPin P.k₀) = inputP := by
    simp +decide [Sbuild, upd_apply]
  have hSBother : ∀ kp : P.K, kp ≠ P.k₀ →
      Sbuild (embedKPin kp) = [] := by
    intro kp hk
    dsimp only [Sbuild]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · simp +decide [S1, S0, loopStacks, auxState, auxK]
      · intro h; cases h
    · intro h; exact hk (Sum.inl.inj (Sum.inr.inj h))
  have hsim0 : SimP (P := P) (Q := Q) (initList P inputP)
      { l := some (lpinP (ΛQ := Q.Λ) P.main), var := sB, stk := Sbuild } :=
    simP_init (P := P) (Q := Q) inputP sB Sbuild (by rfl) hSBk0 hSBother
  obtain ⟨ocF, hPsimEv, hsimF, hrestF⟩ :=
    simP_evals (P := P) (Q := Q) (D := D) pinIn pinOut dIn dOut hsim0 hPev
  rcases ocF with ⟨lblF, varF, stkF⟩
  rcases hsimF with ⟨hFlab, hFvar, hFstk⟩
  rcases hrestF with ⟨hrFlag, hrSym, hrMod, hrDvar, hrAux, hrQ⟩
  dsimp only at hFlab hFvar hFstk hrFlag hrSym hrMod hrDvar hrAux hrQ
  have hFl : lblF = some (lp phPinExtract) := by
    have h1 : lblF = liftLabelP (P := P) (Q := Q) none := hFlab
    simpa +decide [liftLabelP] using h1
  have hFk1 : stkF (embedKPin P.k₁) =
      List.map (fun b : Bool => pinOut.symm b) (bitEncode pRes) := by
    rw [hFstk P.k₁]
    simp +decide [haltList]
  have hFother : ∀ kp : P.K, kp ≠ P.k₁ →
      stkF (embedKPin kp) = [] := by
    intro kp hk
    rw [hFstk kp]
    simp +decide [haltList, hk]
  have hFaux : ∀ a : AuxK,
      stkF (auxK (KP := P.K) (KQ := Q.K) a) = Sbuild (auxK a) := by
    intro a
    rw [hrAux a]
  have hFq : ∀ kq : Q.K, stkF (embedKQ (KP := P.K) kq) = [] := by
    intro kq
    rw [hrQ kq]
    simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK]
  let ocF' : TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ) :=
    { l := some (lp phPinExtract), var := varF, stk := stkF }
  have hPsimEv' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lpinP (ΛQ := Q.Λ) P.main), var := sB, stk := Sbuild }
      (some ocF') mP := by
    have h := hPsimEv
    have hcfg : ({ l := lblF, var := varF, stk := stkF } :
        TM2.Cfg (OurΓ P.Γ Q.Γ) (OurL P.Λ Q.Λ) (OurState P.σ Q.σ)) = ocF' := by
      apply cfg_ext
      · simp +decide [ocF', hFl]
      · rfl
      · rfl
    rw [hcfg] at h
    exact h
  have hFst0 : stkF (auxK (KP := P.K) (KQ := Q.K) aSt) = [] := by
    rw [hFaux aSt]
    simp +decide [Sbuild, upd_apply]
  obtain ⟨s3, hpin⟩ := evals_pinExtract (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut pRes varF stkF [] hFk1 hFst0
  let S_pin : ∀ k, List (OurΓ P.Γ Q.Γ k) :=
    Function.update (Function.update stkF (embedKPin P.k₁) [])
      (auxK aSt) (pRes.reverse ++ [])
  have hpin' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      ocF' (some { l := some (lp phCmpState), var := s3, stk := S_pin })
      (2 * pRes.length + 1) := by
    simpa +decide [ocF', S_pin] using hpin
  have hSpinst : S_pin (auxK (KP := P.K) (KQ := Q.K) aSt) = pRes.reverse := by
    dsimp only [S_pin]
    rw [upd_apply, dif_pos rfl]
    simp
  have hSpincap : S_pin (auxK (KP := P.K) (KQ := Q.K) aCap) =
      List.replicate capLen true := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aCap]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aCap]
      · intro h; cases h
    · intro h; cases h
  have hSpint1 : S_pin (auxK (KP := P.K) (KQ := Q.K) aTmp1) = [] := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aTmp1]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aTmp1]
      · intro h; cases h
    · intro h; cases h
  have hSpint2 : S_pin (auxK (KP := P.K) (KQ := Q.K) aTmp2) = [] := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFaux aTmp2]
        simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aTmp2]
      · intro h; cases h
    · intro h; cases h
  have hS_pinP : ∀ kp : P.K, S_pin (embedKPin kp) = [] := by
    intro kp
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply]
      by_cases hk : kp = P.k₁
      · subst hk
        rw [dif_pos rfl]
      · rw [dif_neg]
        · rw [hFother kp hk]
        · intro h; exact hk (Sum.inl.inj (Sum.inr.inj h))
    · intro h; cases h
  have hS_pinQ : ∀ kq : Q.K, S_pin (embedKQ kq) = [] := by
    intro kq
    dsimp only [S_pin]
    rw [upd_apply, dif_neg]
    · rw [upd_apply, dif_neg]
      · rw [hFq kq]
      · intro h; cases h
    · intro h; cases h
  have hgt' : capLen < pRes.reverse.length := by
    rw [List.length_reverse]; exact hgt
  have hS_pinOut : S_pin (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
    dsimp only [S_pin]
    rw [upd_apply, dif_neg (auxK_ne (by decide : aOut ≠ aSt)),
      upd_apply, dif_neg (by intro h; cases h)]
    rw [hFaux aOut]
    simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK, aOut]
  have hfail := evals_cmpFail (P := P) (Q := Q) (D := D)
    pinIn pinOut dIn dOut pRes.reverse capLen s3 S_pin [] []
    hSpinst hSpincap hSpint1 hSpint2 hS_pinP hS_pinQ hS_pinOut hgt'
  have haux : auxSize P Q S_pin =
      pRes.length + rest.length + M + capLen := by
    have h1 : ∀ a : AuxK, S_pin (auxK a) =
        if a = aSt then pRes.reverse else Sbuild (auxK a) := by
      intro a
      by_cases ha : a = aSt
      · subst ha
        simp +decide [hSpinst]
      · have h2 : S_pin (auxK a) = Sbuild (auxK a) := by
          dsimp only [S_pin]
          rw [upd_apply, dif_neg (auxK_ne ha), upd_apply, dif_neg (by intro h; cases h)]
          exact hFaux a
        simp +decide [ha, h2]
    simp only [auxSize, h1]
    simp +decide [Sbuild, S1, S0, loopStacks, auxState, auxK,
      aInp, aSt, aBits, aTempB, aCnt, aCap, aCapNew, aDeg, aTmp1,
      aTmp2, aTempM, List.length_reverse]
  rw [haux] at hfail
  have hcomp := evalsTrans h1 (evalsTrans h2' (evalsTrans hPsimEv'
    (evalsTrans hpin' hfail)))
  have hsteps : 1 + ((st.length + 3) + (mP + ((2 * pRes.length + 1) +
      (2 * capLen + 4 + (pRes.length + rest.length + M + capLen) + 11)))) =
      mP + st.length + 3 * pRes.length + rest.length + M + 3 * capLen + 20 := by
    ring
  rw [hsteps] at hcomp
  exact hcomp


lemma evals_loop (M capLen K SB Qb Biter Qfin : ℕ)
    (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool)
    (bits st : List Bool) (s0 : OurState P.σ Q.σ)
    (hlen : st.length ≤ capLen) (hrest : bits.length ≤ M)
    (hP : ∀ (st' : List Bool) (bit : Bool), st'.length ≤ capLen →
      EvalsIn P.step
        (initList P (List.map (fun b : Bool => pinIn.symm b)
          (bitEncode (st', bit))))
        (some (haltList P (List.map (fun b : Bool => pinOut.symm b)
          (bitEncode (step (st', bit))))))
        K)
    (hSB : ∀ (st' : List Bool) (bit : Bool), st'.length ≤ capLen →
      (step (st', bit)).length ≤ SB)
    (hQ : ∀ st' : List Bool, st'.length ≤ capLen →
      EvalsIn Q.step
        (initList Q (List.map (fun b : Bool => dIn.symm b) (bitEncode st')))
        (some (haltList Q (List.map (fun b : Bool => dOut.symm b)
          (bitEncode (out st')))))
        Qb)
    (hBsucc : K + capLen + 6 * SB + 8 ≤ Biter)
    (hBfail : K + capLen + 3 * SB + M + M + 3 * capLen + 20 ≤ Biter)
    (hQfin : Qb + capLen + M + capLen + 16 ≤ Qfin) :
    EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
      { l := some (lp phLoopTop), var := s0,
        stk := loopStacks P Q M capLen st.reverse bits }
      (some (haltList (buildOurTM P Q D pinIn pinOut dIn dOut)
        (bitEncode (foldLoop capLen step out bits.length st bits))))
      (bits.length * Biter + Qfin) := by
  revert hlen hrest
  revert s0 st
  induction bits with
  | nil =>
    intro st s0 hlen hrest
    have hQev := hQ st hlen
    have hfin := evals_finishQ (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut M capLen st (out st) s0 Qb hQev
    have hfold : foldLoop capLen step out ([] : List Bool).length st [] = out st := by
      simpa using foldLoop_nil capLen step out st hlen
    rw [hfold]
    apply evalsMono hfin
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    have hstlen : st.length ≤ capLen := hlen
    omega
  | cons b rest ih =>
    intro st s0 hlen hrest
    have hrest' : rest.length ≤ M := by
      simp only [List.length_cons] at hrest
      omega
    let pRes : List Bool := step (st, b)
    have hPev := hP st b hlen
    have hPev' : EvalsIn P.step
        (initList P (List.map (fun b' : Bool => pinIn.symm b')
          (bitEncode (st, b))))
        (some (haltList P (List.map (fun b' : Bool => pinOut.symm b')
          (bitEncode pRes))))
        K := hPev
    have hpResLen := hSB st b hlen
    by_cases hle : pRes.length ≤ capLen
    · obtain ⟨s1, hit⟩ := evals_iteration (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut M capLen st rest b pRes s0 K hPev' hle
      have hit' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
          { l := some (lp phLoopTop), var := s0,
            stk := loopStacks P Q M capLen st.reverse (b :: rest) }
          (some { l := some (lp phLoopTop), var := s1,
                  stk := loopStacks P Q M capLen pRes.reverse rest })
          (K + st.length + 6 * pRes.length + 8) := hit
      have hih := ih pRes s1 hle hrest' 
      have hcomp := evalsTrans hit' hih
      have hfold : foldLoop capLen step out (b :: rest).length st (b :: rest) =
          foldLoop capLen step out rest.length pRes rest :=
        foldLoop_cons capLen step out b rest st hlen
      rw [hfold]
      apply evalsMono hcomp
      have h1 : K + st.length + 6 * pRes.length + 8 ≤ Biter := by
        have h2 : st.length + 6 * pRes.length ≤ capLen + 6 * SB := by
          have := Nat.add_le_add hlen (Nat.mul_le_mul_left 6 hpResLen)
          exact this
        omega
      have hlencons : (b :: rest).length = rest.length + 1 := rfl
      rw [hlencons]
      calc
        K + st.length + 6 * pRes.length + 8 +
            (rest.length * Biter + Qfin)
            ≤ Biter + (rest.length * Biter + Qfin) := by
              exact Nat.add_le_add_right h1 _
        _ = (rest.length + 1) * Biter + Qfin := by
              rw [Nat.succ_mul]; omega
    · have hgt : capLen < pRes.length := by omega
      have hfail := evals_iteration_fail (P := P) (Q := Q) (D := D)
        pinIn pinOut dIn dOut M capLen st rest b pRes s0 K hPev' hgt
      have hfold : foldLoop capLen step out (b :: rest).length st (b :: rest) =
          false := by
        rw [foldLoop_cons capLen step out b rest st hlen]
        exact foldLoop_false_of_len capLen step out rest pRes hgt
      rw [hfold]
      apply evalsMono hfail
      have h1 : K + st.length + 3 * pRes.length + rest.length + M +
          3 * capLen + 20 ≤ Biter := by
        have h2 : st.length + 3 * pRes.length ≤ capLen + 3 * SB := by
          have := Nat.add_le_add hlen (Nat.mul_le_mul_left 3 hpResLen)
          exact this
        omega
      have hlencons : (b :: rest).length = rest.length + 1 := rfl
      rw [hlencons]
      calc
        K + st.length + 3 * pRes.length + rest.length + M +
            3 * capLen + 20
            ≤ Biter := h1
        _ ≤ (rest.length + 1) * Biter + Qfin := by
              rw [Nat.succ_mul]; omega


end GenericLoops
end PhaseLemmas

end OMA_ComplexityTheory_P_ne_NP_R2_H3_R2_H3

open OMA_ComplexityTheory_P_ne_NP_R2_H3_R2_H3
open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2
open Turing.TM2.Stmt StateTransition

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3 := by
  classical
  intro step out b hstep hout
  rcases hstep with ⟨Pm⟩
  rcases hout with ⟨Qm⟩
  let P : FinTM2 := Pm.tm
  let Q : FinTM2 := Qm.tm
  let pinIn : P.Γ P.k₀ ≃ Bool := Pm.inputAlphabet
  let pinOut : P.Γ P.k₁ ≃ Bool := Pm.outputAlphabet
  let dIn : Q.Γ Q.k₀ ≃ Bool := Qm.inputAlphabet
  let dOut : Q.Γ Q.k₁ ≃ Bool := Qm.outputAlphabet
  let pP : Polynomial ℕ := Pm.time
  let pQ : Polynomial ℕ := Qm.time
  let dP : ℕ := pP.natDegree
  let dQ : ℕ := pQ.natDegree
  let SP : ℕ := ∑ i ∈ Finset.range (dP + 1), pP.coeff i
  let SQ : ℕ := ∑ i ∈ Finset.range (dQ + 1), pQ.coeff i
  let BP : ℕ := pushBound P
  let BQ : ℕ := pushBound Q
  let Sb : ℕ := ∑ i ∈ Finset.range (b.natDegree + 1), b.coeff i
  let D : ℕ := b.natDegree + Sb + 1
  let base : ℕ := SP + BP + SQ + BQ + D + dP + dQ + 10
  let Cs : ℕ := 1000000 * base ^ 20
  let C0 : ℕ := 1000 * Cs
  let Eiter : ℕ := 1000000 * (D + dP + dQ + 10) ^ 3
  let Efin : ℕ := Eiter + 100
  let Tpoly : Polynomial ℕ := boundPoly2 C0 Efin
  let tm : FinTM2 := buildOurTM P Q D pinIn pinOut dIn dOut
  let replay : List Bool × List Bool → Bool := fun p =>
    foldLoop (((bitEncode p).length + 2) ^ D) step out p.2.length p.1 p.2
  refine ⟨replay, ?_, ?_⟩
  · refine ⟨{
      tm := tm
      inputAlphabet := by
        change Bool ≃ Bool
        exact Equiv.refl Bool
      outputAlphabet := by
        change Bool ≃ Bool
        exact Equiv.refl Bool
      time := Tpoly
      outputsFun := ?_ }⟩
    intro p
    rcases p with ⟨s, bits⟩
    let N : ℕ := (bitEncode (s, bits)).length
    let M : ℕ := N + 2
    let capLen : ℕ := M ^ D
    let K : ℕ := 10 * Cs * M ^ Eiter
    let Biter : ℕ := 100 * K + 100
    let Qfin : ℕ := 10 * K + 100
    let Bstage : ℕ := 100 * Cs * M ^ Efin
    have hN : N = 6 * s.length + 1 + 3 * bits.length := by
      simp +decide [N, length_bitEncode_pair]
    have hDpos : 1 ≤ D := by dsimp +decide [D]; omega
    have hM3 : 3 ≤ M := by dsimp +decide [M]; omega
    have hM1 : 1 ≤ M := by omega
    have hbase_ge : 10 ≤ base := by dsimp +decide [base]; omega
    have hS_ge : 10 ≤ D + dP + dQ + 10 := by omega
    have hS_base : D + dP + dQ + 10 ≤ base := by dsimp +decide [base]; omega
    have hEiter_ge : Efin = Eiter + 100 := rfl
    have hcap_pos : 1 ≤ capLen := Nat.one_le_pow D M (by omega)
    have hcap_ge3 : 3 ≤ capLen := by
      calc 3 ≤ M := hM3
        _ = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ D := Nat.pow_le_pow_right hM1 hDpos
    have hCs_pos : 1 ≤ Cs := by
      dsimp only [Cs]
      have hbp : 1 ≤ base := by omega
      have hp : 1 ≤ base ^ 20 := Nat.one_le_pow 20 base hbp
      have h := Nat.mul_le_mul (by decide : 1 ≤ 1000000) hp
      simpa using h
    have hK_pos : 1 ≤ K := by
      dsimp only [K]
      have h2 : 1 ≤ M ^ Eiter := Nat.one_le_pow Eiter M hM1
      have h3 : 1 ≤ 10 * Cs := by omega
      have h4 : 1 ≤ 10 * Cs * M ^ Eiter := Nat.mul_le_mul h3 h2
      simpa using h4
    have hBiter_pos : 1 ≤ Biter := by dsimp +decide [Biter]; omega
    have hQfin_pos : 1 ≤ Qfin := by dsimp +decide [Qfin]; omega
    have hD_le_S : D ≤ D + dP + dQ + 10 := by omega
    have hDP_le_S : dP ≤ D + dP + dQ + 10 := by omega
    have hDQ_le_S : dQ ≤ D + dP + dQ + 10 := by omega
    have hD2_le_S : D + 2 ≤ D + dP + dQ + 10 := by omega
    have hD2_le_Eiter : D + 2 ≤ Eiter := by
      dsimp +decide [Eiter]
      exact le_cube_absorb (D + dP + dQ + 10) (D + 2) hS_ge hD2_le_S
    have hDPprod_le_Eiter : (D + 2) * dP ≤ Eiter := by
      dsimp +decide [Eiter]
      exact mul_le_cube_absorb (D + dP + dQ + 10) (D + 2) dP hS_ge hD2_le_S hDP_le_S
    have hDQprod_le_Eiter : (D + 2) * dQ ≤ Eiter := by
      dsimp +decide [Eiter]
      exact mul_le_cube_absorb (D + dP + dQ + 10) (D + 2) dQ hS_ge hD2_le_S hDQ_le_S
    have hD_Eiter : D ≤ Eiter := by
      have h1 : D ≤ D + dP + dQ + 10 := by omega
      exact le_cube_absorb (D + dP + dQ + 10) D hS_ge h1
    have hcap_le_M_Eiter : capLen ≤ M ^ Eiter := by
      dsimp +decide [capLen]
      exact Nat.pow_le_pow_right hM1 hD_Eiter
    have hSP_le : SP ≤ base := by dsimp +decide [base]; omega
    have hSQ_le : SQ ≤ base := by dsimp +decide [base]; omega
    have hBP_le : BP ≤ base := by dsimp +decide [base]; omega
    have hBQ_le : BQ ≤ base := by dsimp +decide [base]; omega
    have hD_le_base : D ≤ base := by dsimp +decide [base]; omega
    have hdP_le_base : dP ≤ base := by dsimp +decide [base]; omega
    have hdQ_le_base : dQ ≤ base := by dsimp +decide [base]; omega
    have hSP_Cs : SP ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base SP hbase_ge hSP_le
    have hSQ_Cs : SQ ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base SQ hbase_ge hSQ_le
    have hBP_Cs : BP ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base BP hbase_ge hBP_le
    have hBQ_Cs : BQ ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base BQ hbase_ge hBQ_le
    have hD_Cs : D ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base D hbase_ge hD_le_base
    have hSPBP_Cs : SP * BP ≤ Cs := by
      dsimp +decide [Cs]; exact mul_le_pow20_absorb base SP BP hbase_ge hSP_le hBP_le
    have hdP_Cs : dP ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base dP hbase_ge hdP_le_base
    have hdQ_Cs : dQ ≤ Cs := by
      dsimp +decide [Cs]; exact le_pow20_absorb base dQ hbase_ge hdQ_le_base
    have hLin_bounds : ∀ (st' : List Bool) (bit : Bool),
        st'.length ≤ capLen → (bitEncode (st', bit)).length + 1 ≤ M ^ (D + 2) := by
      intro st' bit hst'
      have hstcap : st'.length ≤ M ^ D := by simpa +decide [capLen] using hst'
      have hLin : (bitEncode (st', bit)).length = 6 * st'.length + 2 := by
        rw [bitEncode_pair_list]
        simp [List.length_append, length_delimit', length_bitEncode_list, bitEncode_bool]
        omega
      have hle : (bitEncode (st', bit)).length + 1 ≤ 9 * M ^ D := by
        rw [hLin]
        omega
      have h9M : 9 ≤ M ^ 2 := by
        have h := Nat.mul_le_mul hM3 hM3
        simpa +decide [pow_two] using h
      calc (bitEncode (st', bit)).length + 1
          ≤ 9 * M ^ D := hle
        _ ≤ M ^ 2 * M ^ D := Nat.mul_le_mul_right (M ^ D) h9M
        _ = M ^ (D + 2) := by
          rw [← pow_add]
          congr 1
          omega
    have hpP_eval_le : ∀ (st' : List Bool) (bit : Bool),
        st'.length ≤ capLen →
          pP.eval (bitEncode (st', bit)).length ≤ SP * M ^ ((D + 2) * dP) := by
      intro st' bit hst'
      have hc := poly_eval_coeff_bound pP (bitEncode (st', bit)).length
      have hc' : pP.eval (bitEncode (st', bit)).length ≤
          SP * ((bitEncode (st', bit)).length + 1) ^ dP := by
        simpa +decide [SP, dP] using hc
      have hpow := Nat.pow_le_pow_left (hLin_bounds st' bit hst') dP
      calc pP.eval (bitEncode (st', bit)).length
          ≤ SP * ((bitEncode (st', bit)).length + 1) ^ dP := hc'
        _ ≤ SP * (M ^ (D + 2)) ^ dP := Nat.mul_le_mul_left SP hpow
        _ = SP * M ^ ((D + 2) * dP) := by
          rw [← pow_mul]
    have hpP_le_K : ∀ (st' : List Bool) (bit : Bool),
        st'.length ≤ capLen → pP.eval (bitEncode (st', bit)).length ≤ K := by
      intro st' bit hst'
      have h1 := hpP_eval_le st' bit hst'
      have h2 : SP * M ^ ((D + 2) * dP) ≤ SP * M ^ Eiter :=
        Nat.mul_le_mul_left SP (Nat.pow_le_pow_right hM1 hDPprod_le_Eiter)
      have h3 : SP * M ^ Eiter ≤ Cs * M ^ Eiter :=
        Nat.mul_le_mul_right _ hSP_Cs
      have h4 : Cs * M ^ Eiter ≤ (10 * Cs) * M ^ Eiter := by
        exact Nat.mul_le_mul_right _ (by omega : Cs ≤ 10 * Cs)
      have h5 : (10 * Cs) * M ^ Eiter ≤ 10 * Cs * M ^ Eiter := le_rfl
      dsimp +decide [K]
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    have hPbound : ∀ (st' : List Bool) (bit : Bool), st'.length ≤ capLen →
        EvalsIn P.step
          (initList P (List.map (fun b : Bool => pinIn.symm b)
            (bitEncode (st', bit))))
          (some (haltList P (List.map (fun b : Bool => pinOut.symm b)
            (bitEncode (step (st', bit))))))
          K := by
      intro st' bit hst'
      let Lin := (bitEncode (st', bit)).length
      have houtT : TM2OutputsInTime P
          (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st', bit)))
          (some (List.map (fun b : Bool => pinOut.symm b)
            (bitEncode (step (st', bit)))))
          (pP.eval Lin) := by
        simpa +decide [P, pP, pinIn, pinOut, bitEncode, Lin] using
          Pm.outputsFun (st', bit)
      have hPev : EvalsIn P.step
          (initList P (List.map (fun b : Bool => pinIn.symm b)
            (bitEncode (st', bit))))
          (some (haltList P (List.map (fun b : Bool => pinOut.symm b)
            (bitEncode (step (st', bit))))))
          (pP.eval Lin) := by
        refine ⟨?_⟩
        simpa [TM2OutputsInTime] using houtT
      exact evalsMono hPev (hpP_le_K st' bit hst')
    have hSB : ∀ (st' : List Bool) (bit : Bool),
        st'.length ≤ capLen → (step (st', bit)).length ≤ K := by
      intro st' bit hst'
      let Lin := (bitEncode (st', bit)).length
      let pRes := step (st', bit)
      have houtT : TM2OutputsInTime P
          (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st', bit)))
          (some (List.map (fun b : Bool => pinOut.symm b) (bitEncode pRes)))
          (pP.eval Lin) := by
        simpa +decide [P, pP, pinIn, pinOut, bitEncode, Lin, pRes] using
          Pm.outputsFun (st', bit)
      have hlen := TM2OutputsInTime_stack_length_le P
        (List.map (fun b : Bool => pinIn.symm b) (bitEncode (st', bit)))
        (List.map (fun b : Bool => pinOut.symm b) (bitEncode pRes))
        (pP.eval Lin) houtT
      have hOutLen : (List.map (fun b : Bool => pinOut.symm b)
          (bitEncode pRes)).length = 3 * pRes.length := by
        simp +decide [length_bitEncode_list]
      have hInLen : (List.map (fun b : Bool => pinIn.symm b)
          (bitEncode (st', bit))).length = Lin := by
        simp +decide [Lin]
      rw [hOutLen, hInLen] at hlen
      have hLin_le : Lin ≤ M ^ (D + 2) := by
        have := hLin_bounds st' bit hst'
        dsimp +decide [Lin]
        omega
      have hpP := hpP_eval_le st' bit hst'
      have hprod : pP.eval Lin * BP ≤ SP * BP * M ^ ((D + 2) * dP) := by
        have h1 : pP.eval Lin * BP ≤ (SP * M ^ ((D + 2) * dP)) * BP :=
          Nat.mul_le_mul_right BP hpP
        calc pP.eval Lin * BP ≤ (SP * M ^ ((D + 2) * dP)) * BP := h1
          _ = SP * BP * M ^ ((D + 2) * dP) := by
            rw [Nat.mul_assoc, Nat.mul_comm (M ^ ((D + 2) * dP)) BP,
              ← Nat.mul_assoc]
      have hprodE : SP * BP * M ^ ((D + 2) * dP) ≤ SP * BP * M ^ Eiter :=
        Nat.mul_le_mul_left (SP * BP) (Nat.pow_le_pow_right hM1 hDPprod_le_Eiter)
      have hprodCs : SP * BP * M ^ Eiter ≤ Cs * M ^ Eiter :=
        Nat.mul_le_mul_right _ hSPBP_Cs
      have h1 : Lin ≤ Cs * M ^ Eiter := by
        have h2 : M ^ (D + 2) ≤ M ^ Eiter :=
          Nat.pow_le_pow_right hM1 (le_trans hD2_le_Eiter le_rfl)
        calc Lin ≤ M ^ (D + 2) := hLin_le
          _ ≤ M ^ Eiter := h2
          _ ≤ Cs * M ^ Eiter := by
            have h1 : M ^ Eiter * 1 ≤ M ^ Eiter * Cs := Nat.mul_le_mul_left _ hCs_pos
            rw [Nat.mul_one, Nat.mul_comm (M ^ Eiter) Cs] at h1
            exact h1
      have h2 : pP.eval Lin * BP ≤ Cs * M ^ Eiter :=
        le_trans hprod (le_trans hprodE hprodCs)
      have hsum : 3 * pRes.length ≤ 2 * (Cs * M ^ Eiter) := by
        have hlen' : 3 * pRes.length ≤ Lin + pP.eval Lin * BP := hlen
        have hadd := Nat.add_le_add h1 h2
        calc 3 * pRes.length ≤ Lin + pP.eval Lin * BP := hlen'
          _ ≤ (Cs * M ^ Eiter) + (Cs * M ^ Eiter) := hadd
          _ = 2 * (Cs * M ^ Eiter) := (two_mul (Cs * M ^ Eiter)).symm
      have h3 : pRes.length ≤ 3 * pRes.length := by omega
      have h4 : 2 * (Cs * M ^ Eiter) ≤ Cs * M ^ Eiter * 10 := by
        have hh : 2 ≤ 10 := by omega
        have h := Nat.mul_le_mul_left (Cs * M ^ Eiter) hh
        rw [Nat.mul_comm 2 (Cs * M ^ Eiter)]
        exact h
      have h5 : Cs * M ^ Eiter * 10 = K := by
        dsimp only [K]
        rw [Nat.mul_comm (Cs * M ^ Eiter) 10,
          Nat.mul_assoc 10 Cs (M ^ Eiter)]
      dsimp +decide [pRes] at h3
      exact le_trans h3 (le_trans hsum (le_trans h4 (le_of_eq h5)))
    have hQbound : ∀ st' : List Bool, st'.length ≤ capLen →
        EvalsIn Q.step
          (initList Q (List.map (fun b : Bool => dIn.symm b) (bitEncode st')))
          (some (haltList Q (List.map (fun b : Bool => dOut.symm b)
            (bitEncode (out st')))))
          K := by
      intro st' hst'
      let LinQ := (bitEncode st').length
      have hstcap : st'.length ≤ M ^ D := by simpa +decide [capLen] using hst'
      have hLinQ_eq : LinQ = 3 * st'.length := by
        dsimp +decide [LinQ]
        exact length_bitEncode_list st'
      have hLinQ_le : LinQ + 1 ≤ M ^ (D + 2) := by
        rw [hLinQ_eq]
        have hle : 3 * st'.length + 1 ≤ 9 * M ^ D := by omega
        have h9M : 9 ≤ M ^ 2 := by
          have h := Nat.mul_le_mul hM3 hM3
          simpa +decide [pow_two] using h
        calc 3 * st'.length + 1 ≤ 9 * M ^ D := hle
          _ ≤ M ^ 2 * M ^ D := Nat.mul_le_mul_right (M ^ D) h9M
          _ = M ^ (D + 2) := by
            rw [← pow_add]
            congr 1
            omega
      have hc := poly_eval_coeff_bound pQ LinQ
      have hc' : pQ.eval LinQ ≤ SQ * (LinQ + 1) ^ dQ := by
        simpa +decide [SQ, dQ] using hc
      have hpow := Nat.pow_le_pow_left hLinQ_le dQ
      have h1 : pQ.eval LinQ ≤ SQ * M ^ ((D + 2) * dQ) := by
        calc pQ.eval LinQ ≤ SQ * (LinQ + 1) ^ dQ := hc'
          _ ≤ SQ * (M ^ (D + 2)) ^ dQ := Nat.mul_le_mul_left SQ hpow
          _ = SQ * M ^ ((D + 2) * dQ) := by rw [← pow_mul]
      have h2 : SQ * M ^ ((D + 2) * dQ) ≤ SQ * M ^ Eiter :=
        Nat.mul_le_mul_left SQ (Nat.pow_le_pow_right hM1 hDQprod_le_Eiter)
      have h3 : SQ * M ^ Eiter ≤ Cs * M ^ Eiter :=
        Nat.mul_le_mul_right _ hSQ_Cs
      have h4 : Cs * M ^ Eiter ≤ K := by
        dsimp +decide [K]
        have : Cs * M ^ Eiter ≤ (10 * Cs) * M ^ Eiter :=
          Nat.mul_le_mul_right _ (by omega : Cs ≤ 10 * Cs)
        exact this
      have hpQ_K : pQ.eval LinQ ≤ K := le_trans h1 (le_trans h2 (le_trans h3 h4))
      have hout := Qm.outputsFun st'
      have hQev : EvalsIn Q.step
          (initList Q (List.map (fun b : Bool => dIn.symm b) (bitEncode st')))
          (some (haltList Q (List.map (fun b : Bool => dOut.symm b)
            (bitEncode (out st')))))
          (pQ.eval LinQ) := by
        refine ⟨?_⟩
        simpa +decide [Q, pQ, dIn, dOut, bitEncode, EvalsIn, TM2OutputsInTime, LinQ] using hout
      exact evalsMono hQev hpQ_K
    have hM_Eiter : M ≤ M ^ Eiter := by
      have h1 : M ≤ M ^ 1 := (pow_one M).symm.le
      have he : 1 ≤ Eiter := by
        dsimp only [Eiter]
        have h1 : 1 ≤ (D + dP + dQ + 10) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        have h2 := Nat.mul_le_mul (by decide : 1 ≤ 1000000) h1
        simpa using h2
      exact le_trans h1 (Nat.pow_le_pow_right hM1 he)
    have hCs_M : M ^ Eiter ≤ Cs * M ^ Eiter := by
      have h1 : M ^ Eiter * 1 ≤ M ^ Eiter * Cs := Nat.mul_le_mul_left _ hCs_pos
      rw [Nat.mul_one, Nat.mul_comm (M ^ Eiter) Cs] at h1
      exact h1
    have hK_ge_M : M ≤ K := by
      have h1 : M ≤ M ^ Eiter := hM_Eiter
      have h2 : M ^ Eiter ≤ Cs * M ^ Eiter := hCs_M
      have h3 : Cs * M ^ Eiter ≤ 10 * Cs * M ^ Eiter := by
        have : Cs * M ^ Eiter ≤ (10 * Cs) * M ^ Eiter :=
          Nat.mul_le_mul_right _ (by omega : Cs ≤ 10 * Cs)
        exact this
      dsimp +decide [K]
      exact le_trans h1 (le_trans h2 h3)
    have hcap_le_K : capLen ≤ K := by
      have h1 : capLen ≤ M ^ Eiter := hcap_le_M_Eiter
      have h2 : M ^ Eiter ≤ Cs * M ^ Eiter := hCs_M
      have h3 : Cs * M ^ Eiter ≤ 10 * Cs * M ^ Eiter := by
        have : Cs * M ^ Eiter ≤ (10 * Cs) * M ^ Eiter :=
          Nat.mul_le_mul_right _ (by omega : Cs ≤ 10 * Cs)
        exact this
      dsimp +decide [K]
      exact le_trans h1 (le_trans h2 h3)
    have hBsucc : K + capLen + 6 * K + 8 ≤ Biter := by
      dsimp +decide [Biter]
      omega
    have hBfail : K + capLen + 3 * K + M + M + 3 * capLen + 20 ≤ Biter := by
      dsimp +decide [Biter]
      omega
    have hQfin_le : K + capLen + M + capLen + 16 ≤ Qfin := by
      dsimp +decide [Qfin]
      omega
    have hInitCfg : initList tm (bitEncode (s, bits)) =
        { l := some (lp phParseS), var := initialOurState P Q,
          stk := initStacks P Q (bitEncode (s, bits)) } := by
      apply cfg_ext
      · rfl
      · rfl
      · exact initList_buildOurTM_stk (P := P) (Q := Q) (D := D)
          pinIn pinOut dIn dOut (bitEncode (s, bits))
    have hParseEx := evals_parseToMul (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut s bits
    let sM := Classical.choose hParseEx
    have hParse := Classical.choose_spec hParseEx
    have hParse' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        (initList tm (bitEncode (s, bits)))
        (some { l := some (lp phMulStart), var := sM,
                stk := capBuildStacks P Q M D s.reverse bits })
        (2 * s.length + 3 * bits.length + 5) := by
      have h := hParse
      rw [hInitCfg]
      exact h
    have hCapStacksStart : capBuildStacks P Q M D s.reverse bits =
        capStacks P Q s.reverse bits M (List.replicate 1 true) []
          (List.replicate D true) := by
      funext k
      cases k with
      | inl a => cases a <;> simp +decide [capBuildStacks, capStacks, auxState, auxK,
          aSt, aBits, aCnt, aCap, aDeg, aCapNew]
      | inr k' => cases k' <;> simp +decide [capBuildStacks, capStacks, auxState, auxK,
          embedKPin, embedKQ]
    have hCapStacksRes : capStacks P Q s.reverse bits M
        (List.replicate (1 * M ^ D) true) [] [] =
        loopStacks P Q M capLen s.reverse bits := by
      funext k
      cases k with
      | inl a => cases a <;> simp +decide [capStacks, loopStacks, auxState, auxK,
          aSt, aBits, aCnt, aCap, aCapNew, aDeg, capLen]
      | inr k' => cases k' <;> simp +decide [capStacks, loopStacks, auxState, auxK,
          embedKPin, embedKQ]
    have hCapEx := evals_capBuild (P := P) (Q := Q) (D := D)
      pinIn pinOut dIn dOut D 1 M (by omega) s.reverse bits sM
    rw [← hCapStacksStart, hCapStacksRes] at hCapEx
    let sC := Classical.choose hCapEx
    have hCapEv := Classical.choose_spec hCapEx
    have hCapEv' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        { l := some (lp phMulStart), var := sM,
          stk := capBuildStacks P Q M D s.reverse bits }
        (some { l := some (lp phCmpState), var := sC,
                stk := loopStacks P Q M capLen s.reverse bits })
        ((1 + 1) * (D + 1) * (3 * M + 3) * (M + 1) ^ (2 * D + 3)) :=
      hCapEv
    have hEiter_one : 1 ≤ Eiter := by
      dsimp only [Eiter]
      have h1 : 1 ≤ (D + dP + dQ + 10) ^ 3 :=
        Nat.one_le_pow 3 _ (by omega)
      have h2 := Nat.mul_le_mul (by decide : 1 ≤ 1000000) h1
      simpa using h2
    have hParse_stage : 2 * s.length + 3 * bits.length + 5 ≤ Bstage := by
      have h1 : 2 * s.length + 3 * bits.length + 5 ≤ M ^ 2 := by
        have hleN : 2 * s.length + 3 * bits.length + 5 ≤ N + 4 := by
          rw [hN]; omega
        have hleM : N + 4 = M + 2 := by
          rw [show M = N + 2 from rfl]
        rw [hleM] at hleN
        rw [pow_two]
        have hmul : 3 * M ≤ M * M := by
          rw [Nat.mul_comm 3 M]
          exact Nat.mul_le_mul_left M hM3
        have hlin : M + 2 ≤ 3 * M := by omega
        exact le_trans hleN (le_trans hlin hmul)
      have h2 : M ^ 2 ≤ M ^ Efin := by
        apply Nat.pow_le_pow_right hM1
        dsimp +decide [Efin]
        omega
      have h3 : M ^ Efin ≤ Cs * M ^ Efin := by
        have h := Nat.mul_le_mul_right (M ^ Efin) hCs_pos
        simpa using h
      have h4 : Cs * M ^ Efin ≤ Bstage := by
        dsimp +decide [Bstage]
        have h := Nat.mul_le_mul_right (M ^ Efin) (by omega : Cs ≤ 100 * Cs)
        simpa +decide [Nat.mul_assoc] using h
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    have hCap_stage :
        (1 + 1) * (D + 1) * (3 * M + 3) * (M + 1) ^ (2 * D + 3) ≤ Bstage := by
      have hD1 : D + 1 ≤ Cs := by
        have hb1 : base + 1 ≤ base ^ 2 := by
          rw [pow_two]
          have h2 : 2 * base ≤ base * base :=
            Nat.mul_le_mul_right base (by omega : 2 ≤ base)
          have hlin : base + 1 ≤ 2 * base := by omega
          exact le_trans hlin h2
        have hb2 : base + 1 ≤ Cs := by
          dsimp only [Cs]
          have h1 : base + 1 ≤ base ^ 20 :=
            le_trans hb1 (Nat.pow_le_pow_right (by omega : 1 ≤ base) (by omega))
          have h2 : base ^ 20 ≤ 1000000 * base ^ 20 := by
            have h := Nat.mul_le_mul_right (base ^ 20) (by decide : 1 ≤ 1000000)
            simpa using h
          exact le_trans h1 h2
        omega
      have hM3rd : 2 * (3 * M + 3) ≤ M ^ 3 := by
        rw [show M ^ 3 = M * M * M by ring]
        have h9 : 9 ≤ M * M := by
          have h := Nat.mul_le_mul hM3 hM3
          norm_num at h
          exact h
        have h1 : 6 * M + 6 ≤ 9 * M := by omega
        have h2 : 9 * M ≤ (M * M) * M := Nat.mul_le_mul_right M h9
        omega
      have hbase1 : M + 1 ≤ M ^ 2 := by
        rw [pow_two]
        have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega : 2 ≤ M)
        have hlin : M + 1 ≤ 2 * M := by omega
        exact le_trans hlin h2
      have hpow1 : (M + 1) ^ (2 * D + 3) ≤ (M ^ 2) ^ (2 * D + 3) :=
        Nat.pow_le_pow_left hbase1 _
      have hpow2 : (M ^ 2) ^ (2 * D + 3) = M ^ (2 * (2 * D + 3)) := by
        rw [← pow_mul]
      have hexp : 2 * (2 * D + 3) ≤ Eiter := by
        have hx : 2 * (2 * D + 3) ≤ 100 * (D + dP + dQ + 10) := by omega
        exact le_cube_of_le_mul (D + dP + dQ + 10) 100
          (2 * (2 * D + 3)) hS_ge le_rfl hx
      have hpow3 : (M ^ 2) ^ (2 * D + 3) ≤ M ^ Eiter := by
        rw [hpow2]
        exact Nat.pow_le_pow_right hM1 hexp
      have hLinExp : 4 * D + 9 ≤ Eiter := by
        have hx : 4 * D + 9 ≤ 4 * (D + dP + dQ + 10) := by omega
        exact le_cube_of_le_mul (D + dP + dQ + 10) 4
          (4 * D + 9) hS_ge (by omega) hx
      have hcombine :
          (1 + 1) * (D + 1) * (3 * M + 3) * (M + 1) ^ (2 * D + 3)
            = (D + 1) * (2 * (3 * M + 3)) * (M + 1) ^ (2 * D + 3) := by
        rw [show (1 + 1 : ℕ) = 2 by rfl]
        rw [Nat.mul_assoc 2 (D + 1) (3 * M + 3),
          Nat.mul_comm 2 ((D + 1) * (3 * M + 3)),
          Nat.mul_assoc (D + 1) (3 * M + 3) 2,
          Nat.mul_comm (3 * M + 3) 2]
      rw [hcombine]
      calc (D + 1) * (2 * (3 * M + 3)) * (M + 1) ^ (2 * D + 3)
          ≤ Cs * M ^ 3 * M ^ Eiter := by
            have hprod1 : (D + 1) * (2 * (3 * M + 3)) ≤ Cs * M ^ 3 :=
              Nat.mul_le_mul hD1 hM3rd
            have hprod2 : (D + 1) * (2 * (3 * M + 3)) *
                (M + 1) ^ (2 * D + 3) ≤ (Cs * M ^ 3) * M ^ Eiter :=
              Nat.mul_le_mul hprod1 (le_trans hpow1 (le_trans hpow3 le_rfl))
            exact hprod2
        _ = Cs * M ^ (3 + Eiter) := by rw [Nat.mul_assoc, ← pow_add]
        _ ≤ Cs * M ^ Efin := by
            apply Nat.mul_le_mul_left Cs
            apply Nat.pow_le_pow_right hM1
            dsimp +decide [Efin]; omega
        _ ≤ Bstage := by
            dsimp +decide [Bstage]
            have h := Nat.mul_le_mul_right (M ^ Efin) (by omega : Cs ≤ 100 * Cs)
            simpa +decide [Nat.mul_assoc] using h
    have hCmp_stage : 4 * s.reverse.length + 3 ≤ Bstage := by
      have h1 : 4 * s.reverse.length + 3 ≤ M ^ 2 := by
        rw [List.length_reverse]
        have hsN : s.length ≤ N := by rw [hN]; omega
        have h2 : 4 * s.length + 3 ≤ 4 * N + 3 := by omega
        have h3 : 4 * N + 3 ≤ M ^ 2 := by
          dsimp only [M]
          rw [pow_two, show (N + 2) * (N + 2) = N * N + 4 * N + 4 by ring]
          have hsq : 0 ≤ N * N := Nat.zero_le (N * N)
          omega
        exact le_trans h2 h3
      have h2 : M ^ 2 ≤ M ^ Efin := by
        apply Nat.pow_le_pow_right hM1
        dsimp +decide [Efin]; omega
      have h3 : M ^ Efin ≤ Cs * M ^ Efin := by
        have h := Nat.mul_le_mul_right (M ^ Efin) hCs_pos
        simpa using h
      have h4 : Cs * M ^ Efin ≤ Bstage := by
        dsimp +decide [Bstage]
        have h := Nat.mul_le_mul_right (M ^ Efin) (by omega : Cs ≤ 100 * Cs)
        simpa +decide [Nat.mul_assoc] using h
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    have hbits_le_M : bits.length ≤ M := by
      dsimp only [M]; rw [hN]; omega
    have hs_le_M : s.length ≤ M := by
      dsimp only [M]; rw [hN]; omega
    have hME_ge_M : M ≤ M ^ Eiter := hM_Eiter
    have hauxLoop : auxSize P Q (loopStacks P Q M capLen s.reverse bits) =
        s.length + bits.length + M + capLen := by
      dsimp +decide [auxSize]
      simp +decide [loopStacks, auxState, auxK, aInp, aSt, aBits, aTempB,
        aCnt, aCap, aCapNew, aDeg, aTmp1, aTmp2, aTempM, List.length_reverse]
    have hEiter_two : 2 ≤ Eiter := by
      have hx : 2 ≤ D + dP + dQ + 10 := by omega
      exact le_cube_absorb (D + dP + dQ + 10) 2 hS_ge hx
    have hME_ge4 : 4 ≤ M ^ Eiter := by
      have hM2 : 4 ≤ M ^ 2 := by
        have h9 : 9 ≤ M ^ 2 := by
          have h := Nat.mul_le_mul hM3 hM3
          simpa +decide [pow_two] using h
        omega
      have hpow2 : M ^ 2 ≤ M ^ Eiter := Nat.pow_le_pow_right hM1 hEiter_two
      exact le_trans hM2 hpow2
    have hFail_stage : 2 * capLen + 4 +
        auxSize P Q (loopStacks P Q M capLen s.reverse bits) + 11 ≤ Bstage := by
      rw [hauxLoop]
      have hsum : 2 * capLen + 4 + (s.length + bits.length + M + capLen) + 11
          ≤ 10 * M ^ Eiter := by
        have h1 : capLen ≤ M ^ Eiter := hcap_le_M_Eiter
        have h2 : s.length ≤ M ^ Eiter := le_trans hs_le_M hME_ge_M
        have h3 : bits.length ≤ M ^ Eiter := le_trans hbits_le_M hME_ge_M
        have h4 : M ≤ M ^ Eiter := hME_ge_M
        omega
      have h1 : 10 * M ^ Eiter ≤ 10 * M ^ Efin := by
        apply Nat.mul_le_mul_left 10
        apply Nat.pow_le_pow_right hM1
        dsimp +decide [Efin]; omega
      have h2 : 10 * M ^ Efin ≤ Bstage := by
        have hc : 10 ≤ 100 * Cs := by omega
        have h := Nat.mul_le_mul_right (M ^ Efin) hc
        simpa +decide [Bstage, Nat.mul_assoc] using h
      exact le_trans hsum (le_trans h1 h2)

    have hLoop_stage : bits.length * Biter + Qfin ≤ Bstage := by
      have h1 : bits.length * Biter + Qfin ≤
          M * (100 * K + 100) + (10 * K + 100) := by
        have hb : bits.length * Biter ≤ M * Biter :=
          Nat.mul_le_mul_right Biter hbits_le_M
        have h := Nat.add_le_add hb (le_rfl : Qfin ≤ 10 * K + 100)
        simpa +decide [Biter, Qfin] using h
      have h2 : M * (100 * K + 100) + (10 * K + 100) =
          (1000 * M + 100) * Cs * M ^ Eiter + (100 * M + 100) := by
        have hK : K = 10 * Cs * M ^ Eiter := rfl
        rw [hK]
        generalize hC : Cs = C
        generalize hME : M ^ Eiter = ME
        ring
      have hpow8 : 1000 * M + 100 ≤ M ^ 8 := linear_le_pow8 M hM3
      have hpow6 : 100 * M + 100 ≤ M ^ 6 := linear_le_pow6 M hM3
      have h3 : (1000 * M + 100) * Cs * M ^ Eiter ≤ Cs * M ^ Efin := by
        have h := Nat.mul_le_mul_right (Cs * M ^ Eiter) hpow8
        have h' : (1000 * M + 100) * (Cs * M ^ Eiter) ≤
            M ^ 8 * (Cs * M ^ Eiter) := h
        have heq1 : (1000 * M + 100) * Cs * M ^ Eiter =
            (1000 * M + 100) * (Cs * M ^ Eiter) :=
          Nat.mul_assoc (1000 * M + 100) Cs (M ^ Eiter)
        have heq2 : M ^ 8 * (Cs * M ^ Eiter) =
            Cs * M ^ (8 + Eiter) := by
          calc M ^ 8 * (Cs * M ^ Eiter) = Cs * (M ^ 8 * M ^ Eiter) := by rw [Nat.mul_comm (M ^ 8) (Cs * M ^ Eiter), Nat.mul_assoc Cs (M ^ Eiter) (M ^ 8), Nat.mul_comm (M ^ Eiter) (M ^ 8)]
            _ = Cs * M ^ (8 + Eiter) := by rw [pow_add]
        have h8E : 8 + Eiter ≤ Efin := by dsimp +decide [Efin]; omega
        have hpow := Nat.mul_le_mul_left Cs (Nat.pow_le_pow_right hM1 h8E)
        rw [heq1]
        exact le_trans h' (le_trans (le_of_eq heq2) hpow)
      have h4 : 100 * M + 100 ≤ Cs * M ^ Efin := by
        have h6 := le_cube_absorb (D + dP + dQ + 10) 6 hS_ge (by omega)
        have hME : M ^ 6 ≤ M ^ Efin := by
          apply Nat.pow_le_pow_right hM1
          dsimp +decide [Efin]
          omega
        have hM6le : M ^ 6 ≤ Cs * M ^ Efin := by
          have h1 : M ^ 6 ≤ M ^ Efin := hME
          have h2 : 1 * M ^ Efin ≤ Cs * M ^ Efin :=
            Nat.mul_le_mul_right _ hCs_pos
          exact le_trans h1 (by simpa using h2)
        exact le_trans hpow6 hM6le
      have h5 : (1000 * M + 100) * Cs * M ^ Eiter +
          (100 * M + 100) ≤ Cs * M ^ Efin + Cs * M ^ Efin :=
        Nat.add_le_add h3 h4
      have h6 : Cs * M ^ Efin + Cs * M ^ Efin ≤ Bstage := by
        dsimp +decide [Bstage]
        have h := Nat.mul_le_mul_right (M ^ Efin) (by omega : 2 * Cs ≤ 100 * Cs)
        have heq : (2 * Cs) * M ^ Efin = Cs * M ^ Efin + Cs * M ^ Efin := by
          rw [Nat.mul_assoc, two_mul]
        rw [← heq]
        exact Nat.mul_le_mul_right (M ^ Efin) (by omega : 2 * Cs ≤ 100 * Cs)
      exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h5 h6))
    have hLSt : loopStacks P Q M capLen s.reverse bits
        (auxK (KP := P.K) (KQ := Q.K) aSt) = s.reverse := by
      simp +decide [loopStacks, auxState, auxK, aSt]
    have hLCap : loopStacks P Q M capLen s.reverse bits
        (auxK (KP := P.K) (KQ := Q.K) aCap) = List.replicate capLen true := by
      simp +decide [loopStacks, auxState, auxK, aCap]
    have hLT1 : loopStacks P Q M capLen s.reverse bits
        (auxK (KP := P.K) (KQ := Q.K) aTmp1) = [] := by
      simp +decide [loopStacks, auxState, auxK, aTmp1]
    have hLT2 : loopStacks P Q M capLen s.reverse bits
        (auxK (KP := P.K) (KQ := Q.K) aTmp2) = [] := by
      simp +decide [loopStacks, auxState, auxK, aTmp2]
    have hLP : ∀ kp : P.K,
        loopStacks P Q M capLen s.reverse bits (embedKPin kp) = [] := by
      intro kp
      simp +decide [loopStacks, auxState, embedKPin, auxK]
    have hLQ : ∀ kq : Q.K,
        loopStacks P Q M capLen s.reverse bits (embedKQ kq) = [] := by
      intro kq
      simp +decide [loopStacks, auxState, embedKQ, auxK]
    have hStageBound : Bstage + (Bstage + (Bstage + Bstage)) ≤ Tpoly.eval N := by
      have h4 : Bstage + (Bstage + (Bstage + Bstage)) = 4 * Bstage := by omega
      rw [h4]
      have hT : Tpoly.eval N = C0 * M ^ Efin := by
        simpa only [Tpoly, boundPoly2_eval, M]
      rw [hT]
      have hcoef : 4 * (100 * Cs) ≤ 1000 * Cs := by omega
      have h := Nat.mul_le_mul_right (M ^ Efin) hcoef
      have heq : 4 * Bstage = (4 * (100 * Cs)) * M ^ Efin := by
        dsimp only [Bstage]
        exact (Nat.mul_assoc 4 (100 * Cs) (M ^ Efin)).symm
      rw [heq]
      have hC0 : C0 * M ^ Efin = (1000 * Cs) * M ^ Efin := rfl
      rw [hC0]
      exact h
    have h3StageBound : Bstage + (Bstage + Bstage) ≤ Tpoly.eval N := by
      have h3 : Bstage + (Bstage + Bstage) = 3 * Bstage := by omega
      rw [h3]
      have hT : Tpoly.eval N = C0 * M ^ Efin := by
        simpa only [Tpoly, boundPoly2_eval, M]
      rw [hT]
      have hcoef : 3 * (100 * Cs) ≤ 1000 * Cs := by omega
      have h := Nat.mul_le_mul_right (M ^ Efin) hcoef
      have heq : 3 * Bstage = (3 * (100 * Cs)) * M ^ Efin := by
        dsimp only [Bstage]
        exact (Nat.mul_assoc 3 (100 * Cs) (M ^ Efin)).symm
      rw [heq]
      have hC0 : C0 * M ^ Efin = (1000 * Cs) * M ^ Efin := rfl
      rw [hC0]
      exact h
    have hFolded : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
        (initList tm (bitEncode (s, bits)))
        (some (haltList tm (bitEncode (replay (s, bits)))))
        (Tpoly.eval N) := by
      by_cases hlenS : s.length ≤ capLen
      · have hcmpStk : Function.update (Function.update (Function.update
            (Function.update (loopStacks P Q M capLen s.reverse bits)
              (auxK aSt) (([].reverse) ++ s.reverse))
              (auxK aCap) (([].reverse) ++ List.replicate capLen true))
              (auxK aTmp1) []) (auxK aTmp2) [] =
            loopStacks P Q M capLen s.reverse bits := by
          funext k
          cases k with
          | inl a =>
            cases a <;>
              simp +decide [loopStacks, auxState, upd_apply, auxK, aSt, aBits, aInp,
                aTempB, aCnt, aCap, aCapNew, aDeg, aTmp1, aTmp2, aTempM, aOut]
          | inr k' =>
            cases k' <;>
              simp +decide [loopStacks, auxState, upd_apply, auxK, embedKPin, embedKQ]
        obtain ⟨s0cmp, hcmpEv⟩ := evals_cmpSuccess (P := P) (Q := Q) (D := D)
          pinIn pinOut dIn dOut s.reverse capLen sC
          (loopStacks P Q M capLen s.reverse bits) [] []
          hLSt hLCap hLT1 hLT2 (by rw [List.length_reverse]; exact hlenS)
        have hcmp' : EvalsIn (ourStep P Q D pinIn pinOut dIn dOut)
            { l := some (lp phCmpState), var := sC,
              stk := loopStacks P Q M capLen s.reverse bits }
            (some { l := some (lp phLoopTop), var := s0cmp,
                    stk := loopStacks P Q M capLen s.reverse bits })
            (4 * s.reverse.length + 3) := by
          have h := hcmpEv
          rw [hcmpStk] at h
          simpa using h
        have hloop := evals_loop (P := P) (Q := Q) (D := D)
          pinIn pinOut dIn dOut M capLen K K K Biter Qfin
          step out bits s s0cmp hlenS hbits_le_M hPbound hSB hQbound
          hBsucc hBfail hQfin_le
        have hfold_eq : foldLoop capLen step out bits.length s bits =
            replay (s, bits) := by
          simp +decide [replay, capLen, M, N]
        have hParseB := evalsMono hParse' hParse_stage
        have hCapB := evalsMono hCapEv' hCap_stage
        have hCmpB := evalsMono hcmp' hCmp_stage
        have hLoopB := evalsMono hloop hLoop_stage
        rw [hfold_eq] at hLoopB
        have hEv := evalsTrans hParseB (evalsTrans hCapB (evalsTrans hCmpB hLoopB))
        exact evalsMono hEv hStageBound
      · have hgt : capLen < s.length := by omega
        have hgt' : capLen < s.reverse.length := by
          rw [List.length_reverse]; exact hgt
        have hLOut : loopStacks P Q M capLen s.reverse bits
            (auxK (KP := P.K) (KQ := Q.K) aOut) = [] := by
          simp +decide [loopStacks, auxState, auxK, aOut]
        have hfailEv := evals_cmpFail (P := P) (Q := Q) (D := D)
          pinIn pinOut dIn dOut s.reverse capLen sC
          (loopStacks P Q M capLen s.reverse bits) [] []
          hLSt hLCap hLT1 hLT2 hLP hLQ hLOut hgt'
        have hfailB := evalsMono hfailEv hFail_stage
        have hfoldf := foldLoop_false_of_len capLen step out bits s hgt
        have hrepf : replay (s, bits) = false := by
          have hfold_eq : foldLoop capLen step out bits.length s bits =
              replay (s, bits) := by
            simp +decide [replay, capLen, M, N]
          rw [← hfold_eq]
          exact hfoldf
        have hParseB := evalsMono hParse' hParse_stage
        have hCapB := evalsMono hCapEv' hCap_stage
        have hEv := evalsTrans hParseB (evalsTrans hCapB hfailB)
        have hEv' := evalsMono hEv h3StageBound
        rw [← hrepf] at hEv'
        exact hEv'
    change TM2OutputsInTime tm
      ((List.map (fun x : Bool => x) (bitEncode (s, bits)) : List Bool))
      (some ((List.map (fun x : Bool => x) (bitEncode (replay (s, bits))) : List Bool)))
      (Tpoly.eval N)
    rw [List.map_id', List.map_id']
    unfold TM2OutputsInTime
    change EvalsToInTime (ourStep P Q D pinIn pinOut dIn dOut)
      (initList tm (bitEncode (s, bits)))
      (some (haltList tm (bitEncode (replay (s, bits)))))
      (Tpoly.eval N)
    exact Classical.choice hFolded
  · intro s bits hbound
    have hN : (bitEncode (s, bits)).length = 6 * s.length + 1 + 3 * bits.length := by
      simp +decide [length_bitEncode_pair]
    have hM3 : 3 ≤ (bitEncode (s, bits)).length + 2 := by omega
    have hM1 : 1 ≤ (bitEncode (s, bits)).length + 2 := by omega
    let M := (bitEncode (s, bits)).length + 2
    let capLen := M ^ D
    have hSb_le : Sb ≤ M ^ Sb := by
      have h2 : 2 ≤ M := by dsimp +decide [M]; omega
      have hle2 : Sb ≤ 2 ^ Sb := nat_le_two_pow Sb
      have hpow2 : 2 ^ Sb ≤ M ^ Sb := Nat.pow_le_pow_left h2 Sb
      exact le_trans hle2 hpow2
    have hb_eval : b.eval bits.length ≤ capLen := by
      let db := b.natDegree
      have hc := poly_eval_coeff_bound b bits.length
      have hc' : b.eval bits.length ≤ Sb * (bits.length + 1) ^ db := by
        simpa +decide [Sb, db] using hc
      have hm1_le : bits.length + 1 ≤ M := by
        dsimp +decide [M]; omega
      have hpow_m : (bits.length + 1) ^ db ≤ M ^ db :=
        Nat.pow_le_pow_left hm1_le db
      have hmul := Nat.mul_le_mul_right (M ^ db) hSb_le
      have hmb : Sb * M ^ db ≤ M ^ Sb * M ^ db := by
        exact hmul
      have hpowadd : M ^ Sb * M ^ db = M ^ (Sb + db) := (pow_add M Sb db).symm
      have hexp : Sb + db ≤ D := by dsimp +decide [D, db]; omega
      have hpowD : M ^ (Sb + db) ≤ M ^ D := Nat.pow_le_pow_right hM1 hexp
      calc b.eval bits.length ≤ Sb * (bits.length + 1) ^ db := hc'
        _ ≤ Sb * M ^ db := Nat.mul_le_mul_left Sb hpow_m
        _ ≤ M ^ Sb * M ^ db := hmb
        _ = M ^ (Sb + db) := hpowadd
        _ ≤ M ^ D := hpowD
    have hcapEq : ((bitEncode (s, bits)).length + 2) ^ D = capLen := rfl
    have hb : ∀ pre rest : List Bool, pre ++ rest = bits →
        (pre.foldl (fun st bit => step (st, bit)) s).length ≤ capLen := by
      intro pre rest hs
      have h1 := hbound pre rest hs
      have h2 : b.eval bits.length ≤ capLen := hb_eval
      omega
    have hreplay : replay (s, bits) =
        foldLoop capLen step out bits.length s bits := by
      simp +decide [replay, capLen, M]
    rw [hreplay]
    exact foldLoop_correct capLen step out bits s hb
