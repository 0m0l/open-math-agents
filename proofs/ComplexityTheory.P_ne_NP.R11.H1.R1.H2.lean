import OMAReductions.R_ComplexityTheory_P_ne_NP_R11_H1_R1


/-!
# Proof of H2 for ComplexityTheory.P_ne_NP.R11.H1.R1

Every language decided in time `2 ^ q(n)` by a deterministic multi-stack machine
has a polynomial-time verifier whose certificates are unary gate clocks: the witness
is a list of bits long enough to let the verifier simulate the machine for its
exponential running time.
-/

namespace OMA_P_ne_NP_R11_H1_R1_H2

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2
open Turing.TM2.Stmt StateTransition

lemma bitEncode_list_eq (l : List Bool) :
    bitEncode l = (l.map fun b => [true, b, false]).flatten := by
  change ((l.map (fun b : Bool => [b])).map delimit).flatten = _
  rw [List.map_map]
  rfl

lemma bitEncode_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := by
  simp [bitEncode_list_eq]

lemma length_bitEncode (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  simp only [bitEncode_list_eq, List.length_flatten, List.map_map]
  induction l with
  | nil => rfl
  | cons b t ih => simp [ih]; omega

lemma bitEncode_rev_triples (l : List Bool) :
    (bitEncode l).reverse = ((l.reverse).map fun b => [false, b, true]).flatten := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have h1 : (bitEncode (b :: t)).reverse =
        (bitEncode t).reverse ++ [false, b, true] := by
      rw [bitEncode_cons]
      simp [List.reverse_cons, List.append_assoc]
    rw [h1, ih, List.reverse_cons, List.map_append, List.map_singleton,
      List.flatten_append]
    simp

def evalsMono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

def evalsStep {σ : Type*} (f : σ → Option σ) {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simp [flip, h]⟩, le_rfl⟩

def evalsTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip Option.bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

instance instFintypeK (Q : FinTM2) : Fintype Q.K := Q.kFin
instance instDecEqK (Q : FinTM2) : DecidableEq Q.K := Q.kDecidableEq
instance instFintypeLam (Q : FinTM2) : Fintype Q.Λ := Q.ΛFin
instance instFintypeSig (Q : FinTM2) : Fintype Q.σ := Q.σFin

inductive AuxK : Type
  | inp | tmp | out
  deriving DecidableEq

instance instFintypeAuxK : Fintype AuxK :=
  Fintype.ofList [AuxK.inp, AuxK.tmp, AuxK.out]
    (by intro x; cases x <;> simp)

abbrev Ktot (Q : FinTM2) := AuxK ⊕ Q.K

abbrev Γtot (Q : FinTM2) : Ktot Q → Type
  | Sum.inl _ => Bool
  | Sum.inr k => Q.Γ k

abbrev inpK (Q : FinTM2) : Ktot Q := Sum.inl AuxK.inp
abbrev tmpK (Q : FinTM2) : Ktot Q := Sum.inl AuxK.tmp
abbrev outK (Q : FinTM2) : Ktot Q := Sum.inl AuxK.out

structure St (σQ : Type) where
  qvar : σQ
  bit : Bool
  flag : Bool

def stEquiv (σQ : Type) : St σQ ≃ σQ × Bool × Bool where
  toFun s := (s.qvar, s.bit, s.flag)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨a,b,c⟩; rfl

instance instFintypeSt (σQ : Type) [Fintype σQ] : Fintype (St σQ) :=
  Fintype.ofEquiv _ (stEquiv σQ).symm

def initSt (σQ : Type) (q0 : σQ) : St σQ := ⟨q0, false, false⟩

noncomputable def cardK (Q : FinTM2) : ℕ := Fintype.card (Ktot Q)
noncomputable def idxEquiv (Q : FinTM2) : Ktot Q ≃ Fin (cardK Q) :=
  Fintype.equivFin (Ktot Q)
noncomputable def kAt (Q : FinTM2) (i : Fin (cardK Q)) : Ktot Q :=
  (idxEquiv Q).symm i
noncomputable def zeroIdx (Q : FinTM2) : Fin (cardK Q) :=
  ⟨0, Fintype.card_pos_iff.mpr ⟨Sum.inl AuxK.inp⟩⟩

inductive PhaseBase : Type
  | pDelimTag | pDelimBit | rZero | rBit | rOne
  | check1 | check2 | writeTrue | writeFalse
  deriving DecidableEq

instance instFintypePhaseBase : Fintype PhaseBase :=
  Fintype.ofList [PhaseBase.pDelimTag, PhaseBase.pDelimBit, PhaseBase.rZero,
    PhaseBase.rBit, PhaseBase.rOne, PhaseBase.check1, PhaseBase.check2,
    PhaseBase.writeTrue, PhaseBase.writeFalse]
    (by intro x; cases x <;> simp)

abbrev Phase (Q : FinTM2) := PhaseBase ⊕ (Fin (cardK Q) × Bool)
abbrev Label (Q : FinTM2) := Phase Q ⊕ Q.Λ

abbrev labBase {Q : FinTM2} (b : PhaseBase) : Label Q := Sum.inl (Sum.inl b)
abbrev labDrain {Q : FinTM2} (i : Fin (cardK Q)) (r : Bool) : Label Q :=
  Sum.inl (Sum.inr (i, r))
abbrev labQ {Q : FinTM2} (l : Q.Λ) : Label Q := Sum.inr l

noncomputable def liftStmt (Q : FinTM2) :
    TM2.Stmt Q.Γ Q.Λ Q.σ → TM2.Stmt (Γtot Q) (Label Q) (St Q.σ)
  | .push k f q => .push (Sum.inr k) (fun s => f s.qvar) (liftStmt Q q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => { s with qvar := f s.qvar o }) (liftStmt Q q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => { s with qvar := f s.qvar o }) (liftStmt Q q)
  | .load f q => .load (fun s => { s with qvar := f s.qvar }) (liftStmt Q q)
  | .branch f q₁ q₂ =>
      .branch (fun s => f s.qvar) (liftStmt Q q₁) (liftStmt Q q₂)
  | .goto f =>
      .pop (Sum.inl AuxK.inp) (fun s o => { s with flag := o.isSome })
        (.branch (fun s => s.flag)
          (.goto (fun s => labQ (f s.qvar)))
          (.goto (fun _ => labDrain (zeroIdx Q) false)))
  | .halt => .goto (fun _ => labBase PhaseBase.check1)

abbrev AuxStk := AuxK → List Bool

def mix (Q : FinTM2) (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k)) :
    ∀ k : Ktot Q, List (Γtot Q k)
  | Sum.inl a => A a
  | Sum.inr k => S k

lemma mix_inr (Q : FinTM2) (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k))
    (k : Q.K) : mix Q A S (Sum.inr k) = S k := rfl

lemma mix_inl (Q : FinTM2) (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k))
    (a : AuxK) : mix Q A S (Sum.inl a) = A a := rfl

lemma mix_update_Q {Q : FinTM2} (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k))
    (k : Q.K) (v : List (Q.Γ k)) :
    Function.update (mix Q A S) (Sum.inr k) v =
      mix Q A (Function.update S k v) := by
  funext j
  rcases j with a | k'
  · have hne : (Sum.inr k : Ktot Q) ≠ Sum.inl a := by intro h; cases h
    simp [mix, Function.update_of_ne hne]
  · by_cases h : k' = k
    · subst h
      simp [mix, Function.update_self]
    · have hne : (Sum.inr k' : Ktot Q) ≠ Sum.inr k := by
        intro h'; exact h (Sum.inr.inj h')
      simp [mix, Function.update_of_ne hne, h]

lemma mix_update_aux {Q : FinTM2} (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k))
    (a : AuxK) (v : List Bool) :
    Function.update (mix Q A S) (Sum.inl a) v =
      mix Q (Function.update A a v) S := by
  funext j
  rcases j with a' | k
  · by_cases h : a' = a
    · subst h
      simp [mix, Function.update_self]
    · have hne : (Sum.inl a' : Ktot Q) ≠ Sum.inl a := by
        intro h'; exact h (Sum.inl.inj h')
      simp [mix, Function.update_of_ne hne, h]
  · have hne : (Sum.inr k : Ktot Q) ≠ Sum.inl a := by intro h'; cases h'
    simp [mix, Function.update_of_ne hne]

lemma stepAux_liftStmt (Q : FinTM2) (q : TM2.Stmt Q.Γ Q.Λ Q.σ)
    (s : St Q.σ) (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k)) :
    TM2.stepAux (liftStmt Q q) s (mix Q A S) =
      let c := TM2.stepAux q s.qvar S
      match c.l with
      | none =>
          { l := some (labBase PhaseBase.check1),
            var := { s with qvar := c.var },
            stk := mix Q A c.stk }
      | some l =>
          match A AuxK.inp with
          | b :: rest =>
              { l := some (labQ l),
                var := { s with qvar := c.var, flag := true },
                stk := mix Q (Function.update A AuxK.inp rest) c.stk }
          | [] =>
              { l := some (labDrain (zeroIdx Q) false),
                var := { s with qvar := c.var, flag := false },
                stk := mix Q A c.stk } := by
  induction q generalizing s S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    have hhead : mix Q A S (Sum.inr k) = S k := rfl
    rw [hhead]
    have h2 : Function.update (mix Q A S) (Sum.inr k) (f s.qvar :: S k) =
        mix Q A (Function.update S k (f s.qvar :: S k)) :=
      mix_update_Q A S k _
    rw [h2]
    exact ih (s := s) (S := Function.update S k (f s.qvar :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    have hhead : mix Q A S (Sum.inr k) = S k := rfl
    rw [hhead]
    exact ih (s := { s with qvar := f s.qvar (S k).head? }) (S := S)
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    have hhead : mix Q A S (Sum.inr k) = S k := rfl
    rw [hhead]
    have h2 : Function.update (mix Q A S) (Sum.inr k) (S k).tail =
        mix Q A (Function.update S k (S k).tail) :=
      mix_update_Q A S k _
    rw [h2]
    exact ih (s := { s with qvar := f s.qvar (S k).head? })
      (S := Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (s := { s with qvar := f s.qvar }) (S := S)
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases h : f s.qvar <;> simp [h, ih₁, ih₂]
  | goto f =>
    simp only [liftStmt, TM2.stepAux]
    have hmix : mix Q A S (Sum.inl AuxK.inp) = A AuxK.inp := rfl
    rw [hmix]
    cases hA : A AuxK.inp with
    | nil =>
      have hupd : Function.update A AuxK.inp (A AuxK.inp).tail = A := by
        funext a
        by_cases ha : a = AuxK.inp
        · subst ha; simp [hA]
        · simp [Function.update_of_ne ha]
      simp [hA, hupd, hmix]
    | cons b rest =>
      simp [hA, hmix, mix_update_aux]
  | halt =>
    simp [liftStmt, TM2.stepAux]

def nextIdx {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

noncomputable def prog (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (eOut : Q.Γ Q.k₁ ≃ Bool) :
    Label Q → TM2.Stmt (Γtot Q) (Label Q) (St Q.σ)
  | Sum.inr l => liftStmt Q (Q.m l)
  | Sum.inl (Sum.inl pb) =>
      match pb with
      | .pDelimTag =>
          .pop (inpK Q) (fun s o => { s with bit := o.getD false })
            (.branch (fun s => s.bit)
              (.goto fun _ => labBase PhaseBase.pDelimBit)
              (.goto fun _ => labBase PhaseBase.rZero))
      | .pDelimBit =>
          .pop (inpK Q) (fun s o => { s with bit := o.getD false })
            (.push (tmpK Q) (fun s => s.bit)
              (.goto fun _ => labBase PhaseBase.pDelimTag))
      | .rZero =>
          .pop (tmpK Q) (fun s o => { s with bit := o.getD false, flag := o.isNone })
            (.branch (fun s => s.flag)
              (.load (fun s => { s with bit := false, flag := false })
                (.goto fun _ => labQ Q.main))
              (.push (Sum.inr Q.k₀) (fun s => eIn.invFun s.bit)
                (.goto fun _ => labBase PhaseBase.rZero)))
      | .rBit =>
          .pop (tmpK Q) (fun s o => { s with bit := o.getD false })
            (.push (Sum.inr Q.k₀) (fun s => eIn.invFun s.bit)
              (.goto fun _ => labBase PhaseBase.rOne))
      | .rOne =>
          .pop (tmpK Q) (fun s _ => s)
            (.goto fun _ => labBase PhaseBase.rZero)
      | .check1 =>
          .pop (Sum.inr Q.k₁)
            (fun s o => { s with bit := match o with
              | some a => eOut a
              | none => false })
            (.branch (fun s => s.bit)
              (.goto fun _ => labBase PhaseBase.check2)
              (.goto fun _ => labDrain (zeroIdx Q) false))
      | .check2 =>
          .pop (Sum.inr Q.k₁) (fun s o => { s with flag := o.isNone })
            (.branch (fun s => s.flag)
              (.goto fun _ => labDrain (zeroIdx Q) true)
              (.goto fun _ => labDrain (zeroIdx Q) false))
      | .writeTrue =>
          .push (outK Q) (fun _ => true)
            (.load (fun _ => initSt Q.σ Q.initialState) .halt)
      | .writeFalse =>
          .push (outK Q) (fun _ => false)
            (.load (fun _ => initSt Q.σ Q.initialState) .halt)
  | Sum.inl (Sum.inr (i, res)) =>
      .pop (kAt Q i) (fun s o => { s with flag := o.isNone })
        (.branch (fun s => s.flag)
          (match nextIdx i with
           | some i' => .goto fun _ => labDrain i' res
           | none =>
               .goto fun _ =>
                 labBase (if res then PhaseBase.writeTrue else PhaseBase.writeFalse))
          (.goto fun _ => labDrain i res))

noncomputable abbrev verifyTM (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) : FinTM2 where
  K := Ktot Q
  k₀ := inpK Q
  k₁ := outK Q
  Γ := Γtot Q
  Λ := Label Q
  main := labBase PhaseBase.pDelimTag
  σ := St Q.σ
  initialState := initSt Q.σ Q.initialState
  m := prog Q eIn eOut
  Γk₀Fin := by change Fintype Bool; infer_instance

abbrev OurCfg (Q : FinTM2) := TM2.Cfg (Γtot Q) (Label Q) (St Q.σ)

noncomputable def ourStep (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (c : OurCfg Q) : Option (OurCfg Q) :=
  (verifyTM Q eIn eOut).step c

noncomputable def cfgAt (Q : FinTM2) (l : Label Q) (s : St Q.σ)
    (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k)) : OurCfg Q :=
  ⟨some l, s, mix Q A S⟩

abbrev cfgT (Q : FinTM2) (l : Label Q) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) : OurCfg Q :=
  ⟨some l, s, T⟩

lemma step_phase (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (eOut : Q.Γ Q.k₁ ≃ Bool)
    (p : Phase Q) (s : St Q.σ) (S : ∀ k : Ktot Q, List (Γtot Q k)) :
    ourStep Q eIn eOut { l := some (Sum.inl p), var := s, stk := S } =
      some (TM2.stepAux (prog Q eIn eOut (Sum.inl p)) s S) := by
  simp only [ourStep, verifyTM, FinTM2.step, TM2.step]

lemma step_Q (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (eOut : Q.Γ Q.k₁ ≃ Bool)
    (l : Q.Λ) (s : St Q.σ) (S : ∀ k : Ktot Q, List (Γtot Q k)) :
    ourStep Q eIn eOut { l := some (Sum.inr l), var := s, stk := S } =
      some (TM2.stepAux (prog Q eIn eOut (Sum.inr l)) s S) := by
  simp only [ourStep, verifyTM, FinTM2.step, TM2.step]

lemma step_pDelimTag_true (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (rest : List Bool)
    (h : T (inpK Q) = true :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.pDelimTag) s T) =
      some (cfgT Q (labBase PhaseBase.pDelimBit) { s with bit := true }
        (Function.update T (inpK Q) rest)) := by
  have hc : cfgT Q (labBase PhaseBase.pDelimTag) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.pDelimTag)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_pDelimTag_false (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (rest : List Bool)
    (h : T (inpK Q) = false :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.pDelimTag) s T) =
      some (cfgT Q (labBase PhaseBase.rZero) { s with bit := false }
        (Function.update T (inpK Q) rest)) := by
  have hc : cfgT Q (labBase PhaseBase.pDelimTag) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.pDelimTag)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_pDelimBit (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (b : Bool) (rest : List Bool)
    (h : T (inpK Q) = b :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.pDelimBit) s T) =
      some (cfgT Q (labBase PhaseBase.pDelimTag) { s with bit := b }
        (Function.update (Function.update T (inpK Q) rest) (tmpK Q)
          (b :: T (tmpK Q)))) := by
  have hc : cfgT Q (labBase PhaseBase.pDelimBit) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.pDelimBit)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_rZero_none (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k))
    (h : T (tmpK Q) = []) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.rZero) s T) =
      some (cfgT Q (labQ Q.main) { s with bit := false, flag := false } T) := by
  have hc : cfgT Q (labBase PhaseBase.rZero) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.rZero)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  have hupd : Function.update T (tmpK Q) [] = T := by
    funext k
    by_cases hk : k = tmpK Q
    · subst hk; simp [h]
    · simp [Function.update_of_ne hk]
  simp [prog, TM2.stepAux, h, hupd]

lemma step_rZero_cons (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (b : Bool) (rest : List Bool)
    (h : T (tmpK Q) = b :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.rZero) s T) =
      some (cfgT Q (labBase PhaseBase.rZero) { s with bit := b, flag := false }
        (Function.update (Function.update T (tmpK Q) rest) (Sum.inr Q.k₀)
          (eIn.invFun b :: T (Sum.inr Q.k₀)))) := by
  have hc : cfgT Q (labBase PhaseBase.rZero) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.rZero)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_rBit (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (b : Bool) (rest : List Bool)
    (h : T (tmpK Q) = b :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.rBit) s T) =
      some (cfgT Q (labBase PhaseBase.rOne) { s with bit := b }
        (Function.update (Function.update T (tmpK Q) rest) (Sum.inr Q.k₀)
          (eIn.invFun b :: T (Sum.inr Q.k₀)))) := by
  have hc : cfgT Q (labBase PhaseBase.rBit) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.rBit)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_rOne (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (b : Bool) (rest : List Bool)
    (h : T (tmpK Q) = b :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.rOne) s T) =
      some (cfgT Q (labBase PhaseBase.rZero) s
        (Function.update T (tmpK Q) rest)) := by
  have hc : cfgT Q (labBase PhaseBase.rOne) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.rOne)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

lemma step_check1_cons (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (a : Q.Γ Q.k₁) (rest : List (Q.Γ Q.k₁))
    (h : T (Sum.inr Q.k₁) = a :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.check1) s T) =
      some (cfgT Q (if eOut a then labBase PhaseBase.check2
          else labDrain (zeroIdx Q) false)
        { s with bit := eOut a }
        (Function.update T (Sum.inr Q.k₁) rest)) := by
  have hc : cfgT Q (labBase PhaseBase.check1) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.check1)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  cases hbit : eOut a <;> simp [prog, TM2.stepAux, h, hbit]

lemma step_check2_none (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k))
    (h : T (Sum.inr Q.k₁) = []) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.check2) s T) =
      some (cfgT Q (labDrain (zeroIdx Q) true) { s with flag := true } T) := by
  have hc : cfgT Q (labBase PhaseBase.check2) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.check2)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  have hupd : Function.update T (Sum.inr Q.k₁) [] = T := by
    funext k
    by_cases hk : k = Sum.inr Q.k₁
    · subst hk; simp [h]
    · simp [Function.update_of_ne hk]
  simp [prog, TM2.stepAux, h, hupd]

lemma step_check2_cons (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) (b : Q.Γ Q.k₁) (rest : List (Q.Γ Q.k₁))
    (h : T (Sum.inr Q.k₁) = b :: rest) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.check2) s T) =
      some (cfgT Q (labDrain (zeroIdx Q) false) { s with flag := false }
        (Function.update T (Sum.inr Q.k₁) rest)) := by
  have hc : cfgT Q (labBase PhaseBase.check2) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.check2)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, h]

noncomputable def writeCfg (Q : FinTM2) (b : Bool)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) : OurCfg Q :=
  ⟨none, initSt Q.σ Q.initialState,
    Function.update T (outK Q) (b :: T (outK Q))⟩

lemma step_writeTrue (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.writeTrue) s T) =
      some (writeCfg Q true T) := by
  have hc : cfgT Q (labBase PhaseBase.writeTrue) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.writeTrue)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, writeCfg]

lemma step_writeFalse (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.writeFalse) s T) =
      some (writeCfg Q false T) := by
  have hc : cfgT Q (labBase PhaseBase.writeFalse) s T =
      { l := some (Sum.inl (Sum.inl PhaseBase.writeFalse)), var := s, stk := T } := rfl
  rw [hc, step_phase]
  simp [prog, TM2.stepAux, writeCfg]

lemma update_update_same {K : Type*} [DecidableEq K] {B : K → Type*}
    (T : ∀ k, B k) (a : K) (x y : B a) :
    Function.update (Function.update T a x) a y = Function.update T a y := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp only [Function.update_self]
  · simp [Function.update, hk]

noncomputable def drainNextLabel (Q : FinTM2) (res : Bool) (i : Fin (cardK Q)) : Label Q :=
  match nextIdx i with
  | some i' => labDrain i' res
  | none => labBase (if res then PhaseBase.writeTrue else PhaseBase.writeFalse)

noncomputable def writeLabel (Q : FinTM2) (res : Bool) : Label Q :=
  labBase (if res then PhaseBase.writeTrue else PhaseBase.writeFalse)

noncomputable def clearFrom (Q : FinTM2) (i : Fin (cardK Q))
    (T : ∀ k : Ktot Q, List (Γtot Q k)) : ∀ k : Ktot Q, List (Γtot Q k) :=
  fun k => if (idxEquiv Q k).val < i.val then T k else []

noncomputable def drainCost (Q : FinTM2) :
    (m : ℕ) → (i : Fin (cardK Q)) → i.val + m = cardK Q →
      (∀ k : Ktot Q, List (Γtot Q k)) → ℕ
  | 0, i, _, T => (T (kAt Q i)).length + 1
  | m + 1, i, hm, T =>
      if h : i.val + 1 < cardK Q then
        (T (kAt Q i)).length + 1 +
          drainCost Q m ⟨i.val + 1, h⟩ (by simp only [Fin.val_mk]; omega)
            (Function.update T (kAt Q i) [])
      else (T (kAt Q i)).length + 1

lemma idxEquiv_kAt (Q : FinTM2) (i : Fin (cardK Q)) : idxEquiv Q (kAt Q i) = i := by
  simp [kAt]

lemma clearFrom_zero (Q : FinTM2) (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    clearFrom Q (zeroIdx Q) T = fun _ => [] := by
  funext k
  simp [clearFrom, zeroIdx]

lemma clearFrom_step (Q : FinTM2) (i : Fin (cardK Q)) (h1 : i.val + 1 < cardK Q)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    clearFrom Q ⟨i.val + 1, h1⟩ (Function.update T (kAt Q i) []) =
      clearFrom Q i T := by
  funext k
  by_cases hk : k = kAt Q i
  · subst hk
    have hval := congrArg Fin.val (idxEquiv_kAt Q i)
    simp [clearFrom, update_update_same, hval]
    -- maybe goal clearFrom with idx val < i+1 true returns update ... [] = []?
    -- We'll see
  · have hne : idxEquiv Q k ≠ i := by
      intro h
      apply hk
      have h2 := congrArg (idxEquiv Q).symm h
      simpa [kAt] using h2
    have hvalne : (idxEquiv Q k).val ≠ i.val := fun hv => hne (Fin.ext hv)
    simp only [clearFrom]
    rw [Function.update_of_ne hk]
    by_cases hlt : (idxEquiv Q k).val < i.val
    · have hlt' : (idxEquiv Q k).val < i.val + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (idxEquiv Q k).val < i.val + 1 := by
        have := (idxEquiv Q k).isLt
        omega
      simp [hlt, hlt']

lemma clearFrom_last (Q : FinTM2) (i : Fin (cardK Q)) (T : ∀ k : Ktot Q, List (Γtot Q k))
    (hlast : i.val + 1 = cardK Q) :
    clearFrom Q i T = Function.update T (kAt Q i) [] := by
  funext k
  by_cases hk : k = kAt Q i
  · subst hk
    have hval := congrArg Fin.val (idxEquiv_kAt Q i)
    simp [clearFrom, hval, Function.update_self]
  · have hne : idxEquiv Q k ≠ i := by
      intro h
      apply hk
      have h2 := congrArg (idxEquiv Q).symm h
      simpa [kAt] using h2
    have hvalne : (idxEquiv Q k).val ≠ i.val := fun hv => hne (Fin.ext hv)
    have hlt : (idxEquiv Q k).val < i.val := by
      have := (idxEquiv Q k).isLt
      omega
    simp [clearFrom, hlt, Function.update_of_ne hk]

lemma step_drain (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (i : Fin (cardK Q)) (res : Bool)
    (s : St Q.σ) (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    ourStep Q eIn eOut (cfgT Q (labDrain i res) s T) =
      match T (kAt Q i) with
      | [] => some (cfgT Q (drainNextLabel Q res i) { s with flag := true }
          (Function.update T (kAt Q i) []))
      | _ :: rest => some (cfgT Q (labDrain i res) { s with flag := false }
          (Function.update T (kAt Q i) rest)) := by
  have hc : cfgT Q (labDrain i res) s T =
      { l := some (Sum.inl (Sum.inr (i, res))), var := s, stk := T } := rfl
  rw [hc, step_phase]
  unfold prog drainNextLabel
  cases h : T (kAt Q i) with
  | nil =>
      cases hn : nextIdx i <;> simp [TM2.stepAux, h, hn, cfgT]
  | cons b rest =>
      simp [TM2.stepAux, h, cfgT]

lemma step_sim_cons (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l l' : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (b : Bool) (rest : List Bool) (hA : A AuxK.inp = b :: rest)
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = some l') :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS)) =
      some (cfgT Q (labQ l') { s with qvar := c'.var, flag := true }
        (mix Q (Function.update A AuxK.inp rest) c'.stk)) := by
  change ourStep Q eIn eOut
      { l := some (Sum.inr l), var := { s with qvar := cv }, stk := mix Q A cS } =
    some (cfgT Q (Sum.inr l') { s with qvar := c'.var, flag := true }
      (mix Q (Function.update A AuxK.inp rest) c'.stk))
  rw [step_Q]
  have hprog : prog Q eIn eOut (Sum.inr l) = liftStmt Q (Q.m l) := rfl
  rw [hprog, stepAux_liftStmt Q (Q.m l) { s with qvar := cv } A cS]
  have hstep' : TM2.stepAux (Q.m l) cv cS = c' := by
    simpa [TM2.step] using Option.some.inj hstep
  rw [hstep']
  simp [hcl', hA]

lemma step_sim_empty (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l l' : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (hA : A AuxK.inp = [])
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = some l') :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS)) =
      some (cfgT Q (labDrain (zeroIdx Q) false)
        { s with qvar := c'.var, flag := false } (mix Q A c'.stk)) := by
  change ourStep Q eIn eOut
      { l := some (Sum.inr l), var := { s with qvar := cv }, stk := mix Q A cS } =
    some (cfgT Q (labDrain (zeroIdx Q) false)
      { s with qvar := c'.var, flag := false } (mix Q A c'.stk))
  rw [step_Q]
  have hprog : prog Q eIn eOut (Sum.inr l) = liftStmt Q (Q.m l) := rfl
  rw [hprog, stepAux_liftStmt Q (Q.m l) { s with qvar := cv } A cS]
  have hstep' : TM2.stepAux (Q.m l) cv cS = c' := by
    simpa [TM2.step] using Option.some.inj hstep
  rw [hstep']
  simp [hcl', hA]

lemma step_sim_halt (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = none) :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS)) =
      some (cfgT Q (labBase PhaseBase.check1)
        { s with qvar := c'.var } (mix Q A c'.stk)) := by
  change ourStep Q eIn eOut
      { l := some (Sum.inr l), var := { s with qvar := cv }, stk := mix Q A cS } =
    some (cfgT Q (labBase PhaseBase.check1)
      { s with qvar := c'.var } (mix Q A c'.stk))
  rw [step_Q]
  have hprog : prog Q eIn eOut (Sum.inr l) = liftStmt Q (Q.m l) := rfl
  rw [hprog, stepAux_liftStmt Q (Q.m l) { s with qvar := cv } A cS]
  have hstep' : TM2.stepAux (Q.m l) cv cS = c' := by
    simpa [TM2.step] using Option.some.inj hstep
  rw [hstep']
  simp [hcl']

def auxOf (inp tmp out : List Bool) : AuxStk
  | .inp => inp
  | .tmp => tmp
  | .out => out

abbrev Tof (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) : ∀ k : Ktot Q, List (Γtot Q k) :=
  mix Q (auxOf inp tmp out) S

@[simp] lemma Tof_inp (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) : Tof Q inp tmp out S (inpK Q) = inp := rfl

@[simp] lemma Tof_tmp (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) : Tof Q inp tmp out S (tmpK Q) = tmp := rfl

@[simp] lemma Tof_out (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) : Tof Q inp tmp out S (outK Q) = out := rfl

@[simp] lemma Tof_ctm (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) (k : Q.K) :
    Tof Q inp tmp out S (Sum.inr k) = S k := rfl

lemma Tof_update_inp (Q : FinTM2) (inp tmp out inp' : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) :
    Function.update (Tof Q inp tmp out S) (inpK Q) inp' =
      Tof Q inp' tmp out S := by
  show Function.update (mix Q (auxOf inp tmp out) S) (Sum.inl AuxK.inp) inp' =
    mix Q (auxOf inp' tmp out) S
  rw [mix_update_aux]
  congr 1
  funext a
  cases a <;> simp [auxOf, Function.update]

lemma Tof_update_tmp (Q : FinTM2) (inp tmp out tmp' : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) :
    Function.update (Tof Q inp tmp out S) (tmpK Q) tmp' =
      Tof Q inp tmp' out S := by
  show Function.update (mix Q (auxOf inp tmp out) S) (Sum.inl AuxK.tmp) tmp' =
    mix Q (auxOf inp tmp' out) S
  rw [mix_update_aux]
  congr 1
  funext a
  cases a <;> simp [auxOf, Function.update]

lemma Tof_update_ctm (Q : FinTM2) (inp tmp out : List Bool)
    (S : ∀ k : Q.K, List (Q.Γ k)) (k : Q.K) (v : List (Q.Γ k)) :
    Function.update (Tof Q inp tmp out S) (Sum.inr k) v =
      Tof Q inp tmp out (Function.update S k v) := by
  show Function.update (mix Q (auxOf inp tmp out) S) (Sum.inr k) v =
    mix Q (auxOf inp tmp out) (Function.update S k v)
  rw [mix_update_Q]

lemma initList_verify (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (L : List Bool) :
    initList (verifyTM Q eIn eOut) L =
      cfgT Q (labBase PhaseBase.pDelimTag) (initSt Q.σ Q.initialState)
        (Tof Q L [] [] (fun _ => [])) := by
  simp only [cfgT, initList, verifyTM, inpK, Tof, mix, auxOf, labBase, labQ]
  congr 1
  funext k
  rcases k with a | k
  · cases a <;> rfl
  · rfl

lemma writeCfg_haltList (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (b : Bool) :
    writeCfg Q b (fun _ => []) = haltList (verifyTM Q eIn eOut) [b] := by
  simp only [writeCfg, haltList, verifyTM, outK]
  congr 1
  funext k
  simp only [Function.update]
  by_cases h : k = Sum.inl AuxK.out
  · subst h
    rw [dif_pos rfl]
    simp [Function.update]
  · rw [dif_neg]
    · simp [Function.update, h]
    · intro hh; apply h; simpa using hh

noncomputable def evals_delim (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (y rest : List Bool)
    (s : St Q.σ) (T0 : List Bool) (S : ∀ k : Q.K, List (Q.Γ k)) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.pDelimTag) s (Tof Q (delimit y ++ rest) T0 [] S))
      (some (cfgT Q (labBase PhaseBase.rZero) { s with bit := false }
        (Tof Q rest (y.reverse ++ T0) [] S)))
      (2 * y.length + 1) := by
  induction y generalizing s T0 with
  | nil =>
    have h := step_pDelimTag_false Q eIn eOut s
      (Tof Q (false :: rest) T0 [] S) rest rfl
    have h' : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labBase PhaseBase.pDelimTag) s
          (Tof Q (delimit [] ++ rest) T0 [] S))
        (some (cfgT Q (labBase PhaseBase.rZero) { s with bit := false }
          (Tof Q rest (([].reverse) ++ T0) [] S))) 1 := by
      simpa [delimit, Tof_update_inp] using evalsStep (ourStep Q eIn eOut) h
    refine evalsMono h' ?_
    simp
  | cons q t ih =>
    have h1 := step_pDelimTag_true Q eIn eOut s
      (Tof Q (true :: q :: (delimit t ++ rest)) T0 [] S)
      (q :: (delimit t ++ rest)) rfl
    have h1e : ourStep Q eIn eOut
        (cfgT Q (labBase PhaseBase.pDelimTag) s
          (Tof Q (delimit (q :: t) ++ rest) T0 [] S)) =
        some (cfgT Q (labBase PhaseBase.pDelimBit) { s with bit := true }
          (Tof Q (q :: (delimit t ++ rest)) T0 [] S)) := by
      simpa [delimit, Tof_update_inp] using h1
    have h1' : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labBase PhaseBase.pDelimTag) s
          (Tof Q (delimit (q :: t) ++ rest) T0 [] S))
        (some (cfgT Q (labBase PhaseBase.pDelimBit) { s with bit := true }
          (Tof Q (q :: (delimit t ++ rest)) T0 [] S))) 1 :=
      evalsStep (ourStep Q eIn eOut) h1e
    have h2 := step_pDelimBit Q eIn eOut { s with bit := true }
      (Tof Q (q :: (delimit t ++ rest)) T0 [] S) q (delimit t ++ rest) rfl
    have h2e : ourStep Q eIn eOut
        (cfgT Q (labBase PhaseBase.pDelimBit) { s with bit := true }
          (Tof Q (q :: (delimit t ++ rest)) T0 [] S)) =
        some (cfgT Q (labBase PhaseBase.pDelimTag) { s with bit := q }
          (Tof Q (delimit t ++ rest) (q :: T0) [] S)) := by
      simpa [Tof_update_inp, Tof_update_tmp] using h2
    have h2' : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labBase PhaseBase.pDelimBit) { s with bit := true }
          (Tof Q (q :: (delimit t ++ rest)) T0 [] S))
        (some (cfgT Q (labBase PhaseBase.pDelimTag) { s with bit := q }
          (Tof Q (delimit t ++ rest) (q :: T0) [] S))) 1 :=
      evalsStep (ourStep Q eIn eOut) h2e
    have h3 := ih (s := { s with bit := q }) (T0 := q :: T0)
    have h123 := evalsTrans (evalsTrans h1' h2') h3
    exact evalsMono (by simpa [List.reverse_cons, List.append_assoc] using h123)
      (by simp [List.length_cons]; omega)

noncomputable def evals_parseRev (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (L rest : List Bool)
    (s : St Q.σ) (S : ∀ k : Q.K, List (Q.Γ k)) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.rZero) s (Tof Q rest L [] S))
      (some (cfgT Q (labQ Q.main) { s with bit := false, flag := false }
        (Tof Q rest [] []
          (Function.update S Q.k₀
            ((L.reverse.map fun b => eIn.invFun b) ++ S Q.k₀)))))
      (L.length + 1) := by
  induction L generalizing s S with
  | nil =>
    have hstep := step_rZero_none Q eIn eOut s (Tof Q rest [] [] S) rfl
    have h1 : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labBase PhaseBase.rZero) s (Tof Q rest [] [] S))
        (some (cfgT Q (labQ Q.main) { s with bit := false, flag := false }
          (Tof Q rest [] [] S))) 1 :=
      evalsStep (ourStep Q eIn eOut) hstep
    have hupd : Function.update S Q.k₀ (S Q.k₀) = S :=
      Function.update_eq_self Q.k₀ S
    simpa [hupd] using h1
  | cons b t ih =>
    have hstep := step_rZero_cons Q eIn eOut s (Tof Q rest (b :: t) [] S) b t rfl
    have hstep' : ourStep Q eIn eOut
        (cfgT Q (labBase PhaseBase.rZero) s (Tof Q rest (b :: t) [] S)) =
        some (cfgT Q (labBase PhaseBase.rZero) { s with bit := b, flag := false }
          (Tof Q rest t []
            (Function.update S Q.k₀ (eIn.invFun b :: S Q.k₀)))) := by
      simpa [Tof_update_tmp, Tof_update_ctm] using hstep
    have h1 : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labBase PhaseBase.rZero) s (Tof Q rest (b :: t) [] S))
        (some (cfgT Q (labBase PhaseBase.rZero) { s with bit := b, flag := false }
          (Tof Q rest t []
            (Function.update S Q.k₀ (eIn.invFun b :: S Q.k₀))))) 1 :=
      evalsStep (ourStep Q eIn eOut) hstep'
    have h2 := ih (s := { s with bit := b, flag := false })
      (S := Function.update S Q.k₀ (eIn.invFun b :: S Q.k₀))
    have hupd : Function.update (Function.update S Q.k₀ (eIn.invFun b :: S Q.k₀))
          Q.k₀
          ((t.reverse.map fun x => eIn.invFun x) ++
            Function.update S Q.k₀ (eIn.invFun b :: S Q.k₀) Q.k₀) =
        Function.update S Q.k₀
          (((b :: t).reverse.map fun x => eIn.invFun x) ++ S Q.k₀) := by
      rw [Function.update_self, update_update_same]
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have htot := evalsTrans h1 h2
    have hcost : 1 + (t.length + 1) = (b :: t).length + 1 := by simp; omega
    simpa [hupd, hcost] using htot

noncomputable def evals_drain_stack (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (i : Fin (cardK Q)) (res : Bool)
    (s : St Q.σ) (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labDrain i res) s T)
      (some (cfgT Q (drainNextLabel Q res i) { s with flag := true }
        (Function.update T (kAt Q i) [])))
      ((T (kAt Q i)).length + 1) := by
  have aux : ∀ (L : List (Γtot Q (kAt Q i)))
      (T : ∀ k : Ktot Q, List (Γtot Q k)) (s : St Q.σ), T (kAt Q i) = L →
      EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labDrain i res) s T)
        (some (cfgT Q (drainNextLabel Q res i) { s with flag := true }
          (Function.update T (kAt Q i) [])))
        (L.length + 1) := by
    intro L
    induction L with
    | nil =>
      intro T s hL
      have hstep := step_drain Q eIn eOut i res s T
      have hstep' : ourStep Q eIn eOut (cfgT Q (labDrain i res) s T) =
          some (cfgT Q (drainNextLabel Q res i) { s with flag := true }
            (Function.update T (kAt Q i) [])) := by
        simpa [hL] using hstep
      simpa using evalsStep (ourStep Q eIn eOut) hstep'
    | cons b rest ih =>
      intro T s hL
      have hstep := step_drain Q eIn eOut i res s T
      have hstep' : ourStep Q eIn eOut (cfgT Q (labDrain i res) s T) =
          some (cfgT Q (labDrain i res) { s with flag := false }
            (Function.update T (kAt Q i) rest)) := by
        simpa [hL] using hstep
      have h1 : EvalsToInTime (ourStep Q eIn eOut)
          (cfgT Q (labDrain i res) s T)
          (some (cfgT Q (labDrain i res) { s with flag := false }
            (Function.update T (kAt Q i) rest))) 1 :=
        evalsStep (ourStep Q eIn eOut) hstep'
      have h2 := ih (T := Function.update T (kAt Q i) rest)
        (s := { s with flag := false }) (by simp)
      have hupd := update_update_same T (kAt Q i) rest ([] : List (Γtot Q (kAt Q i)))
      have h2' : EvalsToInTime (ourStep Q eIn eOut)
          (cfgT Q (labDrain i res) { s with flag := false }
            (Function.update T (kAt Q i) rest))
          (some (cfgT Q (drainNextLabel Q res i) { s with flag := true }
            (Function.update T (kAt Q i) []))) (rest.length + 1) := by
        simpa [hupd] using h2
      have h12 := evalsTrans h1 h2'
      have hcosteq : 1 + (rest.length + 1) = rest.length + 1 + 1 := by omega
      rw [hcosteq] at h12
      simpa using h12
  simpa using aux (T (kAt Q i)) T s rfl

noncomputable def evals_drain_aux (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (res : Bool) :
    (m : ℕ) → (i : Fin (cardK Q)) → (s : St Q.σ) →
      (T : ∀ k : Ktot Q, List (Γtot Q k)) → (hm : i.val + m = cardK Q) →
      EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labDrain i res) s T)
        (some (cfgT Q (writeLabel Q res) { s with flag := true }
          (clearFrom Q i T)))
        (drainCost Q m i hm T) := by
  intro m
  induction m with
  | zero =>
    intro i s T hm
    omega
  | succ m ih =>
    intro i s T hm
    by_cases h : i.val + 1 < cardK Q
    · let i1 : Fin (cardK Q) := ⟨i.val + 1, h⟩
      have hm1 : i1.val + m = cardK Q := by
        dsimp [i1]
        omega
      have hdn : drainNextLabel Q res i = labDrain i1 res := by
        simp [drainNextLabel, nextIdx, h, i1]
      have hcost : drainCost Q (m + 1) i hm T =
          (T (kAt Q i)).length + 1 + drainCost Q m i1 hm1
            (Function.update T (kAt Q i) []) := by
        simp only [drainCost]
        rw [dif_pos h]
      have hstack := evals_drain_stack Q eIn eOut i res s T
      have hstack' : EvalsToInTime (ourStep Q eIn eOut)
          (cfgT Q (labDrain i res) s T)
          (some (cfgT Q (labDrain i1 res) { s with flag := true }
            (Function.update T (kAt Q i) []))) ((T (kAt Q i)).length + 1) := by
        simpa [hdn] using hstack
      have hrec := ih i1 { s with flag := true }
        (Function.update T (kAt Q i) []) hm1
      have hcl : clearFrom Q i1 (Function.update T (kAt Q i) []) = clearFrom Q i T :=
        clearFrom_step Q i h T
      have hrec' : EvalsToInTime (ourStep Q eIn eOut)
          (cfgT Q (labDrain i1 res) { s with flag := true }
            (Function.update T (kAt Q i) []))
          (some (cfgT Q (writeLabel Q res) { s with flag := true }
            (clearFrom Q i T)))
          (drainCost Q m i1 hm1 (Function.update T (kAt Q i) [])) := by
        simpa [hcl] using hrec
      have htot := evalsTrans hstack' hrec'
      rw [hcost]
      simpa using htot
    · have hlast : i.val + 1 = cardK Q := by
        have := i.isLt
        omega
      have hnext : nextIdx i = none := by
        simp [nextIdx, h]
      have hdn : drainNextLabel Q res i = writeLabel Q res := by
        simp [drainNextLabel, writeLabel, hnext]
      have hstack := evals_drain_stack Q eIn eOut i res s T
      have hstack' : EvalsToInTime (ourStep Q eIn eOut)
          (cfgT Q (labDrain i res) s T)
          (some (cfgT Q (writeLabel Q res) { s with flag := true }
            (Function.update T (kAt Q i) []))) ((T (kAt Q i)).length + 1) := by
        simpa [hdn] using hstack
      have hcl : clearFrom Q i T = Function.update T (kAt Q i) [] :=
        clearFrom_last Q i T hlast
      have hcost : drainCost Q (m + 1) i hm T = (T (kAt Q i)).length + 1 := by
        simp only [drainCost]
        rw [dif_neg h]
      rw [hcost, hcl]
      exact hstack'

lemma sum_length_update_le (Q : FinTM2) (T : ∀ k : Ktot Q, List (Γtot Q k))
    (a : Ktot Q) :
    (∑ k : Ktot Q, (Function.update T a [] k).length) ≤
      ∑ k : Ktot Q, (T k).length := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = a
  · subst hk
    simp [Function.update]
  · simp [Function.update, hk]

lemma length_le_sum_length (Q : FinTM2) (T : ∀ k : Ktot Q, List (Γtot Q k))
    (a : Ktot Q) :
    (T a).length ≤ ∑ k : Ktot Q, (T k).length :=
  Finset.single_le_sum (f := fun k => (T k).length) (fun k _ => Nat.zero_le _)
    (Finset.mem_univ a)

lemma drainCost_le (Q : FinTM2) :
    ∀ (m : ℕ) (i : Fin (cardK Q)) (hm : i.val + m = cardK Q)
      (T : ∀ k : Ktot Q, List (Γtot Q k)),
      drainCost Q m i hm T ≤ (m + 1) * ((∑ k : Ktot Q, (T k).length) + 1) := by
  intro m
  induction m with
  | zero =>
    intro i hm T
    have := i.isLt
    omega
  | succ m ih =>
    intro i hm T
    by_cases h : i.val + 1 < cardK Q
    · let i1 : Fin (cardK Q) := ⟨i.val + 1, h⟩
      have hm1 : i1.val + m = cardK Q := by
        dsimp [i1]; omega
      have hc : drainCost Q (m + 1) i hm T =
          (T (kAt Q i)).length + 1 +
            drainCost Q m i1 hm1 (Function.update T (kAt Q i) []) := by
        simp only [drainCost]
        rw [dif_pos h]
      rw [hc]
      set S := ∑ k : Ktot Q, (T k).length with hS
      set A := (T (kAt Q i)).length with hA
      have hnext := ih i1 hm1 (Function.update T (kAt Q i) [])
      have hsum := sum_length_update_le Q T (kAt Q i)
      have hlen := length_le_sum_length Q T (kAt Q i)
      calc A + 1 +
            drainCost Q m i1 hm1 (Function.update T (kAt Q i) [])
          ≤ A + 1 +
              (m + 1) * ((∑ k : Ktot Q,
                (Function.update T (kAt Q i) [] k).length) + 1) :=
              Nat.add_le_add_left hnext _
        _ ≤ A + 1 + (m + 1) * (S + 1) := by
              exact Nat.add_le_add_left
                (Nat.mul_le_mul_left (m + 1) (Nat.add_le_add_right hsum 1)) _
        _ ≤ S + 1 + (m + 1) * (S + 1) := by
              exact Nat.add_le_add_right (Nat.add_le_add_right hlen 1) _
        _ = (m + 2) * (S + 1) := by ring
    · have hc : drainCost Q (m + 1) i hm T = (T (kAt Q i)).length + 1 := by
        simp only [drainCost]
        rw [dif_neg h]
      rw [hc]
      set S := ∑ k : Ktot Q, (T k).length with hS
      have hlen := length_le_sum_length Q T (kAt Q i)
      calc (T (kAt Q i)).length + 1 ≤ S + 1 := Nat.add_le_add_right hlen 1
        _ = 1 * (S + 1) := by rw [one_mul]
        _ ≤ (m + 2) * (S + 1) := Nat.mul_le_mul_right _ (by omega)

noncomputable def evals_drain (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (res : Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labDrain (zeroIdx Q) res) s T)
      (some (cfgT Q (writeLabel Q res) { s with flag := true } (fun _ => [])))
      (drainCost Q (cardK Q) (zeroIdx Q) (by simp [zeroIdx]) T) := by
  have hm : (zeroIdx Q).val + cardK Q = cardK Q := by simp [zeroIdx]
  have h := evals_drain_aux Q eIn eOut res (cardK Q) (zeroIdx Q) s T hm
  have hcl := clearFrom_zero Q T
  simpa [hcl] using h

noncomputable def evals_write (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (res : Bool) (s : St Q.σ) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (writeLabel Q res) s (fun _ => []))
      (some (writeCfg Q res (fun _ => []))) 1 := by
  cases res with
  | false =>
    have h := step_writeFalse Q eIn eOut s (fun _ => [])
    have h' : ourStep Q eIn eOut (cfgT Q (writeLabel Q false) s (fun _ => [])) =
        some (writeCfg Q false (fun _ => [])) := by
      simpa [writeLabel] using h
    exact evalsStep (ourStep Q eIn eOut) h'
  | true =>
    have h := step_writeTrue Q eIn eOut s (fun _ => [])
    have h' : ourStep Q eIn eOut (cfgT Q (writeLabel Q true) s (fun _ => [])) =
        some (writeCfg Q true (fun _ => [])) := by
      simpa [writeLabel] using h
    exact evalsStep (ourStep Q eIn eOut) h'

noncomputable def evals_drain_write (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (res : Bool) (s : St Q.σ)
    (T : ∀ k : Ktot Q, List (Γtot Q k)) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labDrain (zeroIdx Q) res) s T)
      (some (writeCfg Q res (fun _ => [])))
      (drainCost Q (cardK Q) (zeroIdx Q) (by simp [zeroIdx]) T + 1) :=
  evalsTrans (evals_drain Q eIn eOut res s T)
    (evals_write Q eIn eOut res { s with flag := true })

lemma flip_bind_some {σ : Type*} (f : σ → Option σ) (a : σ) :
    (flip Option.bind f) (some a) = f a := rfl

lemma step_iterate_succ {σ : Type*} (f : σ → Option σ) (n : ℕ) (a : σ) :
    (flip Option.bind f)^[n + 1] (some a) =
      (flip Option.bind f)^[n] (f a) := by
  rw [Function.iterate_succ_apply]
  rfl

lemma terminal_unique_iterate {σ : Type*} (f : σ → Option σ) :
    ∀ (m n : ℕ) (a b c : σ),
      (flip Option.bind f)^[m] (some a) = some b → f b = none →
      (flip Option.bind f)^[n] (some a) = some c → f c = none → b = c := by
  intro m
  induction m with
  | zero =>
    intro n a b c hm hb hn hc
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hm
    subst hm
    cases n with
    | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hn
      exact hn
    | succ n =>
      rw [step_iterate_succ, hb, iterate_none] at hn
      cases hn
  | succ m ih =>
    intro n a b c hm hb hn hc
    rw [step_iterate_succ] at hm
    cases hfa : f a with
    | none =>
      rw [hfa, iterate_none] at hm
      cases hm
    | some a1 =>
      rw [hfa] at hm
      cases n with
      | zero =>
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hn
        subst hn
        rw [hfa] at hc
        cases hc
      | succ n =>
        rw [step_iterate_succ, hfa] at hn
        exact ih n a1 b c hm hb hn hc

noncomputable def outGood (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool)
    (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ) : Bool := by
  classical
  exact if cfg.stk Q.k₁ = [eOut.invFun true] then true else false

lemma outGood_eq_true_iff (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool)
    (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ) :
    outGood Q eOut cfg = true ↔ cfg.stk Q.k₁ = [eOut.invFun true] := by
  classical
  unfold outGood
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro hb; cases hb
    · intro hh; exact absurd hh h

noncomputable def simBool (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool) :
    ℕ → TM2.Cfg Q.Γ Q.Λ Q.σ → Bool
  | 0, cfg =>
      match cfg.l with
      | none => outGood Q eOut cfg
      | some _ => false
  | k + 1, cfg =>
      match cfg.l with
      | none => outGood Q eOut cfg
      | some _ =>
          match TM2.step Q.m cfg with
          | none => false
          | some cfg' => simBool Q eOut k cfg'

lemma simBool_eq_true_iff (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool) (s : ℕ)
    (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ) :
    simBool Q eOut s cfg = true ↔
      ∃ t ≤ s, ∃ cH : TM2.Cfg Q.Γ Q.Λ Q.σ,
        (flip Option.bind (TM2.step Q.m))^[t] (some cfg) = some cH ∧
        cH.l = none ∧ cH.stk Q.k₁ = [eOut.invFun true] := by
  induction s generalizing cfg with
  | zero =>
    cases hcl : cfg.l with
    | none =>
      simp only [simBool, hcl]
      constructor
      · intro h
        refine ⟨0, le_rfl, cfg, rfl, hcl, (outGood_eq_true_iff Q eOut cfg).mp h⟩
      · rintro ⟨t, ht, cH, hit, hnone, hstk⟩
        have ht0 : t = 0 := Nat.le_zero.mp ht
        subst ht0
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hit
        subst hit
        exact (outGood_eq_true_iff Q eOut cfg).mpr hstk
    | some l =>
      simp only [simBool, hcl]
      constructor
      · intro h; cases h
      · rintro ⟨t, ht, cH, hit, hnone, hstk⟩
        have ht0 : t = 0 := Nat.le_zero.mp ht
        subst ht0
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hit
        subst hit
        rw [hcl] at hnone
        cases hnone
  | succ s ih =>
    cases hcl : cfg.l with
    | none =>
      simp only [simBool, hcl]
      constructor
      · intro h
        refine ⟨0, Nat.zero_le _, cfg, rfl, hcl, (outGood_eq_true_iff Q eOut cfg).mp h⟩
      · rintro ⟨t, ht, cH, hit, hnone, hstk⟩
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · simp only [Function.iterate_zero_apply, Option.some.injEq] at hit
          subst hit
          exact (outGood_eq_true_iff Q eOut cfg).mpr hstk
        · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
          have hf : TM2.step Q.m cfg = none := by
            rcases cfg with ⟨cl, cv, cS⟩
            simp only at hcl
            subst cl
            simp [TM2.step]
          rw [step_iterate_succ, hf, iterate_none] at hit
          cases hit
    | some l =>
      rcases cfg with ⟨cl, cv, cS⟩
      simp only at hcl
      subst cl
      let cfg1 : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m l) cv cS
      have hstep : TM2.step Q.m { l := some l, var := cv, stk := cS } = some cfg1 := by
        simp [TM2.step, cfg1]
      have hsim : simBool Q eOut (s + 1) { l := some l, var := cv, stk := cS } =
          simBool Q eOut s cfg1 := by
        simp [simBool, hstep]
      rw [hsim]
      constructor
      · intro h
        obtain ⟨t, ht, cH, hit, hnone, hstk⟩ := (ih cfg1).mp h
        refine ⟨t + 1, Nat.succ_le_succ ht, cH, ?_, hnone, hstk⟩
        rw [step_iterate_succ, hstep]
        exact hit
      · rintro ⟨t, ht, cH, hit, hnone, hstk⟩
        cases t with
        | zero =>
          simp only [Function.iterate_zero_apply, Option.some.injEq] at hit
          subst hit
          cases hnone
        | succ t =>
          rw [step_iterate_succ, hstep] at hit
          exact (ih cfg1).mpr ⟨t, Nat.le_of_succ_le_succ ht, cH, hit, hnone, hstk⟩

lemma simBool_eq_false_iff (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool) (s : ℕ)
    (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ) :
    simBool Q eOut s cfg = false ↔
      ¬ ∃ t ≤ s, ∃ cH : TM2.Cfg Q.Γ Q.Λ Q.σ,
        (flip Option.bind (TM2.step Q.m))^[t] (some cfg) = some cH ∧
        cH.l = none ∧ cH.stk Q.k₁ = [eOut.invFun true] := by
  constructor
  · intro hf h
    have ht := (simBool_eq_true_iff Q eOut s cfg).mpr h
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro h
    cases hb : simBool Q eOut s cfg with
    | false => rfl
    | true => exact absurd ((simBool_eq_true_iff Q eOut s cfg).mp hb) h

lemma step_sim_cons' (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l l' : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (b : Bool) (rest : List Bool) (hA : A AuxK.inp = b :: rest)
    (hvar : s.qvar = cv)
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = some l') :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) s (mix Q A cS)) =
      some (cfgT Q (labQ l') { s with qvar := c'.var, flag := true }
        (mix Q (Function.update A AuxK.inp rest) c'.stk)) := by
  have hs : ({ s with qvar := cv } : St Q.σ) = s := by cases s; simp [← hvar]
  have hcfg : cfgT Q (labQ l) s (mix Q A cS) =
      cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS) := by rw [hs]
  rw [hcfg]
  exact step_sim_cons Q eIn eOut l l' cv cS s A b rest hA c' hstep hcl'

lemma step_sim_empty' (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l l' : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (hA : A AuxK.inp = [])
    (hvar : s.qvar = cv)
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = some l') :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) s (mix Q A cS)) =
      some (cfgT Q (labDrain (zeroIdx Q) false)
        { s with qvar := c'.var, flag := false } (mix Q A c'.stk)) := by
  have hs : ({ s with qvar := cv } : St Q.σ) = s := by cases s; simp [← hvar]
  have hcfg : cfgT Q (labQ l) s (mix Q A cS) =
      cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS) := by rw [hs]
  rw [hcfg]
  exact step_sim_empty Q eIn eOut l l' cv cS s A hA c' hstep hcl'

lemma step_sim_halt' (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (l : Q.Λ) (cv : Q.σ)
    (cS : ∀ k : Q.K, List (Q.Γ k)) (s : St Q.σ) (A : AuxStk)
    (hvar : s.qvar = cv)
    (c' : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hstep : TM2.step Q.m ⟨some l, cv, cS⟩ = some c')
    (hcl' : c'.l = none) :
    ourStep Q eIn eOut
        (cfgT Q (labQ l) s (mix Q A cS)) =
      some (cfgT Q (labBase PhaseBase.check1)
        { s with qvar := c'.var } (mix Q A c'.stk)) := by
  have hs : ({ s with qvar := cv } : St Q.σ) = s := by cases s; simp [← hvar]
  have hcfg : cfgT Q (labQ l) s (mix Q A cS) =
      cfgT Q (labQ l) { s with qvar := cv } (mix Q A cS) := by rw [hs]
  rw [hcfg]
  exact step_sim_halt Q eIn eOut l cv cS s A c' hstep hcl'

def simStateAfter {Q : FinTM2} (s : St Q.σ) (ct : TM2.Cfg Q.Γ Q.Λ Q.σ) : ℕ → St Q.σ
  | 0 => s
  | _ + 1 => { s with qvar := ct.var, flag := true }

noncomputable def sim_nonhalt_aux (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) :
    ∀ (t : ℕ) (C : List Bool) (c ct : TM2.Cfg Q.Γ Q.Λ Q.σ) (l lt : Q.Λ)
      (s : St Q.σ) (A : AuxStk),
      c.l = some l → ct.l = some lt → s.qvar = c.var →
      A AuxK.inp = C → t ≤ C.length →
      (flip Option.bind (TM2.step Q.m))^[t] (some c) = some ct →
      EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labQ l) s (mix Q A c.stk))
        (some (cfgT Q (labQ lt) (simStateAfter s ct t)
          (mix Q (Function.update A AuxK.inp (C.drop t)) ct.stk)))
        t := by
  intro t
  induction t with
  | zero =>
    intro C c ct l lt s A hcl hct hvar hA ht hiter
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
    subst hiter
    have hllt : l = lt := Option.some.inj (hcl.symm.trans hct)
    subst hllt
    have hupd : Function.update A AuxK.inp C = A := by
      rw [← hA]
      exact Function.update_eq_self AuxK.inp A
    simpa [simStateAfter, List.drop_zero, hupd] using EvalsToInTime.refl (ourStep Q eIn eOut)
      (cfgT Q (labQ l) s (mix Q A c.stk))
  | succ t ih =>
    intro C c ct l lt s A hcl hct hvar hA ht hiter
    cases C with
    | nil => simp at ht
    | cons b Ctl =>
      have ht' : t ≤ Ctl.length := by simp at ht; omega
      rw [step_iterate_succ] at hiter
      rcases c with ⟨cl, cv, cS⟩
      simp only at hcl hvar
      subst cl
      let c1 : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m l) cv cS
      have hstep : TM2.step Q.m { l := some l, var := cv, stk := cS } = some c1 := by
        simp [TM2.step, c1]
      rw [hstep] at hiter
      cases hc1 : c1.l with
      | none =>
        exact False.elim (by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
            subst hiter
            rw [hc1] at hct
            cases hct
          · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
            have hf : TM2.step Q.m c1 = none := by
              rcases c1 with ⟨cl1, cv1, cS1⟩
              simp only at hc1
              subst cl1
              simp [TM2.step]
            rw [step_iterate_succ, hf, iterate_none] at hiter
            cases hiter)
      | some l1 =>
        have hstep1 := step_sim_cons' Q eIn eOut l l1 cv cS s A b Ctl hA hvar c1 hstep hc1
        have h1 : EvalsToInTime (ourStep Q eIn eOut)
            (cfgT Q (labQ l) s (mix Q A cS))
            (some (cfgT Q (labQ l1) { s with qvar := c1.var, flag := true }
              (mix Q (Function.update A AuxK.inp Ctl) c1.stk))) 1 :=
          evalsStep (ourStep Q eIn eOut) hstep1
        have hrec := ih Ctl c1 ct l1 lt
          ({ s with qvar := c1.var, flag := true })
          (Function.update A AuxK.inp Ctl) hc1 hct rfl
          (by simp) ht' hiter
        have hsimvar : simStateAfter ({ s with qvar := c1.var, flag := true } : St Q.σ)
              ct t = simStateAfter s ct (t + 1) := by
          cases t with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
            subst hiter
            simp [simStateAfter]
          | succ t' => simp [simStateAfter]
        have hupd : Function.update (Function.update A AuxK.inp Ctl) AuxK.inp
              (Ctl.drop t) = Function.update A AuxK.inp (Ctl.drop t) :=
          update_update_same A AuxK.inp Ctl (Ctl.drop t)
        have hdrop : (b :: Ctl).drop (t + 1) = Ctl.drop t := by simp
        have htot := evalsTrans h1 hrec
        simpa [hupd, hdrop, hsimvar, Nat.add_comm] using htot

def simHaltState {Q : FinTM2} (s : St Q.σ) (ct : TM2.Cfg Q.Γ Q.Λ Q.σ) : ℕ → St Q.σ
  | 0 => { s with qvar := ct.var }
  | _ + 1 => { s with qvar := ct.var, flag := true }

lemma simHaltState_shift {Q : FinTM2} (s : St Q.σ) (cv : Q.σ)
    (ct : TM2.Cfg Q.Γ Q.Λ Q.σ) (n : ℕ) :
    simHaltState ({ s with qvar := cv, flag := true } : St Q.σ) ct n =
      simHaltState s ct (n + 1) := by
  cases n <;> rfl

noncomputable def sim_to_halt_aux (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) :
    ∀ (n : ℕ) (C : List Bool) (c ct : TM2.Cfg Q.Γ Q.Λ Q.σ) (l : Q.Λ)
      (s : St Q.σ) (A : AuxStk),
      c.l = some l → ct.l = none → s.qvar = c.var →
      A AuxK.inp = C → n ≤ C.length →
      (flip Option.bind (TM2.step Q.m))^[n + 1] (some c) = some ct →
      EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labQ l) s (mix Q A c.stk))
        (some (cfgT Q (labBase PhaseBase.check1) (simHaltState s ct n)
          (mix Q (Function.update A AuxK.inp (C.drop n)) ct.stk)))
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro C c ct l s A hcl hct hvar hA htle hiter
    rw [step_iterate_succ] at hiter
    rcases c with ⟨cl, cv, cS⟩
    simp only at hcl hvar
    subst cl
    let c1 : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m l) cv cS
    have hstep : TM2.step Q.m { l := some l, var := cv, stk := cS } = some c1 := by
      simp [TM2.step, c1]
    rw [hstep] at hiter
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
    subst hiter
    have hstep1 := step_sim_halt' Q eIn eOut l cv cS s A hvar c1 hstep hct
    have hupd : Function.update A AuxK.inp C = A := by
      rw [← hA]
      exact Function.update_eq_self AuxK.inp A
    have hst : simHaltState s c1 0 = { s with qvar := c1.var } := rfl
    have hres : EvalsToInTime (ourStep Q eIn eOut)
        (cfgT Q (labQ l) s (mix Q A cS))
        (some (cfgT Q (labBase PhaseBase.check1) { s with qvar := c1.var }
          (mix Q A c1.stk))) 1 :=
      evalsStep (ourStep Q eIn eOut) hstep1
    simpa [hst, List.drop_zero, hupd] using hres
  | succ n ih =>
    intro C c ct l s A hcl hct hvar hA htle hiter
    cases C with
    | nil => simp at htle
    | cons b Ctl =>
      have htle' : n ≤ Ctl.length := by simp at htle; omega
      rw [step_iterate_succ] at hiter
      rcases c with ⟨cl, cv, cS⟩
      simp only at hcl hvar
      subst cl
      let c1 : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m l) cv cS
      have hstep : TM2.step Q.m { l := some l, var := cv, stk := cS } = some c1 := by
        simp [TM2.step, c1]
      rw [hstep] at hiter
      cases hc1 : c1.l with
      | none =>
        exact False.elim (by
          have hf : TM2.step Q.m c1 = none := by
            rcases c1 with ⟨cl1, cv1, cS1⟩
            simp only at hc1
            subst cl1
            simp [TM2.step]
          rw [step_iterate_succ, hf, iterate_none] at hiter
          cases hiter)
      | some l1 =>
        have hstep1 := step_sim_cons' Q eIn eOut l l1 cv cS s A b Ctl hA hvar c1 hstep hc1
        have h1 : EvalsToInTime (ourStep Q eIn eOut)
            (cfgT Q (labQ l) s (mix Q A cS))
            (some (cfgT Q (labQ l1) { s with qvar := c1.var, flag := true }
              (mix Q (Function.update A AuxK.inp Ctl) c1.stk))) 1 :=
          evalsStep (ourStep Q eIn eOut) hstep1
        have hrec := ih Ctl c1 ct l1
          ({ s with qvar := c1.var, flag := true })
          (Function.update A AuxK.inp Ctl) hc1 hct rfl
          (by simp) htle' hiter
        have hshift := simHaltState_shift s c1.var ct n
        have hupd : Function.update (Function.update A AuxK.inp Ctl) AuxK.inp
              (Ctl.drop n) = Function.update A AuxK.inp (Ctl.drop n) :=
          update_update_same A AuxK.inp Ctl (Ctl.drop n)
        have hdrop : (b :: Ctl).drop (n + 1) = Ctl.drop n := by simp
        have htot := evalsTrans h1 hrec
        simpa [hupd, hdrop, hshift, Nat.add_comm] using htot

lemma initList_l (Q : FinTM2) (L : List (Q.Γ Q.k₀)) :
    (initList Q L).l = some Q.main := rfl

lemma initList_var (Q : FinTM2) (L : List (Q.Γ Q.k₀)) :
    (initList Q L).var = Q.initialState := rfl

lemma initList_stk (Q : FinTM2) (L : List (Q.Γ Q.k₀)) :
    (initList Q L).stk = Function.update (fun _ => []) Q.k₀ L := by
  funext k
  by_cases hk : k = Q.k₀
  · subst hk
    simp [initList, Function.update]
  · simp [initList, Function.update, hk]

lemma bitEncode_pair (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

noncomputable def evals_parse (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (x w : List Bool) :
    EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w) [] []
          (Function.update (fun _ => []) Q.k₀
            (List.map eIn.invFun (bitEncode x))))))
      (9 * x.length + 2) := by
  have hinit := initList_verify Q eIn eOut (bitEncode (x, w))
  rw [bitEncode_pair] at hinit
  have h1 := evals_delim Q eIn eOut (bitEncode x) (bitEncode w)
    (initSt Q.σ Q.initialState) [] (fun _ => [])
  have h1' : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.pDelimTag) (initSt Q.σ Q.initialState)
        (Tof Q (delimit (bitEncode x) ++ bitEncode w) [] [] (fun _ => [])))
      (some (cfgT Q (labBase PhaseBase.rZero) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w) ((bitEncode x).reverse) [] (fun _ => []))))
      (2 * (bitEncode x).length + 1) := by
    simpa [initSt] using h1
  have h1'' : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.pDelimTag) (initSt Q.σ Q.initialState)
        (Tof Q (delimit (bitEncode x) ++ bitEncode w) [] [] (fun _ => [])))
      (some (cfgT Q (labBase PhaseBase.rZero) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w)
          (((x.reverse).map fun b => [false, b, true]).flatten) [] (fun _ => []))))
      (2 * (bitEncode x).length + 1) := by
    simpa [bitEncode_rev_triples] using h1'
  have h2 := evals_parseRev Q eIn eOut ((bitEncode x).reverse) (bitEncode w)
    (initSt Q.σ Q.initialState) (fun _ => [])
  have hmaprev : (List.map (fun b => [false, b, true]) x).reverse.flatten =
      (bitEncode x).reverse := by
    rw [← List.map_reverse]
    exact (bitEncode_rev_triples x).symm
  have h2' : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.rZero) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w)
          (((x.reverse).map fun b => [false, b, true]).flatten) [] (fun _ => [])))
      (some (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w) [] []
          (Function.update (fun _ => []) Q.k₀
            (List.map eIn.invFun (bitEncode x))))))
      ((bitEncode x).length + 1) := by
    simpa [hmaprev, initSt, List.reverse_reverse, List.append_nil,
      List.length_reverse] using h2
  have htot := evalsTrans h1'' h2'
  have hfin : EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (Tof Q (bitEncode w) [] []
          (Function.update (fun _ => []) Q.k₀
            (List.map eIn.invFun (bitEncode x))))))
      (2 * (bitEncode x).length + 1 + ((bitEncode x).length + 1)) := by
    simpa [bitEncode_pair, hinit] using htot
  exact evalsMono hfin (by simp [length_bitEncode]; omega)

noncomputable def c0 (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (x : List Bool) :
    TM2.Cfg Q.Γ Q.Λ Q.σ :=
  initList Q (List.map eIn.invFun (bitEncode x))

lemma c0_l (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (x : List Bool) :
    (c0 Q eIn x).l = some Q.main := rfl

lemma c0_var (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (x : List Bool) :
    (c0 Q eIn x).var = Q.initialState := rfl

lemma c0_stk (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (x : List Bool) :
    (c0 Q eIn x).stk = Function.update (fun _ => []) Q.k₀
      (List.map eIn.invFun (bitEncode x)) :=
  initList_stk Q _

noncomputable def Rfun (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (p : List Bool × List Bool) : Bool :=
  simBool Q eOut ((bitEncode p.2).length + 1) (c0 Q eIn p.1)

lemma haltList_l (Q : FinTM2) (L : List (Q.Γ Q.k₁)) :
    (haltList Q L).l = none := rfl

lemma haltList_var (Q : FinTM2) (L : List (Q.Γ Q.k₁)) :
    (haltList Q L).var = Q.initialState := rfl

lemma haltList_stk_self (Q : FinTM2) (L : List (Q.Γ Q.k₁)) :
    (haltList Q L).stk Q.k₁ = L := by
  simp [haltList]

lemma haltList_stk_ne (Q : FinTM2) (L : List (Q.Γ Q.k₁)) {k : Q.K} (hk : k ≠ Q.k₁) :
    (haltList Q L).stk k = [] := by
  simp [haltList, hk]

noncomputable def check_true (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ) (A : AuxStk)
    (S : ∀ k : Q.K, List (Q.Γ k))
    (hS : S Q.k₁ = [eOut.invFun true]) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.check1) s (mix Q A S))
      (some (cfgT Q (labDrain (zeroIdx Q) true) { s with bit := true, flag := true }
        (mix Q A (Function.update S Q.k₁ []))))
      2 := by
  have heout : eOut (eOut.invFun true) = true := by
    change eOut (eOut.symm true) = true
    exact eOut.apply_symm_apply true
  have hT : mix Q A S (Sum.inr Q.k₁) = eOut.invFun true :: [] := by
    simpa using (mix_inr Q A S Q.k₁ ▸ hS)
  have hstep1 := step_check1_cons Q eIn eOut s (mix Q A S)
    (eOut.invFun true) [] hT
  have h1e : ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.check1) s (mix Q A S)) =
      some (cfgT Q (labBase PhaseBase.check2) { s with bit := true }
        (mix Q A (Function.update S Q.k₁ []))) := by
    simpa [heout, mix_update_Q] using hstep1
  have h1 : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.check1) s (mix Q A S))
      (some (cfgT Q (labBase PhaseBase.check2) { s with bit := true }
        (mix Q A (Function.update S Q.k₁ [])))) 1 :=
    evalsStep (ourStep Q eIn eOut) h1e
  have hT2 : mix Q A (Function.update S Q.k₁ []) (Sum.inr Q.k₁) = [] := by
    rw [mix_inr, Function.update_self]
  have hstep2 := step_check2_none Q eIn eOut { s with bit := true }
    (mix Q A (Function.update S Q.k₁ [])) hT2
  have h2 : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.check2) { s with bit := true }
        (mix Q A (Function.update S Q.k₁ [])))
      (some (cfgT Q (labDrain (zeroIdx Q) true) { s with bit := true, flag := true }
        (mix Q A (Function.update S Q.k₁ [])))) 1 :=
    evalsStep (ourStep Q eIn eOut) hstep2
  exact evalsTrans h1 h2

noncomputable def check_false (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (s : St Q.σ) (A : AuxStk)
    (S : ∀ k : Q.K, List (Q.Γ k))
    (hS : S Q.k₁ = [eOut.invFun false]) :
    EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labBase PhaseBase.check1) s (mix Q A S))
      (some (cfgT Q (labDrain (zeroIdx Q) false) { s with bit := false }
        (mix Q A (Function.update S Q.k₁ []))))
      1 := by
  have heout : eOut (eOut.invFun false) = false := by
    change eOut (eOut.symm false) = false
    exact eOut.apply_symm_apply false
  have hT : mix Q A S (Sum.inr Q.k₁) = eOut.invFun false :: [] := by
    simpa using (mix_inr Q A S Q.k₁ ▸ hS)
  have hstep := step_check1_cons Q eIn eOut s (mix Q A S)
    (eOut.invFun false) [] hT
  have h1e : ourStep Q eIn eOut (cfgT Q (labBase PhaseBase.check1) s (mix Q A S)) =
      some (cfgT Q (labDrain (zeroIdx Q) false) { s with bit := false }
        (mix Q A (Function.update S Q.k₁ []))) := by
    simpa [heout, mix_update_Q] using hstep
  exact evalsStep (ourStep Q eIn eOut) h1e

noncomputable def evals_parse_sim (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (x w : List Bool) :
    EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (mix Q (auxOf (bitEncode w) [] []) (c0 Q eIn x).stk)))
      (9 * x.length + 2) := by
  have h := evals_parse Q eIn eOut x w
  simpa [c0_stk, Tof] using h

noncomputable def path_to_drain_true (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (x w : List Bool) (t : ℕ)
    (htpos : 1 ≤ t) (htle : t ≤ (bitEncode w).length + 1)
    (cH : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hiter : (flip Option.bind (TM2.step Q.m))^[t] (some (c0 Q eIn x)) = some cH)
    (hHnone : cH.l = none) (hHout : cH.stk Q.k₁ = [eOut.invFun true]) :
    EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labDrain (zeroIdx Q) true)
        { simHaltState (initSt Q.σ Q.initialState) cH (t - 1) with
          bit := true, flag := true }
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop (t - 1))) (Function.update cH.stk Q.k₁ []))))
      (9 * x.length + 2 + t + 2) := by
  have hparse := evals_parse_sim Q eIn eOut x w
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel htpos
  have hle' : t - 1 ≤ (bitEncode w).length := by omega
  have hiter' : (flip Option.bind (TM2.step Q.m))^[t - 1 + 1] (some (c0 Q eIn x)) =
      some cH := by
    rw [ht_eq]; exact hiter
  have hsim := sim_to_halt_aux Q eIn eOut (t - 1) (bitEncode w)
    (c0 Q eIn x) cH Q.main (initSt Q.σ Q.initialState)
    (auxOf (bitEncode w) [] []) (c0_l Q eIn x) hHnone rfl rfl hle' hiter'
  have hsim' : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (mix Q (auxOf (bitEncode w) [] []) (c0 Q eIn x).stk))
      (some (cfgT Q (labBase PhaseBase.check1)
        (simHaltState (initSt Q.σ Q.initialState) cH (t - 1))
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop (t - 1))) cH.stk))) t := by
    simpa [ht_eq] using hsim
  have hcheck := check_true Q eIn eOut
    (simHaltState (initSt Q.σ Q.initialState) cH (t - 1))
    (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop (t - 1))) cH.stk hHout
  have htot := evalsTrans hparse (evalsTrans hsim' hcheck)
  simpa [Nat.add_assoc] using htot

noncomputable def path_to_drain_false_halt (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (x w : List Bool) (t : ℕ)
    (htpos : 1 ≤ t) (htle : t ≤ (bitEncode w).length + 1)
    (cH : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (hiter : (flip Option.bind (TM2.step Q.m))^[t] (some (c0 Q eIn x)) = some cH)
    (hHnone : cH.l = none) (hHout : cH.stk Q.k₁ = [eOut.invFun false]) :
    EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labDrain (zeroIdx Q) false)
        { simHaltState (initSt Q.σ Q.initialState) cH (t - 1) with bit := false }
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop (t - 1))) (Function.update cH.stk Q.k₁ []))))
      (9 * x.length + 2 + t + 1) := by
  have hparse := evals_parse_sim Q eIn eOut x w
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel htpos
  have hle' : t - 1 ≤ (bitEncode w).length := by omega
  have hiter' : (flip Option.bind (TM2.step Q.m))^[t - 1 + 1] (some (c0 Q eIn x)) =
      some cH := by
    rw [ht_eq]; exact hiter
  have hsim := sim_to_halt_aux Q eIn eOut (t - 1) (bitEncode w)
    (c0 Q eIn x) cH Q.main (initSt Q.σ Q.initialState)
    (auxOf (bitEncode w) [] []) (c0_l Q eIn x) hHnone rfl rfl hle' hiter'
  have hsim' : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labQ Q.main) (initSt Q.σ Q.initialState)
        (mix Q (auxOf (bitEncode w) [] []) (c0 Q eIn x).stk))
      (some (cfgT Q (labBase PhaseBase.check1)
        (simHaltState (initSt Q.σ Q.initialState) cH (t - 1))
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop (t - 1))) cH.stk))) t := by
    simpa [ht_eq] using hsim
  have hcheck := check_false Q eIn eOut
    (simHaltState (initSt Q.σ Q.initialState) cH (t - 1))
    (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop (t - 1))) cH.stk hHout
  have htot := evalsTrans hparse (evalsTrans hsim' hcheck)
  simpa [Nat.add_assoc] using htot

lemma simStateAfter_qvar_of_iter {Q : FinTM2} (s : St Q.σ)
    (c0 cm : TM2.Cfg Q.Γ Q.Λ Q.σ) (m : ℕ)
    (hvar : s.qvar = c0.var)
    (hiter : (flip Option.bind (TM2.step Q.m))^[m] (some c0) = some cm) :
    (simStateAfter s cm m).qvar = cm.var := by
  cases m with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
    simp only [simStateAfter]
    rw [← hiter]
    exact hvar
  | succ k => simp [simStateAfter]

noncomputable def path_to_drain_false_nohalt (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool)
    (eOut : Q.Γ Q.k₁ ≃ Bool) (x w : List Bool)
    (cm cn : TM2.Cfg Q.Γ Q.Λ Q.σ) (lm ln : Q.Λ)
    (hiter : (flip Option.bind (TM2.step Q.m))^[((bitEncode w).length)]
      (some (c0 Q eIn x)) = some cm)
    (hcm : cm.l = some lm)
    (hstep : TM2.step Q.m cm = some cn)
    (hcn : cn.l = some ln) :
    EvalsToInTime (ourStep Q eIn eOut)
      (initList (verifyTM Q eIn eOut) (bitEncode (x, w)))
      (some (cfgT Q (labDrain (zeroIdx Q) false)
        { simStateAfter (initSt Q.σ Q.initialState) cm ((bitEncode w).length) with
          qvar := cn.var, flag := false }
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop ((bitEncode w).length))) cn.stk)))
      (9 * x.length + 2 + ((bitEncode w).length + 1)) := by
  have hparse := evals_parse_sim Q eIn eOut x w
  have hsim := sim_nonhalt_aux Q eIn eOut ((bitEncode w).length) (bitEncode w)
    (c0 Q eIn x) cm Q.main lm (initSt Q.σ Q.initialState)
    (auxOf (bitEncode w) [] []) (c0_l Q eIn x) hcm rfl rfl (le_refl _) hiter
  have hqvar := simStateAfter_qvar_of_iter (initSt Q.σ Q.initialState)
    (c0 Q eIn x) cm ((bitEncode w).length) rfl hiter
  have hA_m : (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop ((bitEncode w).length))) AuxK.inp = [] := by
    simp
  have hstep_cfg : TM2.step Q.m
      { l := some lm, var := cm.var, stk := cm.stk } = some cn := by
    cases cm with
    | mk cml cmv cmS =>
      simp only at hcm
      subst cml
      exact hstep
  have hstepE := step_sim_empty' Q eIn eOut lm ln cm.var cm.stk
    (simStateAfter (initSt Q.σ Q.initialState) cm ((bitEncode w).length))
    (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop ((bitEncode w).length))) hA_m hqvar cn hstep_cfg hcn
  have hstepEv : EvalsToInTime (ourStep Q eIn eOut)
      (cfgT Q (labQ lm) (simStateAfter (initSt Q.σ Q.initialState) cm ((bitEncode w).length))
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop ((bitEncode w).length))) cm.stk))
      (some (cfgT Q (labDrain (zeroIdx Q) false)
        { simStateAfter (initSt Q.σ Q.initialState) cm ((bitEncode w).length) with
          qvar := cn.var, flag := false }
        (mix Q (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
          ((bitEncode w).drop ((bitEncode w).length))) cn.stk))) 1 :=
    evalsStep (ourStep Q eIn eOut) hstepE
  have htot := evalsTrans hparse (evalsTrans hsim hstepEv)
  simpa [Nat.add_assoc] using htot

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma boolToEncoding_encode (b : Bool) :
    (BitstringEncoding.toEncoding (α := Bool)).encode b = [b] := rfl

lemma listToEncoding_encode (x : List Bool) :
    (BitstringEncoding.toEncoding (α := List Bool)).encode x = bitEncode x := rfl

lemma refl_invFun_eq : (Equiv.refl Bool).invFun = id := rfl

lemma refl_symm_fun : ((Equiv.refl Bool).symm : Bool → Bool) = id := rfl

lemma prodToEncoding_encode (x w : List Bool) :
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w) = bitEncode (x, w) := rfl

lemma outputs_hiter (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x : List Bool) :
    (flip Option.bind (TM2.step c.tm.m))^[(c.outputsFun x).steps]
      (some (c0 c.tm c.inputAlphabet x)) =
      some (haltList c.tm [c.outputAlphabet.invFun (L x)]) := by
  have h := (c.outputsFun x).evals_in_steps
  simp only [listToEncoding_encode, boolToEncoding_encode, List.map_cons,
    List.map_nil] at h
  have hmap : Option.map (haltList c.tm) (some [c.outputAlphabet.invFun (L x)]) =
      some (haltList c.tm [c.outputAlphabet.invFun (L x)]) := rfl
  rw [hmap] at h
  simpa [c0, FinTM2.Cfg] using h

lemma outputs_steps_le (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x : List Bool) :
    (c.outputsFun x).steps ≤ c.time (bitEncode x).length := by
  have h := (c.outputsFun x).steps_le_m
  simpa [bitEncode] using h

lemma step_eq_none_of_l_none {Q : FinTM2} {cfg : TM2.Cfg Q.Γ Q.Λ Q.σ}
    (h : cfg.l = none) : TM2.step Q.m cfg = none := by
  cases cfg with
  | mk l v S =>
    simp only at h
    subst l
    rfl

lemma Rfun_replicate_true (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x : List Bool) (hL : L x = true) :
    Rfun c.tm c.inputAlphabet c.outputAlphabet
      (x, List.replicate (c.time (bitEncode x).length) false) = true := by
  unfold Rfun
  dsimp only
  apply (simBool_eq_true_iff c.tm c.outputAlphabet _ _).mpr
  refine ⟨(c.outputsFun x).steps, ?_,
    haltList c.tm [c.outputAlphabet.invFun true], ?_,
    haltList_l c.tm _, haltList_stk_self c.tm _⟩
  · have hle := outputs_steps_le L c x
    have hblen : (bitEncode (List.replicate (c.time (bitEncode x).length) false)).length =
        3 * c.time (bitEncode x).length := by
      rw [length_bitEncode, List.length_replicate]
    omega
  · have hiter := outputs_hiter L c x
    have houtEq : haltList c.tm [c.outputAlphabet.invFun (L x)] =
        haltList c.tm [c.outputAlphabet.invFun true] := by
      rw [hL]
    exact hiter.trans (congrArg some houtEq)

lemma L_true_of_Rfun_true (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x w : List Bool)
    (hR : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) = true) :
    L x = true := by
  unfold Rfun at hR
  obtain ⟨t, htle, cH, hiter, hnone, hstk⟩ :=
    (simBool_eq_true_iff c.tm c.outputAlphabet ((bitEncode w).length + 1)
      (c0 c.tm c.inputAlphabet x)).mp hR
  have hout := outputs_hiter L c x
  have hstepH : TM2.step c.tm.m cH = none := step_eq_none_of_l_none hnone
  have hstepOut : TM2.step c.tm.m (haltList c.tm [c.outputAlphabet.invFun (L x)]) = none :=
    step_eq_none_of_l_none (haltList_l c.tm _)
  have heq := terminal_unique_iterate (TM2.step c.tm.m)
    (c.outputsFun x).steps t (c0 c.tm c.inputAlphabet x)
    (haltList c.tm [c.outputAlphabet.invFun (L x)]) cH hout hstepOut hiter hstepH
  have hstk1 : (haltList c.tm [c.outputAlphabet.invFun (L x)]).stk c.tm.k₁ =
      [c.outputAlphabet.invFun (L x)] := haltList_stk_self c.tm _
  have h1 : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun (L x)] := by
    rw [← heq]
    exact hstk1
  have hlist : [c.outputAlphabet.invFun (L x)] =
      [c.outputAlphabet.invFun true] := h1.symm.trans hstk
  have hval : c.outputAlphabet.invFun (L x) = c.outputAlphabet.invFun true := by
    simpa using hlist
  have hcongr := congrArg (fun z => c.outputAlphabet z) hval
  simpa [Equiv.invFun] using hcongr

lemma auxOf_update_inp (inp tmp out inp' : List Bool) :
    Function.update (auxOf inp tmp out) AuxK.inp inp' = auxOf inp' tmp out := by
  funext a
  cases a <;> simp [auxOf, Function.update]

lemma auxOf_update_tmp (inp tmp out tmp' : List Bool) :
    Function.update (auxOf inp tmp out) AuxK.tmp tmp' = auxOf inp tmp' out := by
  funext a
  cases a <;> simp [auxOf, Function.update]

lemma auxOf_update_out (inp tmp out out' : List Bool) :
    Function.update (auxOf inp tmp out) AuxK.out out' = auxOf inp tmp out' := by
  funext a
  cases a <;> simp [auxOf, Function.update]

lemma sum_length_auxOf (inp tmp out : List Bool) :
    (∑ a : AuxK, (auxOf inp tmp out a).length) =
      inp.length + tmp.length + out.length := by
  have huniv : (Finset.univ : Finset AuxK) = {AuxK.inp, AuxK.tmp, AuxK.out} := by
    apply Finset.ext
    intro x
    cases x <;> simp
  rw [huniv]
  simp [auxOf]
  omega

lemma sum_length_mix (Q : FinTM2) (A : AuxStk) (S : ∀ k : Q.K, List (Q.Γ k)) :
    (∑ k : Ktot Q, (mix Q A S k).length) =
      (∑ a : AuxK, (A a).length) + (∑ k : Q.K, (S k).length) := by
  simp [mix]

lemma sum_length_single (Q : FinTM2) (a : Q.K) (L : List (Q.Γ a)) :
    (∑ k : Q.K, (Function.update (fun _ => []) a L k).length) = L.length := by
  rw [Finset.sum_eq_single a]
  · simp [Function.update]
  · intro k _ hk
    simp [Function.update, hk]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma totalQ_initList (Q : FinTM2) (L : List (Q.Γ Q.k₀)) :
    (∑ k : Q.K, ((initList Q L).stk k).length) = L.length := by
  rw [initList_stk]
  exact sum_length_single Q Q.k₀ L

lemma sumK_update_cons (Q : FinTM2) (S : ∀ k : Q.K, List (Q.Γ k))
    (a : Q.K) (x : Q.Γ a) :
    (∑ k : Q.K, (Function.update S a (x :: S a) k).length) ≤
      (∑ k : Q.K, (S k).length) + 1 := by
  calc (∑ k : Q.K, (Function.update S a (x :: S a) k).length)
      ≤ ∑ k : Q.K, ((S k).length + if k = a then 1 else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k = a
        · subst hk
          simp [Function.update]
        · simp [Function.update, hk]
    _ = (∑ k : Q.K, (S k).length) + 1 := by
        rw [Finset.sum_add_distrib]
        simp

lemma sumK_update_le (Q : FinTM2) (S : ∀ k : Q.K, List (Q.Γ k))
    (a : Q.K) (L : List (Q.Γ a)) (hL : L.length ≤ (S a).length) :
    (∑ k : Q.K, (Function.update S a L k).length) ≤
      (∑ k : Q.K, (S k).length) := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = a
  · subst hk
    simp [Function.update]
    exact hL
  · simp [Function.update, hk]

def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

noncomputable def pushBound (Q : FinTM2) : ℕ :=
  ∑ l : Q.Λ, pushCount (Q.m l)

lemma pushCount_le_bound (Q : FinTM2) (l : Q.Λ) :
    pushCount (Q.m l) ≤ pushBound Q :=
  Finset.single_le_sum (f := fun l => pushCount (Q.m l)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ l)

lemma sum_stepAux_le (Q : FinTM2) (q : TM2.Stmt Q.Γ Q.Λ Q.σ)
    (v : Q.σ) (S : ∀ k : Q.K, List (Q.Γ k)) :
    (∑ k : Q.K, ((TM2.stepAux q v S).stk k).length) ≤
      (∑ k : Q.K, (S k).length) + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := sumK_update_cons Q S k (f v)
    calc (∑ j : Q.K, ((TM2.stepAux q v
            (Function.update S k (f v :: S k))).stk j).length)
        ≤ (∑ j : Q.K, (Function.update S k (f v :: S k) j).length) + pushCount q := h1
      _ ≤ ((∑ j : Q.K, (S j).length) + 1) + pushCount q :=
          Nat.add_le_add_right h2 _
      _ = (∑ j : Q.K, (S j).length) + (pushCount q + 1) := by omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := sumK_update_le Q S k (S k).tail (by simp)
    calc (∑ j : Q.K, ((TM2.stepAux q (f v (S k).head?)
            (Function.update S k (S k).tail)).stk j).length)
        ≤ (∑ j : Q.K, (Function.update S k (S k).tail j).length) + pushCount q := h1
      _ ≤ (∑ j : Q.K, (S j).length) + pushCount q :=
          Nat.add_le_add_right h2 _
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases h : f v
    · simp only [h, cond_false]
      have h1 := ih₂ v S
      exact le_trans h1 (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    · simp only [h, cond_true]
      have h1 := ih₁ v S
      exact le_trans h1 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

lemma totalQ_step_le (Q : FinTM2) {cfg cfg' : TM2.Cfg Q.Γ Q.Λ Q.σ}
    (h : TM2.step Q.m cfg = some cfg') :
    (∑ k : Q.K, (cfg'.stk k).length) ≤
      (∑ k : Q.K, (cfg.stk k).length) + pushBound Q := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    rw [← h]
    exact le_trans (sum_stepAux_le Q (Q.m l) v S)
      (Nat.add_le_add_left (pushCount_le_bound Q l) _)

lemma totalQ_iter_le (Q : FinTM2) (t : ℕ) :
    ∀ (cfg ct : TM2.Cfg Q.Γ Q.Λ Q.σ),
      (flip Option.bind (TM2.step Q.m))^[t] (some cfg) = some ct →
      (∑ k : Q.K, (ct.stk k).length) ≤
        (∑ k : Q.K, (cfg.stk k).length) + t * pushBound Q := by
  induction t with
  | zero =>
    intro cfg ct h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    intro cfg ct h
    rw [step_iterate_succ] at h
    cases hstep : TM2.step Q.m cfg with
    | none =>
      rw [hstep, iterate_none] at h
      cases h
    | some cfg1 =>
      rw [hstep] at h
      have hrec := ih cfg1 ct h
      have hstepb := totalQ_step_le Q hstep
      calc (∑ k : Q.K, (ct.stk k).length)
          ≤ (∑ k : Q.K, (cfg1.stk k).length) + t * pushBound Q := hrec
        _ ≤ ((∑ k : Q.K, (cfg.stk k).length) + pushBound Q) + t * pushBound Q :=
              Nat.add_le_add_right hstepb _
        _ = (∑ k : Q.K, (cfg.stk k).length) + (t + 1) * pushBound Q := by ring

lemma sumQ_haltList_update (Q : FinTM2) (a : Q.Γ Q.k₁) :
    (∑ k : Q.K, (Function.update (haltList Q [a]).stk Q.k₁ [] k).length) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = Q.k₁
  · subst hk
    simp [Function.update]
  · have hstk : (haltList Q [a]).stk k = [] := haltList_stk_ne Q [a] hk
    simp [Function.update, hk, hstk]

lemma totalQ_c0 (Q : FinTM2) (eIn : Q.Γ Q.k₀ ≃ Bool) (x : List Bool) :
    (∑ k : Q.K, ((c0 Q eIn x).stk k).length) = 3 * x.length := by
  rw [c0, totalQ_initList, List.length_map, length_bitEncode]

noncomputable def chooseSimTrue (Q : FinTM2) (eOut : Q.Γ Q.k₁ ≃ Bool)
    (s : ℕ) (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (h : simBool Q eOut s cfg = true) :
    { p : ℕ × TM2.Cfg Q.Γ Q.Λ Q.σ //
      p.1 ≤ s ∧
      (flip Option.bind (TM2.step Q.m))^[p.1] (some cfg) = some p.2 ∧
      p.2.l = none ∧ p.2.stk Q.k₁ = [eOut.invFun true] } := by
  classical
  have hEx := (simBool_eq_true_iff Q eOut s cfg).mp h
  let t := Classical.choose hEx
  have ht := Classical.choose_spec hEx
  let cH := Classical.choose ht.2
  have hcH := Classical.choose_spec ht.2
  exact ⟨(t, cH), ht.1, hcH.1, hcH.2.1, hcH.2.2⟩

noncomputable def chooseAnyHalt (Q : FinTM2) (s : ℕ)
    (cfg : TM2.Cfg Q.Γ Q.Λ Q.σ)
    (h : ∃ t ≤ s, ∃ cH : TM2.Cfg Q.Γ Q.Λ Q.σ,
      (flip Option.bind (TM2.step Q.m))^[t] (some cfg) = some cH ∧ cH.l = none) :
    { p : ℕ × TM2.Cfg Q.Γ Q.Λ Q.σ //
      p.1 ≤ s ∧
      (flip Option.bind (TM2.step Q.m))^[p.1] (some cfg) = some p.2 ∧
      p.2.l = none } := by
  classical
  let t := Classical.choose h
  have ht := Classical.choose_spec h
  let cH := Classical.choose ht.2
  have hcH := Classical.choose_spec ht.2
  exact ⟨(t, cH), ht.1, hcH.1, hcH.2⟩

lemma exists_iterate_nonhalt (Q : FinTM2)
    (cfg0 : TM2.Cfg Q.Γ Q.Λ Q.σ) (h0 : cfg0.l ≠ none) :
    ∀ m : ℕ,
      (¬ ∃ t ≤ m, ∃ cH : TM2.Cfg Q.Γ Q.Λ Q.σ,
        (flip Option.bind (TM2.step Q.m))^[t] (some cfg0) = some cH ∧ cH.l = none) →
      ∃ cm : TM2.Cfg Q.Γ Q.Λ Q.σ,
        (flip Option.bind (TM2.step Q.m))^[m] (some cfg0) = some cm ∧
        cm.l ≠ none := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨cfg0, rfl, h0⟩
  | succ m ih =>
    intro hno
    have hno' : ¬ ∃ t ≤ m, ∃ cH : TM2.Cfg Q.Γ Q.Λ Q.σ,
        (flip Option.bind (TM2.step Q.m))^[t] (some cfg0) = some cH ∧ cH.l = none := by
      intro h; apply hno
      rcases h with ⟨t, ht, cH, hit, hn⟩
      exact ⟨t, Nat.le_succ_of_le ht, cH, hit, hn⟩
    obtain ⟨cm, hiter, hcm⟩ := ih hno'
    rcases cm with ⟨cml, cmv, cmS⟩
    cases cml with
    | none => exact absurd rfl hcm
    | some lm =>
      let cn : TM2.Cfg Q.Γ Q.Λ Q.σ := TM2.stepAux (Q.m lm) cmv cmS
      have hstep : TM2.step Q.m { l := some lm, var := cmv, stk := cmS } = some cn := by
        simp [TM2.step, cn]
      have hiterNext : (flip Option.bind (TM2.step Q.m))^[m + 1] (some cfg0) = some cn := by
        rw [Function.iterate_succ_apply', hiter]
        simpa [flip] using hstep
      have hcn : cn.l ≠ none := by
        intro hnone
        apply hno
        exact ⟨m + 1, le_rfl, cn, hiterNext, hnone⟩
      exact ⟨cn, hiterNext, hcn⟩

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  rw [bitEncode_pair, List.length_append, length_delimit]
  simp only [length_bitEncode]
  omega

noncomputable def timeCoeff (Q : FinTM2) : ℕ :=
  (cardK Q + 1) * (pushBound Q + 2) + 20

lemma coeff_bound (Q : FinTM2) : cardK Q + 15 ≤ timeCoeff Q := by
  have h2 : 2 ≤ pushBound Q + 2 := by omega
  have hmul : 2 * (cardK Q + 1) ≤ (cardK Q + 1) * (pushBound Q + 2) := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left (cardK Q + 1) h2
  unfold timeCoeff
  omega

noncomputable def run_true_case (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x w : List Bool) (t : ℕ) (cH : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)
    (htpos : 1 ≤ t) (htle : t ≤ (bitEncode w).length + 1)
    (hiter : (flip Option.bind (TM2.step c.tm.m))^[t]
      (some (c0 c.tm c.inputAlphabet x)) = some cH)
    (hnone : cH.l = none)
    (hstk : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun true])
    (hcH_eq : cH = haltList c.tm [c.outputAlphabet.invFun (L x)]) :
    EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (writeCfg c.tm true (fun _ => [])))
      (timeCoeff c.tm * ((bitEncode (x, w)).length + 1)) := by
  have hpath := path_to_drain_true c.tm c.inputAlphabet c.outputAlphabet x w t
    htpos htle cH hiter hnone hstk
  rw [hcH_eq] at hpath
  let H := haltList c.tm [c.outputAlphabet.invFun (L x)]
  let sD : St c.tm.σ :=
    { simHaltState (initSt c.tm.σ c.tm.initialState) H (t - 1) with
      bit := true, flag := true }
  let Td : ∀ k : Ktot c.tm, List (Γtot c.tm k) :=
    mix c.tm (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop (t - 1)))
      (Function.update H.stk c.tm.k₁ [])
  have hpathD : EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (cfgT c.tm (labDrain (zeroIdx c.tm) true) sD Td))
      (9 * x.length + 2 + t + 2) := by
    simpa [H, sD, Td] using hpath
  have hdw := evals_drain_write c.tm c.inputAlphabet c.outputAlphabet true sD Td
  have htot := evalsTrans hpathD hdw
  have hTdeq : Td = mix c.tm (auxOf ((bitEncode w).drop (t - 1)) [] [])
      (Function.update H.stk c.tm.k₁ []) := by
    simp [Td, auxOf_update_inp]
  have hsumT : (∑ k : Ktot c.tm, (Td k).length) ≤ 3 * w.length := by
    rw [hTdeq, sum_length_mix, sum_length_auxOf, sumQ_haltList_update]
    have hdrop : ((bitEncode w).drop (t - 1)).length ≤ (bitEncode w).length := by
      rw [List.length_drop]; omega
    rw [length_bitEncode] at hdrop
    simp only [List.length_nil, add_zero]
    omega
  have hdc := drainCost_le c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
  have hsumN : (∑ k : Ktot c.tm, (Td k).length) + 1 ≤
      (bitEncode (x, w)).length + 1 := by
    have hpair := length_bitEncode_pair x w
    omega
  have hdrain : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td ≤
      (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
        ≤ (cardK c.tm + 1) * ((∑ k : Ktot c.tm, (Td k).length) + 1) := hdc
      _ ≤ (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) :=
          Nat.mul_le_mul_left _ hsumN
  let S := (bitEncode (x, w)).length + 1
  have hSpos : 1 ≤ S := by dsimp [S]; omega
  have hx : 9 * x.length + 2 ≤ 9 * S := by
    have hpair := length_bitEncode_pair x w
    dsimp [S]; omega
  have htS : t ≤ S := by
    have hpair := length_bitEncode_pair x w
    have hm := length_bitEncode w
    dsimp [S]; omega
  have h2S : 2 ≤ 2 * S := by
    have := Nat.mul_le_mul_left 2 hSpos
    simpa using this
  have hdplus : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1 ≤
      (cardK c.tm + 2) * S := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1
        ≤ (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) + 1 :=
          Nat.add_le_add_right hdrain 1
      _ ≤ (cardK c.tm + 1) * S + S := by
          exact Nat.add_le_add_left (by simpa [S] using hSpos) _
      _ = (cardK c.tm + 2) * S := by ring
  have hcoeff := coeff_bound c.tm
  have hcost : 9 * x.length + 2 + t + 2 +
        (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1) ≤
      timeCoeff c.tm * S := by
    calc 9 * x.length + 2 + t + 2 +
          (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1)
        ≤ 9 * S + S + 2 * S + (cardK c.tm + 2) * S := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx htS) h2S) hdplus
      _ = (cardK c.tm + 14) * S := by ring
      _ ≤ timeCoeff c.tm * S := Nat.mul_le_mul_right S (by omega)
  have hres := evalsMono htot hcost
  simpa [S] using hres

lemma step_of_l {Q : FinTM2} {cfg : TM2.Cfg Q.Γ Q.Λ Q.σ} {l : Q.Λ}
    (h : cfg.l = some l) :
    TM2.step Q.m cfg = some (TM2.stepAux (Q.m l) cfg.var cfg.stk) := by
  cases cfg with
  | mk cl cv cS =>
    simp only at h
    subst cl
    simp [TM2.step]

noncomputable def run_false_halt_case (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x w : List Bool) (t : ℕ) (cH : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)
    (htpos : 1 ≤ t) (htle : t ≤ (bitEncode w).length + 1)
    (hiter : (flip Option.bind (TM2.step c.tm.m))^[t]
      (some (c0 c.tm c.inputAlphabet x)) = some cH)
    (hnone : cH.l = none)
    (hstk : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun false])
    (hcH_eq : cH = haltList c.tm [c.outputAlphabet.invFun (L x)]) :
    EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (writeCfg c.tm false (fun _ => [])))
      (timeCoeff c.tm * ((bitEncode (x, w)).length + 1)) := by
  have hpath := path_to_drain_false_halt c.tm c.inputAlphabet c.outputAlphabet x w t
    htpos htle cH hiter hnone hstk
  rw [hcH_eq] at hpath
  let H := haltList c.tm [c.outputAlphabet.invFun (L x)]
  let sD : St c.tm.σ :=
    { simHaltState (initSt c.tm.σ c.tm.initialState) H (t - 1) with bit := false }
  let Td : ∀ k : Ktot c.tm, List (Γtot c.tm k) :=
    mix c.tm (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop (t - 1)))
      (Function.update H.stk c.tm.k₁ [])
  have hpathD : EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (cfgT c.tm (labDrain (zeroIdx c.tm) false) sD Td))
      (9 * x.length + 2 + t + 1) := by
    simpa [H, sD, Td] using hpath
  have hdw := evals_drain_write c.tm c.inputAlphabet c.outputAlphabet false sD Td
  have htot := evalsTrans hpathD hdw
  have hTdeq : Td = mix c.tm (auxOf ((bitEncode w).drop (t - 1)) [] [])
      (Function.update H.stk c.tm.k₁ []) := by
    simp [Td, auxOf_update_inp]
  have hsumT : (∑ k : Ktot c.tm, (Td k).length) ≤ 3 * w.length := by
    rw [hTdeq, sum_length_mix, sum_length_auxOf, sumQ_haltList_update]
    have hdrop : ((bitEncode w).drop (t - 1)).length ≤ (bitEncode w).length := by
      rw [List.length_drop]; omega
    rw [length_bitEncode] at hdrop
    simp only [List.length_nil, add_zero]
    omega
  have hdc := drainCost_le c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
  have hsumN : (∑ k : Ktot c.tm, (Td k).length) + 1 ≤
      (bitEncode (x, w)).length + 1 := by
    have hpair := length_bitEncode_pair x w
    omega
  have hdrain : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td ≤
      (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
        ≤ (cardK c.tm + 1) * ((∑ k : Ktot c.tm, (Td k).length) + 1) := hdc
      _ ≤ (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) :=
          Nat.mul_le_mul_left _ hsumN
  let S := (bitEncode (x, w)).length + 1
  have hSpos : 1 ≤ S := by dsimp [S]; omega
  have hx : 9 * x.length + 2 ≤ 9 * S := by
    have hpair := length_bitEncode_pair x w
    dsimp [S]; omega
  have htS : t ≤ S := by
    have hpair := length_bitEncode_pair x w
    have hm := length_bitEncode w
    dsimp [S]; omega
  have h1S : 1 ≤ S := hSpos
  have hdplus : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1 ≤
      (cardK c.tm + 2) * S := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1
        ≤ (cardK c.tm + 1) * ((bitEncode (x, w)).length + 1) + 1 :=
          Nat.add_le_add_right hdrain 1
      _ ≤ (cardK c.tm + 1) * S + S := by
          exact Nat.add_le_add_left (by simpa [S] using hSpos) _
      _ = (cardK c.tm + 2) * S := by ring
  have hcoeff := coeff_bound c.tm
  have hcost : 9 * x.length + 2 + t + 1 +
        (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1) ≤
      timeCoeff c.tm * S := by
    calc 9 * x.length + 2 + t + 1 +
          (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1)
        ≤ 9 * S + S + S + (cardK c.tm + 2) * S := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx htS) h1S) hdplus
      _ = (cardK c.tm + 13) * S := by ring
      _ ≤ timeCoeff c.tm * S := Nat.mul_le_mul_right S (by omega)
  have hres := evalsMono htot hcost
  simpa [S] using hres

noncomputable def run_false_nohalt_case (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x w : List Bool) (cm cn : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)
    (lm ln : c.tm.Λ)
    (hiter : (flip Option.bind (TM2.step c.tm.m))^[((bitEncode w).length)]
      (some (c0 c.tm c.inputAlphabet x)) = some cm)
    (hcm : cm.l = some lm)
    (hstep : TM2.step c.tm.m cm = some cn)
    (hcn : cn.l = some ln) :
    EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (writeCfg c.tm false (fun _ => [])))
      (timeCoeff c.tm * ((bitEncode (x, w)).length + 1)) := by
  have hpath := path_to_drain_false_nohalt c.tm c.inputAlphabet c.outputAlphabet
    x w cm cn lm ln hiter hcm hstep hcn
  let m := (bitEncode w).length
  let sD : St c.tm.σ :=
    { simStateAfter (initSt c.tm.σ c.tm.initialState) cm m with
      qvar := cn.var, flag := false }
  let Td : ∀ k : Ktot c.tm, List (Γtot c.tm k) :=
    mix c.tm (Function.update (auxOf (bitEncode w) [] []) AuxK.inp
      ((bitEncode w).drop m)) cn.stk
  have hpathD : EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (cfgT c.tm (labDrain (zeroIdx c.tm) false) sD Td))
      (9 * x.length + 2 + (m + 1)) := by
    simpa [m, sD, Td] using hpath
  have hdw := evals_drain_write c.tm c.inputAlphabet c.outputAlphabet false sD Td
  have htot := evalsTrans hpathD hdw
  have hdrop : (bitEncode w).drop ((bitEncode w).length) = [] :=
    List.drop_eq_nil_of_le (le_refl _)
  have hTdeq : Td = mix c.tm (auxOf [] [] []) cn.stk := by
    dsimp [Td, m]
    rw [hdrop, auxOf_update_inp]
  have hsumTd : (∑ k : Ktot c.tm, (Td k).length) =
      ∑ k : c.tm.K, (cn.stk k).length := by
    rw [hTdeq, sum_length_mix, sum_length_auxOf]
    simp
  have hiter' : (flip Option.bind (TM2.step c.tm.m))^[m]
      (some (c0 c.tm c.inputAlphabet x)) = some cm := hiter
  have hiterCN : (flip Option.bind (TM2.step c.tm.m))^[m + 1]
      (some (c0 c.tm c.inputAlphabet x)) = some cn := by
    rw [Function.iterate_succ_apply', hiter']
    simpa [flip] using hstep
  have hsumT : (∑ k : Ktot c.tm, (Td k).length) ≤
      3 * x.length + (m + 1) * pushBound c.tm := by
    rw [hsumTd]
    have h := totalQ_iter_le c.tm (m + 1) (c0 c.tm c.inputAlphabet x) cn hiterCN
    rw [totalQ_c0] at h
    exact h
  let S := (bitEncode (x, w)).length + 1
  have hpair := length_bitEncode_pair x w
  have hm : m = 3 * w.length := length_bitEncode w
  have hS_eq : S = 6 * x.length + 3 * w.length + 2 := by
    dsimp [S]; omega
  have hSpos : 1 ≤ S := by rw [hS_eq]; omega
  have hB : m + 1 ≤ S := by rw [hS_eq]; omega
  have hx2 : 3 * x.length + 1 ≤ 2 * S := by rw [hS_eq]; omega
  have hsumStep : (∑ k : Ktot c.tm, (Td k).length) + 1 ≤
      (pushBound c.tm + 2) * S := by
    calc (∑ k : Ktot c.tm, (Td k).length) + 1
        ≤ (3 * x.length + (m + 1) * pushBound c.tm) + 1 :=
          Nat.add_le_add_right hsumT 1
      _ = (3 * x.length + 1) + (m + 1) * pushBound c.tm := by ring
      _ ≤ 2 * S + S * pushBound c.tm := by
          apply Nat.add_le_add hx2
          exact Nat.mul_le_mul_right (pushBound c.tm) hB
      _ = (pushBound c.tm + 2) * S := by ring
  have hdc := drainCost_le c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
  have hdrain : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td ≤
      ((cardK c.tm + 1) * (pushBound c.tm + 2)) * S := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td
        ≤ (cardK c.tm + 1) * ((∑ k : Ktot c.tm, (Td k).length) + 1) := hdc
      _ ≤ (cardK c.tm + 1) * ((pushBound c.tm + 2) * S) :=
          Nat.mul_le_mul_left _ hsumStep
      _ = ((cardK c.tm + 1) * (pushBound c.tm + 2)) * S := by ring
  have hparse : 9 * x.length + 2 ≤ 9 * S := by rw [hS_eq]; omega
  have hdplus : drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1 ≤
      ((cardK c.tm + 1) * (pushBound c.tm + 2) + 1) * S := by
    calc drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1
        ≤ ((cardK c.tm + 1) * (pushBound c.tm + 2)) * S + 1 :=
          Nat.add_le_add_right hdrain 1
      _ ≤ ((cardK c.tm + 1) * (pushBound c.tm + 2)) * S + S :=
          Nat.add_le_add_left hSpos _
      _ = ((cardK c.tm + 1) * (pushBound c.tm + 2) + 1) * S := by ring
  have hcost : 9 * x.length + 2 + (m + 1) +
        (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1) ≤
      timeCoeff c.tm * S := by
    calc 9 * x.length + 2 + (m + 1) +
          (drainCost c.tm (cardK c.tm) (zeroIdx c.tm) (by simp [zeroIdx]) Td + 1)
        ≤ 9 * S + S +
            ((cardK c.tm + 1) * (pushBound c.tm + 2) + 1) * S := by
          exact Nat.add_le_add (Nat.add_le_add hparse hB) hdplus
      _ = ((cardK c.tm + 1) * (pushBound c.tm + 2) + 11) * S := by ring
      _ ≤ timeCoeff c.tm * S := by
          apply Nat.mul_le_mul_right S
          unfold timeCoeff
          omega
  have hres := evalsMono htot hcost
  simpa [S] using hres

noncomputable def machine_run (L : DecisionProblem)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (x w : List Bool) :
    EvalsToInTime (ourStep c.tm c.inputAlphabet c.outputAlphabet)
      (initList (verifyTM c.tm c.inputAlphabet c.outputAlphabet) (bitEncode (x, w)))
      (some (writeCfg c.tm (Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w)) (fun _ => [])))
      (timeCoeff c.tm * ((bitEncode (x, w)).length + 1)) := by
  let cfg0 := c0 c.tm c.inputAlphabet x
  by_cases hr : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) = true
  · have hr' : simBool c.tm c.outputAlphabet ((bitEncode w).length + 1)
        (c0 c.tm c.inputAlphabet x) = true := by
      simpa [Rfun] using hr
    let pw := chooseSimTrue c.tm c.outputAlphabet ((bitEncode w).length + 1)
      (c0 c.tm c.inputAlphabet x) hr'
    let t := pw.val.1
    let cH := pw.val.2
    have htle : t ≤ (bitEncode w).length + 1 := pw.property.1
    have hiter : (flip Option.bind (TM2.step c.tm.m))^[t]
        (some (c0 c.tm c.inputAlphabet x)) = some cH := pw.property.2.1
    have hnone : cH.l = none := pw.property.2.2.1
    have hstk : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun true] := pw.property.2.2.2
    have htpos : 1 ≤ t := by
      by_contra hlt
      have ht0 : t = 0 := by omega
      rw [ht0] at hiter
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
      have hnonec : (c0 c.tm c.inputAlphabet x).l = none := by
        rw [hiter]; exact hnone
      rw [c0_l] at hnonec
      cases hnonec
    have hout := outputs_hiter L c x
    have hstepH : TM2.step c.tm.m cH = none := step_eq_none_of_l_none hnone
    have hstepOut : TM2.step c.tm.m
        (haltList c.tm [c.outputAlphabet.invFun (L x)]) = none :=
      step_eq_none_of_l_none (haltList_l c.tm _)
    have heq := terminal_unique_iterate (TM2.step c.tm.m) (c.outputsFun x).steps t
      (c0 c.tm c.inputAlphabet x)
      (haltList c.tm [c.outputAlphabet.invFun (L x)]) cH hout hstepOut hiter hstepH
    have hcH_eq : cH = haltList c.tm [c.outputAlphabet.invFun (L x)] := heq.symm
    have hrun := run_true_case L c x w t cH htpos htle hiter hnone hstk hcH_eq
    simpa [hr] using hrun
  · have hrf : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) = false := by
      cases h : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) <;> simp_all
    by_cases hhalt : ∃ t ≤ (bitEncode w).length + 1,
        ∃ cH : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ,
          (flip Option.bind (TM2.step c.tm.m))^[t] (some cfg0) = some cH ∧ cH.l = none
    · let ph := chooseAnyHalt c.tm ((bitEncode w).length + 1) cfg0 hhalt
      let t := ph.val.1
      let cH := ph.val.2
      have htle : t ≤ (bitEncode w).length + 1 := ph.property.1
      have hiter : (flip Option.bind (TM2.step c.tm.m))^[t] (some cfg0) = some cH :=
        ph.property.2.1
      have hnone : cH.l = none := ph.property.2.2
      have htpos : 1 ≤ t := by
        by_contra hlt
        have ht0 : t = 0 := by omega
        rw [ht0] at hiter
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
        have hnonec : cfg0.l = none := by
          rw [hiter]; exact hnone
        dsimp [cfg0] at hnonec
        rw [c0_l] at hnonec
        cases hnonec
      have hout := outputs_hiter L c x
      have hstepH : TM2.step c.tm.m cH = none := step_eq_none_of_l_none hnone
      have hstepOut : TM2.step c.tm.m
          (haltList c.tm [c.outputAlphabet.invFun (L x)]) = none :=
        step_eq_none_of_l_none (haltList_l c.tm _)
      have heq := terminal_unique_iterate (TM2.step c.tm.m) (c.outputsFun x).steps t
        (c0 c.tm c.inputAlphabet x)
        (haltList c.tm [c.outputAlphabet.invFun (L x)]) cH hout hstepOut hiter hstepH
      have hcH_eq : cH = haltList c.tm [c.outputAlphabet.invFun (L x)] := heq.symm
      have hLx_false : L x = false := by
        cases hLx : L x with
        | false => rfl
        | true =>
          have hstkTrue : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun true] := by
            rw [hcH_eq, hLx]
            exact haltList_stk_self c.tm _
          have hsimTrue : simBool c.tm c.outputAlphabet ((bitEncode w).length + 1)
              (c0 c.tm c.inputAlphabet x) = true := by
            apply (simBool_eq_true_iff c.tm c.outputAlphabet _ _).mpr
            exact ⟨t, htle, cH, hiter, hnone, hstkTrue⟩
          have hbad : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) = true := hsimTrue
          rw [hrf] at hbad
          cases hbad
      have hstkFalse : cH.stk c.tm.k₁ = [c.outputAlphabet.invFun false] := by
        rw [hcH_eq, hLx_false]
        exact haltList_stk_self c.tm _
      have hrun := run_false_halt_case L c x w t cH htpos htle hiter hnone hstkFalse hcH_eq
      simpa [hrf] using hrun
    · have hhalt' : ¬ ∃ t ≤ (bitEncode w).length,
          ∃ cH : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ,
            (flip Option.bind (TM2.step c.tm.m))^[t] (some cfg0) = some cH ∧ cH.l = none := by
        intro h; apply hhalt
        rcases h with ⟨t, ht, cH, hit, hn⟩
        exact ⟨t, by omega, cH, hit, hn⟩
      have h0 : cfg0.l ≠ none := by
        dsimp [cfg0]
        rw [c0_l]
        simp
      have hExM := exists_iterate_nonhalt c.tm cfg0 h0 ((bitEncode w).length) hhalt'
      let cm := Classical.choose hExM
      have hcmSpec := Classical.choose_spec hExM
      have hiterM : (flip Option.bind (TM2.step c.tm.m))^[((bitEncode w).length)]
          (some cfg0) = some cm := hcmSpec.1
      have hcmNe : cm.l ≠ none := hcmSpec.2
      cases hcmOpt : cm.l with
      | none => exact False.elim (hcmNe hcmOpt)
      | some lm =>
        let cn : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ :=
          TM2.stepAux (c.tm.m lm) cm.var cm.stk
        have hstep : TM2.step c.tm.m cm = some cn := by
          simpa [cn] using step_of_l hcmOpt
        have hiterCN : (flip Option.bind (TM2.step c.tm.m))^[((bitEncode w).length) + 1]
            (some cfg0) = some cn := by
          rw [Function.iterate_succ_apply', hiterM]
          simpa [flip] using hstep
        have hcnNe : cn.l ≠ none := by
          intro hcnn
          apply hhalt
          exact ⟨(bitEncode w).length + 1, le_rfl, cn, hiterCN, hcnn⟩
        cases hcnOpt : cn.l with
        | none => exact False.elim (hcnNe hcnOpt)
        | some ln =>
          have hrun := run_false_nohalt_case L c x w cm cn lm ln hiterM hcmOpt hstep hcnOpt
          simpa [hrf] using hrun

end OMA_P_ne_NP_R11_H1_R1_H2

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 StateTransition
open OMA_P_ne_NP_R11_H1_R1_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1.H2 := by
  intro L q c htime
  let p : Polynomial ℕ := q.comp (Polynomial.C 3 * Polynomial.X)
  let R : List Bool × List Bool → Bool := Rfun c.tm c.inputAlphabet c.outputAlphabet
  refine ⟨p, R, ?_, ?_⟩
  · unfold IsPolyTime IsPolyTimeWithEncoding
    refine ⟨{
      tm := verifyTM c.tm c.inputAlphabet c.outputAlphabet
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C (timeCoeff c.tm) * Polynomial.X + Polynomial.C (timeCoeff c.tm)
      outputsFun := by
        intro a
        rcases a with ⟨x, w⟩
        have hm := machine_run L c x w
        have hIn : List.map (Equiv.refl Bool).invFun
              ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)) =
            bitEncode (x, w) := by
          rw [refl_invFun_eq, prodToEncoding_encode]
          simp
        have hOut : List.map (Equiv.refl Bool).invFun
              ((BitstringEncoding.toEncoding (α := Bool)).encode
                (Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w))) =
            [Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w)] := by
          rw [refl_invFun_eq, boolToEncoding_encode]
          simp
        have hTime : (Polynomial.C (timeCoeff c.tm) * Polynomial.X +
              Polynomial.C (timeCoeff c.tm)).eval
              ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length =
            timeCoeff c.tm * ((bitEncode (x, w)).length + 1) := by
          rw [prodToEncoding_encode]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          ring
        have h := hm
        rw [writeCfg_haltList] at h
        unfold TM2OutputsInTime
        rw [hIn, hOut, hTime]
        have hmap : Option.map (haltList (verifyTM c.tm c.inputAlphabet c.outputAlphabet))
            (some [Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w)]) =
            some (haltList (verifyTM c.tm c.inputAlphabet c.outputAlphabet)
              [Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w)]) := rfl
        rw [hmap]
        have hstep_eq : (verifyTM c.tm c.inputAlphabet c.outputAlphabet).step =
            ourStep c.tm c.inputAlphabet c.outputAlphabet := rfl
        rw [hstep_eq]
        exact h }⟩
  · intro x
    constructor
    · intro hL
      let M := c.time (bitEncode x).length
      refine ⟨List.replicate M false, ?_, ?_⟩
      · have hM := htime (bitEncode x).length
        rw [length_bitEncode] at hM
        have hp_eval : p.eval x.length = q.eval (3 * x.length) := by
          dsimp [p]
          rw [Polynomial.eval_comp]
          simp
        rw [hp_eval]
        dsimp [M]
        simpa [length_bitEncode] using hM
      · dsimp [R]
        exact Rfun_replicate_true L c x hL
    · rintro ⟨w, hwlen, hR⟩
      have hR' : Rfun c.tm c.inputAlphabet c.outputAlphabet (x, w) = true := by
        simpa [R] using hR
      exact L_true_of_Rfun_true L c x w hR'
