import OMAReductions.R_wpc_graph_isomorphism_in_p_R4
import Mathlib

open Turing StateTransition OMA.S_wpc_graph_isomorphism_in_p

namespace OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof

private inductive K' (K : Type)
  | orig (k : K)
  | backup
  | g1rev
  | g1
  deriving DecidableEq

private def K'Equiv (K : Type) : K' K ≃ K ⊕ Fin 3 where
  toFun
    | .orig k => Sum.inl k
    | .backup => Sum.inr 0
    | .g1rev => Sum.inr 1
    | .g1 => Sum.inr 2
  invFun
    | Sum.inl k => .orig k
    | Sum.inr 0 => .backup
    | Sum.inr 1 => .g1rev
    | Sum.inr 2 => .g1
  left_inv := fun k => by cases k <;> rfl
  right_inv := fun s => by
    rcases s with k | i
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeK' {K : Type} [Fintype K] : Fintype (K' K) :=
  Fintype.ofEquiv (K ⊕ Fin 3) (K'Equiv K).symm

private inductive Λ' (Λ : Type)
  | orig (l : Λ)
  | split1
  | revG1
  | cmpN
  | check2
  | drainK0
  | drainG1
  | drainBackup
  | clearG1
  | restore
  deriving DecidableEq

private def Λ'Equiv (Λ : Type) : Λ' Λ ≃ Λ ⊕ Fin 9 where
  toFun
    | .orig l => Sum.inl l
    | .split1 => Sum.inr 0
    | .revG1 => Sum.inr 1
    | .cmpN => Sum.inr 2
    | .check2 => Sum.inr 3
    | .drainK0 => Sum.inr 4
    | .drainG1 => Sum.inr 5
    | .drainBackup => Sum.inr 6
    | .clearG1 => Sum.inr 7
    | .restore => Sum.inr 8
  invFun
    | Sum.inl l => .orig l
    | Sum.inr 0 => .split1
    | Sum.inr 1 => .revG1
    | Sum.inr 2 => .cmpN
    | Sum.inr 3 => .check2
    | Sum.inr 4 => .drainK0
    | Sum.inr 5 => .drainG1
    | Sum.inr 6 => .drainBackup
    | Sum.inr 7 => .clearG1
    | Sum.inr 8 => .restore
  left_inv := fun l => by cases l <;> rfl
  right_inv := fun s => by
    rcases s with l | i
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeΛ' {Λ : Type} [Fintype Λ] : Fintype (Λ' Λ) :=
  Fintype.ofEquiv (Λ ⊕ Fin 9) (Λ'Equiv Λ).symm

private inductive NatClass
  | s0
  | s1
  | sF
  | s2
  | sOther
  deriving DecidableEq

private def natClassEquiv : NatClass ≃ Fin 5 where
  toFun
    | .s0 => 0
    | .s1 => 1
    | .sF => 2
    | .s2 => 3
    | .sOther => 4
  invFun
    | 0 => .s0
    | 1 => .s1
    | 2 => .sF
    | 3 => .s2
    | 4 => .sOther
  left_inv := fun c => by cases c <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

private instance instFintypeNatClass : Fintype NatClass :=
  Fintype.ofEquiv (Fin 5) natClassEquiv.symm

private def stepClass : NatClass → Bool → NatClass
  | .s0, true => .s1
  | .s0, false => .sF
  | .sF, true => .s2
  | _, _ => .sOther

private lemma foldl_stepClass_sOther (l : List Bool) :
    l.foldl stepClass .sOther = .sOther := by
  induction l with
  | nil => rfl
  | cons b tl ih => exact ih

private lemma foldl_stepClass_s0_eq_s0 (l : List Bool) :
    l.foldl stepClass .s0 = .s0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons b tl =>
    cases b
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 =>
        cases b2
        · simp [stepClass, foldl_stepClass_sOther]
        · cases tl2 with
          | nil => simp [stepClass]
          | cons b3 tl3 => simp [stepClass, foldl_stepClass_sOther]
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 => simp [stepClass, foldl_stepClass_sOther]

private lemma foldl_stepClass_s0_eq_s1 (l : List Bool) :
    l.foldl stepClass .s0 = .s1 ↔ l = [true] := by
  cases l with
  | nil => simp
  | cons b tl =>
    cases b
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 =>
        cases b2
        · simp [stepClass, foldl_stepClass_sOther]
        · cases tl2 with
          | nil => simp [stepClass]
          | cons b3 tl3 => simp [stepClass, foldl_stepClass_sOther]
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 => simp [stepClass, foldl_stepClass_sOther]

private lemma foldl_stepClass_s0_eq_s2 (l : List Bool) :
    l.foldl stepClass .s0 = .s2 ↔ l = [false, true] := by
  cases l with
  | nil => simp
  | cons b tl =>
    cases b
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 =>
        cases b2
        · simp [stepClass, foldl_stepClass_sOther]
        · cases tl2 with
          | nil => simp [stepClass]
          | cons b3 tl3 => simp [stepClass, foldl_stepClass_sOther]
    · cases tl with
      | nil => simp [stepClass]
      | cons b2 tl2 => simp [stepClass, foldl_stepClass_sOther]

private lemma encodeNat_zero : Computability.encodeNat 0 = [] := rfl
private lemma encodeNat_one : Computability.encodeNat 1 = [true] := rfl
private lemma encodeNat_two : Computability.encodeNat 2 = [false, true] := rfl

private lemma encodeNat_injective : Function.Injective Computability.encodeNat :=
  Computability.encodingNatBool.encode_injective

private lemma foldl_stepClass_encodeNat_s0_or_s1 (n : ℕ) :
    ((Computability.encodeNat n).foldl stepClass .s0 == .s0 ||
      (Computability.encodeNat n).foldl stepClass .s0 == .s1) = decide (n ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, foldl_stepClass_s0_eq_s0,
    foldl_stepClass_s0_eq_s1]
  constructor
  · rintro (h0 | h1)
    · have : n = 0 := encodeNat_injective (h0.trans encodeNat_zero.symm)
      omega
    · have : n = 1 := encodeNat_injective (h1.trans encodeNat_one.symm)
      omega
  · intro hle
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl encodeNat_zero
    · exact Or.inr encodeNat_one

private lemma foldl_stepClass_encodeNat_s2 (n : ℕ) :
    ((Computability.encodeNat n).foldl stepClass .s0 == .s2) = decide (n = 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, foldl_stepClass_s0_eq_s2]
  constructor
  · intro h2
    exact encodeNat_injective (h2.trans encodeNat_two.symm)
  · rintro rfl
    exact encodeNat_two

private structure ExtraState where
  o1 : Option Bool
  o2 : Option Bool
  cls : NatClass
  ans : Bool
  deriving DecidableEq

private def extraStateEquiv : ExtraState ≃ Option Bool × Option Bool × NatClass × Bool where
  toFun s := (s.o1, s.o2, s.cls, s.ans)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

private instance instFintypeExtraState : Fintype ExtraState :=
  Fintype.ofEquiv _ extraStateEquiv.symm

private def initExtra : ExtraState := ⟨none, none, .s0, false⟩

private abbrev liftΓ (tm : FinTM2) : K' tm.K → Type
  | .orig k => tm.Γ k
  | .backup => Bool
  | .g1rev => Bool
  | .g1 => Bool

private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (Λ' tm.Λ) (tm.σ × ExtraState)
  | .push k f q => .push (.orig k) (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek (.orig k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop (.orig k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => .orig (f s.1))
  | .halt => .halt

private def liftStk (tm : FinTM2) (bak g1r g1 : List Bool) (S : ∀ k, List (tm.Γ k)) :
    ∀ k', List (liftΓ tm k')
  | .orig k => S k
  | .backup => bak
  | .g1rev => g1r
  | .g1 => g1

private lemma update_liftStk_orig (tm : FinTM2) (bak g1r g1 : List Bool) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (liftStk tm bak g1r g1 S) (.orig k) xs =
      liftStk tm bak g1r g1 (Function.update S k xs) := by
  funext k'
  cases k' with
  | backup => rw [Function.update_of_ne (by simp)]; rfl
  | g1rev => rw [Function.update_of_ne (by simp)]; rfl
  | g1 => rw [Function.update_of_ne (by simp)]; rfl
  | orig j =>
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      dsimp only [liftStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private lemma update_liftStk_backup (tm : FinTM2) (bak g1r g1 bak' : List Bool)
    (S : ∀ k, List (tm.Γ k)) :
    Function.update (liftStk tm bak g1r g1 S) .backup bak' =
      liftStk tm bak' g1r g1 S := by
  funext k'
  cases k' with
  | orig _ => rw [Function.update_of_ne (by simp)]; rfl
  | backup => rw [Function.update_self]; rfl
  | g1rev => rw [Function.update_of_ne (by simp)]; rfl
  | g1 => rw [Function.update_of_ne (by simp)]; rfl

private lemma update_liftStk_g1rev (tm : FinTM2) (bak g1r g1 g1r' : List Bool)
    (S : ∀ k, List (tm.Γ k)) :
    Function.update (liftStk tm bak g1r g1 S) .g1rev g1r' =
      liftStk tm bak g1r' g1 S := by
  funext k'
  cases k' with
  | orig _ => rw [Function.update_of_ne (by simp)]; rfl
  | backup => rw [Function.update_of_ne (by simp)]; rfl
  | g1rev => rw [Function.update_self]; rfl
  | g1 => rw [Function.update_of_ne (by simp)]; rfl

private lemma update_liftStk_g1 (tm : FinTM2) (bak g1r g1 g1' : List Bool)
    (S : ∀ k, List (tm.Γ k)) :
    Function.update (liftStk tm bak g1r g1 S) .g1 g1' =
      liftStk tm bak g1r g1' S := by
  funext k'
  cases k' with
  | orig _ => rw [Function.update_of_ne (by simp)]; rfl
  | backup => rw [Function.update_of_ne (by simp)]; rfl
  | g1rev => rw [Function.update_of_ne (by simp)]; rfl
  | g1 => rw [Function.update_self]; rfl

private def split1Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o1 := o.map c.inputAlphabet }))
    (TM2.Stmt.push .backup (fun s => s.2.o1.getD false)
      (TM2.Stmt.branch (fun s => s.2.o1 == some true)
        (TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o2 := o.map c.inputAlphabet }))
          (TM2.Stmt.push .backup (fun s => s.2.o2.getD false)
            (TM2.Stmt.push .g1rev (fun s => s.2.o2.getD false)
              (TM2.Stmt.goto (fun _ => .split1)))))
        (TM2.Stmt.goto (fun _ => .revG1))))

private def revG1Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .g1rev (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.push .g1 (fun s => s.2.o1.getD false)
        (TM2.Stmt.goto (fun _ => .revG1)))
      (TM2.Stmt.load (fun s => (s.1, { s.2 with cls := .s0 }))
        (TM2.Stmt.goto (fun _ => .cmpN))))

private def cmpNStmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .g1 (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o2 := o.map c.inputAlphabet }))
      (TM2.Stmt.push .backup (fun s => s.2.o2.getD false)
        (TM2.Stmt.branch (fun s => s.2.o1 == some true)
          (TM2.Stmt.branch (fun s => s.2.o2 == some true)
            (TM2.Stmt.pop .g1 (fun s o => (s.1, { s.2 with o1 := o }))
              (TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o2 := o.map c.inputAlphabet }))
                (TM2.Stmt.push .backup (fun s => s.2.o2.getD false)
                  (TM2.Stmt.branch (fun s => s.2.o1 == s.2.o2)
                    (TM2.Stmt.load (fun s => (s.1, { s.2 with cls := stepClass s.2.cls (s.2.o1.getD false) }))
                      (TM2.Stmt.goto (fun _ => .cmpN)))
                    (TM2.Stmt.load (fun s => (s.1, { s.2 with ans := false }))
                      (TM2.Stmt.goto (fun _ => .drainK0)))))))
            (TM2.Stmt.load (fun s => (s.1, { s.2 with ans := false }))
              (TM2.Stmt.goto (fun _ => .drainK0))))
          (TM2.Stmt.branch (fun s => s.2.o2 == some false)
            (TM2.Stmt.branch (fun s => s.2.cls == .s0 || s.2.cls == .s1)
              (TM2.Stmt.load (fun s => (s.1, { s.2 with ans := true }))
                (TM2.Stmt.goto (fun _ => .drainK0)))
              (TM2.Stmt.branch (fun s => s.2.cls == .s2)
                (TM2.Stmt.goto (fun _ => .check2))
                (TM2.Stmt.goto (fun _ => .clearG1))))
            (TM2.Stmt.load (fun s => (s.1, { s.2 with ans := false }))
              (TM2.Stmt.goto (fun _ => .drainK0)))))))

private def check2Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .g1 (fun s _ => s)
    (TM2.Stmt.pop .g1 (fun s o => (s.1, { s.2 with o1 := o }))
      (TM2.Stmt.pop (.orig c.tm.k₀) (fun s _ => s)
        (TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o2 := o.map c.inputAlphabet }))
          (TM2.Stmt.load (fun s => (s.1, { s.2 with ans := (s.2.o1 == s.2.o2) }))
            (TM2.Stmt.goto (fun _ => .drainK0))))))

private def drainK0Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, { s.2 with o1 := o.map c.inputAlphabet }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.goto (fun _ => .drainK0))
      (TM2.Stmt.goto (fun _ => .drainG1)))

private def drainG1Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .g1 (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.goto (fun _ => .drainG1))
      (TM2.Stmt.goto (fun _ => .drainBackup)))

private def drainBackupStmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .backup (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.goto (fun _ => .drainBackup))
      (TM2.Stmt.push (.orig c.tm.k₁) (fun s => c.outputAlphabet.invFun s.2.ans)
        (TM2.Stmt.load (fun _ => (c.tm.initialState, initExtra))
          TM2.Stmt.halt)))

private def clearG1Stmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .g1 (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.goto (fun _ => .clearG1))
      (TM2.Stmt.goto (fun _ => .restore)))

private def restoreStmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × ExtraState) :=
  TM2.Stmt.pop .backup (fun s o => (s.1, { s.2 with o1 := o }))
    (TM2.Stmt.branch (fun s => s.2.o1.isSome)
      (TM2.Stmt.push (.orig c.tm.k₀) (fun s => c.inputAlphabet.invFun (s.2.o1.getD false))
        (TM2.Stmt.goto (fun _ => .restore)))
      (TM2.Stmt.load (fun _ => (c.tm.initialState, initExtra))
        (TM2.Stmt.goto (fun _ => .orig c.tm.main))))

private abbrev wrapTM {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) : FinTM2 where
  K := K' c.tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeK' c.tm.K c.tm.kFin
  k₀ := .orig c.tm.k₀
  k₁ := .orig c.tm.k₁
  Γ := liftΓ c.tm
  Λ := Λ' c.tm.Λ
  main := .split1
  ΛFin := @instFintypeΛ' c.tm.Λ c.tm.ΛFin
  σ := c.tm.σ × ExtraState
  initialState := (c.tm.initialState, initExtra)
  σFin := @instFintypeProd c.tm.σ ExtraState c.tm.σFin inferInstance
  Γk₀Fin := c.tm.Γk₀Fin
  m
    | .orig l => liftStmt c.tm (c.tm.m l)
    | .split1 => split1Stmt c
    | .revG1 => revG1Stmt c
    | .cmpN => cmpNStmt c
    | .check2 => check2Stmt c
    | .drainK0 => drainK0Stmt c
    | .drainG1 => drainG1Stmt c
    | .drainBackup => drainBackupStmt c
    | .clearG1 => clearG1Stmt c
    | .restore => restoreStmt c

private def mkCfg {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (l : Option (Λ' c.tm.Λ)) (v : c.tm.σ × ExtraState)
    (stk : ∀ k', List (liftΓ c.tm k')) : (wrapTM c).Cfg :=
  ⟨l, v, stk⟩

private def liftCfg {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (cfg : c.tm.Cfg) : (wrapTM c).Cfg where
  l := cfg.l.map .orig
  var := (cfg.var, initExtra)
  stk := liftStk c.tm [] [] [] cfg.stk

private lemma stepAux_liftStmt {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) :
    TM2.stepAux (liftStmt c.tm q) (v, initExtra) (liftStk c.tm [] [] [] S) =
      liftCfg c (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk_orig]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk_orig]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma step_liftCfg {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (wrapTM c).step (liftCfg c cfg) = some (liftCfg c cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c (c.tm.m l) v S)

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma flip_bind_some {α : Type*} (f : α → Option α) (x : α) :
    flip bind f (some x) = f x := rfl

private lemma iterate_add_apply_bind {α : Type*} (f : α → Option α) (m n : ℕ)
    {x y z : α}
    (h1 : (flip bind f)^[m] (some x) = some y)
    (h2 : (flip bind f)^[n] (some y) = some z) :
    (flip bind f)^[m + n] (some x) = some z := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma iterate_liftCfg {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM c).step)^[n] (some (liftCfg c cfg)) =
      some (liftCfg c cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c.tm.step)^[n] (c.tm.step cfg) = some cfg' at h
    cases hstep : c.tm.step cfg with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (wrapTM c).step)^[n] ((wrapTM c).step (liftCfg c cfg)) = _
      rw [step_liftCfg c hstep]
      exact ih h

private def inputStk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => if h : k = tm.k₀ then h ▸ s else []

private lemma inputStk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    inputStk tm s tm.k₀ = s := by
  dsimp only [inputStk]
  rw [dif_pos rfl]

private lemma update_inputStk_self (tm : FinTM2) (s s' : List (tm.Γ tm.k₀)) :
    Function.update (inputStk tm s) tm.k₀ s' = inputStk tm s' := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    rw [Function.update_self, inputStk_self]
  · rw [Function.update_of_ne h]
    dsimp only [inputStk]
    rw [dif_neg h, dif_neg h]

private lemma inputStk_nil (tm : FinTM2) :
    inputStk tm [] = (fun _ => []) := by
  funext k
  dsimp only [inputStk]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma initList_wrapTM {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (s : List (c.tm.Γ c.tm.k₀)) :
    initList (wrapTM c) s =
      mkCfg c (some .split1) (c.tm.initialState, initExtra)
        (liftStk c.tm [] [] [] (inputStk c.tm s)) := by
  simp only [initList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | backup => rfl
  | g1rev => rfl
  | g1 => rfl
  | orig k =>
    by_cases hk : k = c.tm.k₀
    · subst hk
      dsimp only [liftStk, inputStk]
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · dsimp only [liftStk, inputStk]
      rw [dif_neg (by simp [hk]), dif_neg hk]

private lemma initList_orig_eq {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (s : List (c.tm.Γ c.tm.k₀)) :
    liftCfg c (initList c.tm s) =
      mkCfg c (some (.orig c.tm.main)) (c.tm.initialState, initExtra)
        (liftStk c.tm [] [] [] (inputStk c.tm s)) := by
  simp only [liftCfg, initList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | backup => rfl
  | g1rev => rfl
  | g1 => rfl
  | orig k =>
    by_cases hk : k = c.tm.k₀
    · subst hk
      dsimp only [liftStk, inputStk]
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · dsimp only [liftStk, inputStk]
      rw [dif_neg hk, dif_neg hk]

private lemma haltList_orig_eq {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (out : List (c.tm.Γ c.tm.k₁)) :
    liftCfg c (haltList c.tm out) = haltList (wrapTM c) out := by
  simp only [liftCfg, haltList]
  congr 1
  funext k'
  cases k' with
  | backup => rw [dif_neg (by simp)]; rfl
  | g1rev => rw [dif_neg (by simp)]; rfl
  | g1 => rw [dif_neg (by simp)]; rfl
  | orig k =>
    by_cases hk : k = c.tm.k₁
    · subst hk
      dsimp only [liftStk]
      rw [dif_pos rfl, dif_pos rfl]
    · dsimp only [liftStk]
      rw [dif_neg hk, dif_neg (by simp [hk])]

private lemma haltList_wrapTM_of_update {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (x : c.tm.Γ c.tm.k₁) :
    mkCfg c none (c.tm.initialState, initExtra)
      (liftStk c.tm [] [] [] (Function.update (fun _ => []) c.tm.k₁ [x])) =
      haltList (wrapTM c) [x] := by
  dsimp only [haltList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | backup => rw [dif_neg (by simp)]; rfl
  | g1rev => rw [dif_neg (by simp)]; rfl
  | g1 => rw [dif_neg (by simp)]; rfl
  | orig k =>
    by_cases hk : k = c.tm.k₁
    · subst hk
      dsimp only [liftStk]
      rw [Function.update_self, dif_pos rfl]
      rfl
    · dsimp only [liftStk]
      rw [Function.update_of_ne hk, dif_neg (by simp [hk])]

private lemma inputAlphabet_inv {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b) (x : Bool) :
    c.inputAlphabet (c.inputAlphabet.invFun x) = x :=
  c.inputAlphabet.right_inv x

private lemma iterate_split1 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (l rest bak acc : List Bool) (e : ExtraState) :
    ∃ e',
      (flip bind (wrapTM c).step)^[l.length + 1]
        (some (mkCfg c (some .split1) (c.tm.initialState, e)
          (liftStk c.tm bak acc []
            (inputStk c.tm ((delimit l ++ rest).map c.inputAlphabet.invFun))))) =
        some (mkCfg c (some .revG1) (c.tm.initialState, e')
          (liftStk c.tm ((delimit l).reverse ++ bak) (l.reverse ++ acc) []
            (inputStk c.tm (rest.map c.inputAlphabet.invFun)))) := by
  induction l generalizing bak acc e with
  | nil =>
    refine ⟨{ e with o1 := some false }, ?_⟩
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      delimit, List.singleton_append, List.map_cons, List.reverse_cons, List.reverse_nil,
      List.nil_append]
    change some (TM2.stepAux (split1Stmt c) (c.tm.initialState, e)
      (liftStk c.tm bak acc [] (inputStk c.tm (c.inputAlphabet.invFun false :: rest.map c.inputAlphabet.invFun)))) = _
    congr 1
    simp only [split1Stmt, TM2.stepAux, liftStk, inputStk_self, List.head?_cons, Option.map_some,
      inputAlphabet_inv, Option.getD_some, List.tail_cons, update_liftStk_orig,
      update_inputStk_self, update_liftStk_backup]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .split1) (c.tm.initialState, e)
            (liftStk c.tm bak acc []
              (inputStk c.tm ((delimit (hd :: tl) ++ rest).map c.inputAlphabet.invFun)))) =
          some (mkCfg c (some .split1) (c.tm.initialState, { e with o1 := some true, o2 := some hd })
            (liftStk c.tm (hd :: true :: bak) (hd :: acc) []
              (inputStk c.tm ((delimit tl ++ rest).map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (split1Stmt c) (c.tm.initialState, e)
        (liftStk c.tm bak acc []
          (inputStk c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun hd ::
            (delimit tl ++ rest).map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [split1Stmt, TM2.stepAux, liftStk, inputStk_self, List.head?_cons, Option.map_some,
        inputAlphabet_inv, Option.getD_some, List.tail_cons, update_liftStk_orig,
        update_inputStk_self, update_liftStk_backup, update_liftStk_g1rev]
      rfl
    rw [hstep]
    obtain ⟨e', he'⟩ := ih (hd :: true :: bak) (hd :: acc) { e with o1 := some true, o2 := some hd }
    refine ⟨e', ?_⟩
    simpa [delimit, List.reverse_cons, List.append_assoc] using he'

private lemma iterate_revG1 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak rem acc : List Bool) (S : ∀ k, List (c.tm.Γ k)) (e : ExtraState) :
    ∃ e', e'.cls = .s0 ∧
      (flip bind (wrapTM c).step)^[rem.length + 1]
        (some (mkCfg c (some .revG1) (c.tm.initialState, e)
          (liftStk c.tm bak rem acc S))) =
        some (mkCfg c (some .cmpN) (c.tm.initialState, e')
          (liftStk c.tm bak [] (rem.reverse ++ acc) S)) := by
  induction rem generalizing acc e with
  | nil =>
    refine ⟨{ e with o1 := none, cls := .s0 }, rfl, ?_⟩
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      List.reverse_nil, List.nil_append]
    change some (TM2.stepAux (revG1Stmt c) (c.tm.initialState, e)
      (liftStk c.tm bak [] acc S)) = _
    congr 1
    simp only [revG1Stmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_g1rev]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .revG1) (c.tm.initialState, e)
            (liftStk c.tm bak (hd :: tl) acc S)) =
          some (mkCfg c (some .revG1) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm bak tl (hd :: acc) S)) := by
      change some (TM2.stepAux (revG1Stmt c) (c.tm.initialState, e)
        (liftStk c.tm bak (hd :: tl) acc S)) = _
      congr 1
      simp only [revG1Stmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons]
      rw [update_liftStk_g1rev, update_liftStk_g1]
      rfl
    rw [hstep]
    obtain ⟨e', hcls, he'⟩ := ih (hd :: acc) { e with o1 := some hd }
    refine ⟨e', hcls, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using he'

private def targetOfClass {Λ : Type} (cls : NatClass) : Λ' Λ :=
  if cls == .s0 || cls == .s1 then .drainK0
  else if cls == .s2 then .check2
  else .clearG1

private lemma iterate_cmpN_eq {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (l a1 a2 bak : List Bool) (e : ExtraState) :
    ∃ e', ((l.foldl stepClass e.cls == .s0 || l.foldl stepClass e.cls == .s1) = true → e'.ans = true) ∧
      (flip bind (wrapTM c).step)^[l.length + 1]
        (some (mkCfg c (some .cmpN) (c.tm.initialState, e)
          (liftStk c.tm bak [] (delimit l ++ a1)
            (inputStk c.tm ((delimit l ++ a2).map c.inputAlphabet.invFun))))) =
        some (mkCfg c (some (targetOfClass (l.foldl stepClass e.cls))) (c.tm.initialState, e')
          (liftStk c.tm ((delimit l).reverse ++ bak) [] a1
            (inputStk c.tm (a2.map c.inputAlphabet.invFun)))) := by
  induction l generalizing bak e with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      delimit, List.singleton_append, List.map_cons, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.foldl_nil]
    by_cases h01 : (e.cls == .s0 || e.cls == .s1) = true
    · refine ⟨{ e with o1 := some false, o2 := some false, ans := true }, fun _ => rfl, ?_⟩
      change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (false :: a1)
          (inputStk c.tm (c.inputAlphabet.invFun false :: a2.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
        update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
        Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
      simp [targetOfClass, h01, mkCfg]
    · by_cases h2 : (e.cls == .s2) = true
      · refine ⟨{ e with o1 := some false, o2 := some false }, fun h => (h01 h).elim, ?_⟩
        change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
          (liftStk c.tm bak [] (false :: a1)
            (inputStk c.tm (c.inputAlphabet.invFun false :: a2.map c.inputAlphabet.invFun)))) = _
        congr 1
        simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
          update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
          Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
        simp [targetOfClass, h01, h2, mkCfg]
      · refine ⟨{ e with o1 := some false, o2 := some false }, fun h => (h01 h).elim, ?_⟩
        change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
          (liftStk c.tm bak [] (false :: a1)
            (inputStk c.tm (c.inputAlphabet.invFun false :: a2.map c.inputAlphabet.invFun)))) = _
        congr 1
        simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
          update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
          Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
        simp [targetOfClass, h01, h2, mkCfg]
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .cmpN) (c.tm.initialState, e)
            (liftStk c.tm bak [] (delimit (hd :: tl) ++ a1)
              (inputStk c.tm ((delimit (hd :: tl) ++ a2).map c.inputAlphabet.invFun)))) =
          some (mkCfg c (some .cmpN)
            (c.tm.initialState, { e with o1 := some hd, o2 := some hd, cls := stepClass e.cls hd })
            (liftStk c.tm (hd :: true :: bak) [] (delimit tl ++ a1)
              (inputStk c.tm ((delimit tl ++ a2).map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (true :: hd :: (delimit tl ++ a1))
          (inputStk c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun hd ::
            (delimit tl ++ a2).map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
        update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
        Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
      simp [mkCfg]
    rw [hstep]
    obtain ⟨e', hans, he'⟩ := ih (hd :: true :: bak)
      { e with o1 := some hd, o2 := some hd, cls := stepClass e.cls hd }
    refine ⟨e', hans, ?_⟩
    simpa [delimit, List.reverse_cons, List.append_assoc, List.foldl_cons] using he'

private lemma iterate_cmpN_ne {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (l1 l2 a1 a2 bak : List Bool) (e : ExtraState) (hne : l1 ≠ l2) :
    ∃ (k : ℕ) (rem1 rem2 bak' : List Bool) (e' : ExtraState),
      k ≤ l1.length + 1 ∧
      rem1.length ≤ (delimit l1 ++ a1).length ∧
      rem2.length ≤ (delimit l2 ++ a2).length ∧
      bak'.length ≤ bak.length + (delimit l2).length ∧
      e'.ans = false ∧
      (flip bind (wrapTM c).step)^[k]
        (some (mkCfg c (some .cmpN) (c.tm.initialState, e)
          (liftStk c.tm bak [] (delimit l1 ++ a1)
            (inputStk c.tm ((delimit l2 ++ a2).map c.inputAlphabet.invFun))))) =
        some (mkCfg c (some .drainK0) (c.tm.initialState, e')
          (liftStk c.tm bak' [] rem1
            (inputStk c.tm (rem2.map c.inputAlphabet.invFun)))) := by
  induction l1 generalizing l2 bak e with
  | nil =>
    cases l2 with
    | nil => exact (hne rfl).elim
    | cons b2 tl2 =>
      refine ⟨1, a1, b2 :: (delimit tl2 ++ a2), true :: bak,
        { e with o1 := some false, o2 := some true, ans := false },
        by simp, by simp [delimit], by simp [delimit], by simp [delimit], rfl, ?_⟩
      simp only [Function.iterate_one, flip_bind_some, delimit, List.cons_append, List.map_cons]
      change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (false :: a1)
          (inputStk c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b2 ::
            (delimit tl2 ++ a2).map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
        update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
        Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
      rfl
  | cons b1 tl1 ih =>
    cases l2 with
    | nil =>
      refine ⟨1, b1 :: (delimit tl1 ++ a1), a2, false :: bak,
        { e with o1 := some true, o2 := some false, ans := false },
        by simp, by simp [delimit], by simp [delimit], by simp [delimit], rfl, ?_⟩
      simp only [Function.iterate_one, flip_bind_some, delimit, List.cons_append, List.map_cons]
      change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (true :: b1 :: (delimit tl1 ++ a1))
          (inputStk c.tm (c.inputAlphabet.invFun false :: a2.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
        update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
        Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
      rfl
    | cons b2 tl2 =>
      by_cases hb : b1 = b2
      · subst hb
        have htl : tl1 ≠ tl2 := fun h => hne (by rw [h])
        have hstep :
            (wrapTM c).step
              (mkCfg c (some .cmpN) (c.tm.initialState, e)
                (liftStk c.tm bak [] (delimit (b1 :: tl1) ++ a1)
                  (inputStk c.tm ((delimit (b1 :: tl2) ++ a2).map c.inputAlphabet.invFun)))) =
              some (mkCfg c (some .cmpN)
                (c.tm.initialState, { e with o1 := some b1, o2 := some b1, cls := stepClass e.cls b1 })
                (liftStk c.tm (b1 :: true :: bak) [] (delimit tl1 ++ a1)
                  (inputStk c.tm ((delimit tl2 ++ a2).map c.inputAlphabet.invFun)))) := by
          change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
            (liftStk c.tm bak [] (true :: b1 :: (delimit tl1 ++ a1))
              (inputStk c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b1 ::
                (delimit tl2 ++ a2).map c.inputAlphabet.invFun)))) = _
          congr 1
          simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
            update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
            Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
          simp [mkCfg]
        obtain ⟨k, rem1, rem2, bak', e', hk, hr1, hr2, hbak, hans, hrun⟩ :=
          ih tl2 (b1 :: true :: bak)
            { e with o1 := some b1, o2 := some b1, cls := stepClass e.cls b1 } htl
        refine ⟨k + 1, rem1, rem2, bak', e', by simp; omega,
          by simp [delimit] at hr1 ⊢; omega,
          by simp [delimit] at hr2 ⊢; omega,
          by simp [delimit] at hbak ⊢; omega,
          hans, ?_⟩
        rw [Function.iterate_succ_apply, flip_bind_some, hstep]
        exact hrun
      · refine ⟨1, delimit tl1 ++ a1, delimit tl2 ++ a2, b2 :: true :: bak,
          { e with o1 := some b1, o2 := some b2, ans := false },
          by simp, by simp [delimit]; omega, by simp [delimit]; omega, by simp [delimit],
          rfl, ?_⟩
        simp only [Function.iterate_one, flip_bind_some, delimit, List.cons_append, List.map_cons]
        change some (TM2.stepAux (cmpNStmt c) (c.tm.initialState, e)
          (liftStk c.tm bak [] (true :: b1 :: (delimit tl1 ++ a1))
            (inputStk c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b2 ::
              (delimit tl2 ++ a2).map c.inputAlphabet.invFun)))) = _
        congr 1
        simp only [cmpNStmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
          update_inputStk_self, update_liftStk_backup, inputStk_self, List.head?_cons,
          Option.map_some, inputAlphabet_inv, Option.getD_some, List.tail_cons]
        have hbeq : ((some b1 == some b2) : Bool) = false := by simp [hb]
        simp [hbeq, mkCfg]

private lemma step_check2 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak : List Bool) (x0 x1 y0 y1 : Bool) (xs ys : List Bool) (e : ExtraState) :
    (wrapTM c).step
      (mkCfg c (some .check2) (c.tm.initialState, e)
        (liftStk c.tm bak [] (x0 :: x1 :: xs)
          (inputStk c.tm ((y0 :: y1 :: ys).map c.inputAlphabet.invFun)))) =
      some (mkCfg c (some .drainK0)
        (c.tm.initialState, { e with o1 := some x1, o2 := some y1, ans := (x1 == y1) })
        (liftStk c.tm bak [] xs (inputStk c.tm (ys.map c.inputAlphabet.invFun)))) := by
  change some (TM2.stepAux (check2Stmt c) (c.tm.initialState, e)
    (liftStk c.tm bak [] (x0 :: x1 :: xs)
      (inputStk c.tm (c.inputAlphabet.invFun y0 :: c.inputAlphabet.invFun y1 ::
        ys.map c.inputAlphabet.invFun)))) = _
  congr 1
  simp only [check2Stmt, TM2.stepAux, liftStk, update_liftStk_g1, update_liftStk_orig,
    update_inputStk_self, inputStk_self, List.head?_cons, Option.map_some,
    inputAlphabet_inv, List.tail_cons]
  simp [mkCfg]

private lemma iterate_drainK0 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak g1 rem : List Bool) (e : ExtraState) :
    ∃ e', e'.ans = e.ans ∧
      (flip bind (wrapTM c).step)^[rem.length + 1]
        (some (mkCfg c (some .drainK0) (c.tm.initialState, e)
          (liftStk c.tm bak [] g1 (inputStk c.tm (rem.map c.inputAlphabet.invFun))))) =
        some (mkCfg c (some .drainG1) (c.tm.initialState, e')
          (liftStk c.tm bak [] g1 (fun _ => []))) := by
  induction rem generalizing e with
  | nil =>
    refine ⟨{ e with o1 := none }, rfl, ?_⟩
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some, List.map_nil]
    change some (TM2.stepAux (drainK0Stmt c) (c.tm.initialState, e)
      (liftStk c.tm bak [] g1 (inputStk c.tm []))) = _
    congr 1
    simp only [drainK0Stmt, TM2.stepAux, liftStk, inputStk_self, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil]
    rw [update_liftStk_orig, update_inputStk_self, inputStk_nil]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .drainK0) (c.tm.initialState, e)
            (liftStk c.tm bak [] g1 (inputStk c.tm ((hd :: tl).map c.inputAlphabet.invFun)))) =
          some (mkCfg c (some .drainK0) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm bak [] g1 (inputStk c.tm (tl.map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (drainK0Stmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] g1
          (inputStk c.tm (c.inputAlphabet.invFun hd :: tl.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [drainK0Stmt, TM2.stepAux, liftStk, inputStk_self, List.head?_cons, Option.map_some,
        inputAlphabet_inv, Option.isSome_some, Bool.cond_true, List.tail_cons,
        update_liftStk_orig, update_inputStk_self]
      rfl
    rw [hstep]
    exact ih { e with o1 := some hd }

private lemma iterate_drainG1 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak rem : List Bool) (e : ExtraState) :
    ∃ e', e'.ans = e.ans ∧
      (flip bind (wrapTM c).step)^[rem.length + 1]
        (some (mkCfg c (some .drainG1) (c.tm.initialState, e)
          (liftStk c.tm bak [] rem (fun _ => [])))) =
        some (mkCfg c (some .drainBackup) (c.tm.initialState, e')
          (liftStk c.tm bak [] [] (fun _ => []))) := by
  induction rem generalizing e with
  | nil =>
    refine ⟨{ e with o1 := none }, rfl, ?_⟩
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (drainG1Stmt c) (c.tm.initialState, e)
      (liftStk c.tm bak [] [] (fun _ => []))) = _
    congr 1
    simp only [drainG1Stmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_g1]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .drainG1) (c.tm.initialState, e)
            (liftStk c.tm bak [] (hd :: tl) (fun _ => []))) =
          some (mkCfg c (some .drainG1) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm bak [] tl (fun _ => []))) := by
      change some (TM2.stepAux (drainG1Stmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (hd :: tl) (fun _ => []))) = _
      congr 1
      simp only [drainG1Stmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      rw [update_liftStk_g1]
      rfl
    rw [hstep]
    exact ih { e with o1 := some hd }

private lemma iterate_drainBackup {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak : List Bool) (e : ExtraState) :
    (flip bind (wrapTM c).step)^[bak.length + 1]
      (some (mkCfg c (some .drainBackup) (c.tm.initialState, e)
        (liftStk c.tm bak [] [] (fun _ => [])))) =
      some (haltList (wrapTM c) [c.outputAlphabet.invFun e.ans]) := by
  induction bak generalizing e with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (drainBackupStmt c) (c.tm.initialState, e)
      (liftStk c.tm [] [] [] (fun _ => []))) = _
    congr 1
    simp only [drainBackupStmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_backup, update_liftStk_orig]
    exact haltList_wrapTM_of_update c (c.outputAlphabet.invFun e.ans)
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .drainBackup) (c.tm.initialState, e)
            (liftStk c.tm (hd :: tl) [] [] (fun _ => []))) =
          some (mkCfg c (some .drainBackup) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm tl [] [] (fun _ => []))) := by
      change some (TM2.stepAux (drainBackupStmt c) (c.tm.initialState, e)
        (liftStk c.tm (hd :: tl) [] [] (fun _ => []))) = _
      congr 1
      simp only [drainBackupStmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      rw [update_liftStk_backup]
      rfl
    rw [hstep]
    exact ih { e with o1 := some hd }

private lemma iterate_clearG1 {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak rem : List Bool) (S : ∀ k, List (c.tm.Γ k)) (e : ExtraState) :
    ∃ e',
      (flip bind (wrapTM c).step)^[rem.length + 1]
        (some (mkCfg c (some .clearG1) (c.tm.initialState, e)
          (liftStk c.tm bak [] rem S))) =
        some (mkCfg c (some .restore) (c.tm.initialState, e')
          (liftStk c.tm bak [] [] S)) := by
  induction rem generalizing e with
  | nil =>
    refine ⟨{ e with o1 := none }, ?_⟩
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (clearG1Stmt c) (c.tm.initialState, e)
      (liftStk c.tm bak [] [] S)) = _
    congr 1
    simp only [clearG1Stmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_g1]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .clearG1) (c.tm.initialState, e)
            (liftStk c.tm bak [] (hd :: tl) S)) =
          some (mkCfg c (some .clearG1) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm bak [] tl S)) := by
      change some (TM2.stepAux (clearG1Stmt c) (c.tm.initialState, e)
        (liftStk c.tm bak [] (hd :: tl) S)) = _
      congr 1
      simp only [clearG1Stmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      rw [update_liftStk_g1]
      rfl
    rw [hstep]
    exact ih { e with o1 := some hd }

private lemma iterate_restore {b : FiniteGraph × FiniteGraph → Bool}
    (c : TM2ComputableInPolyTime encodeGraphPair encodeBool b)
    (bak acc : List Bool) (e : ExtraState) :
    (flip bind (wrapTM c).step)^[bak.length + 1]
      (some (mkCfg c (some .restore) (c.tm.initialState, e)
        (liftStk c.tm bak [] [] (inputStk c.tm (acc.map c.inputAlphabet.invFun))))) =
      some (liftCfg c (initList c.tm ((bak.reverse ++ acc).map c.inputAlphabet.invFun))) := by
  induction bak generalizing acc e with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      List.reverse_nil, List.nil_append]
    rw [initList_orig_eq]
    change some (TM2.stepAux (restoreStmt c) (c.tm.initialState, e)
      (liftStk c.tm [] [] [] (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) = _
    congr 1
    simp only [restoreStmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_backup]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c).step
          (mkCfg c (some .restore) (c.tm.initialState, e)
            (liftStk c.tm (hd :: tl) [] [] (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) =
          some (mkCfg c (some .restore) (c.tm.initialState, { e with o1 := some hd })
            (liftStk c.tm tl [] [] (inputStk c.tm ((hd :: acc).map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (restoreStmt c) (c.tm.initialState, e)
        (liftStk c.tm (hd :: tl) [] [] (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [restoreStmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons, List.map_cons]
      rw [update_liftStk_backup, update_liftStk_orig]
      simp only [liftStk, inputStk_self, update_inputStk_self]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (hd :: acc) { e with o1 := some hd }

private lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    simp only [delimit, List.length_cons, ih]
    omega

private lemma adjBits_of_eq_two (G : FiniteGraph) (h : G.n = 2) :
    ∃ x0 x2 x3 : Bool,
      adjBits G =
        x0 :: @decide (G.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) ::
          x2 :: x3 :: [] := by
  cases G with
  | mk n g =>
    dsimp only at h
    subst h
    refine ⟨@decide (g.Adj 0 0) (Classical.propDecidable _),
      @decide (g.Adj 1 0) (Classical.propDecidable _),
      @decide (g.Adj 1 1) (Classical.propDecidable _), ?_⟩
    classical
    simp only [adjBits, List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl

private lemma beq_decide_eq_decide_iff (P Q : Prop) :
    (@decide P (Classical.propDecidable _) == @decide Q (Classical.propDecidable _)) =
      @decide (P ↔ Q) (Classical.propDecidable _) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

end OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R4.H1 := by
  intro b ⟨c⟩
  refine ⟨{
    tm := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet
    time := c.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 7
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨g, h⟩
  set s := OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair (g, h)
  set g1 := OMA.S_wpc_graph_isomorphism_in_p.encodeGraph g
  set g2 := OMA.S_wpc_graph_isomorphism_in_p.encodeGraph h
  set n1 := Computability.encodeNat g.n
  set n2 := Computability.encodeNat h.n
  set a1 := OMA.S_wpc_graph_isomorphism_in_p.adjBits g
  set a2 := OMA.S_wpc_graph_isomorphism_in_p.adjBits h
  have hs_eq : s = OMA.S_wpc_graph_isomorphism_in_p.delimit g1 ++ g2 := rfl
  have hg1_eq : g1 = OMA.S_wpc_graph_isomorphism_in_p.delimit n1 ++ a1 := rfl
  have hg2_eq : g2 = OMA.S_wpc_graph_isomorphism_in_p.delimit n2 ++ a2 := rfl
  have hlen_s : s.length = 2 * g1.length + 1 + g2.length := by
    rw [hs_eq, List.length_append, OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
  have hlen_g1 : g1.length = 2 * n1.length + 1 + a1.length := by
    rw [hg1_eq, List.length_append, OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
  have hlen_g2 : g2.length = 2 * n2.length + 1 + a2.length := by
    rw [hg2_eq, List.length_append, OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
  have hbound_poly :
      (c.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 7).eval s.length =
        c.time.eval s.length + 6 * s.length + 7 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hex :
      ∃ steps : ℕ,
        steps ≤ (c.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 7).eval s.length ∧
        (flip bind (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c).step)^[steps]
          (some (Turing.initList (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c)
            (s.map c.inputAlphabet.invFun))) =
          Option.map (Turing.haltList (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c))
            (some (List.map c.outputAlphabet.invFun
              (OMA.S_wpc_graph_isomorphism_in_p.encodeBool
                (if hneq : g.n = h.n then
                  if g.n ≤ 1 then true
                  else if h2 : g.n = 2 then
                    @decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
                      h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _)
                  else b (g, h)
                else false)))) := by
    -- Phase 1: split1
    obtain ⟨e1, hSplit⟩ := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_split1 c g1 g2 [] []
      OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.initExtra
    have hPhase1 :
        (flip bind (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c).step)^[g1.length + 1]
          (some (Turing.initList (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c)
            (s.map c.inputAlphabet.invFun))) =
          some (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.mkCfg c (some .revG1)
            (c.tm.initialState, e1)
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.liftStk c.tm
              (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse g1.reverse []
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm (g2.map c.inputAlphabet.invFun)))) := by
      rw [OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.initList_wrapTM, hs_eq]
      simpa using hSplit
    -- Phase 2: revG1
    obtain ⟨e2, he2_cls, hRev⟩ := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_revG1 c
      (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse g1.reverse []
      (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm (g2.map c.inputAlphabet.invFun)) e1
    have hPhase2 :
        (flip bind (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c).step)^[g1.length + 1]
          (some (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.mkCfg c (some .revG1)
            (c.tm.initialState, e1)
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.liftStk c.tm
              (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse g1.reverse []
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm (g2.map c.inputAlphabet.invFun))))) =
          some (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.mkCfg c (some .cmpN)
            (c.tm.initialState, e2)
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.liftStk c.tm
              (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse []
              (OMA.S_wpc_graph_isomorphism_in_p.delimit n1 ++ a1)
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm
                ((OMA.S_wpc_graph_isomorphism_in_p.delimit n2 ++ a2).map c.inputAlphabet.invFun)))) := by
      rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hRev
      exact hRev
    have hP12 := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hPhase1 hPhase2
    -- Split on whether g.n = h.n
    by_cases hneq : g.n = h.n
    · rw [dif_pos hneq]
      have hn_eq : n1 = n2 := by simp only [n1, n2, hneq]
      rw [← hn_eq] at hP12
      obtain ⟨e3, he3_ans, hCmp⟩ :=
        OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_cmpN_eq c n1 a1 a2
          (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse e2
      rw [he2_cls] at he3_ans hCmp
      have hP123 := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP12 hCmp
      have h01_eq := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.foldl_stepClass_encodeNat_s0_or_s1 g.n
      have h2_eq := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.foldl_stepClass_encodeNat_s2 g.n
      by_cases hle1 : g.n ≤ 1
      · rw [if_pos hle1]
        have hcond01 : (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s0 ||
            n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s1) = true := by
          simpa [n1, hle1] using h01_eq
        have htgt : OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass (Λ := c.tm.Λ)
            (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0) = .drainK0 := by
          simp [OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass, hcond01]
        have hans : e3.ans = true := he3_ans hcond01
        rw [htgt] at hP123
        set bak3 := (OMA.S_wpc_graph_isomorphism_in_p.delimit n1).reverse ++
          (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse
        obtain ⟨e4, he4_ans, hDK⟩ :=
          OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainK0 c bak3 a1 a2 e3
        obtain ⟨e5, he5_ans, hDG⟩ :=
          OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainG1 c bak3 a1 e4
        have hDB := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainBackup c bak3 e5
        have hAll := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
          (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP123 hDK) hDG)
          hDB
        refine ⟨(g1.length + 1) + (g1.length + 1) + (n1.length + 1) + (a2.length + 1) +
            (a1.length + 1) + (bak3.length + 1), ?_, ?_⟩
        · have hlen_bak3 : bak3.length = (2 * n1.length + 1) + (2 * g1.length + 1) := by
            simp only [bak3, List.length_append, List.length_reverse,
              OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
          have hn2_len : n2.length = n1.length := by rw [← hn_eq]
          rw [hbound_poly]
          omega
        · simpa [he5_ans, he4_ans, hans, OMA.S_wpc_graph_isomorphism_in_p.encodeBool] using hAll
      · rw [if_neg hle1]
        have hcond01 : (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s0 ||
            n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s1) = false := by
          simpa [n1, hle1] using h01_eq
        by_cases h2 : g.n = 2
        · rw [dif_pos h2]
          have hcond2 : (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s2) = true := by
            simpa [n1, h2] using h2_eq
          have htgt : OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass (Λ := c.tm.Λ)
              (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0) = .check2 := by
            simp [OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass, hcond01, hcond2]
          rw [htgt] at hP123
          set bak3 := (OMA.S_wpc_graph_isomorphism_in_p.delimit n1).reverse ++
            (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse
          obtain ⟨x0, x2, x3, hx⟩ := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.adjBits_of_eq_two g h2
          obtain ⟨y0, y2, y3, hy⟩ := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.adjBits_of_eq_two h (hneq.symm.trans h2)
          have hCheck :
              (flip bind (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.wrapTM c).step)^[1]
                (some (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.mkCfg c (some .check2)
                  (c.tm.initialState, e3)
                  (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.liftStk c.tm bak3 [] a1
                    (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm (a2.map c.inputAlphabet.invFun))))) =
                some (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.mkCfg c (some .drainK0)
                  (c.tm.initialState,
                    { e3 with
                      o1 := some (@decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _))
                      o2 := some (@decide (h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _))
                      ans := (@decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) ==
                        @decide (h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _)) })
                  (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.liftStk c.tm bak3 [] [x2, x3]
                    (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm ([y2, y3].map c.inputAlphabet.invFun)))) := by
            simp only [Function.iterate_one, OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.flip_bind_some]
            rw [show a1 = x0 :: @decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) :: x2 :: x3 :: [] from hx,
                show a2 = y0 :: @decide (h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) :: y2 :: y3 :: [] from hy]
            exact OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.step_check2 c bak3 _ _ _ _ [x2, x3] [y2, y3] e3
          set e3' : OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.ExtraState :=
            { e3 with
              o1 := some (@decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _))
              o2 := some (@decide (h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _))
              ans := (@decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) ==
                @decide (h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _)) }
          obtain ⟨e4, he4_ans, hDK⟩ :=
            OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainK0 c bak3 [x2, x3] [y2, y3] e3'
          obtain ⟨e5, he5_ans, hDG⟩ :=
            OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainG1 c bak3 [x2, x3] e4
          have hDB := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainBackup c bak3 e5
          have hAll := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
                (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP123 hCheck) hDK) hDG)
            hDB
          refine ⟨(g1.length + 1) + (g1.length + 1) + (n1.length + 1) + 1 +
              ([y2, y3].length + 1) + ([x2, x3].length + 1) + (bak3.length + 1), ?_, ?_⟩
          · have hlen_bak3 : bak3.length = (2 * n1.length + 1) + (2 * g1.length + 1) := by
              simp only [bak3, List.length_append, List.length_reverse,
                OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
            have hlen_a1 : a1.length = 4 := by rw [show a1 = _ from hx]; rfl
            have hlen_a2 : a2.length = 4 := by rw [show a2 = _ from hy]; rfl
            have hn2_len : n2.length = n1.length := by rw [← hn_eq]
            simp only [List.length_cons, List.length_nil]
            rw [hbound_poly]
            omega
          · have hans_eq : e5.ans =
                @decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
                  h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) := by
              rw [he5_ans, he4_ans]
              exact OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.beq_decide_eq_decide_iff _ _
            simpa [hans_eq, OMA.S_wpc_graph_isomorphism_in_p.encodeBool] using hAll
        · rw [dif_neg h2]
          have hcond2 : (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0 == .s2) = false := by
            simpa [n1, h2] using h2_eq
          have htgt : OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass (Λ := c.tm.Λ)
              (n1.foldl OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.stepClass .s0) = .clearG1 := by
            simp [OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.targetOfClass, hcond01, hcond2]
          rw [htgt] at hP123
          set bak3 := (OMA.S_wpc_graph_isomorphism_in_p.delimit n1).reverse ++
            (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse
          obtain ⟨e4, hClear⟩ :=
            OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_clearG1 c bak3 a1
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.inputStk c.tm (a2.map c.inputAlphabet.invFun)) e3
          have hRest := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_restore c bak3 a2 e4
          have hbak_rev : bak3.reverse ++ a2 = s := by
            simp only [bak3, List.reverse_append, List.reverse_reverse, hs_eq, hg2_eq, ← hn_eq,
              List.append_assoc]
          rw [hbak_rev] at hRest
          have hrun := c.outputsFun (g, h)
          have hSim := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_liftCfg c
            hrun.steps hrun.evals_in_steps
          rw [OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.haltList_orig_eq] at hSim
          have hAll := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
            (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
              (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP123 hClear) hRest)
            hSim
          refine ⟨(g1.length + 1) + (g1.length + 1) + (n1.length + 1) + (a1.length + 1) +
              (bak3.length + 1) + hrun.steps, ?_, hAll⟩
          have hlen_bak3 : bak3.length = (2 * n1.length + 1) + (2 * g1.length + 1) := by
            simp only [bak3, List.length_append, List.length_reverse,
              OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit]
          have hn2_len : n2.length = n1.length := by rw [← hn_eq]
          have hle : hrun.steps ≤ c.time.eval s.length := hrun.steps_le_m
          rw [hbound_poly]
          omega
    · rw [dif_neg hneq]
      have hn_ne : n1 ≠ n2 := fun h => hneq (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.encodeNat_injective h)
      obtain ⟨k, rem1, rem2, bak', e3, hk, hr1, hr2, hbak', hans, hCmp⟩ :=
        OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_cmpN_ne c n1 n2 a1 a2
          (OMA.S_wpc_graph_isomorphism_in_p.delimit g1).reverse e2 hn_ne
      have hP123 := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP12 hCmp
      obtain ⟨e4, he4_ans, hDK⟩ :=
        OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainK0 c bak' rem1 rem2 e3
      obtain ⟨e5, he5_ans, hDG⟩ :=
        OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainG1 c bak' rem1 e4
      have hDB := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_drainBackup c bak' e5
      have hAll := OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
        (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _
          (OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.iterate_add_apply_bind _ _ _ hP123 hDK) hDG)
        hDB
      refine ⟨(g1.length + 1) + (g1.length + 1) + k + (rem2.length + 1) +
          (rem1.length + 1) + (bak'.length + 1), ?_, ?_⟩
      · simp only [List.length_append, List.length_reverse,
          OMA.R_wpc_graph_isomorphism_in_p_R4.H1Proof.length_delimit] at hr1 hr2 hbak'
        rw [hbound_poly]
        omega
      · simpa [he5_ans, he4_ans, hans, OMA.S_wpc_graph_isomorphism_in_p.encodeBool] using hAll
  exact {
    steps := Classical.choose hex
    evals_in_steps := (Classical.choose_spec hex).2
    steps_le_m := (Classical.choose_spec hex).1
  }
