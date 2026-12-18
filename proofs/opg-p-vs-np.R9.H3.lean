import OMAReductions.R_opg_p_vs_np_R9
import Mathlib

open Computability Turing StateTransition

namespace OMA.R_opg_p_vs_np_R9.H3Proof

private inductive K' (K : Type)
  | orig (k : K)
  | backup
  | out
  deriving DecidableEq

private def K'Equiv (K : Type) : K' K ≃ K ⊕ Bool where
  toFun
    | .orig k => Sum.inl k
    | .backup => Sum.inr false
    | .out => Sum.inr true
  invFun
    | Sum.inl k => .orig k
    | Sum.inr false => .backup
    | Sum.inr true => .out
  left_inv := fun k => by cases k <;> rfl
  right_inv := fun s => by
    rcases s with k | b
    · rfl
    · cases b <;> rfl

private instance instFintypeK' {K : Type} [Fintype K] : Fintype (K' K) :=
  Fintype.ofEquiv (K ⊕ Bool) (K'Equiv K).symm

private inductive Λ' (Λ : Type)
  | orig (l : Λ)
  | copyToBackup
  | restoreInput
  | post
  | drainBackup
  | copyOut
  deriving DecidableEq

private def Λ'Equiv (Λ : Type) : Λ' Λ ≃ Λ ⊕ Fin 5 where
  toFun
    | .orig l => Sum.inl l
    | .copyToBackup => Sum.inr 0
    | .restoreInput => Sum.inr 1
    | .post => Sum.inr 2
    | .drainBackup => Sum.inr 3
    | .copyOut => Sum.inr 4
  invFun
    | Sum.inl l => .orig l
    | Sum.inr 0 => .copyToBackup
    | Sum.inr 1 => .restoreInput
    | Sum.inr 2 => .post
    | Sum.inr 3 => .drainBackup
    | Sum.inr 4 => .copyOut
  left_inv := fun l => by cases l <;> rfl
  right_inv := fun s => by
    rcases s with l | i
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeΛ' {Λ : Type} [Fintype Λ] : Fintype (Λ' Λ) :=
  Fintype.ofEquiv (Λ ⊕ Fin 5) (Λ'Equiv Λ).symm

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => TM2.Stmt.push k (fun _ => x) (pushList k xs q)

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil =>
    simp [pushList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev liftΓ (tm : FinTM2) : K' tm.K → Type
  | .orig k => tm.Γ k
  | .backup => Bool
  | .out => Bool

private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (Λ' tm.Λ) (tm.σ × Option Bool)
  | .push k f q => .push (.orig k) (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek (.orig k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop (.orig k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => .orig (f s.1))
  | .halt => .goto (fun _ => .post)

private def liftStk (tm : FinTM2) (bak out : List Bool) (S : ∀ k, List (tm.Γ k)) :
    ∀ k', List (liftΓ tm k')
  | .orig k => S k
  | .backup => bak
  | .out => out

private lemma update_liftStk_orig (tm : FinTM2) (bak out : List Bool) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (liftStk tm bak out S) (.orig k) xs =
      liftStk tm bak out (Function.update S k xs) := by
  funext k'
  cases k' with
  | backup =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | out =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | orig j =>
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      dsimp only [liftStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private lemma update_liftStk_backup (tm : FinTM2) (bak out bak' : List Bool)
    (S : ∀ k, List (tm.Γ k)) :
    Function.update (liftStk tm bak out S) .backup bak' =
      liftStk tm bak' out S := by
  funext k'
  cases k' with
  | orig j =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | backup =>
    rw [Function.update_self]
    rfl
  | out =>
    rw [Function.update_of_ne (by simp)]
    rfl

private lemma update_liftStk_out (tm : FinTM2) (bak out out' : List Bool)
    (S : ∀ k, List (tm.Γ k)) :
    Function.update (liftStk tm bak out S) .out out' =
      liftStk tm bak out' S := by
  funext k'
  cases k' with
  | orig j =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | backup =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | out =>
    rw [Function.update_self]
    rfl

private def copyToBackupStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × Option Bool) :=
  TM2.Stmt.pop (.orig c.tm.k₀) (fun s o => (s.1, o.map c.inputAlphabet))
    (TM2.Stmt.branch (fun s => s.2.isSome)
      (TM2.Stmt.push .backup (fun s => s.2.getD false)
        (TM2.Stmt.push .out (fun s => s.2.getD false)
          (TM2.Stmt.goto (fun _ => .copyToBackup))))
      (TM2.Stmt.goto (fun _ => .restoreInput)))

private def restoreInputStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × Option Bool) :=
  TM2.Stmt.pop .out (fun s o => (s.1, o))
    (TM2.Stmt.branch (fun s => s.2.isSome)
      (TM2.Stmt.push (.orig c.tm.k₀) (fun s => c.inputAlphabet.invFun (s.2.getD false))
        (TM2.Stmt.goto (fun _ => .restoreInput)))
      (TM2.Stmt.load (fun _ => (c.tm.initialState, none))
        (TM2.Stmt.goto (fun _ => .orig c.tm.main))))

private def postStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) : TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × Option Bool) :=
  TM2.Stmt.pop (.orig c.tm.k₁) (fun s o => (s.1, o.map c.outputAlphabet))
    (TM2.Stmt.branch (fun s => s.2 == some b)
      (TM2.Stmt.goto (fun _ => .drainBackup))
      (TM2.Stmt.goto (fun _ => .copyOut)))

private def drainBackupStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (a : List Bool) : TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × Option Bool) :=
  TM2.Stmt.pop .backup (fun s o => (s.1, o))
    (TM2.Stmt.branch (fun s => s.2.isSome)
      (TM2.Stmt.goto (fun _ => .drainBackup))
      (pushList .out a.reverse
        (TM2.Stmt.load (fun _ => (c.tm.initialState, none)) TM2.Stmt.halt)))

private def copyOutStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D) :
    TM2.Stmt (liftΓ c.tm) (Λ' c.tm.Λ) (c.tm.σ × Option Bool) :=
  TM2.Stmt.pop .backup (fun s o => (s.1, o))
    (TM2.Stmt.branch (fun s => s.2.isSome)
      (TM2.Stmt.push .out (fun s => s.2.getD false)
        (TM2.Stmt.goto (fun _ => .copyOut)))
      (TM2.Stmt.load (fun _ => (c.tm.initialState, none)) TM2.Stmt.halt))

private abbrev wrapTM {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) : FinTM2 where
  K := K' c.tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeK' c.tm.K c.tm.kFin
  k₀ := .orig c.tm.k₀
  k₁ := .out
  Γ := liftΓ c.tm
  Λ := Λ' c.tm.Λ
  main := .copyToBackup
  ΛFin := @instFintypeΛ' c.tm.Λ c.tm.ΛFin
  σ := c.tm.σ × Option Bool
  initialState := (c.tm.initialState, none)
  σFin := @instFintypeProd c.tm.σ (Option Bool) c.tm.σFin inferInstance
  Γk₀Fin := c.tm.Γk₀Fin
  m
    | .orig l => liftStmt c.tm (c.tm.m l)
    | .copyToBackup => copyToBackupStmt c
    | .restoreInput => restoreInputStmt c
    | .post => postStmt c b
    | .drainBackup => drainBackupStmt c a
    | .copyOut => copyOutStmt c

private def mkCfg {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) (l : Option (Λ' c.tm.Λ)) (v : c.tm.σ × Option Bool)
    (stk : ∀ k', List (liftΓ c.tm k')) : (wrapTM c b a).Cfg :=
  ⟨l, v, stk⟩

private def liftCfg {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) (bak : List Bool) (cfg : c.tm.Cfg) : (wrapTM c b a).Cfg where
  l := some (cfg.l.elim .post .orig)
  var := (cfg.var, none)
  stk := liftStk c.tm bak [] cfg.stk

private lemma stepAux_liftStmt {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) :
    TM2.stepAux (liftStmt c.tm q) (v, none) (liftStk c.tm bak [] S) =
      liftCfg c b a bak (TM2.stepAux q v S) := by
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
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (wrapTM c b a).step (liftCfg c b a bak cfg) = some (liftCfg c b a bak cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c b a bak (c.tm.m l) v S)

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

private lemma iterate_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM c b a).step)^[n] (some (liftCfg c b a bak cfg)) =
      some (liftCfg c b a bak cfg') := by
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
      change (flip bind (wrapTM c b a).step)^[n]
        ((wrapTM c b a).step (liftCfg c b a bak cfg)) = _
      rw [step_liftCfg c b a bak hstep]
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

private lemma initList_wrapTM {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (s : List (c.tm.Γ c.tm.k₀)) :
    initList (wrapTM c b a) s =
      mkCfg c b a (some .copyToBackup) (c.tm.initialState, none)
        (liftStk c.tm [] [] (inputStk c.tm s)) := by
  simp only [initList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | backup => rfl
  | out => rfl
  | orig k =>
    by_cases hk : k = c.tm.k₀
    · subst hk
      dsimp only [liftStk, inputStk]
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · dsimp only [liftStk, inputStk]
      rw [dif_neg (by simp [hk]), dif_neg hk]

private lemma initList_orig_eq {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) (s : List (c.tm.Γ c.tm.k₀)) :
    liftCfg c b a bak (initList c.tm s) =
      mkCfg c b a (some (.orig c.tm.main)) (c.tm.initialState, none)
        (liftStk c.tm bak [] (inputStk c.tm s)) := by
  simp only [liftCfg, initList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | backup => rfl
  | out => rfl
  | orig k =>
    by_cases hk : k = c.tm.k₀
    · subst hk
      dsimp only [liftStk, inputStk]
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · dsimp only [liftStk, inputStk]
      rw [dif_neg hk, dif_neg hk]

private lemma iterate_copyToBackup {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (rem acc : List Bool) (v : Option Bool) :
    (flip bind (wrapTM c b a).step)^[rem.length + 1]
      (some (mkCfg c b a (some .copyToBackup) (c.tm.initialState, v)
        (liftStk c.tm acc acc (inputStk c.tm (rem.map c.inputAlphabet.invFun))))) =
      some (mkCfg c b a (some .restoreInput) (c.tm.initialState, none)
        (liftStk c.tm (rem.reverse ++ acc) (rem.reverse ++ acc) (fun _ => []))) := by
  induction rem generalizing acc v with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      List.map_nil, List.reverse_nil, List.nil_append]
    change some (TM2.stepAux (copyToBackupStmt c) (c.tm.initialState, v)
      (liftStk c.tm acc acc (inputStk c.tm []))) = _
    congr 1
    simp only [copyToBackupStmt, TM2.stepAux, liftStk, inputStk_self, List.head?_nil,
      Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil]
    rw [update_liftStk_orig, update_inputStk_self, inputStk_nil]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c b a).step
          (mkCfg c b a (some .copyToBackup) (c.tm.initialState, v)
            (liftStk c.tm acc acc
              (inputStk c.tm ((hd :: tl).map c.inputAlphabet.invFun)))) =
          some (mkCfg c b a (some .copyToBackup) (c.tm.initialState, some hd)
            (liftStk c.tm (hd :: acc) (hd :: acc)
              (inputStk c.tm (tl.map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (copyToBackupStmt c) (c.tm.initialState, v)
        (liftStk c.tm acc acc (inputStk c.tm (c.inputAlphabet.invFun hd :: tl.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [copyToBackupStmt, TM2.stepAux, liftStk, inputStk_self, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
      have hhd : c.inputAlphabet (c.inputAlphabet.invFun hd) = hd := c.inputAlphabet.right_inv hd
      rw [hhd, update_liftStk_orig, update_inputStk_self, update_liftStk_backup, update_liftStk_out]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (hd :: acc) (some hd)

private lemma iterate_restoreInput {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak rem acc : List Bool) (v : Option Bool) :
    (flip bind (wrapTM c b a).step)^[rem.length + 1]
      (some (mkCfg c b a (some .restoreInput) (c.tm.initialState, v)
        (liftStk c.tm bak rem (inputStk c.tm (acc.map c.inputAlphabet.invFun))))) =
      some (mkCfg c b a (some (.orig c.tm.main)) (c.tm.initialState, none)
        (liftStk c.tm bak []
          (inputStk c.tm ((rem.reverse ++ acc).map c.inputAlphabet.invFun)))) := by
  induction rem generalizing acc v with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      List.reverse_nil, List.nil_append]
    change some (TM2.stepAux (restoreInputStmt c) (c.tm.initialState, v)
      (liftStk c.tm bak [] (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) = _
    congr 1
    simp only [restoreInputStmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_out]
    rfl
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c b a).step
          (mkCfg c b a (some .restoreInput) (c.tm.initialState, v)
            (liftStk c.tm bak (hd :: tl) (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) =
          some (mkCfg c b a (some .restoreInput) (c.tm.initialState, some hd)
            (liftStk c.tm bak tl
              (inputStk c.tm ((hd :: acc).map c.inputAlphabet.invFun)))) := by
      change some (TM2.stepAux (restoreInputStmt c) (c.tm.initialState, v)
        (liftStk c.tm bak (hd :: tl) (inputStk c.tm (acc.map c.inputAlphabet.invFun)))) = _
      congr 1
      simp only [restoreInputStmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons, List.map_cons]
      rw [update_liftStk_out, update_liftStk_orig]
      simp only [liftStk, inputStk_self, update_inputStk_self]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (hd :: acc) (some hd)

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma step_post {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) (r : Bool) :
    (wrapTM c b a).step (liftCfg c b a bak (haltList c.tm [c.outputAlphabet.invFun r])) =
      some (mkCfg c b a (some (if r = b then .drainBackup else .copyOut))
        (c.tm.initialState, some r)
        (liftStk c.tm bak [] (fun _ => []))) := by
  change some (TM2.stepAux (postStmt c b) (c.tm.initialState, none)
    (liftStk c.tm bak [] (haltList c.tm [c.outputAlphabet.invFun r]).stk)) = _
  congr 1
  simp only [postStmt, TM2.stepAux, liftStk, haltList_stk_self, List.head?_cons, Option.map_some,
    List.tail_cons]
  have hr : c.outputAlphabet (c.outputAlphabet.invFun r) = r := c.outputAlphabet.right_inv r
  rw [hr]
  have hempty :
      Function.update (liftStk c.tm bak [] (haltList c.tm [c.outputAlphabet.invFun r]).stk)
        (.orig c.tm.k₁) [] = liftStk c.tm bak [] (fun _ => []) := by
    rw [update_liftStk_orig]
    congr 1
    funext k
    by_cases hk : k = c.tm.k₁
    · subst hk; rw [Function.update_self]
    · rw [Function.update_of_ne hk]; exact haltList_stk_ne c.tm _ hk
  rw [hempty]
  by_cases hrb : r = b
  · subst hrb
    simp [mkCfg]
  · have hne : ((some r == some b) : Bool) = false := by
      simp [hrb]
    simp [hrb, hne, mkCfg]

private lemma liftStk_out_eq_haltList {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (out : List Bool) :
    mkCfg c b a none (c.tm.initialState, none) (liftStk c.tm [] out (fun _ => [])) =
      haltList (wrapTM c b a) out := by
  dsimp only [haltList, mkCfg]
  congr 1
  funext k'
  cases k' with
  | orig k =>
    rw [dif_neg (by simp)]
    rfl
  | backup =>
    rw [dif_neg (by simp)]
    rfl
  | out =>
    rw [dif_pos rfl]
    rfl

private lemma iterate_drainBackup {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak : List Bool) (v : Option Bool) :
    (flip bind (wrapTM c b a).step)^[bak.length + 1]
      (some (mkCfg c b a (some .drainBackup) (c.tm.initialState, v)
        (liftStk c.tm bak [] (fun _ => [])))) =
      some (haltList (wrapTM c b a) a) := by
  induction bak generalizing v with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (drainBackupStmt c a) (c.tm.initialState, v)
      (liftStk c.tm [] [] (fun _ => []))) = _
    congr 1
    simp only [drainBackupStmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, stepAux_pushList, List.reverse_reverse]
    rw [update_liftStk_backup, update_liftStk_out]
    simp only [liftStk, List.append_nil]
    exact liftStk_out_eq_haltList c b a a
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c b a).step
          (mkCfg c b a (some .drainBackup) (c.tm.initialState, v)
            (liftStk c.tm (hd :: tl) [] (fun _ => []))) =
          some (mkCfg c b a (some .drainBackup) (c.tm.initialState, some hd)
            (liftStk c.tm tl [] (fun _ => []))) := by
      change some (TM2.stepAux (drainBackupStmt c a) (c.tm.initialState, v)
        (liftStk c.tm (hd :: tl) [] (fun _ => []))) = _
      congr 1
      simp only [drainBackupStmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      rw [update_liftStk_backup]
      rfl
    rw [hstep]
    exact ih (some hd)

private lemma iterate_copyOut {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (b : Bool) (a : List Bool)
    (bak out : List Bool) (v : Option Bool) :
    (flip bind (wrapTM c b a).step)^[bak.length + 1]
      (some (mkCfg c b a (some .copyOut) (c.tm.initialState, v)
        (liftStk c.tm bak out (fun _ => [])))) =
      some (haltList (wrapTM c b a) (bak.reverse ++ out)) := by
  induction bak generalizing out v with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
      List.reverse_nil, List.nil_append]
    change some (TM2.stepAux (copyOutStmt c) (c.tm.initialState, v)
      (liftStk c.tm [] out (fun _ => []))) = _
    congr 1
    simp only [copyOutStmt, TM2.stepAux, liftStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [update_liftStk_backup]
    exact liftStk_out_eq_haltList c b a out
  | cons hd tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, flip_bind_some]
    have hstep :
        (wrapTM c b a).step
          (mkCfg c b a (some .copyOut) (c.tm.initialState, v)
            (liftStk c.tm (hd :: tl) out (fun _ => []))) =
          some (mkCfg c b a (some .copyOut) (c.tm.initialState, some hd)
            (liftStk c.tm tl (hd :: out) (fun _ => []))) := by
      change some (TM2.stepAux (copyOutStmt c) (c.tm.initialState, v)
        (liftStk c.tm (hd :: tl) out (fun _ => []))) = _
      congr 1
      simp only [copyOutStmt, TM2.stepAux, liftStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons]
      rw [update_liftStk_backup, update_liftStk_out]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (hd :: out) (some hd)

end OMA.R_opg_p_vs_np_R9.H3Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R9.H3 := by
  intro D ⟨c⟩ b a
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a
    inputAlphabet := c.inputAlphabet
    outputAlphabet := Equiv.refl Bool
    time := c.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 4
    outputsFun := fun x => ?_
  }⟩
  have hrun : EvalsToInTime c.tm.step
      (initList c.tm (List.map c.inputAlphabet.invFun (id x)))
      (Option.map (haltList c.tm) (some (List.map c.outputAlphabet.invFun (encodeBool (D x)))))
      (c.time.eval (id x).length) := c.outputsFun x
  refine {
    steps := (x.length + 1) + (x.length + 1) + hrun.steps + 1 + (x.length + 1)
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · have hA :
        (flip bind (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a).step)^[x.length + 1]
          (some (initList (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a)
            (List.map c.inputAlphabet.invFun x))) =
          some (OMA.R_opg_p_vs_np_R9.H3Proof.mkCfg c b a (some .restoreInput)
            (c.tm.initialState, none)
            (OMA.R_opg_p_vs_np_R9.H3Proof.liftStk c.tm x.reverse x.reverse (fun _ => []))) := by
      rw [OMA.R_opg_p_vs_np_R9.H3Proof.initList_wrapTM]
      simpa using OMA.R_opg_p_vs_np_R9.H3Proof.iterate_copyToBackup c b a x [] none
    have hB :
        (flip bind (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a).step)^[x.length + 1]
          (some (OMA.R_opg_p_vs_np_R9.H3Proof.mkCfg c b a (some .restoreInput)
            (c.tm.initialState, none)
            (OMA.R_opg_p_vs_np_R9.H3Proof.liftStk c.tm x.reverse x.reverse (fun _ => [])))) =
          some (OMA.R_opg_p_vs_np_R9.H3Proof.liftCfg c b a x.reverse
            (initList c.tm (List.map c.inputAlphabet.invFun x))) := by
      rw [OMA.R_opg_p_vs_np_R9.H3Proof.initList_orig_eq]
      have h := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_restoreInput c b a x.reverse x.reverse [] none
      simpa [OMA.R_opg_p_vs_np_R9.H3Proof.inputStk_nil] using h
    have hAB := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_add_apply_bind _ _ _ hA hB
    have hSim := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_liftCfg c b a x.reverse
      hrun.steps hrun.evals_in_steps
    have hABSim := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_add_apply_bind _ _ _ hAB hSim
    have hPost :
        (flip bind (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a).step)^[1]
          (some (OMA.R_opg_p_vs_np_R9.H3Proof.liftCfg c b a x.reverse
            (haltList c.tm (List.map c.outputAlphabet.invFun (encodeBool (D x)))))) =
          some (OMA.R_opg_p_vs_np_R9.H3Proof.mkCfg c b a
            (some (if D x = b then .drainBackup else .copyOut))
            (c.tm.initialState, some (D x))
            (OMA.R_opg_p_vs_np_R9.H3Proof.liftStk c.tm x.reverse [] (fun _ => []))) := by
      simp only [Function.iterate_one, OMA.R_opg_p_vs_np_R9.H3Proof.flip_bind_some]
      exact OMA.R_opg_p_vs_np_R9.H3Proof.step_post c b a x.reverse (D x)
    have hABSimPost := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_add_apply_bind _ _ _ hABSim hPost
    have hFinish :
        (flip bind (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a).step)^[x.length + 1]
          (some (OMA.R_opg_p_vs_np_R9.H3Proof.mkCfg c b a
            (some (if D x = b then .drainBackup else .copyOut))
            (c.tm.initialState, some (D x))
            (OMA.R_opg_p_vs_np_R9.H3Proof.liftStk c.tm x.reverse [] (fun _ => [])))) =
          some (haltList (OMA.R_opg_p_vs_np_R9.H3Proof.wrapTM c b a)
            (if D x = b then a else x)) := by
      by_cases hDb : D x = b
      · simp only [hDb, ↓reduceIte]
        simpa using OMA.R_opg_p_vs_np_R9.H3Proof.iterate_drainBackup c b a x.reverse (some b)
      · simp only [hDb, ↓reduceIte]
        simpa using OMA.R_opg_p_vs_np_R9.H3Proof.iterate_copyOut c b a x.reverse [] (some (D x))
    have hAll := OMA.R_opg_p_vs_np_R9.H3Proof.iterate_add_apply_bind _ _ _ hABSimPost hFinish
    simpa [List.map_id] using hAll
  · have hle := hrun.steps_le_m
    dsimp only [id_eq] at hle
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
