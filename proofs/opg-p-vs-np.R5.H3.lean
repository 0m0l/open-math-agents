import OMAReductions.R_opg_p_vs_np_R5
import Mathlib

open Computability Turing StateTransition OMA.S_opg_p_vs_np

namespace OMA.R_opg_p_vs_np_R5.H3Proof

private inductive AuxK
  | rawIn
  | xrev
  | nStk
  | nTmp
  | acc
  | nextAcc
  deriving DecidableEq

private def auxKEquivFin : AuxK ≃ Fin 6 where
  toFun
    | .rawIn => 0
    | .xrev => 1
    | .nStk => 2
    | .nTmp => 3
    | .acc => 4
    | .nextAcc => 5
  invFun
    | ⟨0, _⟩ => .rawIn
    | ⟨1, _⟩ => .xrev
    | ⟨2, _⟩ => .nStk
    | ⟨3, _⟩ => .nTmp
    | ⟨4, _⟩ => .acc
    | ⟨5, _⟩ => .nextAcc
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxK := Fintype.ofEquiv (Fin 6) auxKEquivFin.symm

private inductive AuxL (k : ℕ)
  | readIn
  | mulPop (j : Fin k)
  | mulAdd (j : Fin k)
  | mulRestore (j : Fin k)
  | mulMove (j : Fin k)
  | drainN
  | emitBudget
  | emitX
  | post

private def auxLEquiv (k : ℕ) : AuxL k ≃ Fin 5 ⊕ (Fin 4 × Fin k) where
  toFun
    | .readIn => Sum.inl 0
    | .drainN => Sum.inl 1
    | .emitBudget => Sum.inl 2
    | .emitX => Sum.inl 3
    | .post => Sum.inl 4
    | .mulPop j => Sum.inr (0, j)
    | .mulAdd j => Sum.inr (1, j)
    | .mulRestore j => Sum.inr (2, j)
    | .mulMove j => Sum.inr (3, j)
  invFun
    | Sum.inl ⟨0, _⟩ => .readIn
    | Sum.inl ⟨1, _⟩ => .drainN
    | Sum.inl ⟨2, _⟩ => .emitBudget
    | Sum.inl ⟨3, _⟩ => .emitX
    | Sum.inl ⟨4, _⟩ => .post
    | Sum.inr (⟨0, _⟩, j) => .mulPop j
    | Sum.inr (⟨1, _⟩, j) => .mulAdd j
    | Sum.inr (⟨2, _⟩, j) => .mulRestore j
    | Sum.inr (⟨3, _⟩, j) => .mulMove j
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, j⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private instance (k : ℕ) : Fintype (AuxL k) := Fintype.ofEquiv _ (auxLEquiv k).symm

private def mulStart (k : ℕ) (j : ℕ) : AuxL k :=
  if h : j < k then .mulPop ⟨j, h⟩ else .drainN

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

private abbrev liftΓ (tm : FinTM2) : tm.K ⊕ AuxK → Type :=
  Sum.rec tm.Γ (fun _ => Bool)

private def liftStmt (tm : FinTM2) (k : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (tm.Λ ⊕ AuxL k) (tm.σ × Option Bool)
  | .push s f q => .push (.inl s) (fun v => f v.1) (liftStmt tm k q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm k q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm k q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm k q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm k q₁) (liftStmt tm k q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .post)

private def auxStmt {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) :
    AuxL k → TM2.Stmt (liftΓ c.tm) (c.tm.Λ ⊕ AuxL k) (c.tm.σ × Option Bool)
  | .readIn =>
    .pop (.inr .rawIn) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .xrev) (fun v => v.2.getD false)
          (.push (.inr .nStk) (fun _ => false)
            (.goto (fun _ => .inr .readIn))))
        (.push (.inr .acc) (fun _ => false)
          (.goto (fun _ => .inr (mulStart k 0)))))
  | .mulPop j =>
    .pop (.inr .acc) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr (.mulAdd j)))
        (.goto (fun _ => .inr (.mulMove j))))
  | .mulAdd j =>
    .pop (.inr .nStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .nTmp) (fun _ => false)
          (.push (.inr .nextAcc) (fun _ => false)
            (.goto (fun _ => .inr (.mulAdd j)))))
        (.goto (fun _ => .inr (.mulRestore j))))
  | .mulRestore j =>
    .pop (.inr .nTmp) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .nStk) (fun _ => false)
          (.goto (fun _ => .inr (.mulRestore j))))
        (.goto (fun _ => .inr (.mulPop j))))
  | .mulMove j =>
    .pop (.inr .nextAcc) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .acc) (fun _ => false)
          (.goto (fun _ => .inr (.mulMove j))))
        (.goto (fun _ => .inr (mulStart k (j.val + 1)))))
  | .drainN =>
    .pop (.inr .nStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainN))
        (pushList (.inl c.tm.k₀) (List.replicate k (c.inputAlphabet.invFun false))
          (.goto (fun _ => .inr .emitBudget))))
  | .emitBudget =>
    .pop (.inr .acc) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .emitBudget)))
        (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .emitX))))
  | .emitX =>
    .pop (.inr .xrev) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl c.tm.k₀) (fun v => c.inputAlphabet.invFun (v.2.getD false))
          (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
            (.goto (fun _ => .inr .emitX))))
        (.load (fun _ => (c.tm.initialState, none))
          (.goto (fun _ => .inl c.tm.main))))
  | .post =>
    .pop (.inl c.tm.k₁) (fun _ _ => (c.tm.initialState, none)) .halt

private abbrev wrapTM {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) : FinTM2 where
  K := c.tm.K ⊕ AuxK
  kDecidableEq := inferInstance
  kFin := @instFintypeSum c.tm.K AuxK c.tm.kFin inferInstance
  k₀ := .inr .rawIn
  k₁ := .inl c.tm.k₁
  Γ := liftΓ c.tm
  Λ := c.tm.Λ ⊕ AuxL k
  main := .inr .readIn
  ΛFin := @instFintypeSum c.tm.Λ (AuxL k) c.tm.ΛFin inferInstance
  σ := c.tm.σ × Option Bool
  initialState := (c.tm.initialState, none)
  σFin := @instFintypeProd c.tm.σ (Option Bool) c.tm.σFin inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => liftStmt c.tm k (c.tm.m l)
    | .inr l => auxStmt c k l

private def mkStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (rawIn xrev nStk nTmp acc nextAcc : List Bool) : ∀ s', List (liftΓ tm s')
  | .inl s => S s
  | .inr .rawIn => rawIn
  | .inr .xrev => xrev
  | .inr .nStk => nStk
  | .inr .nTmp => nTmp
  | .inr .acc => acc
  | .inr .nextAcc => nextAcc

private abbrev liftStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) : ∀ s', List (liftΓ tm s') :=
  mkStk tm S [] [] [] [] [] []

private def singleK₀ (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ s, List (tm.Γ s) :=
  Function.update (fun _ => []) tm.k₀ w

private lemma singleK₀_self (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w tm.k₀ = w := by
  simp [singleK₀]

private lemma update_singleK₀ (tm : FinTM2) (w w' : List (tm.Γ tm.k₀)) :
    Function.update (singleK₀ tm w) tm.k₀ w' = singleK₀ tm w' := by
  simp [singleK₀]

private lemma singleK₀_eq_initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w = (initList tm w).stk := by
  funext s
  dsimp only [singleK₀, initList]
  by_cases h : s = tm.k₀
  · subst h
    rw [Function.update_self, dif_pos rfl]
    rfl
  · rw [Function.update_of_ne h, dif_neg h]

private lemma update_mkStk_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na : List Bool) (s : tm.K) (xs : List (tm.Γ s)) :
    Function.update (mkStk tm S r x n t a na) (.inl s) xs =
      mkStk tm (Function.update S s xs) r x n t a na := by
  funext s'
  cases s' with
  | inr b =>
    rw [Function.update_of_ne (by simp)]
    cases b <;> rfl
  | inl j =>
    by_cases h : j = s
    · subst h
      rw [Function.update_self]
      dsimp only [mkStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [mkStk]
      rw [Function.update_of_ne h]

private lemma update_mkStk_rawIn (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .rawIn) l =
      mkStk tm S l x n t a na := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma update_mkStk_xrev (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .xrev) l =
      mkStk tm S r l n t a na := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma update_mkStk_nStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .nStk) l =
      mkStk tm S r x l t a na := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma update_mkStk_nTmp (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .nTmp) l =
      mkStk tm S r x n l a na := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma update_mkStk_acc (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .acc) l =
      mkStk tm S r x n t l na := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma update_mkStk_nextAcc (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (r x n t a na l : List Bool) :
    Function.update (mkStk tm S r x n t a na) (.inr .nextAcc) l =
      mkStk tm S r x n t a l := by
  funext s'
  rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [mkStk]

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_trans {α : Type*} {f : α → Option α} {a b d : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[m + n] (some a) = some d := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma iterate_one {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  simpa [flip] using h

private lemma iterate_succ_of_step {α : Type*} {f : α → Option α} {a b d : α} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[n + 1] (some a) = some d := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some d
  rw [h1]
  exact h2

private def auxCfg {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (l : AuxL k) (ob : Option Bool) (S : ∀ s, List (c.tm.Γ s))
    (r x n t a na : List Bool) : (wrapTM c k).Cfg where
  l := some (.inr l)
  var := (c.tm.initialState, ob)
  stk := mkStk c.tm S r x n t a na

private def liftCfg {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (cfg : c.tm.Cfg) :
    (wrapTM c k).Cfg where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr .post)
  var := (cfg.var, none)
  stk := liftStk c.tm cfg.stk

private lemma stepAux_liftStmt {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ) (S : ∀ s, List (c.tm.Γ s)) :
    TM2.stepAux (liftStmt c.tm k q) (v, none) (liftStk c.tm S) =
      liftCfg c k (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk, mkStk]
    rw [update_mkStk_inl]
    exact ih v (Function.update S s (f v :: S s))
  | peek s f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk, mkStk]
    exact ih (f v (S s).head?) S
  | pop s f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk, mkStk]
    rw [update_mkStk_inl]
    exact ih (f v (S s).head?) (Function.update S s (S s).tail)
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

private lemma step_liftCfg {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (wrapTM c k).step (liftCfg c k cfg) = some (liftCfg c k cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c k (c.tm.m l) v S)

private lemma iterate_liftCfg {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM c k).step)^[n] (some (liftCfg c k cfg)) =
      some (liftCfg c k cfg') := by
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
      change (flip bind (wrapTM c k).step)^[n] ((wrapTM c k).step (liftCfg c k cfg)) = _
      rw [step_liftCfg c k hstep]
      exact ih h

private lemma initList_wrapTM {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (x : List Bool) :
    initList (wrapTM c k) x = auxCfg c k .readIn none (fun _ => []) x [] [] [] [] [] := by
  simp only [initList, auxCfg]
  congr 1
  funext s'
  rcases s' with j | b
  · rw [dif_neg (by simp)]; rfl
  · cases b with
    | rawIn => rw [dif_pos rfl]; rfl
    | xrev => rw [dif_neg (by simp)]; rfl
    | nStk => rw [dif_neg (by simp)]; rfl
    | nTmp => rw [dif_neg (by simp)]; rfl
    | acc => rw [dif_neg (by simp)]; rfl
    | nextAcc => rw [dif_neg (by simp)]; rfl

private lemma run_readIn {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (xs rev : List Bool) (m : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[xs.length + 1]
      (some (auxCfg c k .readIn ob (fun _ => []) xs rev (List.replicate m false) [] [] [])) =
      some (auxCfg c k (mulStart k 0) none (fun _ => [])
        [] (xs.reverse ++ rev) (List.replicate (xs.length + m) false) [] [false] []) := by
  induction xs generalizing rev m ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_rawIn, update_mkStk_acc, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    rfl
  | cons b xs ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k .readIn ob (fun _ => []) (b :: xs) rev (List.replicate m false) [] [] []) =
        some (auxCfg c k .readIn (some b) (fun _ => []) xs (b :: rev)
          (List.replicate (m + 1) false) [] [] []) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_rawIn, update_mkStk_xrev, update_mkStk_nStk,
        List.replicate_succ]
      rfl
    have hnext := ih (b :: rev) (m + 1) (some b)
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    have hrev : xs.reverse ++ b :: rev = (b :: xs).reverse ++ rev := by
      simp [List.reverse_cons, List.append_assoc]
    have hadd : xs.length + (m + 1) = (b :: xs).length + m := by simp; omega
    rw [hrev, hadd] at hnext
    exact hnext

private lemma run_mulAdd {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (j : Fin k)
    (xrev : List Bool) (n t a na : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[n + 1]
      (some (auxCfg c k (.mulAdd j) ob (fun _ => [])
        [] xrev (List.replicate n false) (List.replicate t false)
        (List.replicate a false) (List.replicate na false))) =
      some (auxCfg c k (.mulRestore j) none (fun _ => [])
        [] xrev [] (List.replicate (n + t) false)
        (List.replicate a false) (List.replicate (n + na) false)) := by
  induction n generalizing t na ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_nStk, Nat.zero_add]
    rfl
  | succ n ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k (.mulAdd j) ob (fun _ => [])
          [] xrev (List.replicate (n + 1) false) (List.replicate t false)
          (List.replicate a false) (List.replicate na false)) =
        some (auxCfg c k (.mulAdd j) (some false) (fun _ => [])
          [] xrev (List.replicate n false) (List.replicate (t + 1) false)
          (List.replicate a false) (List.replicate (na + 1) false)) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_nStk, update_mkStk_nTmp, update_mkStk_nextAcc]
      rfl
    refine iterate_succ_of_step hstep ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t + 1) (na + 1) (some false)

private lemma run_mulRestore {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (j : Fin k)
    (xrev : List Bool) (n t a na : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[t + 1]
      (some (auxCfg c k (.mulRestore j) ob (fun _ => [])
        [] xrev (List.replicate n false) (List.replicate t false)
        (List.replicate a false) (List.replicate na false))) =
      some (auxCfg c k (.mulPop j) none (fun _ => [])
        [] xrev (List.replicate (t + n) false) []
        (List.replicate a false) (List.replicate na false)) := by
  induction t generalizing n ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_nTmp, Nat.zero_add]
    rfl
  | succ t ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k (.mulRestore j) ob (fun _ => [])
          [] xrev (List.replicate n false) (List.replicate (t + 1) false)
          (List.replicate a false) (List.replicate na false)) =
        some (auxCfg c k (.mulRestore j) (some false) (fun _ => [])
          [] xrev (List.replicate (n + 1) false) (List.replicate t false)
          (List.replicate a false) (List.replicate na false)) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_nTmp, update_mkStk_nStk]
      rfl
    refine iterate_succ_of_step hstep ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1) (some false)

private lemma run_mulPop {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (j : Fin k)
    (xrev : List Bool) (n a na : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[a * (2 * n + 3) + 1]
      (some (auxCfg c k (.mulPop j) ob (fun _ => [])
        [] xrev (List.replicate n false) []
        (List.replicate a false) (List.replicate na false))) =
      some (auxCfg c k (.mulMove j) none (fun _ => [])
        [] xrev (List.replicate n false) []
        [] (List.replicate (a * n + na) false)) := by
  induction a generalizing na ob with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_acc]
    rfl
  | succ a ih =>
    have hpop : (wrapTM c k).step
        (auxCfg c k (.mulPop j) ob (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate (a + 1) false) (List.replicate na false)) =
        some (auxCfg c k (.mulAdd j) (some false) (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate a false) (List.replicate na false)) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_acc]
      rfl
    have hadd := run_mulAdd c k j xrev n 0 a na (some false)
    have hres := run_mulRestore c k j xrev 0 n a (n + na) none
    simp only [List.replicate_zero, Nat.add_zero] at hadd hres
    have hone := iterate_trans hadd hres
    have hrest := ih (n + na) none
    have hcomb := iterate_trans hone hrest
    have hfinal := iterate_succ_of_step hpop hcomb
    have hsteps : (n + 1 + (n + 1) + (a * (2 * n + 3) + 1)) + 1 =
        (a + 1) * (2 * n + 3) + 1 := by ring
    have hlen : a * n + (n + na) = (a + 1) * n + na := by ring
    rw [hsteps, hlen] at hfinal
    exact hfinal

private lemma run_mulMove {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) (j : Fin k)
    (xrev : List Bool) (n a na : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[na + 1]
      (some (auxCfg c k (.mulMove j) ob (fun _ => [])
        [] xrev (List.replicate n false) []
        (List.replicate a false) (List.replicate na false))) =
      some (auxCfg c k (mulStart k (j.val + 1)) none (fun _ => [])
        [] xrev (List.replicate n false) []
        (List.replicate (na + a) false) []) := by
  induction na generalizing a ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_nextAcc, Nat.zero_add]
    rfl
  | succ na ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k (.mulMove j) ob (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate a false) (List.replicate (na + 1) false)) =
        some (auxCfg c k (.mulMove j) (some false) (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate (a + 1) false) (List.replicate na false)) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_nextAcc, update_mkStk_acc]
      rfl
    refine iterate_succ_of_step hstep ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a + 1) (some false)

private def mulSteps (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, d + 1 => (n ^ j * (2 * n + 3) + 1 + (n ^ j * n + 1)) + mulSteps n (j + 1) d

private lemma mulSteps_le (k n : ℕ) :
    ∀ d j : ℕ, j + d = k → mulSteps n j d ≤ d * ((n + 1) ^ k * (3 * n + 3) + 2) := by
  intro d
  induction d with
  | zero =>
    intro j _
    exact Nat.zero_le _
  | succ d ih =>
    intro j hj
    have hlt : j < k := by omega
    have hpow : n ^ j ≤ (n + 1) ^ k :=
      le_trans (Nat.pow_le_pow_left (Nat.le_succ n) j)
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt hlt))
    have hstep_le : n ^ j * (2 * n + 3) + 1 + (n ^ j * n + 1) ≤
        (n + 1) ^ k * (3 * n + 3) + 2 := by
      have h1 : n ^ j * (2 * n + 3) + 1 + (n ^ j * n + 1) = n ^ j * (3 * n + 3) + 2 := by ring
      rw [h1]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right (3 * n + 3) hpow) 2
    have hrest := ih (j + 1) (by omega)
    have hmul : (d + 1) * ((n + 1) ^ k * (3 * n + 3) + 2) =
        ((n + 1) ^ k * (3 * n + 3) + 2) + d * ((n + 1) ^ k * (3 * n + 3) + 2) := by ring
    dsimp only [mulSteps]
    rw [hmul]
    exact Nat.add_le_add hstep_le hrest

private lemma run_mulLoop {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (xrev : List Bool) (n : ℕ) :
    ∀ d j : ℕ, j + d = k →
      (flip bind (wrapTM c k).step)^[mulSteps n j d]
        (some (auxCfg c k (mulStart k j) none (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate (n ^ j) false) [])) =
        some (auxCfg c k .drainN none (fun _ => [])
          [] xrev (List.replicate n false) []
          (List.replicate (n ^ k) false) []) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hjk : j = k := by omega
    subst hjk
    simp [mulSteps, mulStart]
  | succ d ih =>
    intro j hj
    have hlt : j < k := by omega
    have hstart : mulStart k j = .mulPop ⟨j, hlt⟩ := by simp [mulStart, hlt]
    rw [hstart]
    have hpop := run_mulPop c k ⟨j, hlt⟩ xrev n (n ^ j) 0 none
    have hmove := run_mulMove c k ⟨j, hlt⟩ xrev n 0 (n ^ j * n) none
    simp only [List.replicate_zero, Nat.add_zero] at hpop hmove
    have hphase := iterate_trans hpop hmove
    rw [← Nat.pow_succ] at hphase
    have hrest := ih (j + 1) (by omega)
    exact iterate_trans hphase hrest

private lemma run_drainN {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (xrev acc : List Bool) (n : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[n + 1]
      (some (auxCfg c k .drainN ob (fun _ => [])
        [] xrev (List.replicate n false) [] acc [])) =
      some (auxCfg c k .emitBudget none
        (singleK₀ c.tm (List.replicate k (c.inputAlphabet.invFun false)))
        [] xrev [] [] acc []) := by
  induction n generalizing ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_nStk, stepAux_pushList, List.reverse_replicate, List.append_nil,
      update_mkStk_inl, singleK₀]
    rfl
  | succ n ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k .drainN ob (fun _ => [])
          [] xrev (List.replicate (n + 1) false) [] acc []) =
        some (auxCfg c k .drainN (some false) (fun _ => [])
          [] xrev (List.replicate n false) [] acc []) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_nStk]
      rfl
    exact iterate_succ_of_step hstep (ih (some false))

private lemma run_emitBudget {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (xrev : List Bool) (m a : ℕ) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[a + 1]
      (some (auxCfg c k .emitBudget ob
        (singleK₀ c.tm (List.replicate m (c.inputAlphabet.invFun false)))
        [] xrev [] [] (List.replicate a false) [])) =
      some (auxCfg c k .emitX none
        (singleK₀ c.tm (c.inputAlphabet.invFun false ::
          List.replicate (a + m) (c.inputAlphabet.invFun false)))
        [] xrev [] [] [] []) := by
  induction a generalizing m ob with
  | zero =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_acc, singleK₀_self, update_mkStk_inl, update_singleK₀, Nat.zero_add]
    rfl
  | succ a ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k .emitBudget ob
          (singleK₀ c.tm (List.replicate m (c.inputAlphabet.invFun false)))
          [] xrev [] [] (List.replicate (a + 1) false) []) =
        some (auxCfg c k .emitBudget (some false)
          (singleK₀ c.tm (List.replicate (m + 1) (c.inputAlphabet.invFun false)))
          [] xrev [] [] (List.replicate a false) []) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_acc, singleK₀_self, update_mkStk_inl, update_singleK₀]
      rfl
    refine iterate_succ_of_step hstep ?_
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (m + 1) (some false)

private def encPush {α : Type*} (f : Bool → α) : List Bool → List α → List α
  | [], w => w
  | b :: r, w => encPush f r (f true :: f b :: w)

private lemma encPush_append {α : Type*} (f : Bool → α) (r₁ r₂ : List Bool) (w : List α) :
    encPush f (r₁ ++ r₂) w = encPush f r₂ (encPush f r₁ w) := by
  induction r₁ generalizing w with
  | nil => rfl
  | cons b r₁ ih => exact ih (f true :: f b :: w)

private lemma encPush_reverse {α : Type*} (f : Bool → α) (x rest : List Bool) :
    encPush f x.reverse (f false :: List.map f rest) =
      List.map f (encodeBitsWithEnd x ++ rest) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, encPush_append, ih]
    rfl

private lemma run_emitX {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (r : List Bool) (w : List (c.tm.Γ c.tm.k₀)) (ob : Option Bool) :
    (flip bind (wrapTM c k).step)^[r.length + 1]
      (some (auxCfg c k .emitX ob (singleK₀ c.tm w) [] r [] [] [] [])) =
      some (liftCfg c k (initList c.tm (encPush c.inputAlphabet.invFun r w))) := by
  induction r generalizing w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_xrev, encPush, liftCfg, initList, liftStk]
    congr 1
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons b r ih =>
    have hstep : (wrapTM c k).step
        (auxCfg c k .emitX ob (singleK₀ c.tm w) [] (b :: r) [] [] [] []) =
        some (auxCfg c k .emitX (some b)
          (singleK₀ c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w))
          [] r [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_xrev, singleK₀_self, update_mkStk_inl, update_singleK₀]
      rfl
    have hlen : (b :: r).length + 1 = (r.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep
      (ih (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w) (some b))

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma step_post {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ)
    (out : List (c.tm.Γ c.tm.k₁)) :
    (wrapTM c k).step (liftCfg c k (haltList c.tm out)) =
      some (haltList (wrapTM c k) out.tail) := by
  change some (TM2.stepAux (auxStmt c k .post) (c.tm.initialState, none)
    (liftStk c.tm (haltList c.tm out).stk)) =
      some (haltList (wrapTM c k) out.tail)
  congr 1
  simp only [auxStmt, TM2.stepAux, liftStk, mkStk, haltList_stk_self, update_mkStk_inl]
  dsimp only [haltList]
  congr 1
  funext s'
  rcases s' with j | b
  · by_cases hj : j = c.tm.k₁
    · subst hj
      rw [dif_pos rfl]
      dsimp only [mkStk]
      rw [Function.update_self]
      rfl
    · rw [dif_neg (by simp [hj])]
      dsimp only [mkStk]
      rw [Function.update_of_ne hj]
      exact haltList_stk_ne c.tm out hj
  · rw [dif_neg (by simp)]
    cases b <;> rfl

private lemma length_encodeBitsWithEnd (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp [encodeBitsWithEnd, ih]
    omega

private noncomputable def timePoly {g : List Bool × List Bool → List Bool}
    (c : TM2ComputableInPolyTime encodeBitPair id g) (k : ℕ) : Polynomial ℕ :=
  (3 * Polynomial.X + 5) +
    Polynomial.C k * ((Polynomial.X + 1) ^ k * (3 * Polynomial.X + 3) + 2) +
    Polynomial.X ^ k +
    c.time.comp (2 * Polynomial.X + 1 + Polynomial.X ^ k + Polynomial.C k)

end OMA.R_opg_p_vs_np_R5.H3Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R5.H3 := by
  intro k g ⟨c⟩
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R5.H3Proof.wrapTM c k
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := c.outputAlphabet
    time := OMA.R_opg_p_vs_np_R5.H3Proof.timePoly c k
    outputsFun := fun x => ?_
  }⟩
  let n := x.length
  let bud := List.replicate (n ^ k + k) false
  have h1 := OMA.R_opg_p_vs_np_R5.H3Proof.run_readIn c k x [] 0 none
  simp only [List.append_nil, Nat.add_zero, List.replicate_zero] at h1
  rw [← OMA.R_opg_p_vs_np_R5.H3Proof.initList_wrapTM c k x] at h1
  have h2 := OMA.R_opg_p_vs_np_R5.H3Proof.run_mulLoop c k x.reverse n k 0 (Nat.zero_add k)
  simp only [Nat.pow_zero, List.replicate_one] at h2
  have hsMul := OMA.R_opg_p_vs_np_R5.H3Proof.mulSteps_le k n k 0 (Nat.zero_add k)
  have h3 := OMA.R_opg_p_vs_np_R5.H3Proof.run_drainN c k x.reverse
    (List.replicate (n ^ k) false) n none
  have h4 := OMA.R_opg_p_vs_np_R5.H3Proof.run_emitBudget c k x.reverse k (n ^ k) none
  have h5 := OMA.R_opg_p_vs_np_R5.H3Proof.run_emitX c k x.reverse
    (c.inputAlphabet.invFun false :: List.replicate (n ^ k + k) (c.inputAlphabet.invFun false)) none
  have henc : OMA.R_opg_p_vs_np_R5.H3Proof.encPush c.inputAlphabet.invFun x.reverse
      (c.inputAlphabet.invFun false :: List.replicate (n ^ k + k) (c.inputAlphabet.invFun false)) =
      List.map c.inputAlphabet.invFun (encodeBitPair (x, bud)) := by
    have hmap_rep : List.replicate (n ^ k + k) (c.inputAlphabet.invFun false) =
        List.map c.inputAlphabet.invFun bud := by
      simp [bud]
    rw [hmap_rep, OMA.R_opg_p_vs_np_R5.H3Proof.encPush_reverse]
    rfl
  rw [henc, List.length_reverse] at h5
  have hrun : EvalsToInTime c.tm.step
      (initList c.tm (List.map c.inputAlphabet.invFun (encodeBitPair (x, bud))))
      (Option.map (haltList c.tm) (some (List.map c.outputAlphabet.invFun (id (g (x, bud))))))
      (c.time.eval (encodeBitPair (x, bud)).length) := c.outputsFun (x, bud)
  have h6 := OMA.R_opg_p_vs_np_R5.H3Proof.iterate_liftCfg c k hrun.steps hrun.evals_in_steps
  have h7 : (flip bind (OMA.R_opg_p_vs_np_R5.H3Proof.wrapTM c k).step)^[1]
      (some (OMA.R_opg_p_vs_np_R5.H3Proof.liftCfg c k
        (haltList c.tm (List.map c.outputAlphabet.invFun (g (x, bud)))))) =
      some (haltList (OMA.R_opg_p_vs_np_R5.H3Proof.wrapTM c k)
        (List.map c.outputAlphabet.invFun (g (x, bud)).tail)) := by
    refine OMA.R_opg_p_vs_np_R5.H3Proof.iterate_one ?_
    rw [OMA.R_opg_p_vs_np_R5.H3Proof.step_post, List.map_tail]
  have hall :=
    OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans
      (OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans
        (OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans
          (OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans
            (OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans
              (OMA.R_opg_p_vs_np_R5.H3Proof.iterate_trans h1 h2) h3) h4) h5) h6) h7
  refine {
    steps := (((((n + 1 + OMA.R_opg_p_vs_np_R5.H3Proof.mulSteps n 0 k) + (n + 1)) +
      (n ^ k + 1)) + (n + 1)) + hrun.steps) + 1
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · simpa [List.map_id] using hall
  · have hlen : (encodeBitPair (x, bud)).length = 2 * n + 1 + n ^ k + k := by
      simp only [encodeBitPair, List.length_append,
        OMA.R_opg_p_vs_np_R5.H3Proof.length_encodeBitsWithEnd, bud, List.length_replicate, n]
      omega
    have hrun_le : hrun.steps ≤
        (c.time.comp (2 * Polynomial.X + 1 + Polynomial.X ^ k + Polynomial.C k)).eval n := by
      rw [Polynomial.eval_comp]
      have hq : (2 * Polynomial.X + 1 + Polynomial.X ^ k + Polynomial.C k).eval n =
          2 * n + 1 + n ^ k + k := by
        simp
      rw [hq, ← hlen]
      exact hrun.steps_le_m
    have hpoly : (OMA.R_opg_p_vs_np_R5.H3Proof.timePoly c k).eval n =
        (3 * n + 5) + k * ((n + 1) ^ k * (3 * n + 3) + 2) + n ^ k +
          (c.time.comp (2 * Polynomial.X + 1 + Polynomial.X ^ k + Polynomial.C k)).eval n := by
      simp [OMA.R_opg_p_vs_np_R5.H3Proof.timePoly]
    change (((((n + 1 + OMA.R_opg_p_vs_np_R5.H3Proof.mulSteps n 0 k) + (n + 1)) +
      (n ^ k + 1)) + (n + 1)) + hrun.steps) + 1 ≤
      (OMA.R_opg_p_vs_np_R5.H3Proof.timePoly c k).eval n
    rw [hpoly]
    omega
