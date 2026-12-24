import OMAReductions.R_opg_p_vs_np_R5
import Mathlib

open Computability Turing StateTransition OMA.S_opg_p_vs_np

namespace OMA.R_opg_p_vs_np_R5.H2Proof

/-! ### Section A: Common Iteration, Polynomial, and Encoding Helpers -/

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

private noncomputable def evalsOfExists {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m : ℕ}
    (h : ∃ steps, steps ≤ m ∧ (flip bind f)^[steps] (some a) = b) : EvalsToInTime f a b m :=
  { steps := Classical.choose h
    evals_in_steps := (Classical.choose_spec h).2
    steps_le_m := (Classical.choose_spec h).1 }

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private def singleK₀ (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ s, List (tm.Γ s) :=
  Function.update (fun _ => []) tm.k₀ w

private lemma singleK₀_self (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w tm.k₀ = w := by
  simp [singleK₀]

private lemma update_singleK₀ (tm : FinTM2) (w w' : List (tm.Γ tm.k₀)) :
    Function.update (singleK₀ tm w) tm.k₀ w' = singleK₀ tm w' := by
  simp [singleK₀]

private lemma singleK₀_nil (tm : FinTM2) :
    singleK₀ tm [] = fun _ => [] := by
  funext s
  dsimp only [singleK₀]
  by_cases h : s = tm.k₀
  · subst h; simp
  · rw [Function.update_of_ne h]

private lemma singleK₀_eq_initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w = (initList tm w).stk := by
  funext s
  dsimp only [singleK₀, initList]
  by_cases h : s = tm.k₀
  · subst h
    rw [Function.update_self, dif_pos rfl]
    rfl
  · rw [Function.update_of_ne h, dif_neg h]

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

private lemma length_encodeBitsWithEnd (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp [encodeBitsWithEnd, ih]
    omega

private def decodeBitsWithEnd : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | [true] => none
  | true :: b :: rest =>
      match decodeBitsWithEnd rest with
      | some (xs, tail) => some (b :: xs, tail)
      | none => none

private lemma decodeBitsWithEnd_encodeBitsWithEnd (x rest : List Bool) :
    decodeBitsWithEnd (encodeBitsWithEnd x ++ rest) = some (x, rest) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp [encodeBitsWithEnd, decodeBitsWithEnd, ih]

private lemma decodeBitsWithEnd_eq_some : ∀ (u x rest : List Bool),
    decodeBitsWithEnd u = some (x, rest) → u = encodeBitsWithEnd x ++ rest
  | [], _, _, h => by simp [decodeBitsWithEnd] at h
  | false :: rest, x, tail, h => by
      simp [decodeBitsWithEnd] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | [true], _, _, h => by simp [decodeBitsWithEnd] at h
  | true :: b :: rest, x, tail, h => by
      simp only [decodeBitsWithEnd] at h
      cases hd : decodeBitsWithEnd rest with
      | none => rw [hd] at h; cases h
      | some p =>
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := decodeBitsWithEnd_eq_some rest p.1 p.2 hd
          simp [encodeBitsWithEnd, ih]

private def encodeTriple (x rem pref : List Bool) : List Bool :=
  encodeBitsWithEnd x ++ encodeBitsWithEnd rem ++ pref

private def decodeTriple (u : List Bool) : Option (List Bool × List Bool × List Bool) :=
  match decodeBitsWithEnd u with
  | some (x, rest1) =>
      match decodeBitsWithEnd rest1 with
      | some (rem, pref) => some (x, rem, pref)
      | none => none
  | none => none

private lemma decodeTriple_encodeTriple (x rem pref : List Bool) :
    decodeTriple (encodeTriple x rem pref) = some (x, rem, pref) := by
  simp [decodeTriple, encodeTriple, List.append_assoc, decodeBitsWithEnd_encodeBitsWithEnd]

private lemma decodeTriple_eq_some {u x rem pref : List Bool}
    (h : decodeTriple u = some (x, rem, pref)) :
    u = encodeTriple x rem pref := by
  unfold decodeTriple at h
  cases h1 : decodeBitsWithEnd u with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨x1, rest1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeBitsWithEnd rest1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rcases p2 with ⟨rem1, pref1⟩
          rw [h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hu := decodeBitsWithEnd_eq_some u x1 rest1 h1
          have hr := decodeBitsWithEnd_eq_some rest1 rem1 pref1 h2
          simp [encodeTriple, hu, hr, List.append_assoc]

private lemma length_encodeTriple (x rem pref : List Bool) :
    (encodeTriple x rem pref).length = 2 * x.length + 2 * rem.length + pref.length + 2 := by
  simp [encodeTriple, length_encodeBitsWithEnd]
  omega

private def V_ext (R : List Bool × List Bool → Bool) : List Bool × List Bool → Bool
  | (u, suff) =>
      match decodeTriple u with
      | some (x, rem, pref) => decide (suff.length ≤ rem.length) && R (x, pref ++ suff)
      | none => false

private noncomputable def L_ext (R : List Bool × List Bool → Bool) (u : List Bool) : Bool :=
  open Classical in
  decide (∃ suff : List Bool, suff.length ≤ u.length ∧ V_ext R (u, suff) = true)

private lemma L_ext_iff (R : List Bool × List Bool → Bool) (u : List Bool) :
    L_ext R u = true ↔ ∃ suff : List Bool, suff.length ≤ u.length ∧ V_ext R (u, suff) = true := by
  unfold L_ext
  simp

private lemma L_ext_encodeTriple (R : List Bool × List Bool → Bool) (x rem pref : List Bool) :
    L_ext R (encodeTriple x rem pref) = true ↔
      ∃ suff : List Bool, suff.length ≤ rem.length ∧ R (x, pref ++ suff) = true := by
  rw [L_ext_iff]
  constructor
  · rintro ⟨suff, -, hV⟩
    simp [V_ext, decodeTriple_encodeTriple] at hV
    exact ⟨suff, hV.1, hV.2⟩
  · rintro ⟨suff, hle, hR⟩
    refine ⟨suff, ?_, ?_⟩
    · rw [length_encodeTriple]; omega
    · simp [V_ext, decodeTriple_encodeTriple, hle, hR]

/-! ### Section B: Polynomial-Time Verifier `FinTM2` for `V_ext` and `L_ext ∈ NPClass` -/

private inductive VExtK
  | inStk
  | tmp
  | uStk
  | xRev
  | remStk
  | out
  deriving DecidableEq

private def vextKEquiv : VExtK ≃ Fin 6 where
  toFun
    | .inStk => 0
    | .tmp => 1
    | .uStk => 2
    | .xRev => 3
    | .remStk => 4
    | .out => 5
  invFun
    | ⟨0, _⟩ => .inStk
    | ⟨1, _⟩ => .tmp
    | ⟨2, _⟩ => .uStk
    | ⟨3, _⟩ => .xRev
    | ⟨4, _⟩ => .remStk
    | ⟨5, _⟩ => .out
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype VExtK := Fintype.ofEquiv (Fin 6) vextKEquiv.symm

private inductive VExtL
  | readU
  | revU
  | parseX
  | parseRem
  | checkSuff
  | drainRem
  | pushSuff
  | revPref
  | pushPref
  | emitX
  | post
  | drainIn
  | drainTmp
  | drainU
  | drainX
  | drainRemReject
  deriving DecidableEq

private def vextLEquiv : VExtL ≃ Fin 4 × Fin 4 where
  toFun
    | .readU => (0, 0)
    | .revU => (0, 1)
    | .parseX => (0, 2)
    | .parseRem => (0, 3)
    | .checkSuff => (1, 0)
    | .drainRem => (1, 1)
    | .pushSuff => (1, 2)
    | .revPref => (1, 3)
    | .pushPref => (2, 0)
    | .emitX => (2, 1)
    | .post => (2, 2)
    | .drainIn => (2, 3)
    | .drainTmp => (3, 0)
    | .drainU => (3, 1)
    | .drainX => (3, 2)
    | .drainRemReject => (3, 3)
  invFun
    | (0, 0) => .readU
    | (0, 1) => .revU
    | (0, 2) => .parseX
    | (0, 3) => .parseRem
    | (1, 0) => .checkSuff
    | (1, 1) => .drainRem
    | (1, 2) => .pushSuff
    | (1, 3) => .revPref
    | (2, 0) => .pushPref
    | (2, 1) => .emitX
    | (2, 2) => .post
    | (2, 3) => .drainIn
    | (3, 0) => .drainTmp
    | (3, 1) => .drainU
    | (3, 2) => .drainX
    | (3, 3) => .drainRemReject
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private instance : Fintype VExtL := Fintype.ofEquiv (Fin 4 × Fin 4) vextLEquiv.symm

private abbrev vextΓ (tm : FinTM2) : tm.K ⊕ VExtK → Type :=
  Sum.rec tm.Γ (fun _ => Bool)

private def vextLiftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (vextΓ tm) (tm.Λ ⊕ VExtL) (tm.σ × Option Bool)
  | .push s f q => .push (.inl s) (fun v => f v.1) (vextLiftStmt tm q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (vextLiftStmt tm q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (vextLiftStmt tm q)
  | .load a q => .load (fun v => (a v.1, v.2)) (vextLiftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (vextLiftStmt tm q₁) (vextLiftStmt tm q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .post)

private def vextAuxStmt {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    VExtL → TM2.Stmt (vextΓ cR.tm) (cR.tm.Λ ⊕ VExtL) (cR.tm.σ × Option Bool)
  | .readU =>
    .pop (.inr .inStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2 == some true)
        (.pop (.inr .inStk) (fun v o => (v.1, o))
          (.push (.inr .tmp) (fun v => v.2.getD false)
            (.goto (fun _ => .inr .readU))))
        (.goto (fun _ => .inr .revU)))
  | .revU =>
    .pop (.inr .tmp) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .uStk) (fun v => v.2.getD false)
          (.goto (fun _ => .inr .revU)))
        (.goto (fun _ => .inr .parseX)))
  | .parseX =>
    .pop (.inr .uStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2 == some true)
        (.pop (.inr .uStk) (fun v o => (v.1, o))
          (.branch (fun v => v.2.isSome)
            (.push (.inr .xRev) (fun v => v.2.getD false)
              (.goto (fun _ => .inr .parseX)))
            (.goto (fun _ => .inr .drainIn))))
        (.branch (fun v => v.2 == some false)
          (.goto (fun _ => .inr .parseRem))
          (.goto (fun _ => .inr .drainIn))))
  | .parseRem =>
    .pop (.inr .uStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2 == some true)
        (.pop (.inr .uStk) (fun v o => (v.1, o))
          (.branch (fun v => v.2.isSome)
            (.push (.inr .remStk) (fun v => v.2.getD false)
              (.goto (fun _ => .inr .parseRem)))
            (.goto (fun _ => .inr .drainIn))))
        (.branch (fun v => v.2 == some false)
          (.goto (fun _ => .inr .checkSuff))
          (.goto (fun _ => .inr .drainIn))))
  | .checkSuff =>
    .pop (.inr .inStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .tmp) (fun v => v.2.getD false)
          (.pop (.inr .remStk) (fun v o => (v.1, o))
            (.branch (fun v => v.2.isSome)
              (.goto (fun _ => .inr .checkSuff))
              (.goto (fun _ => .inr .drainIn)))))
        (.goto (fun _ => .inr .drainRem)))
  | .drainRem =>
    .pop (.inr .remStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainRem))
        (.goto (fun _ => .inr .pushSuff)))
  | .pushSuff =>
    .pop (.inr .tmp) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl cR.tm.k₀) (fun v => cR.inputAlphabet.invFun (v.2.getD false))
          (.goto (fun _ => .inr .pushSuff)))
        (.goto (fun _ => .inr .revPref)))
  | .revPref =>
    .pop (.inr .uStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .tmp) (fun v => v.2.getD false)
          (.goto (fun _ => .inr .revPref)))
        (.goto (fun _ => .inr .pushPref)))
  | .pushPref =>
    .pop (.inr .tmp) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl cR.tm.k₀) (fun v => cR.inputAlphabet.invFun (v.2.getD false))
          (.goto (fun _ => .inr .pushPref)))
        (.push (.inl cR.tm.k₀) (fun _ => cR.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .emitX))))
  | .emitX =>
    .pop (.inr .xRev) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl cR.tm.k₀) (fun v => cR.inputAlphabet.invFun (v.2.getD false))
          (.push (.inl cR.tm.k₀) (fun _ => cR.inputAlphabet.invFun true)
            (.goto (fun _ => .inr .emitX))))
        (.load (fun _ => (cR.tm.initialState, none))
          (.goto (fun _ => .inl cR.tm.main))))
  | .post =>
    .pop (.inl cR.tm.k₁) (fun v o => (v.1, o.map cR.outputAlphabet))
      (.push (.inr .out) (fun v => v.2.getD false)
        (.load (fun _ => (cR.tm.initialState, none)) .halt))
  | .drainIn =>
    .pop (.inr .inStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainIn))
        (.goto (fun _ => .inr .drainTmp)))
  | .drainTmp =>
    .pop (.inr .tmp) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainTmp))
        (.goto (fun _ => .inr .drainU)))
  | .drainU =>
    .pop (.inr .uStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainU))
        (.goto (fun _ => .inr .drainX)))
  | .drainX =>
    .pop (.inr .xRev) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainX))
        (.goto (fun _ => .inr .drainRemReject)))
  | .drainRemReject =>
    .pop (.inr .remStk) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.goto (fun _ => .inr .drainRemReject))
        (.push (.inr .out) (fun _ => false)
          (.load (fun _ => (cR.tm.initialState, none)) .halt)))

private abbrev vextTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) : FinTM2 where
  K := cR.tm.K ⊕ VExtK
  kDecidableEq := inferInstance
  kFin := @instFintypeSum cR.tm.K VExtK cR.tm.kFin inferInstance
  k₀ := .inr .inStk
  k₁ := .inr .out
  Γ := vextΓ cR.tm
  Λ := cR.tm.Λ ⊕ VExtL
  main := .inr .readU
  ΛFin := @instFintypeSum cR.tm.Λ VExtL cR.tm.ΛFin inferInstance
  σ := cR.tm.σ × Option Bool
  initialState := (cR.tm.initialState, none)
  σFin := @instFintypeProd cR.tm.σ (Option Bool) cR.tm.σFin inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => vextLiftStmt cR.tm (cR.tm.m l)
    | .inr l => vextAuxStmt cR l

private def vextMkStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (inS tmpS uS xR rS outS : List Bool) : ∀ s', List (vextΓ tm s')
  | .inl s => S s
  | .inr .inStk => inS
  | .inr .tmp => tmpS
  | .inr .uStk => uS
  | .inr .xRev => xR
  | .inr .remStk => rS
  | .inr .out => outS

private abbrev vextLiftStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) :
    ∀ s', List (vextΓ tm s') :=
  vextMkStk tm S [] [] [] [] [] []

private lemma update_vextMkStk_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o : List Bool) (s : tm.K) (xs : List (tm.Γ s)) :
    Function.update (vextMkStk tm S i t u x r o) (.inl s) xs =
      vextMkStk tm (Function.update S s xs) i t u x r o := by
  funext s'
  cases s' with
  | inr b => rw [Function.update_of_ne (by simp)]; cases b <;> rfl
  | inl j =>
    by_cases h : j = s
    · subst h; rw [Function.update_self]; dsimp only [vextMkStk]; rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]; dsimp only [vextMkStk]; rw [Function.update_of_ne h]

private lemma update_vextMkStk_inStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .inStk) l =
      vextMkStk tm S l t u x r o := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma update_vextMkStk_tmp (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .tmp) l =
      vextMkStk tm S i l u x r o := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma update_vextMkStk_uStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .uStk) l =
      vextMkStk tm S i t l x r o := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma update_vextMkStk_xRev (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .xRev) l =
      vextMkStk tm S i t u l r o := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma update_vextMkStk_remStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .remStk) l =
      vextMkStk tm S i t u x l o := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma update_vextMkStk_out (tm : FinTM2) (S : ∀ s, List (tm.Γ s))
    (i t u x r o l : List Bool) :
    Function.update (vextMkStk tm S i t u x r o) (.inr .out) l =
      vextMkStk tm S i t u x r l := by
  funext s'; rcases s' with j | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private def vextAuxCfg {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (l : VExtL) (ob : Option Bool) (S : ∀ s, List (cR.tm.Γ s))
    (i t u x r o : List Bool) : (vextTM cR).Cfg where
  l := some (.inr l)
  var := (cR.tm.initialState, ob)
  stk := vextMkStk cR.tm S i t u x r o

private def vextLiftCfg {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) (cfg : cR.tm.Cfg) :
    (vextTM cR).Cfg where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr .post)
  var := (cfg.var, none)
  stk := vextLiftStk cR.tm cfg.stk

private lemma vext_stepAux_liftStmt {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (q : TM2.Stmt cR.tm.Γ cR.tm.Λ cR.tm.σ) (v : cR.tm.σ) (S : ∀ s, List (cR.tm.Γ s)) :
    TM2.stepAux (vextLiftStmt cR.tm q) (v, none) (vextLiftStk cR.tm S) =
      vextLiftCfg cR (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s f q ih =>
    simp only [vextLiftStmt, TM2.stepAux, vextLiftStk, vextMkStk]
    rw [update_vextMkStk_inl]
    exact ih v (Function.update S s (f v :: S s))
  | peek s f q ih =>
    simp only [vextLiftStmt, TM2.stepAux, vextLiftStk, vextMkStk]
    exact ih (f v (S s).head?) S
  | pop s f q ih =>
    simp only [vextLiftStmt, TM2.stepAux, vextLiftStk, vextMkStk]
    rw [update_vextMkStk_inl]
    exact ih (f v (S s).head?) (Function.update S s (S s).tail)
  | load f q ih =>
    simp only [vextLiftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [vextLiftStmt, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma vext_step_liftCfg {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    {cfg cfg' : cR.tm.Cfg} (h : cR.tm.step cfg = some cfg') :
    (vextTM cR).step (vextLiftCfg cR cfg) = some (vextLiftCfg cR cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (vext_stepAux_liftStmt cR (cR.tm.m l) v S)

private lemma vext_iterate_liftCfg {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (n : ℕ) {cfg cfg' : cR.tm.Cfg}
    (h : (flip bind cR.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (vextTM cR).step)^[n] (some (vextLiftCfg cR cfg)) =
      some (vextLiftCfg cR cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cR.tm.step)^[n] (cR.tm.step cfg) = some cfg' at h
    cases hstep : cR.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (vextTM cR).step)^[n] ((vextTM cR).step (vextLiftCfg cR cfg)) = _
      rw [vext_step_liftCfg cR hstep]
      exact ih h

private lemma initList_vextTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) (w : List Bool) :
    initList (vextTM cR) w = vextAuxCfg cR .readU none (fun _ => []) w [] [] [] [] [] := by
  simp only [initList, vextAuxCfg]
  congr 1
  funext s'
  rcases s' with j | b
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma haltList_vextTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) (outS : List Bool) :
    ⟨none, (cR.tm.initialState, none), vextMkStk cR.tm (fun _ => []) [] [] [] [] [] outS⟩ =
      haltList (vextTM cR) outS := by
  dsimp only [haltList]
  congr 1
  funext s'
  rcases s' with j | b
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [vextMkStk]

private lemma vext_run_readU {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (u rest acc : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[u.length + 1]
      (some (vextAuxCfg cR .readU ob (fun _ => []) (encodeBitsWithEnd u ++ rest) acc [] [] [] [])) =
      some (vextAuxCfg cR .revU (some false) (fun _ => []) rest (u.reverse ++ acc) [] [] [] []) := by
  induction u generalizing acc ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      update_vextMkStk_inStk, List.reverse_nil]
    rfl
  | cons b xs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .readU ob (fun _ => []) (encodeBitsWithEnd (b :: xs) ++ rest) acc [] [] [] []) =
        some (vextAuxCfg cR .readU (some b) (fun _ => [])
          (encodeBitsWithEnd xs ++ rest) (b :: acc) [] [] [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        update_vextMkStk_inStk, update_vextMkStk_tmp, Option.getD_some]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) (some b)

private lemma vext_run_revU {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (inS t u : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[t.length + 1]
      (some (vextAuxCfg cR .revU ob (fun _ => []) inS t u [] [] [])) =
      some (vextAuxCfg cR .parseX none (fun _ => []) inS [] (t.reverse ++ u) [] [] []) := by
  induction t generalizing u ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_tmp, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .revU ob (fun _ => []) inS (b :: xs) u [] [] []) =
        some (vextAuxCfg cR .revU (some b) (fun _ => []) inS xs (b :: u) [] [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_tmp, update_vextMkStk_uStk]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: u) (some b)

private lemma vext_run_parseX_ok {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (inS x rest acc : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[x.length + 1]
      (some (vextAuxCfg cR .parseX ob (fun _ => []) inS [] (encodeBitsWithEnd x ++ rest) acc [] [])) =
      some (vextAuxCfg cR .parseRem (some false) (fun _ => []) inS [] rest (x.reverse ++ acc) [] []) := by
  induction x generalizing acc ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      update_vextMkStk_uStk, List.reverse_nil]
    rfl
  | cons b xs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .parseX ob (fun _ => []) inS [] (encodeBitsWithEnd (b :: xs) ++ rest) acc [] []) =
        some (vextAuxCfg cR .parseX (some b) (fun _ => [])
          inS [] (encodeBitsWithEnd xs ++ rest) (b :: acc) [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_uStk, update_vextMkStk_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) (some b)

private lemma vext_run_parseX_none {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    ∀ (u inS xR : List Bool) (ob : Option Bool),
      decodeBitsWithEnd u = none →
      ∃ (steps : ℕ) (xR' : List Bool) (ob' : Option Bool),
        steps ≤ u.length + 1 ∧
        xR'.length ≤ xR.length + u.length ∧
        (flip bind (vextTM cR).step)^[steps]
          (some (vextAuxCfg cR .parseX ob (fun _ => []) inS [] u xR [] [])) =
          some (vextAuxCfg cR .drainIn ob' (fun _ => []) inS [] [] xR' [] [])
  | [], inS, xR, ob, _ => by
      refine ⟨1, xR, none, by simp, by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_nil, List.tail_nil, update_vextMkStk_uStk]
      rfl
  | false :: _, _, _, _, h => by simp [decodeBitsWithEnd] at h
  | [true], inS, xR, ob, _ => by
      refine ⟨1, xR, none, by simp, by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false, update_vextMkStk_uStk]
      rfl
  | true :: b :: rest, inS, xR, ob, h => by
      have hrest : decodeBitsWithEnd rest = none := by
        simp only [decodeBitsWithEnd] at h
        cases hd : decodeBitsWithEnd rest with
        | none => rfl
        | some p => rw [hd] at h; cases h
      have hstep : (vextTM cR).step
          (vextAuxCfg cR .parseX ob (fun _ => []) inS [] (true :: b :: rest) xR [] []) =
          some (vextAuxCfg cR .parseX (some b) (fun _ => []) inS [] rest (b :: xR) [] []) := by
        simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          update_vextMkStk_uStk, update_vextMkStk_xRev]
        rfl
      obtain ⟨steps, xR', ob', hsteps, hlen, hrun⟩ :=
        vext_run_parseX_none cR rest inS (b :: xR) (some b) hrest
      refine ⟨steps + 1, xR', ob', ?_, ?_, iterate_succ_of_step hstep hrun⟩
      · simp; omega
      · simp at hlen ⊢; omega

private lemma vext_run_parseRem_ok {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (inS rem rest xR acc : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[rem.length + 1]
      (some (vextAuxCfg cR .parseRem ob (fun _ => []) inS [] (encodeBitsWithEnd rem ++ rest) xR acc [])) =
      some (vextAuxCfg cR .checkSuff (some false) (fun _ => []) inS [] rest xR (rem.reverse ++ acc) []) := by
  induction rem generalizing acc ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      update_vextMkStk_uStk, List.reverse_nil]
    rfl
  | cons b xs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .parseRem ob (fun _ => []) inS [] (encodeBitsWithEnd (b :: xs) ++ rest) xR acc []) =
        some (vextAuxCfg cR .parseRem (some b) (fun _ => [])
          inS [] (encodeBitsWithEnd xs ++ rest) xR (b :: acc) []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_uStk, update_vextMkStk_remStk]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) (some b)

private lemma vext_run_parseRem_none {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    ∀ (u inS xR rS : List Bool) (ob : Option Bool),
      decodeBitsWithEnd u = none →
      ∃ (steps : ℕ) (rS' : List Bool) (ob' : Option Bool),
        steps ≤ u.length + 1 ∧
        rS'.length ≤ rS.length + u.length ∧
        (flip bind (vextTM cR).step)^[steps]
          (some (vextAuxCfg cR .parseRem ob (fun _ => []) inS [] u xR rS [])) =
          some (vextAuxCfg cR .drainIn ob' (fun _ => []) inS [] [] xR rS' [])
  | [], inS, xR, rS, ob, _ => by
      refine ⟨1, rS, none, by simp, by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_nil, List.tail_nil, update_vextMkStk_uStk]
      rfl
  | false :: _, _, _, _, _, h => by simp [decodeBitsWithEnd] at h
  | [true], inS, xR, rS, ob, _ => by
      refine ⟨1, rS, none, by simp, by simp, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false, update_vextMkStk_uStk]
      rfl
  | true :: b :: rest, inS, xR, rS, ob, h => by
      have hrest : decodeBitsWithEnd rest = none := by
        simp only [decodeBitsWithEnd] at h
        cases hd : decodeBitsWithEnd rest with
        | none => rfl
        | some p => rw [hd] at h; cases h
      have hstep : (vextTM cR).step
          (vextAuxCfg cR .parseRem ob (fun _ => []) inS [] (true :: b :: rest) xR rS []) =
          some (vextAuxCfg cR .parseRem (some b) (fun _ => []) inS [] rest xR (b :: rS) []) := by
        simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          update_vextMkStk_uStk, update_vextMkStk_remStk]
        rfl
      obtain ⟨steps, rS', ob', hsteps, hlen, hrun⟩ :=
        vext_run_parseRem_none cR rest inS xR (b :: rS) (some b) hrest
      refine ⟨steps + 1, rS', ob', ?_, ?_, iterate_succ_of_step hstep hrun⟩
      · simp; omega
      · simp at hlen ⊢; omega

private lemma vext_run_checkSuff_le {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (suff acc pref xR rem : List Bool) (ob : Option Bool) (hle : suff.length ≤ rem.length) :
    (flip bind (vextTM cR).step)^[suff.length + 1]
      (some (vextAuxCfg cR .checkSuff ob (fun _ => []) suff acc pref xR rem [])) =
      some (vextAuxCfg cR .drainRem none (fun _ => [])
        [] (suff.reverse ++ acc) pref xR (rem.drop suff.length) []) := by
  induction suff generalizing acc rem ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_inStk, List.reverse_nil, List.nil_append, List.length_nil, List.drop_zero]
    rfl
  | cons b s ih =>
    cases rem with
    | nil => simp at hle
    | cons r rs =>
      have hstep : (vextTM cR).step
          (vextAuxCfg cR .checkSuff ob (fun _ => []) (b :: s) acc pref xR (r :: rs) []) =
          some (vextAuxCfg cR .checkSuff (some r) (fun _ => []) s (b :: acc) pref xR rs []) := by
        simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          update_vextMkStk_inStk, update_vextMkStk_tmp, update_vextMkStk_remStk]
        rfl
      have hlen : (b :: s).length + 1 = (s.length + 1) + 1 := by simp
      rw [hlen]
      refine iterate_succ_of_step hstep ?_
      have hle' : s.length ≤ rs.length := by simp at hle; omega
      simpa [List.reverse_cons, List.append_assoc, List.length_cons, List.drop_succ_cons] using
        ih (b :: acc) rs (some r) hle'

private lemma vext_run_checkSuff_gt {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (rem suff acc pref xR : List Bool) (ob : Option Bool) (hgt : rem.length < suff.length) :
    ∃ (steps : ℕ) (inS' tmp' : List Bool) (ob' : Option Bool),
      steps ≤ rem.length + 1 ∧
      inS'.length + tmp'.length = suff.length + acc.length ∧
      (flip bind (vextTM cR).step)^[steps]
        (some (vextAuxCfg cR .checkSuff ob (fun _ => []) suff acc pref xR rem [])) =
        some (vextAuxCfg cR .drainIn ob' (fun _ => []) inS' tmp' pref xR [] []) := by
  induction rem generalizing suff acc ob with
  | nil =>
    cases suff with
    | nil => simp at hgt
    | cons b s =>
      refine ⟨1, s, b :: acc, none, by simp, by simp; omega, iterate_one ?_⟩
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false, Option.getD_some,
        update_vextMkStk_inStk, update_vextMkStk_tmp, update_vextMkStk_remStk]
      rfl
  | cons r rs ih =>
    cases suff with
    | nil => simp at hgt
    | cons b s =>
      have hstep : (vextTM cR).step
          (vextAuxCfg cR .checkSuff ob (fun _ => []) (b :: s) acc pref xR (r :: rs) []) =
          some (vextAuxCfg cR .checkSuff (some r) (fun _ => []) s (b :: acc) pref xR rs []) := by
        simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          update_vextMkStk_inStk, update_vextMkStk_tmp, update_vextMkStk_remStk]
        rfl
      have hgt' : rs.length < s.length := by simp at hgt; omega
      obtain ⟨steps, inS', tmp', ob', hsteps, hlen, hrun⟩ := ih s (b :: acc) (some r) hgt'
      refine ⟨steps + 1, inS', tmp', ob', by simp; omega, by simp at hlen ⊢; omega,
        iterate_succ_of_step hstep hrun⟩

private lemma vext_run_drainRem {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (t pref xR rem : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[rem.length + 1]
      (some (vextAuxCfg cR .drainRem ob (fun _ => []) [] t pref xR rem [])) =
      some (vextAuxCfg cR .pushSuff none (fun _ => []) [] t pref xR [] []) := by
  induction rem generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_vextMkStk_remStk]
    rfl
  | cons b rs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainRem ob (fun _ => []) [] t pref xR (b :: rs) []) =
        some (vextAuxCfg cR .drainRem (some b) (fun _ => []) [] t pref xR rs []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_remStk]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_pushSuff {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (t pref xR : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[t.length + 1]
      (some (vextAuxCfg cR .pushSuff ob (singleK₀ cR.tm w) [] t pref xR [] [])) =
      some (vextAuxCfg cR .revPref none
        (singleK₀ cR.tm (t.reverse.map cR.inputAlphabet.invFun ++ w)) [] [] pref xR [] []) := by
  induction t generalizing w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_tmp, List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b ts ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .pushSuff ob (singleK₀ cR.tm w) [] (b :: ts) pref xR [] []) =
        some (vextAuxCfg cR .pushSuff (some b)
          (singleK₀ cR.tm (cR.inputAlphabet.invFun b :: w)) [] ts pref xR [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_tmp, update_vextMkStk_inl, singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (cR.inputAlphabet.invFun b :: w) (some b)

private lemma vext_run_revPref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (u t xR : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[u.length + 1]
      (some (vextAuxCfg cR .revPref ob (singleK₀ cR.tm w) [] t u xR [] [])) =
      some (vextAuxCfg cR .pushPref none (singleK₀ cR.tm w) [] (u.reverse ++ t) [] xR [] []) := by
  induction u generalizing t ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_uStk, List.reverse_nil, List.nil_append]
    rfl
  | cons b us ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .revPref ob (singleK₀ cR.tm w) [] t (b :: us) xR [] []) =
        some (vextAuxCfg cR .revPref (some b) (singleK₀ cR.tm w) [] (b :: t) us xR [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_uStk, update_vextMkStk_tmp]
      rfl
    have hlen : (b :: us).length + 1 = (us.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: t) (some b)

private lemma vext_run_pushPref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (t xR : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[t.length + 1]
      (some (vextAuxCfg cR .pushPref ob (singleK₀ cR.tm w) [] t [] xR [] [])) =
      some (vextAuxCfg cR .emitX none
        (singleK₀ cR.tm (cR.inputAlphabet.invFun false ::
          (t.reverse.map cR.inputAlphabet.invFun ++ w)))
        [] [] [] xR [] []) := by
  induction t generalizing w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_tmp, update_vextMkStk_inl, singleK₀_self, update_singleK₀,
      List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b ts ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .pushPref ob (singleK₀ cR.tm w) [] (b :: ts) [] xR [] []) =
        some (vextAuxCfg cR .pushPref (some b)
          (singleK₀ cR.tm (cR.inputAlphabet.invFun b :: w)) [] ts [] xR [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_tmp, update_vextMkStk_inl, singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (cR.inputAlphabet.invFun b :: w) (some b)

private lemma vext_run_emitX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (r : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[r.length + 1]
      (some (vextAuxCfg cR .emitX ob (singleK₀ cR.tm w) [] [] [] r [] [])) =
      some (vextLiftCfg cR (initList cR.tm (encPush cR.inputAlphabet.invFun r w))) := by
  induction r generalizing w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_vextMkStk_xRev, encPush, vextLiftCfg, initList, vextLiftStk]
    congr 1
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons b rs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .emitX ob (singleK₀ cR.tm w) [] [] [] (b :: rs) [] []) =
        some (vextAuxCfg cR .emitX (some b)
          (singleK₀ cR.tm (cR.inputAlphabet.invFun true :: cR.inputAlphabet.invFun b :: w))
          [] [] [] rs [] []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_vextMkStk_xRev, singleK₀_self, update_vextMkStk_inl, update_singleK₀]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep
      (ih (cR.inputAlphabet.invFun true :: cR.inputAlphabet.invFun b :: w) (some b))

private lemma vext_step_post {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) (res : Bool) :
    (vextTM cR).step (vextLiftCfg cR (haltList cR.tm [cR.outputAlphabet.invFun res])) =
      some (haltList (vextTM cR) [res]) := by
  change some (TM2.stepAux (vextAuxStmt cR .post) (cR.tm.initialState, none)
    (vextLiftStk cR.tm (haltList cR.tm [cR.outputAlphabet.invFun res]).stk)) =
      some (haltList (vextTM cR) [res])
  congr 1
  simp only [vextAuxStmt, TM2.stepAux, vextLiftStk, vextMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some, Option.getD_some]
  have hr : cR.outputAlphabet (cR.outputAlphabet.invFun res) = res := cR.outputAlphabet.right_inv res
  rw [hr, update_vextMkStk_inl]
  have hempty : Function.update (haltList cR.tm [cR.outputAlphabet.invFun res]).stk cR.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cR.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cR.tm _ hs
  rw [hempty, update_vextMkStk_out]
  exact haltList_vextTM cR [res]

private lemma vext_run_drainIn {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (i t u x r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[i.length + 1]
      (some (vextAuxCfg cR .drainIn ob (fun _ => []) i t u x r [])) =
      some (vextAuxCfg cR .drainTmp none (fun _ => []) [] t u x r []) := by
  induction i generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_vextMkStk_inStk]
    rfl
  | cons b is ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainIn ob (fun _ => []) (b :: is) t u x r []) =
        some (vextAuxCfg cR .drainIn (some b) (fun _ => []) is t u x r []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_inStk]
      rfl
    have hlen : (b :: is).length + 1 = (is.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_drainTmp {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (t u x r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[t.length + 1]
      (some (vextAuxCfg cR .drainTmp ob (fun _ => []) [] t u x r [])) =
      some (vextAuxCfg cR .drainU none (fun _ => []) [] [] u x r []) := by
  induction t generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_vextMkStk_tmp]
    rfl
  | cons b ts ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainTmp ob (fun _ => []) [] (b :: ts) u x r []) =
        some (vextAuxCfg cR .drainTmp (some b) (fun _ => []) [] ts u x r []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_tmp]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_drainU {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (u x r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[u.length + 1]
      (some (vextAuxCfg cR .drainU ob (fun _ => []) [] [] u x r [])) =
      some (vextAuxCfg cR .drainX none (fun _ => []) [] [] [] x r []) := by
  induction u generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_vextMkStk_uStk]
    rfl
  | cons b us ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainU ob (fun _ => []) [] [] (b :: us) x r []) =
        some (vextAuxCfg cR .drainU (some b) (fun _ => []) [] [] us x r []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_uStk]
      rfl
    have hlen : (b :: us).length + 1 = (us.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_drainX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (x r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[x.length + 1]
      (some (vextAuxCfg cR .drainX ob (fun _ => []) [] [] [] x r [])) =
      some (vextAuxCfg cR .drainRemReject none (fun _ => []) [] [] [] [] r []) := by
  induction x generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_vextMkStk_xRev]
    rfl
  | cons b xs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainX ob (fun _ => []) [] [] [] (b :: xs) r []) =
        some (vextAuxCfg cR .drainX (some b) (fun _ => []) [] [] [] xs r []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_drainRemReject {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[r.length + 1]
      (some (vextAuxCfg cR .drainRemReject ob (fun _ => []) [] [] [] [] r [])) =
      some (haltList (vextTM cR) [false]) := by
  induction r generalizing ob with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (vextAuxStmt cR .drainRemReject) (cR.tm.initialState, ob)
      (vextMkStk cR.tm (fun _ => []) [] [] [] [] [] [])) = some (haltList (vextTM cR) [false])
    congr 1
    simp only [vextAuxStmt, TM2.stepAux, vextMkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, update_vextMkStk_remStk, update_vextMkStk_out]
    exact haltList_vextTM cR [false]
  | cons b rs ih =>
    have hstep : (vextTM cR).step
        (vextAuxCfg cR .drainRemReject ob (fun _ => []) [] [] [] [] (b :: rs) []) =
        some (vextAuxCfg cR .drainRemReject (some b) (fun _ => []) [] [] [] [] rs []) := by
      simp only [FinTM2.step, TM2.step, vextTM, vextAuxCfg, vextAuxStmt, TM2.stepAux, vextMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_vextMkStk_remStk]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma vext_run_drainAll {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (i t u x r : List Bool) (ob : Option Bool) :
    (flip bind (vextTM cR).step)^[i.length + t.length + u.length + x.length + r.length + 5]
      (some (vextAuxCfg cR .drainIn ob (fun _ => []) i t u x r [])) =
      some (haltList (vextTM cR) [false]) := by
  have h1 := vext_run_drainIn cR i t u x r ob
  have h2 := vext_run_drainTmp cR t u x r none
  have h3 := vext_run_drainU cR u x r none
  have h4 := vext_run_drainX cR x r none
  have h5 := vext_run_drainRemReject cR r none
  have hall := iterate_trans (iterate_trans (iterate_trans (iterate_trans h1 h2) h3) h4) h5
  have hsteps :
      (((i.length + 1) + (t.length + 1)) + (u.length + 1)) + (x.length + 1) + (r.length + 1) =
        i.length + t.length + u.length + x.length + r.length + 5 := by omega
  rw [hsteps] at hall
  exact hall

private lemma vext_isPolyTimeVerifier {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    IsPolyTimeVerifier (V_ext R) := by
  refine ⟨{
    tm := vextTM cR
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := cR.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 20
    outputsFun := fun ⟨u, suff⟩ => evalsOfExists ?_
  }⟩
  have hN : (encodeBitPair (u, suff)).length = 2 * u.length + 1 + suff.length := by
    simp [encodeBitPair, length_encodeBitsWithEnd]
  have hinit : initList (vextTM cR) (List.map (Equiv.refl Bool).invFun (encodeBitPair (u, suff))) =
      vextAuxCfg cR .readU none (fun _ => []) (encodeBitsWithEnd u ++ suff) [] [] [] [] [] := by
    simpa [List.map_id, encodeBitPair] using initList_vextTM cR (encodeBitPair (u, suff))
  have h1 := vext_run_readU cR u suff [] none
  simp only [List.append_nil] at h1
  have h2 := vext_run_revU cR suff u.reverse [] (some false)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h12 := iterate_trans h1 h2
  rw [← hinit] at h12
  cases hdec1 : decodeBitsWithEnd u with
  | none =>
    have hV : V_ext R (u, suff) = false := by
      simp [V_ext, decodeTriple, hdec1]
    obtain ⟨stepsX, xR', ob', hstepsX, hxR', h3⟩ := vext_run_parseX_none cR u suff [] none hdec1
    have h4 := vext_run_drainAll cR suff [] [] xR' [] ob'
    have hall := iterate_trans (iterate_trans h12 h3) h4
    refine ⟨(u.length + 1 + (u.length + 1) + stepsX) +
        (suff.length + ([] : List Bool).length + ([] : List Bool).length + xR'.length +
          ([] : List Bool).length + 5), ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_nil] at hxR' ⊢
      omega
    · simpa [hV, encodeBool, List.map_id] using hall
  | some p1 =>
    rcases p1 with ⟨x, rest1⟩
    have hu_eq : u = encodeBitsWithEnd x ++ rest1 := decodeBitsWithEnd_eq_some u x rest1 hdec1
    have hu_len : u.length = 2 * x.length + 1 + rest1.length := by
      rw [hu_eq, List.length_append, length_encodeBitsWithEnd]
    have h3 := vext_run_parseX_ok cR suff x rest1 [] none
    simp only [List.append_nil] at h3
    rw [← hu_eq] at h3
    have h123 := iterate_trans h12 h3
    cases hdec2 : decodeBitsWithEnd rest1 with
    | none =>
      have hV : V_ext R (u, suff) = false := by
        simp [V_ext, decodeTriple, hdec1, hdec2]
      obtain ⟨stepsR, rS', ob', hstepsR, hrS', h4⟩ :=
        vext_run_parseRem_none cR rest1 suff x.reverse [] (some false) hdec2
      have h5 := vext_run_drainAll cR suff [] [] x.reverse rS' ob'
      have hall := iterate_trans (iterate_trans h123 h4) h5
      refine ⟨((u.length + 1 + (u.length + 1) + (x.length + 1)) + stepsR) +
          (suff.length + ([] : List Bool).length + ([] : List Bool).length + x.reverse.length +
            rS'.length + 5), ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_nil, List.length_reverse] at hrS' ⊢
        omega
      · simpa [hV, encodeBool, List.map_id] using hall
    | some p2 =>
      rcases p2 with ⟨rem, pref⟩
      have hr1_eq : rest1 = encodeBitsWithEnd rem ++ pref :=
        decodeBitsWithEnd_eq_some rest1 rem pref hdec2
      have hr1_len : rest1.length = 2 * rem.length + 1 + pref.length := by
        rw [hr1_eq, List.length_append, length_encodeBitsWithEnd]
      have hdecT : decodeTriple u = some (x, rem, pref) := by
        simp [decodeTriple, hdec1, hdec2]
      have h4 := vext_run_parseRem_ok cR suff rem pref x.reverse [] (some false)
      simp only [List.append_nil] at h4
      rw [← hr1_eq] at h4
      have h1234 := iterate_trans h123 h4
      by_cases hle : suff.length ≤ rem.length
      · have hV : V_ext R (u, suff) = R (x, pref ++ suff) := by
          simp [V_ext, hdecT, hle]
        have h5 := vext_run_checkSuff_le cR suff [] pref x.reverse rem.reverse (some false)
          (by simpa using hle)
        simp only [List.append_nil] at h5
        have h6 := vext_run_drainRem cR suff.reverse pref x.reverse (rem.reverse.drop suff.length) none
        have h7 := vext_run_pushSuff cR suff.reverse pref x.reverse [] none
        simp only [singleK₀_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h7
        have h8 := vext_run_revPref cR pref [] x.reverse (suff.map cR.inputAlphabet.invFun) none
        simp only [List.append_nil] at h8
        have h9 := vext_run_pushPref cR pref.reverse x.reverse (suff.map cR.inputAlphabet.invFun) none
        simp only [List.reverse_reverse, List.length_reverse] at h9
        have h10 := vext_run_emitX cR x.reverse
          (cR.inputAlphabet.invFun false ::
            (pref.map cR.inputAlphabet.invFun ++ suff.map cR.inputAlphabet.invFun)) none
        have henc : encPush cR.inputAlphabet.invFun x.reverse
            (cR.inputAlphabet.invFun false ::
              (pref.map cR.inputAlphabet.invFun ++ suff.map cR.inputAlphabet.invFun)) =
            List.map cR.inputAlphabet.invFun (encodeBitPair (x, pref ++ suff)) := by
          rw [← List.map_append, encPush_reverse]
          rfl
        rw [henc, List.length_reverse] at h10
        have hrun : EvalsToInTime cR.tm.step
            (initList cR.tm (List.map cR.inputAlphabet.invFun (encodeBitPair (x, pref ++ suff))))
            (Option.map (haltList cR.tm)
              (some (List.map cR.outputAlphabet.invFun (encodeBool (R (x, pref ++ suff))))))
            (cR.time.eval (encodeBitPair (x, pref ++ suff)).length) :=
          cR.outputsFun (x, pref ++ suff)
        have h11 := vext_iterate_liftCfg cR hrun.steps hrun.evals_in_steps
        have h12post :
            (flip bind (vextTM cR).step)^[1]
              (some (vextLiftCfg cR
                (haltList cR.tm (List.map cR.outputAlphabet.invFun (encodeBool (R (x, pref ++ suff))))))) =
              some (haltList (vextTM cR) [R (x, pref ++ suff)]) := by
          refine iterate_one ?_
          exact vext_step_post cR (R (x, pref ++ suff))
        have hall :=
          iterate_trans
            (iterate_trans
              (iterate_trans
                (iterate_trans
                  (iterate_trans
                    (iterate_trans
                      (iterate_trans
                        (iterate_trans h1234 h5) h6) h7) h8) h9) h10) h11) h12post
        have hsub_len : (encodeBitPair (x, pref ++ suff)).length ≤ (encodeBitPair (u, suff)).length := by
          simp only [encodeBitPair, List.length_append, length_encodeBitsWithEnd]
          omega
        have hrun_le : hrun.steps ≤ cR.time.eval (encodeBitPair (u, suff)).length :=
          le_trans hrun.steps_le_m (poly_eval_mono cR.time hsub_len)
        refine ⟨((((((((u.length + 1 + (u.length + 1) + (x.length + 1) + (rem.length + 1)) +
            (suff.length + 1)) + ((rem.reverse.drop suff.length).length + 1)) +
            (suff.length + 1)) + (pref.length + 1)) + (pref.length + 1)) + (x.length + 1)) +
            hrun.steps) + 1, ?_, ?_⟩
        · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            List.length_drop, List.length_reverse]
          omega
        · simpa [hV, encodeBool, List.map_id] using hall
      · have hgt : rem.reverse.length < suff.length := by simp; omega
        have hV : V_ext R (u, suff) = false := by
          simp [V_ext, hdecT, hle]
        obtain ⟨stepsC, inS', tmp', ob', hstepsC, hlenC, h5⟩ :=
          vext_run_checkSuff_gt cR rem.reverse suff [] pref x.reverse (some false) hgt
        have h6 := vext_run_drainAll cR inS' tmp' pref x.reverse [] ob'
        have hall := iterate_trans (iterate_trans h1234 h5) h6
        refine ⟨((u.length + 1 + (u.length + 1) + (x.length + 1) + (rem.length + 1)) + stepsC) +
            (inS'.length + tmp'.length + pref.length + x.reverse.length +
              ([] : List Bool).length + 5), ?_, ?_⟩
        · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            List.length_nil, List.length_reverse] at hstepsC hlenC ⊢
          omega
        · simpa [hV, encodeBool, List.map_id] using hall

private lemma L_ext_mem_NPClass {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    L_ext R ∈ NPClass := by
  refine ⟨Polynomial.X, V_ext R, vext_isPolyTimeVerifier cR, fun u => ?_⟩
  simp [L_ext_iff]

/-! ### Section C: Pure Specification of `findLoop` and `findFn` -/

private noncomputable def findLoop (R : List Bool × List Bool → Bool) (x : List Bool) :
    List Bool → List Bool → List Bool
  | rem, pref =>
      if R (x, pref) then true :: pref
      else match rem with
        | [] => true :: pref
        | _ :: rem' =>
            if L_ext R (encodeTriple x rem' (pref ++ [false])) then
              findLoop R x rem' (pref ++ [false])
            else
              findLoop R x rem' (pref ++ [true])

private noncomputable def findFn (R : List Bool × List Bool → Bool) :
    List Bool × List Bool → List Bool
  | (x, budget) =>
      if L_ext R (encodeTriple x budget []) then
        findLoop R x budget []
      else
        []

private lemma findLoop_spec (R : List Bool × List Bool → Bool) (x : List Bool) :
    ∀ (rem pref : List Bool),
      (∃ suff : List Bool, suff.length ≤ rem.length ∧ R (x, pref ++ suff) = true) →
      ∃ suff : List Bool, suff.length ≤ rem.length ∧ R (x, pref ++ suff) = true ∧
        findLoop R x rem pref = true :: (pref ++ suff)
  | rem, pref, hex => by
      by_cases hRp : R (x, pref) = true
      · refine ⟨[], Nat.zero_le _, by simpa using hRp, ?_⟩
        unfold findLoop
        simp [hRp]
      · have hRpf : R (x, pref) = false := Bool.eq_false_iff.mpr hRp
        rcases hex with ⟨suff, hlen, hRs⟩
        cases rem with
        | nil =>
          have hs0 : suff = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
          subst hs0
          simp [hRpf] at hRs
        | cons b rem' =>
          cases suff with
          | nil =>
            simp [hRpf] at hRs
          | cons s tail =>
            have htail_len : tail.length ≤ rem'.length := by simp at hlen; omega
            have hRs' : R (x, (pref ++ [s]) ++ tail) = true := by
              simpa [List.append_assoc] using hRs
            by_cases hF : L_ext R (encodeTriple x rem' (pref ++ [false])) = true
            · have hexF : ∃ suff' : List Bool, suff'.length ≤ rem'.length ∧
                  R (x, (pref ++ [false]) ++ suff') = true :=
                (L_ext_encodeTriple R x rem' (pref ++ [false])).mp hF
              obtain ⟨suff', hlen', hR', hfl⟩ := findLoop_spec R x rem' (pref ++ [false]) hexF
              refine ⟨false :: suff', by simp; omega, by simpa [List.append_assoc] using hR', ?_⟩
              unfold findLoop
              simp [hRpf, hF, hfl, List.append_assoc]
            · have hs_true : s = true := by
                cases s
                · exfalso
                  exact hF ((L_ext_encodeTriple R x rem' (pref ++ [false])).mpr
                    ⟨tail, htail_len, hRs'⟩)
                · rfl
              subst hs_true
              have hexT : ∃ suff' : List Bool, suff'.length ≤ rem'.length ∧
                  R (x, (pref ++ [true]) ++ suff') = true :=
                ⟨tail, htail_len, hRs'⟩
              obtain ⟨suff', hlen', hR', hfl⟩ := findLoop_spec R x rem' (pref ++ [true]) hexT
              refine ⟨true :: suff', by simp; omega, by simpa [List.append_assoc] using hR', ?_⟩
              unfold findLoop
              simp [hRpf, hF, hfl, List.append_assoc]

private lemma findFn_spec (R : List Bool × List Bool → Bool) (x budget : List Bool) :
    (findFn R (x, budget) = [] ↔
      ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
    (findFn R (x, budget) ≠ [] → ∃ w : List Bool,
      w.length ≤ budget.length ∧ R (x, w) = true ∧ findFn R (x, budget) = true :: w) := by
  by_cases hex : ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true
  · have hL : L_ext R (encodeTriple x budget []) = true :=
      (L_ext_encodeTriple R x budget []).mpr (by simpa using hex)
    obtain ⟨w, hlen, hRw, hfl⟩ := findLoop_spec R x budget [] (by simpa using hex)
    have hval : findFn R (x, budget) = true :: w := by
      simp [findFn, hL, hfl]
    refine ⟨?_, ?_⟩
    · simp [hval, hex]
    · intro _
      exact ⟨w, hlen, by simpa using hRw, hval⟩
  · have hL : L_ext R (encodeTriple x budget []) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hex (by simpa using (L_ext_encodeTriple R x budget []).mp h)
    have hval : findFn R (x, budget) = [] := by
      simp [findFn, hL]
    refine ⟨?_, ?_⟩
    · simp [hval, hex]
    · intro hne
      exact absurd hval hne

/-! ### Section D: Combining `cR` and `cD` into the Polynomial-Time `FinTM2` for `findFn` -/

private inductive FindK
  | inStk
  | xRev
  | prefRev
  | tmp
  | out
  deriving DecidableEq

private def findKEquiv : FindK ≃ Fin 5 where
  toFun
    | .inStk => 0
    | .xRev => 1
    | .prefRev => 2
    | .tmp => 3
    | .out => 4
  invFun
    | ⟨0, _⟩ => .inStk
    | ⟨1, _⟩ => .xRev
    | ⟨2, _⟩ => .prefRev
    | ⟨3, _⟩ => .tmp
    | ⟨4, _⟩ => .out
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype FindK := Fintype.ofEquiv (Fin 5) findKEquiv.symm

private inductive FindL
  | readIn
  | dPushPref
  | dRestorePref
  | dRevRem
  | dPushRem
  | dPushX
  | dRestoreX
  | postD
  | rPushPref
  | rRestorePref
  | rPushX
  | rRestoreX
  | postR
  | drainWinIn
  | drainWinX
  | emitWinOut
  | drainFailIn
  | drainFailX
  deriving DecidableEq

private def findLEquiv : FindL ≃ Fin 3 × Fin 6 where
  toFun
    | .readIn => (0, 0)
    | .dPushPref => (0, 1)
    | .dRestorePref => (0, 2)
    | .dRevRem => (0, 3)
    | .dPushRem => (0, 4)
    | .dPushX => (0, 5)
    | .dRestoreX => (1, 0)
    | .postD => (1, 1)
    | .rPushPref => (1, 2)
    | .rRestorePref => (1, 3)
    | .rPushX => (1, 4)
    | .rRestoreX => (1, 5)
    | .postR => (2, 0)
    | .drainWinIn => (2, 1)
    | .drainWinX => (2, 2)
    | .emitWinOut => (2, 3)
    | .drainFailIn => (2, 4)
    | .drainFailX => (2, 5)
  invFun
    | (0, 0) => .readIn
    | (0, 1) => .dPushPref
    | (0, 2) => .dRestorePref
    | (0, 3) => .dRevRem
    | (0, 4) => .dPushRem
    | (0, 5) => .dPushX
    | (1, 0) => .dRestoreX
    | (1, 1) => .postD
    | (1, 2) => .rPushPref
    | (1, 3) => .rRestorePref
    | (1, 4) => .rPushX
    | (1, 5) => .rRestoreX
    | (2, 0) => .postR
    | (2, 1) => .drainWinIn
    | (2, 2) => .drainWinX
    | (2, 3) => .emitWinOut
    | (2, 4) => .drainFailIn
    | (2, 5) => .drainFailX
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private instance : Fintype FindL := Fintype.ofEquiv (Fin 3 × Fin 6) findLEquiv.symm

private abbrev findΓ (tmR tmD : FinTM2) : (tmR.K ⊕ tmD.K) ⊕ FindK → Type
  | .inl (.inl k) => tmR.Γ k
  | .inl (.inr k) => tmD.Γ k
  | .inr _ => Bool

private abbrev FindState (tmR tmD : FinTM2) : Type :=
  (tmR.σ × tmD.σ) × (Option Bool × Bool)

private def findLiftStmtR (tmR tmD : FinTM2) :
    TM2.Stmt tmR.Γ tmR.Λ tmR.σ →
      TM2.Stmt (findΓ tmR tmD) ((tmR.Λ ⊕ tmD.Λ) ⊕ FindL) (FindState tmR tmD)
  | .push s f q => .push (.inl (.inl s)) (fun v => f v.1.1) (findLiftStmtR tmR tmD q)
  | .peek s f q => .peek (.inl (.inl s)) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (findLiftStmtR tmR tmD q)
  | .pop s f q => .pop (.inl (.inl s)) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (findLiftStmtR tmR tmD q)
  | .load a q => .load (fun v => ((a v.1.1, v.1.2), v.2)) (findLiftStmtR tmR tmD q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1.1) (findLiftStmtR tmR tmD q₁) (findLiftStmtR tmR tmD q₂)
  | .goto f => .goto (fun v => .inl (.inl (f v.1.1)))
  | .halt => .goto (fun _ => .inr .postR)

private def findLiftStmtD (tmR tmD : FinTM2) :
    TM2.Stmt tmD.Γ tmD.Λ tmD.σ →
      TM2.Stmt (findΓ tmR tmD) ((tmR.Λ ⊕ tmD.Λ) ⊕ FindL) (FindState tmR tmD)
  | .push s f q => .push (.inl (.inr s)) (fun v => f v.1.2) (findLiftStmtD tmR tmD q)
  | .peek s f q => .peek (.inl (.inr s)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (findLiftStmtD tmR tmD q)
  | .pop s f q => .pop (.inl (.inr s)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (findLiftStmtD tmR tmD q)
  | .load a q => .load (fun v => ((v.1.1, a v.1.2), v.2)) (findLiftStmtD tmR tmD q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1.2) (findLiftStmtD tmR tmD q₁) (findLiftStmtD tmR tmD q₂)
  | .goto f => .goto (fun v => .inl (.inr (f v.1.2)))
  | .halt => .goto (fun _ => .inr .postD)

private def findAuxStmt {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) :
    FindL → TM2.Stmt (findΓ cR.tm cD.tm) ((cR.tm.Λ ⊕ cD.tm.Λ) ⊕ FindL) (FindState cR.tm cD.tm)
  | .readIn =>
    .pop (.inr .inStk) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1 == some true)
        (.pop (.inr .inStk) (fun v o => (v.1, (o, v.2.2)))
          (.push (.inr .xRev) (fun v => v.2.1.getD false)
            (.goto (fun _ => .inr .readIn))))
        (.goto (fun _ => .inr .dPushPref)))
  | .dPushPref =>
    .pop (.inr .prefRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .tmp) (fun v => v.2.1.getD false)
          (.push (.inl (.inr cD.tm.k₀)) (fun v => cD.inputAlphabet.invFun (v.2.1.getD false))
            (.goto (fun _ => .inr .dPushPref))))
        (.goto (fun _ => .inr .dRestorePref)))
  | .dRestorePref =>
    .pop (.inr .tmp) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .prefRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .dRestorePref)))
        (.goto (fun _ => .inr .dRevRem)))
  | .dRevRem =>
    .pop (.inr .inStk) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .tmp) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .dRevRem)))
        (.push (.inl (.inr cD.tm.k₀)) (fun _ => cD.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .dPushRem))))
  | .dPushRem =>
    .pop (.inr .tmp) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .inStk) (fun v => v.2.1.getD false)
          (.push (.inl (.inr cD.tm.k₀)) (fun v => cD.inputAlphabet.invFun (v.2.1.getD false))
            (.push (.inl (.inr cD.tm.k₀)) (fun _ => cD.inputAlphabet.invFun true)
              (.goto (fun _ => .inr .dPushRem)))))
        (.push (.inl (.inr cD.tm.k₀)) (fun _ => cD.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .dPushX))))
  | .dPushX =>
    .pop (.inr .xRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .tmp) (fun v => v.2.1.getD false)
          (.push (.inl (.inr cD.tm.k₀)) (fun v => cD.inputAlphabet.invFun (v.2.1.getD false))
            (.push (.inl (.inr cD.tm.k₀)) (fun _ => cD.inputAlphabet.invFun true)
              (.goto (fun _ => .inr .dPushX)))))
        (.goto (fun _ => .inr .dRestoreX)))
  | .dRestoreX =>
    .pop (.inr .tmp) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .xRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .dRestoreX)))
        (.load (fun v => ((cR.tm.initialState, cD.tm.initialState), (none, v.2.2)))
          (.goto (fun _ => .inl (.inr cD.tm.main)))))
  | .postD =>
    .pop (.inl (.inr cD.tm.k₁)) (fun v o => (v.1, (o.map cD.outputAlphabet, v.2.2)))
      (.branch (fun v => v.2.2)
        (.branch (fun v => v.2.1 == some true)
          (.goto (fun _ => .inr .rPushPref))
          (.pop (.inr .prefRev) (fun v _ => v)
            (.push (.inr .prefRev) (fun _ => true)
              (.goto (fun _ => .inr .rPushPref)))))
        (.branch (fun v => v.2.1 == some true)
          (.goto (fun _ => .inr .rPushPref))
          (.goto (fun _ => .inr .drainFailIn))))
  | .rPushPref =>
    .pop (.inr .prefRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .tmp) (fun v => v.2.1.getD false)
          (.push (.inl (.inl cR.tm.k₀)) (fun v => cR.inputAlphabet.invFun (v.2.1.getD false))
            (.goto (fun _ => .inr .rPushPref))))
        (.goto (fun _ => .inr .rRestorePref)))
  | .rRestorePref =>
    .pop (.inr .tmp) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .prefRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .rRestorePref)))
        (.push (.inl (.inl cR.tm.k₀)) (fun _ => cR.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .rPushX))))
  | .rPushX =>
    .pop (.inr .xRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .tmp) (fun v => v.2.1.getD false)
          (.push (.inl (.inl cR.tm.k₀)) (fun v => cR.inputAlphabet.invFun (v.2.1.getD false))
            (.push (.inl (.inl cR.tm.k₀)) (fun _ => cR.inputAlphabet.invFun true)
              (.goto (fun _ => .inr .rPushX)))))
        (.goto (fun _ => .inr .rRestoreX)))
  | .rRestoreX =>
    .pop (.inr .tmp) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .xRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .rRestoreX)))
        (.load (fun _ => ((cR.tm.initialState, cD.tm.initialState), (none, true)))
          (.goto (fun _ => .inl (.inl cR.tm.main)))))
  | .postR =>
    .pop (.inl (.inl cR.tm.k₁)) (fun v o => (v.1, (o.map cR.outputAlphabet, v.2.2)))
      (.branch (fun v => v.2.1 == some true)
        (.goto (fun _ => .inr .drainWinIn))
        (.pop (.inr .inStk) (fun v o => (v.1, (o, true)))
          (.branch (fun v => v.2.1.isSome)
            (.push (.inr .prefRev) (fun _ => false)
              (.goto (fun _ => .inr .dPushPref)))
            (.goto (fun _ => .inr .drainWinIn)))))
  | .drainWinIn =>
    .pop (.inr .inStk) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainWinIn))
        (.goto (fun _ => .inr .drainWinX)))
  | .drainWinX =>
    .pop (.inr .xRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainWinX))
        (.goto (fun _ => .inr .emitWinOut)))
  | .emitWinOut =>
    .pop (.inr .prefRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .out) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .emitWinOut)))
        (.push (.inr .out) (fun _ => true)
          (.load (fun _ => ((cR.tm.initialState, cD.tm.initialState), (none, false))) .halt)))
  | .drainFailIn =>
    .pop (.inr .inStk) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainFailIn))
        (.goto (fun _ => .inr .drainFailX)))
  | .drainFailX =>
    .pop (.inr .xRev) (fun v o => (v.1, (o, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainFailX))
        (.load (fun _ => ((cR.tm.initialState, cD.tm.initialState), (none, false))) .halt))

private abbrev findTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) : FinTM2 where
  K := (cR.tm.K ⊕ cD.tm.K) ⊕ FindK
  kDecidableEq := inferInstance
  kFin := @instFintypeSum (cR.tm.K ⊕ cD.tm.K) FindK
    (@instFintypeSum cR.tm.K cD.tm.K cR.tm.kFin cD.tm.kFin) inferInstance
  k₀ := .inr .inStk
  k₁ := .inr .out
  Γ := findΓ cR.tm cD.tm
  Λ := (cR.tm.Λ ⊕ cD.tm.Λ) ⊕ FindL
  main := .inr .readIn
  ΛFin := @instFintypeSum (cR.tm.Λ ⊕ cD.tm.Λ) FindL
    (@instFintypeSum cR.tm.Λ cD.tm.Λ cR.tm.ΛFin cD.tm.ΛFin) inferInstance
  σ := FindState cR.tm cD.tm
  initialState := ((cR.tm.initialState, cD.tm.initialState), (none, false))
  σFin := @instFintypeProd (cR.tm.σ × cD.tm.σ) (Option Bool × Bool)
    (@instFintypeProd cR.tm.σ cD.tm.σ cR.tm.σFin cD.tm.σFin) inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl (.inl l) => findLiftStmtR cR.tm cD.tm (cR.tm.m l)
    | .inl (.inr l) => findLiftStmtD cR.tm cD.tm (cD.tm.m l)
    | .inr l => findAuxStmt cR cD l

private def findMkStk (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (inS xR pR tmpS outS : List Bool) : ∀ s', List (findΓ tmR tmD s')
  | .inl (.inl s) => SR s
  | .inl (.inr s) => SD s
  | .inr .inStk => inS
  | .inr .xRev => xR
  | .inr .prefRev => pR
  | .inr .tmp => tmpS
  | .inr .out => outS

private lemma update_findMkStk_R (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o : List Bool) (s : tmR.K) (xs : List (tmR.Γ s)) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inl (.inl s)) xs =
      findMkStk tmR tmD (Function.update SR s xs) SD i x p t o := by
  funext s'
  rcases s' with (j | j) | b
  · by_cases h : j = s
    · subst h; rw [Function.update_self]; dsimp only [findMkStk]; rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]; dsimp only [findMkStk]; rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; cases b <;> rfl

private lemma update_findMkStk_D (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o : List Bool) (s : tmD.K) (xs : List (tmD.Γ s)) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inl (.inr s)) xs =
      findMkStk tmR tmD SR (Function.update SD s xs) i x p t o := by
  funext s'
  rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = s
    · subst h; rw [Function.update_self]; dsimp only [findMkStk]; rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]; dsimp only [findMkStk]; rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases b <;> rfl

private lemma update_findMkStk_inStk (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o l : List Bool) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inr .inStk) l =
      findMkStk tmR tmD SR SD l x p t o := by
  funext s'; rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma update_findMkStk_xRev (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o l : List Bool) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inr .xRev) l =
      findMkStk tmR tmD SR SD i l p t o := by
  funext s'; rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma update_findMkStk_prefRev (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o l : List Bool) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inr .prefRev) l =
      findMkStk tmR tmD SR SD i x l t o := by
  funext s'; rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma update_findMkStk_tmp (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o l : List Bool) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inr .tmp) l =
      findMkStk tmR tmD SR SD i x p l o := by
  funext s'; rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma update_findMkStk_out (tmR tmD : FinTM2)
    (SR : ∀ s, List (tmR.Γ s)) (SD : ∀ s, List (tmD.Γ s))
    (i x p t o l : List Bool) :
    Function.update (findMkStk tmR tmD SR SD i x p t o) (.inr .out) l =
      findMkStk tmR tmD SR SD i x p t l := by
  funext s'; rcases s' with (j | j) | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private def findAuxCfg {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (l : FindL) (ob : Option Bool) (flag : Bool)
    (SR : ∀ s, List (cR.tm.Γ s)) (SD : ∀ s, List (cD.tm.Γ s))
    (i x p t o : List Bool) : (findTM cR cD).Cfg where
  l := some (.inr l)
  var := ((cR.tm.initialState, cD.tm.initialState), (ob, flag))
  stk := findMkStk cR.tm cD.tm SR SD i x p t o

private def findLiftCfgR {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (i x p : List Bool) (cfg : cR.tm.Cfg) : (findTM cR cD).Cfg where
  l := match cfg.l with
    | some l => some (.inl (.inl l))
    | none => some (.inr .postR)
  var := ((cfg.var, cD.tm.initialState), (none, true))
  stk := findMkStk cR.tm cD.tm cfg.stk (fun _ => []) i x p [] []

private def findLiftCfgD {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (i x p : List Bool) (cfg : cD.tm.Cfg) : (findTM cR cD).Cfg where
  l := match cfg.l with
    | some l => some (.inl (.inr l))
    | none => some (.inr .postD)
  var := ((cR.tm.initialState, cfg.var), (none, flag))
  stk := findMkStk cR.tm cD.tm (fun _ => []) cfg.stk i x p [] []

private lemma find_stepAux_liftStmtR {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (i x p : List Bool)
    (q : TM2.Stmt cR.tm.Γ cR.tm.Λ cR.tm.σ) (v : cR.tm.σ) (SR : ∀ s, List (cR.tm.Γ s)) :
    TM2.stepAux (findLiftStmtR cR.tm cD.tm q) ((v, cD.tm.initialState), (none, true))
      (findMkStk cR.tm cD.tm SR (fun _ => []) i x p [] []) =
      findLiftCfgR cR cD i x p (TM2.stepAux q v SR) := by
  induction q generalizing v SR with
  | push s f q ih =>
    simp only [findLiftStmtR, TM2.stepAux, findMkStk]
    rw [update_findMkStk_R]
    exact ih v (Function.update SR s (f v :: SR s))
  | peek s f q ih =>
    simp only [findLiftStmtR, TM2.stepAux, findMkStk]
    exact ih (f v (SR s).head?) SR
  | pop s f q ih =>
    simp only [findLiftStmtR, TM2.stepAux, findMkStk]
    rw [update_findMkStk_R]
    exact ih (f v (SR s).head?) (Function.update SR s (SR s).tail)
  | load f q ih =>
    simp only [findLiftStmtR, TM2.stepAux]
    exact ih (f v) SR
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [findLiftStmtR, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v SR
    · exact ih₁ v SR
  | goto f => rfl
  | halt => rfl

private lemma find_step_liftCfgR {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (i x p : List Bool) {cfg cfg' : cR.tm.Cfg} (h : cR.tm.step cfg = some cfg') :
    (findTM cR cD).step (findLiftCfgR cR cD i x p cfg) =
      some (findLiftCfgR cR cD i x p cfg') := by
  cases cfg with
  | mk l v SR =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (find_stepAux_liftStmtR cR cD i x p (cR.tm.m l) v SR)

private lemma find_iterate_liftCfgR {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (i x p : List Bool) (n : ℕ) {cfg cfg' : cR.tm.Cfg}
    (h : (flip bind cR.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (findTM cR cD).step)^[n] (some (findLiftCfgR cR cD i x p cfg)) =
      some (findLiftCfgR cR cD i x p cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cR.tm.step)^[n] (cR.tm.step cfg) = some cfg' at h
    cases hstep : cR.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (findTM cR cD).step)^[n]
        ((findTM cR cD).step (findLiftCfgR cR cD i x p cfg)) = _
      rw [find_step_liftCfgR cR cD i x p hstep]
      exact ih h

private lemma find_stepAux_liftStmtD {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (i x p : List Bool)
    (q : TM2.Stmt cD.tm.Γ cD.tm.Λ cD.tm.σ) (v : cD.tm.σ) (SD : ∀ s, List (cD.tm.Γ s)) :
    TM2.stepAux (findLiftStmtD cR.tm cD.tm q) ((cR.tm.initialState, v), (none, flag))
      (findMkStk cR.tm cD.tm (fun _ => []) SD i x p [] []) =
      findLiftCfgD cR cD flag i x p (TM2.stepAux q v SD) := by
  induction q generalizing v SD with
  | push s f q ih =>
    simp only [findLiftStmtD, TM2.stepAux, findMkStk]
    rw [update_findMkStk_D]
    exact ih v (Function.update SD s (f v :: SD s))
  | peek s f q ih =>
    simp only [findLiftStmtD, TM2.stepAux, findMkStk]
    exact ih (f v (SD s).head?) SD
  | pop s f q ih =>
    simp only [findLiftStmtD, TM2.stepAux, findMkStk]
    rw [update_findMkStk_D]
    exact ih (f v (SD s).head?) (Function.update SD s (SD s).tail)
  | load f q ih =>
    simp only [findLiftStmtD, TM2.stepAux]
    exact ih (f v) SD
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [findLiftStmtD, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v SD
    · exact ih₁ v SD
  | goto f => rfl
  | halt => rfl

private lemma find_step_liftCfgD {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (i x p : List Bool) {cfg cfg' : cD.tm.Cfg} (h : cD.tm.step cfg = some cfg') :
    (findTM cR cD).step (findLiftCfgD cR cD flag i x p cfg) =
      some (findLiftCfgD cR cD flag i x p cfg') := by
  cases cfg with
  | mk l v SD =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (find_stepAux_liftStmtD cR cD flag i x p (cD.tm.m l) v SD)

private lemma find_iterate_liftCfgD {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (i x p : List Bool) (n : ℕ) {cfg cfg' : cD.tm.Cfg}
    (h : (flip bind cD.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (findTM cR cD).step)^[n] (some (findLiftCfgD cR cD flag i x p cfg)) =
      some (findLiftCfgD cR cD flag i x p cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cD.tm.step)^[n] (cD.tm.step cfg) = some cfg' at h
    cases hstep : cD.tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (findTM cR cD).step)^[n]
        ((findTM cR cD).step (findLiftCfgD cR cD flag i x p cfg)) = _
      rw [find_step_liftCfgD cR cD flag i x p hstep]
      exact ih h

private lemma initList_findTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) (w : List Bool) :
    initList (findTM cR cD) w =
      findAuxCfg cR cD .readIn none false (fun _ => []) (fun _ => []) w [] [] [] [] := by
  simp only [initList, findAuxCfg]
  congr 1
  funext s'
  rcases s' with (j | j) | b
  · rw [dif_neg (by simp)]; rfl
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma haltList_findTM {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) (outS : List Bool) :
    ⟨none, ((cR.tm.initialState, cD.tm.initialState), (none, false)),
      findMkStk cR.tm cD.tm (fun _ => []) (fun _ => []) [] [] [] [] outS⟩ =
      haltList (findTM cR cD) outS := by
  dsimp only [haltList]
  congr 1
  funext s'
  rcases s' with (j | j) | b
  · rw [dif_neg (by simp)]; rfl
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [findMkStk]

private lemma find_run_readIn {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (x rest acc : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[x.length + 1]
      (some (findAuxCfg cR cD .readIn ob false (fun _ => []) (fun _ => [])
        (encodeBitsWithEnd x ++ rest) acc [] [] [])) =
      some (findAuxCfg cR cD .dPushPref (some false) false (fun _ => []) (fun _ => [])
        rest (x.reverse ++ acc) [] [] []) := by
  induction x generalizing acc ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      encodeBitsWithEnd, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
      update_findMkStk_inStk, List.reverse_nil]
    rfl
  | cons b xs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .readIn ob false (fun _ => []) (fun _ => [])
          (encodeBitsWithEnd (b :: xs) ++ rest) acc [] [] []) =
        some (findAuxCfg cR cD .readIn (some b) false (fun _ => []) (fun _ => [])
          (encodeBitsWithEnd xs ++ rest) (b :: acc) [] [] []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, update_findMkStk_inStk, update_findMkStk_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc) (some b)

private lemma find_run_dPushPref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[pR.length + 1]
      (some (findAuxCfg cR cD .dPushPref ob flag (fun _ => []) (singleK₀ cD.tm w) rem xR pR t [])) =
      some (findAuxCfg cR cD .dRestorePref none flag (fun _ => [])
        (singleK₀ cD.tm (pR.reverse.map cD.inputAlphabet.invFun ++ w))
        rem xR [] (pR.reverse ++ t) []) := by
  induction pR generalizing t w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_prefRev, List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b ps ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dPushPref ob flag (fun _ => []) (singleK₀ cD.tm w)
          rem xR (b :: ps) t []) =
        some (findAuxCfg cR cD .dPushPref (some b) flag (fun _ => [])
          (singleK₀ cD.tm (cD.inputAlphabet.invFun b :: w)) rem xR ps (b :: t) []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_prefRev, update_findMkStk_tmp, update_findMkStk_D,
        singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: ps).length + 1 = (ps.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (b :: t) (cD.inputAlphabet.invFun b :: w) (some b)

private lemma find_run_dRestorePref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[t.length + 1]
      (some (findAuxCfg cR cD .dRestorePref ob flag (fun _ => []) (singleK₀ cD.tm w) rem xR pR t [])) =
      some (findAuxCfg cR cD .dRevRem none flag (fun _ => []) (singleK₀ cD.tm w)
        rem xR (t.reverse ++ pR) [] []) := by
  induction t generalizing pR ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_tmp, List.reverse_nil, List.nil_append]
    rfl
  | cons b ts ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dRestorePref ob flag (fun _ => []) (singleK₀ cD.tm w)
          rem xR pR (b :: ts) []) =
        some (findAuxCfg cR cD .dRestorePref (some b) flag (fun _ => []) (singleK₀ cD.tm w)
          rem xR (b :: pR) ts []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_tmp, update_findMkStk_prefRev]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: pR) (some b)

private lemma find_run_dRevRem {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[rem.length + 1]
      (some (findAuxCfg cR cD .dRevRem ob flag (fun _ => []) (singleK₀ cD.tm w) rem xR pR t [])) =
      some (findAuxCfg cR cD .dPushRem none flag (fun _ => [])
        (singleK₀ cD.tm (cD.inputAlphabet.invFun false :: w)) [] xR pR (rem.reverse ++ t) []) := by
  induction rem generalizing t ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_inStk, update_findMkStk_D, singleK₀_self, update_singleK₀,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b rs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dRevRem ob flag (fun _ => []) (singleK₀ cD.tm w)
          (b :: rs) xR pR t []) =
        some (findAuxCfg cR cD .dRevRem (some b) flag (fun _ => []) (singleK₀ cD.tm w)
          rs xR pR (b :: t) []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_inStk, update_findMkStk_tmp]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: t) (some b)

private lemma find_run_dPushRem {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (acc xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[t.length + 1]
      (some (findAuxCfg cR cD .dPushRem ob flag (fun _ => []) (singleK₀ cD.tm w) acc xR pR t [])) =
      some (findAuxCfg cR cD .dPushX none flag (fun _ => [])
        (singleK₀ cD.tm (cD.inputAlphabet.invFun false :: encPush cD.inputAlphabet.invFun t w))
        (t.reverse ++ acc) xR pR [] []) := by
  induction t generalizing acc w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_tmp, update_findMkStk_D, singleK₀_self, update_singleK₀,
      encPush, List.reverse_nil, List.nil_append]
    rfl
  | cons b ts ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dPushRem ob flag (fun _ => []) (singleK₀ cD.tm w)
          acc xR pR (b :: ts) []) =
        some (findAuxCfg cR cD .dPushRem (some b) flag (fun _ => [])
          (singleK₀ cD.tm (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun b :: w))
          (b :: acc) xR pR ts []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_tmp, update_findMkStk_inStk, update_findMkStk_D,
        singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc, encPush] using
      ih (b :: acc) (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun b :: w) (some b)

private lemma find_run_dPushX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[xR.length + 1]
      (some (findAuxCfg cR cD .dPushX ob flag (fun _ => []) (singleK₀ cD.tm w) rem xR pR t [])) =
      some (findAuxCfg cR cD .dRestoreX none flag (fun _ => [])
        (singleK₀ cD.tm (encPush cD.inputAlphabet.invFun xR w))
        rem [] pR (xR.reverse ++ t) []) := by
  induction xR generalizing t w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_xRev, encPush, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dPushX ob flag (fun _ => []) (singleK₀ cD.tm w)
          rem (b :: xs) pR t []) =
        some (findAuxCfg cR cD .dPushX (some b) flag (fun _ => [])
          (singleK₀ cD.tm (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun b :: w))
          rem xs pR (b :: t) []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_xRev, update_findMkStk_tmp, update_findMkStk_D,
        singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc, encPush] using
      ih (b :: t) (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun b :: w) (some b)

private lemma find_run_dRestoreX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cD.tm.Γ cD.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[t.length + 1]
      (some (findAuxCfg cR cD .dRestoreX ob flag (fun _ => []) (singleK₀ cD.tm w) rem xR pR t [])) =
      some (findLiftCfgD cR cD flag rem (t.reverse ++ xR) pR (initList cD.tm w)) := by
  induction t generalizing xR ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_tmp, findLiftCfgD, initList, List.reverse_nil, List.nil_append]
    congr 1
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons b ts ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .dRestoreX ob flag (fun _ => []) (singleK₀ cD.tm w)
          rem xR pR (b :: ts) []) =
        some (findAuxCfg cR cD .dRestoreX (some b) flag (fun _ => []) (singleK₀ cD.tm w)
          rem (b :: xR) pR ts []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_tmp, update_findMkStk_xRev]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: xR) (some b)

private lemma find_run_callD {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (x rem pref : List Bool) (ob : Option Bool) :
    ∃ steps, steps ≤ 2 * x.length + 2 * rem.length + 2 * pref.length + 6 +
        cD.time.eval (encodeTriple x rem pref).length ∧
      (flip bind (findTM cR cD).step)^[steps]
        (some (findAuxCfg cR cD .dPushPref ob flag (fun _ => []) (fun _ => [])
          rem x.reverse pref.reverse [] [])) =
        some (findLiftCfgD cR cD flag rem x.reverse pref.reverse
          (haltList cD.tm [cD.outputAlphabet.invFun (L_ext R (encodeTriple x rem pref))])) := by
  have h1 := find_run_dPushPref cR cD flag rem x.reverse pref.reverse [] [] ob
  simp only [singleK₀_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h1
  have h2 := find_run_dRestorePref cR cD flag rem x.reverse [] pref
    (pref.map cD.inputAlphabet.invFun) none
  simp only [List.append_nil] at h2
  have h3 := find_run_dRevRem cR cD flag rem x.reverse pref.reverse []
    (pref.map cD.inputAlphabet.invFun) none
  simp only [List.append_nil] at h3
  have h4 := find_run_dPushRem cR cD flag [] x.reverse pref.reverse rem.reverse
    (cD.inputAlphabet.invFun false :: pref.map cD.inputAlphabet.invFun) none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  have henc1 : encPush cD.inputAlphabet.invFun rem.reverse
      (cD.inputAlphabet.invFun false :: pref.map cD.inputAlphabet.invFun) =
      List.map cD.inputAlphabet.invFun (encodeBitsWithEnd rem ++ pref) :=
    encPush_reverse cD.inputAlphabet.invFun rem pref
  rw [henc1] at h4
  have h5 := find_run_dPushX cR cD flag rem x.reverse pref.reverse []
    (cD.inputAlphabet.invFun false ::
      List.map cD.inputAlphabet.invFun (encodeBitsWithEnd rem ++ pref)) none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  have henc2 : encPush cD.inputAlphabet.invFun x.reverse
      (cD.inputAlphabet.invFun false ::
        List.map cD.inputAlphabet.invFun (encodeBitsWithEnd rem ++ pref)) =
      List.map cD.inputAlphabet.invFun (encodeTriple x rem pref) := by
    rw [encPush_reverse]
    simp [encodeTriple, List.append_assoc]
  rw [henc2] at h5
  have h6 := find_run_dRestoreX cR cD flag rem [] pref.reverse x
    (List.map cD.inputAlphabet.invFun (encodeTriple x rem pref)) none
  simp only [List.append_nil] at h6
  have hrun : EvalsToInTime cD.tm.step
      (initList cD.tm (List.map cD.inputAlphabet.invFun (id (encodeTriple x rem pref))))
      (Option.map (haltList cD.tm)
        (some (List.map cD.outputAlphabet.invFun (encodeBool (L_ext R (encodeTriple x rem pref))))))
      (cD.time.eval (id (encodeTriple x rem pref)).length) :=
    cD.outputsFun (encodeTriple x rem pref)
  have h7 := find_iterate_liftCfgD cR cD flag rem x.reverse pref.reverse hrun.steps hrun.evals_in_steps
  have hall :=
    iterate_trans
      (iterate_trans
        (iterate_trans
          (iterate_trans
            (iterate_trans
              (iterate_trans h1 h2) h3) h4) h5) h6) h7
  refine ⟨((((((pref.length + 1) + (pref.length + 1)) + (rem.length + 1)) +
      (rem.length + 1)) + (x.length + 1)) + (x.length + 1)) + hrun.steps, ?_, ?_⟩
  · have hle := hrun.steps_le_m
    dsimp only [id_eq] at hle
    omega
  · simpa [encodeBool] using hall

private lemma find_step_postD_init {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (rem xR : List Bool) (res : Bool) :
    (findTM cR cD).step
      (findLiftCfgD cR cD false rem xR [] (haltList cD.tm [cD.outputAlphabet.invFun res])) =
      some (findAuxCfg cR cD (if res then .rPushPref else .drainFailIn)
        (some res) false (fun _ => []) (fun _ => []) rem xR [] [] []) := by
  change some (TM2.stepAux (findAuxStmt cR cD .postD)
    ((cR.tm.initialState, cD.tm.initialState), (none, false))
    (findMkStk cR.tm cD.tm (fun _ => []) (haltList cD.tm [cD.outputAlphabet.invFun res]).stk
      rem xR [] [] [])) = _
  congr 1
  simp only [findAuxStmt, TM2.stepAux, findMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some, Bool.cond_false]
  have hr : cD.outputAlphabet (cD.outputAlphabet.invFun res) = res := cD.outputAlphabet.right_inv res
  rw [hr, update_findMkStk_D]
  have hempty : Function.update (haltList cD.tm [cD.outputAlphabet.invFun res]).stk cD.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cD.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cD.tm _ hs
  rw [hempty]
  cases res <;> rfl

private lemma find_step_postD_loop {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (rem xR pR : List Bool) (res : Bool) :
    (findTM cR cD).step
      (findLiftCfgD cR cD true rem xR (false :: pR) (haltList cD.tm [cD.outputAlphabet.invFun res])) =
      some (findAuxCfg cR cD .rPushPref (some res) true (fun _ => []) (fun _ => [])
        rem xR ((if res then false else true) :: pR) [] []) := by
  change some (TM2.stepAux (findAuxStmt cR cD .postD)
    ((cR.tm.initialState, cD.tm.initialState), (none, true))
    (findMkStk cR.tm cD.tm (fun _ => []) (haltList cD.tm [cD.outputAlphabet.invFun res]).stk
      rem xR (false :: pR) [] [])) = _
  congr 1
  simp only [findAuxStmt, TM2.stepAux, findMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some, Bool.cond_true]
  have hr : cD.outputAlphabet (cD.outputAlphabet.invFun res) = res := cD.outputAlphabet.right_inv res
  rw [hr, update_findMkStk_D]
  have hempty : Function.update (haltList cD.tm [cD.outputAlphabet.invFun res]).stk cD.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cD.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cD.tm _ hs
  rw [hempty]
  cases res with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, findMkStk, List.tail_cons, update_findMkStk_prefRev]
    rfl

private lemma find_run_rPushPref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[pR.length + 1]
      (some (findAuxCfg cR cD .rPushPref ob flag (singleK₀ cR.tm w) (fun _ => []) rem xR pR t [])) =
      some (findAuxCfg cR cD .rRestorePref none flag
        (singleK₀ cR.tm (pR.reverse.map cR.inputAlphabet.invFun ++ w)) (fun _ => [])
        rem xR [] (pR.reverse ++ t) []) := by
  induction pR generalizing t w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_prefRev, List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b ps ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .rPushPref ob flag (singleK₀ cR.tm w) (fun _ => [])
          rem xR (b :: ps) t []) =
        some (findAuxCfg cR cD .rPushPref (some b) flag
          (singleK₀ cR.tm (cR.inputAlphabet.invFun b :: w)) (fun _ => []) rem xR ps (b :: t) []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_prefRev, update_findMkStk_tmp, update_findMkStk_R,
        singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: ps).length + 1 = (ps.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (b :: t) (cR.inputAlphabet.invFun b :: w) (some b)

private lemma find_run_rRestorePref {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[t.length + 1]
      (some (findAuxCfg cR cD .rRestorePref ob flag (singleK₀ cR.tm w) (fun _ => []) rem xR pR t [])) =
      some (findAuxCfg cR cD .rPushX none flag
        (singleK₀ cR.tm (cR.inputAlphabet.invFun false :: w)) (fun _ => [])
        rem xR (t.reverse ++ pR) [] []) := by
  induction t generalizing pR ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_tmp, update_findMkStk_R, singleK₀_self, update_singleK₀,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b ts ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .rRestorePref ob flag (singleK₀ cR.tm w) (fun _ => [])
          rem xR pR (b :: ts) []) =
        some (findAuxCfg cR cD .rRestorePref (some b) flag (singleK₀ cR.tm w) (fun _ => [])
          rem xR (b :: pR) ts []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_tmp, update_findMkStk_prefRev]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: pR) (some b)

private lemma find_run_rPushX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[xR.length + 1]
      (some (findAuxCfg cR cD .rPushX ob flag (singleK₀ cR.tm w) (fun _ => []) rem xR pR t [])) =
      some (findAuxCfg cR cD .rRestoreX none flag
        (singleK₀ cR.tm (encPush cR.inputAlphabet.invFun xR w)) (fun _ => [])
        rem [] pR (xR.reverse ++ t) []) := by
  induction xR generalizing t w ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_xRev, encPush, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .rPushX ob flag (singleK₀ cR.tm w) (fun _ => [])
          rem (b :: xs) pR t []) =
        some (findAuxCfg cR cD .rPushX (some b) flag
          (singleK₀ cR.tm (cR.inputAlphabet.invFun true :: cR.inputAlphabet.invFun b :: w)) (fun _ => [])
          rem xs pR (b :: t) []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_xRev, update_findMkStk_tmp, update_findMkStk_R,
        singleK₀_self, update_singleK₀]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc, encPush] using
      ih (b :: t) (cR.inputAlphabet.invFun true :: cR.inputAlphabet.invFun b :: w) (some b)

private lemma find_run_rRestoreX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR t : List Bool) (w : List (cR.tm.Γ cR.tm.k₀)) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[t.length + 1]
      (some (findAuxCfg cR cD .rRestoreX ob flag (singleK₀ cR.tm w) (fun _ => []) rem xR pR t [])) =
      some (findLiftCfgR cR cD rem (t.reverse ++ xR) pR (initList cR.tm w)) := by
  induction t generalizing xR ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_findMkStk_tmp, findLiftCfgR, initList, List.reverse_nil, List.nil_append]
    congr 1
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons b ts ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .rRestoreX ob flag (singleK₀ cR.tm w) (fun _ => [])
          rem xR pR (b :: ts) []) =
        some (findAuxCfg cR cD .rRestoreX (some b) flag (singleK₀ cR.tm w) (fun _ => [])
          rem (b :: xR) pR ts []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_tmp, update_findMkStk_xRev]
      rfl
    have hlen : (b :: ts).length + 1 = (ts.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: xR) (some b)

private lemma find_run_callR {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (x rem pref : List Bool) (ob : Option Bool) :
    ∃ steps, steps ≤ 2 * x.length + 2 * pref.length + 4 +
        cR.time.eval (encodeBitPair (x, pref)).length ∧
      (flip bind (findTM cR cD).step)^[steps]
        (some (findAuxCfg cR cD .rPushPref ob flag (fun _ => []) (fun _ => [])
          rem x.reverse pref.reverse [] [])) =
        some (findLiftCfgR cR cD rem x.reverse pref.reverse
          (haltList cR.tm [cR.outputAlphabet.invFun (R (x, pref))])) := by
  have h1 := find_run_rPushPref cR cD flag rem x.reverse pref.reverse [] [] ob
  simp only [singleK₀_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h1
  have h2 := find_run_rRestorePref cR cD flag rem x.reverse [] pref
    (pref.map cR.inputAlphabet.invFun) none
  simp only [List.append_nil] at h2
  have h3 := find_run_rPushX cR cD flag rem x.reverse pref.reverse []
    (cR.inputAlphabet.invFun false :: pref.map cR.inputAlphabet.invFun) none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have henc : encPush cR.inputAlphabet.invFun x.reverse
      (cR.inputAlphabet.invFun false :: pref.map cR.inputAlphabet.invFun) =
      List.map cR.inputAlphabet.invFun (encodeBitPair (x, pref)) :=
    encPush_reverse cR.inputAlphabet.invFun x pref
  rw [henc] at h3
  have h4 := find_run_rRestoreX cR cD flag rem [] pref.reverse x
    (List.map cR.inputAlphabet.invFun (encodeBitPair (x, pref))) none
  simp only [List.append_nil] at h4
  have hrun : EvalsToInTime cR.tm.step
      (initList cR.tm (List.map cR.inputAlphabet.invFun (encodeBitPair (x, pref))))
      (Option.map (haltList cR.tm)
        (some (List.map cR.outputAlphabet.invFun (encodeBool (R (x, pref))))))
      (cR.time.eval (encodeBitPair (x, pref)).length) :=
    cR.outputsFun (x, pref)
  have h5 := find_iterate_liftCfgR cR cD rem x.reverse pref.reverse hrun.steps hrun.evals_in_steps
  have hall :=
    iterate_trans
      (iterate_trans
        (iterate_trans
          (iterate_trans h1 h2) h3) h4) h5
  refine ⟨((((pref.length + 1) + (pref.length + 1)) + (x.length + 1)) + (x.length + 1)) + hrun.steps,
    ?_, ?_⟩
  · have hle := hrun.steps_le_m
    omega
  · simpa [encodeBool] using hall

private lemma find_step_postR_true {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (rem xR pR : List Bool) :
    (findTM cR cD).step
      (findLiftCfgR cR cD rem xR pR (haltList cR.tm [cR.outputAlphabet.invFun true])) =
      some (findAuxCfg cR cD .drainWinIn (some true) true (fun _ => []) (fun _ => [])
        rem xR pR [] []) := by
  change some (TM2.stepAux (findAuxStmt cR cD .postR)
    ((cR.tm.initialState, cD.tm.initialState), (none, true))
    (findMkStk cR.tm cD.tm (haltList cR.tm [cR.outputAlphabet.invFun true]).stk (fun _ => [])
      rem xR pR [] [])) = _
  congr 1
  simp only [findAuxStmt, TM2.stepAux, findMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some]
  have hr : cR.outputAlphabet (cR.outputAlphabet.invFun true) = true := cR.outputAlphabet.right_inv true
  rw [hr, update_findMkStk_R]
  have hempty : Function.update (haltList cR.tm [cR.outputAlphabet.invFun true]).stk cR.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cR.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cR.tm _ hs
  rw [hempty]
  rfl

private lemma find_step_postR_false_nil {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (xR pR : List Bool) :
    (findTM cR cD).step
      (findLiftCfgR cR cD [] xR pR (haltList cR.tm [cR.outputAlphabet.invFun false])) =
      some (findAuxCfg cR cD .drainWinIn none true (fun _ => []) (fun _ => [])
        [] xR pR [] []) := by
  change some (TM2.stepAux (findAuxStmt cR cD .postR)
    ((cR.tm.initialState, cD.tm.initialState), (none, true))
    (findMkStk cR.tm cD.tm (haltList cR.tm [cR.outputAlphabet.invFun false]).stk (fun _ => [])
      [] xR pR [] [])) = _
  congr 1
  simp only [findAuxStmt, TM2.stepAux, findMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some]
  have hr : cR.outputAlphabet (cR.outputAlphabet.invFun false) = false :=
    cR.outputAlphabet.right_inv false
  rw [hr, update_findMkStk_R]
  have hempty : Function.update (haltList cR.tm [cR.outputAlphabet.invFun false]).stk cR.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cR.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cR.tm _ hs
  rw [hempty]
  simp only [Bool.cond_false, findMkStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    update_findMkStk_inStk]
  rfl

private lemma find_step_postR_false_cons {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (b : Bool) (rem' xR pR : List Bool) :
    (findTM cR cD).step
      (findLiftCfgR cR cD (b :: rem') xR pR (haltList cR.tm [cR.outputAlphabet.invFun false])) =
      some (findAuxCfg cR cD .dPushPref (some b) true (fun _ => []) (fun _ => [])
        rem' xR (false :: pR) [] []) := by
  change some (TM2.stepAux (findAuxStmt cR cD .postR)
    ((cR.tm.initialState, cD.tm.initialState), (none, true))
    (findMkStk cR.tm cD.tm (haltList cR.tm [cR.outputAlphabet.invFun false]).stk (fun _ => [])
      (b :: rem') xR pR [] [])) = _
  congr 1
  simp only [findAuxStmt, TM2.stepAux, findMkStk, haltList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some]
  have hr : cR.outputAlphabet (cR.outputAlphabet.invFun false) = false :=
    cR.outputAlphabet.right_inv false
  rw [hr, update_findMkStk_R]
  have hempty : Function.update (haltList cR.tm [cR.outputAlphabet.invFun false]).stk cR.tm.k₁ [] =
      fun _ => [] := by
    funext s
    by_cases hs : s = cR.tm.k₁
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs]; exact haltList_stk_ne cR.tm _ hs
  rw [hempty]
  simp only [findMkStk, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
    update_findMkStk_inStk, update_findMkStk_prefRev]
  rfl

private lemma find_run_drainWinIn {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pR : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[rem.length + 1]
      (some (findAuxCfg cR cD .drainWinIn ob flag (fun _ => []) (fun _ => []) rem xR pR [] [])) =
      some (findAuxCfg cR cD .drainWinX none flag (fun _ => []) (fun _ => []) [] xR pR [] []) := by
  induction rem generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_findMkStk_inStk]
    rfl
  | cons b rs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .drainWinIn ob flag (fun _ => []) (fun _ => []) (b :: rs) xR pR [] []) =
        some (findAuxCfg cR cD .drainWinIn (some b) flag (fun _ => []) (fun _ => []) rs xR pR [] []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_findMkStk_inStk]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma find_run_drainWinX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (xR pR : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[xR.length + 1]
      (some (findAuxCfg cR cD .drainWinX ob flag (fun _ => []) (fun _ => []) [] xR pR [] [])) =
      some (findAuxCfg cR cD .emitWinOut none flag (fun _ => []) (fun _ => []) [] [] pR [] []) := by
  induction xR generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_findMkStk_xRev]
    rfl
  | cons b xs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .drainWinX ob flag (fun _ => []) (fun _ => []) [] (b :: xs) pR [] []) =
        some (findAuxCfg cR cD .drainWinX (some b) flag (fun _ => []) (fun _ => []) [] xs pR [] []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_findMkStk_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma find_run_emitWinOut {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (pR outS : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[pR.length + 1]
      (some (findAuxCfg cR cD .emitWinOut ob flag (fun _ => []) (fun _ => []) [] [] pR [] outS)) =
      some (haltList (findTM cR cD) (true :: (pR.reverse ++ outS))) := by
  induction pR generalizing outS ob with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (findAuxStmt cR cD .emitWinOut)
      ((cR.tm.initialState, cD.tm.initialState), (ob, flag))
      (findMkStk cR.tm cD.tm (fun _ => []) (fun _ => []) [] [] [] [] outS)) =
      some (haltList (findTM cR cD) (true :: ([] ++ outS)))
    congr 1
    simp only [findAuxStmt, TM2.stepAux, findMkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, update_findMkStk_prefRev, update_findMkStk_out,
      List.nil_append]
    exact haltList_findTM cR cD (true :: outS)
  | cons b ps ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .emitWinOut ob flag (fun _ => []) (fun _ => []) [] [] (b :: ps) [] outS) =
        some (findAuxCfg cR cD .emitWinOut (some b) flag (fun _ => []) (fun _ => [])
          [] [] ps [] (b :: outS)) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_findMkStk_prefRev, update_findMkStk_out]
      rfl
    have hlen : (b :: ps).length + 1 = (ps.length + 1) + 1 := by simp
    rw [hlen]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: outS) (some b)

private lemma find_run_drainWin {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR pref : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[rem.length + xR.length + pref.length + 3]
      (some (findAuxCfg cR cD .drainWinIn ob flag (fun _ => []) (fun _ => [])
        rem xR pref.reverse [] [])) =
      some (haltList (findTM cR cD) (true :: pref)) := by
  have h1 := find_run_drainWinIn cR cD flag rem xR pref.reverse ob
  have h2 := find_run_drainWinX cR cD flag xR pref.reverse none
  have h3 := find_run_emitWinOut cR cD flag pref.reverse [] none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have hall := iterate_trans (iterate_trans h1 h2) h3
  have hsteps : (rem.length + 1 + (xR.length + 1)) + (pref.length + 1) =
      rem.length + xR.length + pref.length + 3 := by omega
  rw [hsteps] at hall
  exact hall

private lemma find_run_drainFailIn {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (rem xR : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[rem.length + 1]
      (some (findAuxCfg cR cD .drainFailIn ob flag (fun _ => []) (fun _ => []) rem xR [] [] [])) =
      some (findAuxCfg cR cD .drainFailX none flag (fun _ => []) (fun _ => []) [] xR [] [] []) := by
  induction rem generalizing ob with
  | nil =>
    refine iterate_one ?_
    simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_findMkStk_inStk]
    rfl
  | cons b rs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .drainFailIn ob flag (fun _ => []) (fun _ => []) (b :: rs) xR [] [] []) =
        some (findAuxCfg cR cD .drainFailIn (some b) flag (fun _ => []) (fun _ => []) rs xR [] [] []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_findMkStk_inStk]
      rfl
    have hlen : (b :: rs).length + 1 = (rs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma find_run_drainFailX {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (flag : Bool) (xR : List Bool) (ob : Option Bool) :
    (flip bind (findTM cR cD).step)^[xR.length + 1]
      (some (findAuxCfg cR cD .drainFailX ob flag (fun _ => []) (fun _ => []) [] xR [] [] [])) =
      some (haltList (findTM cR cD) []) := by
  induction xR generalizing ob with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (findAuxStmt cR cD .drainFailX)
      ((cR.tm.initialState, cD.tm.initialState), (ob, flag))
      (findMkStk cR.tm cD.tm (fun _ => []) (fun _ => []) [] [] [] [] [])) =
      some (haltList (findTM cR cD) [])
    congr 1
    simp only [findAuxStmt, TM2.stepAux, findMkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, update_findMkStk_xRev]
    exact haltList_findTM cR cD []
  | cons b xs ih =>
    have hstep : (findTM cR cD).step
        (findAuxCfg cR cD .drainFailX ob flag (fun _ => []) (fun _ => []) [] (b :: xs) [] [] []) =
        some (findAuxCfg cR cD .drainFailX (some b) flag (fun _ => []) (fun _ => []) [] xs [] [] []) := by
      simp only [FinTM2.step, TM2.step, findTM, findAuxCfg, findAuxStmt, TM2.stepAux, findMkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, update_findMkStk_xRev]
      rfl
    have hlen : (b :: xs).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen]
    exact iterate_succ_of_step hstep (ih (some b))

private lemma find_run_loop {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (x : List Bool) (M : ℕ) :
    ∀ (rem pref : List Bool) (flag : Bool) (ob : Option Bool),
      2 * x.length + 1 + rem.length + pref.length ≤ M →
      ∃ steps,
        steps ≤ (rem.length + 1) * (4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)) ∧
        (flip bind (findTM cR cD).step)^[steps]
          (some (findAuxCfg cR cD .rPushPref ob flag (fun _ => []) (fun _ => [])
            rem x.reverse pref.reverse [] [])) =
          some (haltList (findTM cR cD) (findLoop R x rem pref)) := by
  intro rem
  induction rem with
  | nil =>
    intro pref flag ob hM
    obtain ⟨stepsR, hstepsR, hRrun⟩ := find_run_callR cR cD flag x [] pref ob
    have hRlen : (encodeBitPair (x, pref)).length ≤ M := by
      simp only [encodeBitPair, List.length_append, length_encodeBitsWithEnd]
      omega
    have hRmono : cR.time.eval (encodeBitPair (x, pref)).length ≤ cR.time.eval M :=
      poly_eval_mono cR.time hRlen
    cases hRx : R (x, pref) with
    | true =>
      rw [hRx] at hRrun
      have hpost : (flip bind (findTM cR cD).step)^[1]
          (some (findLiftCfgR cR cD [] x.reverse pref.reverse
            (haltList cR.tm [cR.outputAlphabet.invFun true]))) =
          some (findAuxCfg cR cD .drainWinIn (some true) true (fun _ => []) (fun _ => [])
            [] x.reverse pref.reverse [] []) :=
        iterate_one (find_step_postR_true cR cD [] x.reverse pref.reverse)
      have hwin := find_run_drainWin cR cD true [] x.reverse pref (some true)
      have hall := iterate_trans (iterate_trans hRrun hpost) hwin
      refine ⟨(stepsR + 1) + (([] : List Bool).length + x.reverse.length + pref.length + 3), ?_, ?_⟩
      · simp only [List.length_nil, List.length_reverse] at hM ⊢
        omega
      · have hfl : findLoop R x [] pref = true :: pref := by unfold findLoop; simp [hRx]
        rw [hfl]
        exact hall
    | false =>
      rw [hRx] at hRrun
      have hpost : (flip bind (findTM cR cD).step)^[1]
          (some (findLiftCfgR cR cD [] x.reverse pref.reverse
            (haltList cR.tm [cR.outputAlphabet.invFun false]))) =
          some (findAuxCfg cR cD .drainWinIn none true (fun _ => []) (fun _ => [])
            [] x.reverse pref.reverse [] []) :=
        iterate_one (find_step_postR_false_nil cR cD x.reverse pref.reverse)
      have hwin := find_run_drainWin cR cD true [] x.reverse pref none
      have hall := iterate_trans (iterate_trans hRrun hpost) hwin
      refine ⟨(stepsR + 1) + (([] : List Bool).length + x.reverse.length + pref.length + 3), ?_, ?_⟩
      · simp only [List.length_nil, List.length_reverse] at hM ⊢
        omega
      · have hfl : findLoop R x [] pref = true :: pref := by unfold findLoop; simp [hRx]
        rw [hfl]
        exact hall
  | cons b rem' ih =>
    intro pref flag ob hM
    obtain ⟨stepsR, hstepsR, hRrun⟩ := find_run_callR cR cD flag x (b :: rem') pref ob
    have hRlen : (encodeBitPair (x, pref)).length ≤ M := by
      simp only [encodeBitPair, List.length_append, length_encodeBitsWithEnd]
      simp only [List.length_cons] at hM
      omega
    have hRmono : cR.time.eval (encodeBitPair (x, pref)).length ≤ cR.time.eval M :=
      poly_eval_mono cR.time hRlen
    cases hRx : R (x, pref) with
    | true =>
      rw [hRx] at hRrun
      have hpost : (flip bind (findTM cR cD).step)^[1]
          (some (findLiftCfgR cR cD (b :: rem') x.reverse pref.reverse
            (haltList cR.tm [cR.outputAlphabet.invFun true]))) =
          some (findAuxCfg cR cD .drainWinIn (some true) true (fun _ => []) (fun _ => [])
            (b :: rem') x.reverse pref.reverse [] []) :=
        iterate_one (find_step_postR_true cR cD (b :: rem') x.reverse pref.reverse)
      have hwin := find_run_drainWin cR cD true (b :: rem') x.reverse pref (some true)
      have hall := iterate_trans (iterate_trans hRrun hpost) hwin
      let B := 4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)
      refine ⟨(stepsR + 1) + ((b :: rem').length + x.reverse.length + pref.length + 3), ?_, ?_⟩
      · have h1 : (stepsR + 1) + ((b :: rem').length + x.reverse.length + pref.length + 3) ≤ B := by
          simp only [List.length_reverse, B]
          omega
        have h2 : B ≤ ((b :: rem').length + 1) * B :=
          Nat.le_mul_of_pos_left B (Nat.succ_pos _)
        exact le_trans h1 h2
      · have hfl : findLoop R x (b :: rem') pref = true :: pref := by unfold findLoop; simp [hRx]
        rw [hfl]
        exact hall
    | false =>
      rw [hRx] at hRrun
      have hpostR : (flip bind (findTM cR cD).step)^[1]
          (some (findLiftCfgR cR cD (b :: rem') x.reverse pref.reverse
            (haltList cR.tm [cR.outputAlphabet.invFun false]))) =
          some (findAuxCfg cR cD .dPushPref (some b) true (fun _ => []) (fun _ => [])
            rem' x.reverse (false :: pref.reverse) [] []) :=
        iterate_one (find_step_postR_false_cons cR cD b rem' x.reverse pref.reverse)
      have hrevF : (pref ++ [false]).reverse = false :: pref.reverse := by simp
      obtain ⟨stepsD, hstepsD, hDrun⟩ := find_run_callD cR cD true x rem' (pref ++ [false]) (some b)
      rw [hrevF] at hDrun
      have hDlen : (encodeTriple x rem' (pref ++ [false])).length ≤ 2 * M + 2 := by
        rw [length_encodeTriple]
        simp only [List.length_append, List.length_cons, List.length_nil] at hM ⊢
        omega
      have hDmono : cD.time.eval (encodeTriple x rem' (pref ++ [false])).length ≤
          cD.time.eval (2 * M + 2) :=
        poly_eval_mono cD.time hDlen
      let resD := L_ext R (encodeTriple x rem' (pref ++ [false]))
      have hpostD : (flip bind (findTM cR cD).step)^[1]
          (some (findLiftCfgD cR cD true rem' x.reverse (false :: pref.reverse)
            (haltList cD.tm [cD.outputAlphabet.invFun resD]))) =
          some (findAuxCfg cR cD .rPushPref (some resD) true (fun _ => []) (fun _ => [])
            rem' x.reverse ((if resD then false else true) :: pref.reverse) [] []) :=
        iterate_one (find_step_postD_loop cR cD rem' x.reverse pref.reverse resD)
      let nextBit : Bool := if resD then false else true
      have hrevNext : (pref ++ [nextBit]).reverse = nextBit :: pref.reverse := by simp
      have hM' : 2 * x.length + 1 + rem'.length + (pref ++ [nextBit]).length ≤ M := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hM ⊢
        omega
      obtain ⟨stepsNext, hstepsNext, hNext⟩ := ih (pref ++ [nextBit]) true (some resD) hM'
      rw [hrevNext] at hNext
      have hall := iterate_trans (iterate_trans (iterate_trans (iterate_trans hRrun hpostR) hDrun) hpostD) hNext
      let B := 4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)
      refine ⟨(((stepsR + 1) + stepsD) + 1) + stepsNext, ?_, ?_⟩
      · have hcurr : ((stepsR + 1) + stepsD) + 1 ≤ B := by
          simp only [List.length_append, List.length_cons, List.length_nil, B] at hstepsD hM ⊢
          omega
        have hmul : ((b :: rem').length + 1) * B = B + (rem'.length + 1) * B := by
          simp only [List.length_cons]
          ring
        change (((stepsR + 1) + stepsD) + 1) + stepsNext ≤ ((b :: rem').length + 1) * B
        rw [hmul]
        exact Nat.add_le_add hcurr hstepsNext
      · have hfl : findLoop R x (b :: rem') pref = findLoop R x rem' (pref ++ [nextBit]) := by
          rw [findLoop]
          simp only [hRx, Bool.false_eq_true, ↓reduceIte, nextBit, resD]
          by_cases hres : L_ext R (encodeTriple x rem' (pref ++ [false])) = true <;> simp [hres]
        rw [hfl]
        exact hall

private noncomputable def findTimePoly {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) : Polynomial ℕ :=
  (Polynomial.X + 1) +
    (2 * Polynomial.X + 7 + cD.time.comp (2 * Polynomial.X + 2)) +
    (Polynomial.X + 1) *
      (4 * Polynomial.X + 15 + cR.time + cD.time.comp (2 * Polynomial.X + 2))

private lemma findFn_polyTime {R : List Bool × List Bool → Bool}
    (cR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (cD : TM2ComputableInPolyTime id encodeBool (L_ext R)) :
    Nonempty (TM2ComputableInPolyTime encodeBitPair id (findFn R)) := by
  refine ⟨{
    tm := findTM cR cD
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := findTimePoly cR cD
    outputsFun := fun ⟨x, budget⟩ => evalsOfExists ?_
  }⟩
  let M := (encodeBitPair (x, budget)).length
  have hM : M = 2 * x.length + 1 + budget.length := by
    simp [M, encodeBitPair, length_encodeBitsWithEnd]
  have hpoly : (findTimePoly cR cD).eval M =
      (M + 1) + (2 * M + 7 + cD.time.eval (2 * M + 2)) +
        (M + 1) * (4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)) := by
    simp [findTimePoly, Polynomial.eval_comp]
  have hinit : initList (findTM cR cD) (List.map (Equiv.refl Bool).invFun (encodeBitPair (x, budget))) =
      findAuxCfg cR cD .readIn none false (fun _ => []) (fun _ => [])
        (encodeBitsWithEnd x ++ budget) [] [] [] [] := by
    simpa [List.map_id, encodeBitPair] using initList_findTM cR cD (encodeBitPair (x, budget))
  have h1 := find_run_readIn cR cD x budget [] none
  simp only [List.append_nil] at h1
  rw [← hinit] at h1
  obtain ⟨stepsD, hstepsD, h2⟩ := find_run_callD cR cD false x budget [] (some false)
  have hDlen : (encodeTriple x budget []).length ≤ 2 * M + 2 := by
    rw [length_encodeTriple]
    simp only [List.length_nil]
    omega
  have hDmono : cD.time.eval (encodeTriple x budget []).length ≤ cD.time.eval (2 * M + 2) :=
    poly_eval_mono cD.time hDlen
  have h12 := iterate_trans h1 h2
  cases hL : L_ext R (encodeTriple x budget []) with
  | false =>
    rw [hL] at h12
    have hpost : (flip bind (findTM cR cD).step)^[1]
        (some (findLiftCfgD cR cD false budget x.reverse []
          (haltList cD.tm [cD.outputAlphabet.invFun false]))) =
        some (findAuxCfg cR cD .drainFailIn (some false) false (fun _ => []) (fun _ => [])
          budget x.reverse [] [] []) :=
      iterate_one (find_step_postD_init cR cD budget x.reverse false)
    have hf1 := find_run_drainFailIn cR cD false budget x.reverse (some false)
    have hf2 := find_run_drainFailX cR cD false x.reverse none
    have hall := iterate_trans (iterate_trans (iterate_trans h12 hpost) hf1) hf2
    refine ⟨(((x.length + 1 + stepsD) + 1) + (budget.length + 1)) + (x.reverse.length + 1), ?_, ?_⟩
    · change (((x.length + 1 + stepsD) + 1) + (budget.length + 1)) + (x.reverse.length + 1) ≤
        (findTimePoly cR cD).eval M
      rw [hpoly]
      have hmul_ge : 4 * M + 15 ≤
          (M + 1) * (4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)) := by
        have h1' : 4 * M + 15 ≤ 4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2) := by omega
        exact le_trans h1' (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
      simp only [List.length_nil, List.length_reverse] at hstepsD ⊢
      omega
    · have hval : findFn R (x, budget) = [] := by simp [findFn, hL]
      simpa [hval, List.map_id] using hall
  | true =>
    rw [hL] at h12
    have hpost : (flip bind (findTM cR cD).step)^[1]
        (some (findLiftCfgD cR cD false budget x.reverse []
          (haltList cD.tm [cD.outputAlphabet.invFun true]))) =
        some (findAuxCfg cR cD .rPushPref (some true) false (fun _ => []) (fun _ => [])
          budget x.reverse [] [] []) :=
      iterate_one (find_step_postD_init cR cD budget x.reverse true)
    have hMloop : 2 * x.length + 1 + budget.length + ([] : List Bool).length ≤ M := by
      simp only [List.length_nil]
      omega
    obtain ⟨stepsL, hstepsL, hloop⟩ := find_run_loop cR cD x M budget [] false (some true) hMloop
    have hall := iterate_trans (iterate_trans h12 hpost) hloop
    refine ⟨((x.length + 1 + stepsD) + 1) + stepsL, ?_, ?_⟩
    · change ((x.length + 1 + stepsD) + 1) + stepsL ≤ (findTimePoly cR cD).eval M
      rw [hpoly]
      have hbud_le : budget.length + 1 ≤ M + 1 := by omega
      have hloop_le : stepsL ≤
          (M + 1) * (4 * M + 15 + cR.time.eval M + cD.time.eval (2 * M + 2)) :=
        le_trans hstepsL (Nat.mul_le_mul_right _ hbud_le)
      simp only [List.length_nil] at hstepsD
      omega
    · have hval : findFn R (x, budget) = findLoop R x budget [] := by simp [findFn, hL]
      simpa [hval, List.map_id] using hall

end OMA.R_opg_p_vs_np_R5.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R5.H2 := by
  intro hNP R ⟨cR⟩
  obtain ⟨cD⟩ := hNP (OMA.R_opg_p_vs_np_R5.H2Proof.L_ext R)
    (OMA.R_opg_p_vs_np_R5.H2Proof.L_ext_mem_NPClass cR)
  exact ⟨OMA.R_opg_p_vs_np_R5.H2Proof.findFn R,
    OMA.R_opg_p_vs_np_R5.H2Proof.findFn_polyTime cR cD,
    OMA.R_opg_p_vs_np_R5.H2Proof.findFn_spec R⟩
