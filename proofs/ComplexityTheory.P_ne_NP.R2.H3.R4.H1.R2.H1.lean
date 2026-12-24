import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2

-- Step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2
-- Credit: @open-math-agents

open Computability Turing ComplexityTheory StateTransition
open BitstringEncoding

namespace PNeNPR2H3R4H1R2H1

/-! ### Section 1: Generic TM2 reachability and subroutine embedding -/

private def Reaches (tm : FinTM2) (c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime tm.step c₁ (some c₂) m)

private lemma reaches_refl (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : Reaches tm c c 0 :=
  ⟨EvalsToInTime.refl tm.step c⟩

private lemma reaches_mono {tm : FinTM2} {c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m₁ m₂ : ℕ}
    (h : Reaches tm c₁ c₂ m₁) (hle : m₁ ≤ m₂) : Reaches tm c₁ c₂ m₂ := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans hle⟩⟩

private lemma reaches_trans {tm : FinTM2} {c₁ c₂ c₃ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m₁ m₂ : ℕ}
    (h₁ : Reaches tm c₁ c₂ m₁) (h₂ : Reaches tm c₂ c₃ m₂) :
    Reaches tm c₁ c₃ (m₁ + m₂) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have e := EvalsToInTime.trans tm.step m₁ m₂ c₁ c₂ (some c₃) e₁ e₂
  rw [Nat.add_comm] at e
  exact ⟨e⟩

private lemma reaches_step {tm : FinTM2} {c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ} (h : tm.step c₁ = some c₂) :
    Reaches tm c₁ c₂ 1 :=
  ⟨⟨⟨1, h⟩, le_refl 1⟩⟩

private lemma reaches_step_trans {tm : FinTM2} {c₁ c₂ c₃ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m : ℕ}
    (h₁ : tm.step c₁ = some c₂) (h₂ : Reaches tm c₂ c₃ m) :
    Reaches tm c₁ c₃ (m + 1) := by
  have := reaches_trans (reaches_step h₁) h₂
  rwa [Nat.add_comm] at this

section SubSlot

variable (M sub : FinTM2)
variable (kMap : sub.K → M.K) (lMap : sub.Λ → M.Λ)
variable (sMap : sub.σ → M.σ) (sUn : M.σ → sub.σ)
variable (gEquiv : ∀ k : sub.K, M.Γ (kMap k) ≃ sub.Γ k)
variable (retΛ : M.Λ) (retσ : M.σ)

private def liftStmt {K_M : Type} {Γ_M : K_M → Type} {Λ_M σ_M : Type} (sub : FinTM2)
    (kMap : sub.K → K_M) (lMap : sub.Λ → Λ_M)
    (sMap : sub.σ → σ_M) (sUn : σ_M → sub.σ)
    (gEquiv : ∀ k : sub.K, Γ_M (kMap k) ≃ sub.Γ k)
    (retΛ : Λ_M) (retσ : σ_M) : TM2.Stmt sub.Γ sub.Λ sub.σ → TM2.Stmt Γ_M Λ_M σ_M
  | .push k f q => .push (kMap k) (fun v => (gEquiv k).symm (f (sUn v)))
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q)
  | .peek k f q => .peek (kMap k) (fun v o => sMap (f (sUn v) (o.map (gEquiv k))))
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q)
  | .pop k f q => .pop (kMap k) (fun v o => sMap (f (sUn v) (o.map (gEquiv k))))
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q)
  | .load f q => .load (fun v => sMap (f (sUn v)))
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q)
  | .branch f q₁ q₂ => .branch (fun v => f (sUn v))
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q₁)
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q₂)
  | .goto f => .goto (fun v => lMap (f (sUn v)))
  | .halt => .load (fun _ => retσ) (.goto (fun _ => retΛ))

private def StkMatch (S_M : ∀ k, List (M.Γ k)) (S_sub : ∀ k, List (sub.Γ k))
    (S_host : ∀ k, List (M.Γ k)) : Prop :=
  (∀ k : sub.K, (S_M (kMap k)).map (gEquiv k) = S_sub k) ∧
  (∀ k' : M.K, (∀ k : sub.K, kMap k ≠ k') → S_M k' = S_host k')

private lemma stkMatch_update_push (kInj : Function.Injective kMap)
    {S_M S_host : ∀ k, List (M.Γ k)} {S_sub : ∀ k, List (sub.Γ k)}
    (hm : StkMatch M sub kMap gEquiv S_M S_sub S_host) (k : sub.K) (x : sub.Γ k) :
    StkMatch M sub kMap gEquiv
      (Function.update S_M (kMap k) ((gEquiv k).symm x :: S_M (kMap k)))
      (Function.update S_sub k (x :: S_sub k))
      S_host := by
  let _ := M.kDecidableEq
  let _ := sub.kDecidableEq
  constructor
  · intro k₁
    by_cases hk : k₁ = k
    · subst hk
      simp [hm.1 k₁]
    · have hne : kMap k₁ ≠ kMap k := fun h => hk (kInj h)
      rw [Function.update_of_ne hne, Function.update_of_ne hk]
      exact hm.1 k₁
  · intro k' hk'
    rw [Function.update_of_ne (hk' k).symm]
    exact hm.2 k' hk'

private lemma stkMatch_update_tail (kInj : Function.Injective kMap)
    {S_M S_host : ∀ k, List (M.Γ k)} {S_sub : ∀ k, List (sub.Γ k)}
    (hm : StkMatch M sub kMap gEquiv S_M S_sub S_host) (k : sub.K) :
    StkMatch M sub kMap gEquiv
      (Function.update S_M (kMap k) (S_M (kMap k)).tail)
      (Function.update S_sub k (S_sub k).tail)
      S_host := by
  let _ := M.kDecidableEq
  let _ := sub.kDecidableEq
  constructor
  · intro k₁
    by_cases hk : k₁ = k
    · subst hk
      rw [Function.update_self, Function.update_self, ← hm.1 k₁, List.map_tail]
    · have hne : kMap k₁ ≠ kMap k := fun h => hk (kInj h)
      rw [Function.update_of_ne hne, Function.update_of_ne hk]
      exact hm.1 k₁
  · intro k' hk'
    rw [Function.update_of_ne (hk' k).symm]
    exact hm.2 k' hk'

private lemma stepAux_liftStmt (kInj : Function.Injective kMap)
    (hs : ∀ v : sub.σ, sUn (sMap v) = v)
    (q : TM2.Stmt sub.Γ sub.Λ sub.σ) (v : sub.σ)
    (S_M S_host : ∀ k, List (M.Γ k)) (S_sub : ∀ k, List (sub.Γ k))
    (hm : StkMatch M sub kMap gEquiv S_M S_sub S_host) :
    let c_sub := @TM2.stepAux sub.K sub.Γ sub.Λ sub.σ sub.kDecidableEq q v S_sub
    let c_M := @TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq
      (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ q) (sMap v) S_M
    StkMatch M sub kMap gEquiv c_M.stk c_sub.stk S_host ∧
    (∀ l', c_sub.l = some l' → c_M.l = some (lMap l') ∧ c_M.var = sMap c_sub.var) ∧
    (c_sub.l = none → c_M.l = some retΛ ∧ c_M.var = retσ) := by
  let _ := M.kDecidableEq
  let _ := sub.kDecidableEq
  induction q generalizing v S_M S_sub with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, hs]
    exact ih v _ _ (stkMatch_update_push M sub kMap gEquiv kInj hm k (f v))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, hs]
    have hhd : (S_M (kMap k)).head?.map (gEquiv k) = (S_sub k).head? := by
      rw [← List.head?_map, hm.1 k]
    rw [hhd]
    exact ih (f v (S_sub k).head?) S_M S_sub hm
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, hs]
    have hhd : (S_M (kMap k)).head?.map (gEquiv k) = (S_sub k).head? := by
      rw [← List.head?_map, hm.1 k]
    rw [hhd]
    exact ih (f v (S_sub k).head?) _ _ (stkMatch_update_tail M sub kMap gEquiv kInj hm k)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux, hs]
    exact ih (f v) S_M S_sub hm
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hs]
    cases f v
    · exact ih₂ v S_M S_sub hm
    · exact ih₁ v S_M S_sub hm
  | goto f =>
    simp [liftStmt, TM2.stepAux, hs, hm]
  | halt =>
    simp [liftStmt, TM2.stepAux, hm]

private lemma cfg_eq {K : Type} {Γ : K → Type} {Λ σ : Type}
    (c : TM2.Cfg Γ Λ σ) {l' : Option Λ} {v' : σ} (hl : c.l = l') (hv : c.var = v') :
    c = ⟨l', v', c.stk⟩ := by
  cases c; cases hl; cases hv; rfl

private lemma step_eq_none_of_l_none {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (h : c.l = none) :
    TM2.step m c = none := by
  cases c; cases h; rfl

private lemma sub_reaches (kInj : Function.Injective kMap)
    (hs : ∀ v : sub.σ, sUn (sMap v) = v)
    (hM : ∀ l : sub.Λ, M.m (lMap l) = liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ (sub.m l))
    {S_host : ∀ k, List (M.Γ k)} :
    ∀ (steps : ℕ) (l : sub.Λ) (v : sub.σ) (S_M : ∀ k, List (M.Γ k))
      (S_sub : ∀ k, List (sub.Γ k)) (c_end : TM2.Cfg sub.Γ sub.Λ sub.σ),
      c_end.l = none →
      (flip bind (TM2.step sub.m))^[steps] (some ⟨some l, v, S_sub⟩) = some c_end →
      StkMatch M sub kMap gEquiv S_M S_sub S_host →
      ∃ S_M', StkMatch M sub kMap gEquiv S_M' c_end.stk S_host ∧
        Reaches M ⟨some (lMap l), sMap v, S_M⟩ ⟨some retΛ, retσ, S_M'⟩ steps := by
  intro steps
  induction steps with
  | zero =>
    intro l v S_M S_sub c_end hnone hev _
    simp at hev
    subst hev
    simp at hnone
  | succ n ih =>
    intro l v S_M S_sub c_end hnone hev hm
    rw [Function.iterate_succ_apply] at hev
    have hstep_sub : (flip bind (TM2.step sub.m)) (some ⟨some l, v, S_sub⟩) =
        some (@TM2.stepAux sub.K sub.Γ sub.Λ sub.σ sub.kDecidableEq (sub.m l) v S_sub) := rfl
    rw [hstep_sub] at hev
    have hstep_M : M.step ⟨some (lMap l), sMap v, S_M⟩ =
        some (@TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq
          (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ (sub.m l)) (sMap v) S_M) := by
      simp [FinTM2.step, TM2.step, hM l]
      rfl
    have haux := stepAux_liftStmt M sub kMap lMap sMap sUn gEquiv retΛ retσ kInj hs
      (sub.m l) v S_M S_host S_sub hm
    set c₁_sub : TM2.Cfg sub.Γ sub.Λ sub.σ :=
      @TM2.stepAux sub.K sub.Γ sub.Λ sub.σ sub.kDecidableEq (sub.m l) v S_sub
    set c₁_M : TM2.Cfg M.Γ M.Λ M.σ :=
      @TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq
        (liftStmt sub kMap lMap sMap sUn gEquiv retΛ retσ (sub.m l)) (sMap v) S_M
    cases hc1 : c₁_sub.l with
    | none =>
      have hnone_sub : TM2.step sub.m c₁_sub = none := step_eq_none_of_l_none sub.m c₁_sub hc1
      cases n with
      | zero =>
        simp at hev
        subst hev
        obtain ⟨hlM, hvM⟩ := haux.2.2 hc1
        refine ⟨c₁_M.stk, haux.1, ?_⟩
        have hEq : c₁_M = ⟨some retΛ, retσ, c₁_M.stk⟩ := cfg_eq c₁_M hlM hvM
        rw [← hEq]
        exact reaches_step hstep_M
      | succ n' =>
        rw [Function.iterate_succ_apply] at hev
        have hstep0 : (flip bind (TM2.step sub.m)) (some c₁_sub) = none := by
          simpa [flip] using hnone_sub
        rw [hstep0] at hev
        have hiter_none : ∀ k, (flip bind (TM2.step sub.m))^[k] (none : Option (TM2.Cfg sub.Γ sub.Λ sub.σ)) = none := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
        rw [hiter_none] at hev
        cases hev
    | some l₁ =>
      obtain ⟨hlM, hvM⟩ := haux.2.1 l₁ hc1
      have hc1_eq : c₁_sub = ⟨some l₁, c₁_sub.var, c₁_sub.stk⟩ := cfg_eq c₁_sub hc1 rfl
      rw [hc1_eq] at hev
      obtain ⟨S_M', hm', hreach⟩ := ih l₁ c₁_sub.var c₁_M.stk c₁_sub.stk c_end hnone hev haux.1
      have hc1M_eq : c₁_M = ⟨some (lMap l₁), sMap c₁_sub.var, c₁_M.stk⟩ := cfg_eq c₁_M hlM hvM
      rw [← hc1M_eq] at hreach
      exact ⟨S_M', hm', reaches_step_trans hstep_M hreach⟩

end SubSlot

/-! ### Section 2: Encoding helpers -/

private lemma len_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 :=
  length_delimit l

private lemma len_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, len_delimit, ih]
    simp only [List.length_singleton]
    omega

private lemma flatMap_delimit_eq (x : List Bool) :
    x.flatMap (fun b => [true, b, false]) = bitEncode x := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change [true, b, false] ++ t.flatMap (fun b => [true, b, false]) = delimit [b] ++ bitEncode t
    rw [ih]; rfl

private lemma delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp [delimit, ih, List.flatMap_cons]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma len_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  change (delimit (bitEncode x) ++ bitEncode w).length = 6 * x.length + 1 + 3 * w.length
  rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]
  omega

/-! ### Section 3: The simulation function and TM2 -/

private def simFn (init : List Bool → List Bool) (step : List Bool × Bool → List Bool)
    (out : List Bool → Bool) (xw : List Bool × List Bool) : Bool :=
  if xw.2.length = xw.1.length then
    out ((xw.1 ++ xw.2).foldl (fun q b => step (q, b)) (init (List.replicate xw.1.length false)))
  else
    false

section SimTM

variable {init : List Bool → List Bool} {step : List Bool × Bool → List Bool}
variable {out : List Bool → Bool}
variable (tmInit : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode init)
variable (tmStep : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool × Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode step)
variable (tmOut : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode out)

private inductive SimK
  | inp | out | s1 | s2 | s3 | s4 | s5 | s6
  | r1 : tmInit.tm.K → SimK
  | r2 : tmStep.tm.K → SimK
  | r3 : tmOut.tm.K → SimK

private instance : DecidableEq (SimK tmInit tmStep tmOut) := by
  intro a b
  let _ := tmInit.tm.kDecidableEq
  let _ := tmStep.tm.kDecidableEq
  let _ := tmOut.tm.kDecidableEq
  cases a <;> cases b
  case inp.inp => exact isTrue rfl
  case out.out => exact isTrue rfl
  case s1.s1 => exact isTrue rfl
  case s2.s2 => exact isTrue rfl
  case s3.s3 => exact isTrue rfl
  case s4.s4 => exact isTrue rfl
  case s5.s5 => exact isTrue rfl
  case s6.s6 => exact isTrue rfl
  case r1.r1 x y =>
    exact if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  case r2.r2 x y =>
    exact if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  case r3.r3 x y =>
    exact if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  all_goals exact isFalse (by intro h; cases h)

private instance : Fintype (SimK tmInit tmStep tmOut) := by
  let _ := tmInit.tm.kFin
  let _ := tmStep.tm.kFin
  let _ := tmOut.tm.kFin
  let e : SimK tmInit tmStep tmOut ≃ Fin 8 ⊕ (tmInit.tm.K ⊕ (tmStep.tm.K ⊕ tmOut.tm.K)) := {
    toFun
      | .inp => .inl 0 | .out => .inl 1 | .s1 => .inl 2 | .s2 => .inl 3
      | .s3 => .inl 4 | .s4 => .inl 5 | .s5 => .inl 6 | .s6 => .inl 7
      | .r1 k => .inr (.inl k) | .r2 k => .inr (.inr (.inl k)) | .r3 k => .inr (.inr (.inr k))
    invFun
      | .inl 0 => .inp | .inl 1 => .out | .inl 2 => .s1 | .inl 3 => .s2
      | .inl 4 => .s3 | .inl 5 => .s4 | .inl 6 => .s5 | .inl 7 => .s6
      | .inr (.inl k) => .r1 k | .inr (.inr (.inl k)) => .r2 k | .inr (.inr (.inr k)) => .r3 k
    left_inv := fun k => by cases k <;> rfl
    right_inv := fun x => by
      rcases x with f | (k | k | k)
      · fin_cases f <;> rfl
      · rfl
      · rfl
      · rfl
  }
  exact Fintype.ofEquiv _ e.symm

private inductive SimΛ
  | parsePair
  | revPair
  | decX
  | decW
  | cmp1
  | cmp2Some
  | cmp2None
  | revW
  | pushW
  | revX
  | pushX
  | encInit
  | retInit
  | revInitOut
  | foldLoop
  | revState
  | delStateToStep
  | retStep
  | revStepOut
  | toOutRev
  | toOutPush
  | retOut
  | failClear
  | clrS1
  | clrS2
  | clrS3
  | clrS4
  deriving DecidableEq

private instance : Fintype SimΛ :=
  let e : SimΛ ≃ Fin 27 := {
    toFun
      | .parsePair => 0 | .revPair => 1 | .decX => 2 | .decW => 3 | .cmp1 => 4
      | .cmp2Some => 5 | .cmp2None => 6 | .revW => 7 | .pushW => 8 | .revX => 9
      | .pushX => 10 | .encInit => 11 | .retInit => 12 | .revInitOut => 13 | .foldLoop => 14
      | .revState => 15 | .delStateToStep => 16 | .retStep => 17 | .revStepOut => 18
      | .toOutRev => 19 | .toOutPush => 20 | .retOut => 21 | .failClear => 22
      | .clrS1 => 23 | .clrS2 => 24 | .clrS3 => 25 | .clrS4 => 26
    invFun i := match i.val with
      | 0 => .parsePair | 1 => .revPair | 2 => .decX | 3 => .decW | 4 => .cmp1
      | 5 => .cmp2Some | 6 => .cmp2None | 7 => .revW | 8 => .pushW | 9 => .revX
      | 10 => .pushX | 11 => .encInit | 12 => .retInit | 13 => .revInitOut | 14 => .foldLoop
      | 15 => .revState | 16 => .delStateToStep | 17 => .retStep | 18 => .revStepOut
      | 19 => .toOutRev | 20 => .toOutPush | 21 => .retOut | 22 => .failClear
      | 23 => .clrS1 | 24 => .clrS2 | 25 => .clrS3 | _ => .clrS4
    left_inv := fun l => by cases l <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl
  }
  Fintype.ofEquiv _ e.symm

private abbrev Simσ := Option Bool ⊕ (tmInit.tm.σ ⊕ (tmStep.tm.σ ⊕ tmOut.tm.σ))

private instance : Fintype (Simσ tmInit tmStep tmOut) := by
  let _ := tmInit.tm.σFin
  let _ := tmStep.tm.σFin
  let _ := tmOut.tm.σFin
  dsimp only [Simσ]; infer_instance

private instance : Inhabited (Simσ tmInit tmStep tmOut) := ⟨.inl none⟩

private def SimΓ : SimK tmInit tmStep tmOut → Type
  | .inp | .out | .s1 | .s2 | .s3 | .s4 | .s5 | .s6 => Bool
  | .r1 k => tmInit.tm.Γ k
  | .r2 k => tmStep.tm.Γ k
  | .r3 k => tmOut.tm.Γ k

private def readSσ : Simσ tmInit tmStep tmOut → Option Bool
  | .inl o => o
  | .inr _ => none

private def simMainStmt (l : SimΛ) :
    TM2.Stmt (SimΓ tmInit tmStep tmOut) (SimΛ ⊕ (tmInit.tm.Λ ⊕ (tmStep.tm.Λ ⊕ tmOut.tm.Λ)))
      (Simσ tmInit tmStep tmOut) :=
  match l with
  | .parsePair =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.branch (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.pop .inp (fun _ o => .inl o)
            (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
              (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
                (.goto (fun _ => .inl .parsePair)))
              (.goto (fun _ => .inl .failClear))))
          (.goto (fun _ => .inl .revPair)))
        (.goto (fun _ => .inl .failClear)))
  | .revPair =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s3 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .revPair)))
        (.goto (fun _ => .inl .decX)))
  | .decX =>
    .pop .s3 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.branch (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.pop .s3 (fun _ o => .inl o)
            (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
              (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
                (.pop .s3 (fun _ o => .inl o)
                  (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome &&
                      !(readSσ tmInit tmStep tmOut v).getD true)
                    (.goto (fun _ => .inl .decX))
                    (.goto (fun _ => .inl .failClear)))))
              (.goto (fun _ => .inl .failClear))))
          (.goto (fun _ => .inl .failClear)))
        (.goto (fun _ => .inl .decW)))
  | .decW =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.branch (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.pop .inp (fun _ o => .inl o)
            (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
              (.push .s2 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
                (.pop .inp (fun _ o => .inl o)
                  (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome &&
                      !(readSσ tmInit tmStep tmOut v).getD true)
                    (.goto (fun _ => .inl .decW))
                    (.goto (fun _ => .inl .failClear)))))
              (.goto (fun _ => .inl .failClear))))
          (.goto (fun _ => .inl .failClear)))
        (.goto (fun _ => .inl .cmp1)))
  | .cmp1 =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s3 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .cmp2Some)))
        (.goto (fun _ => .inl .cmp2None)))
  | .cmp2Some =>
    .pop .s2 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s4 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .cmp1)))
        (.goto (fun _ => .inl .failClear)))
  | .cmp2None =>
    .pop .s2 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.goto (fun _ => .inl .failClear))
        (.goto (fun _ => .inl .revW)))
  | .revW =>
    .pop .s4 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s2 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .revW)))
        (.goto (fun _ => .inl .pushW)))
  | .pushW =>
    .pop .s2 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s6 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .pushW)))
        (.goto (fun _ => .inl .revX)))
  | .revX =>
    .pop .s3 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s2 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.push .s5 (fun _ => false)
            (.goto (fun _ => .inl .revX))))
        (.goto (fun _ => .inl .pushX)))
  | .pushX =>
    .pop .s2 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s6 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .pushX)))
        (.goto (fun _ => .inl .encInit)))
  | .encInit =>
    .pop .s5 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push (.r1 tmInit.tm.k₀) (fun _ => tmInit.inputAlphabet.symm false)
          (.push (.r1 tmInit.tm.k₀) (fun _ => tmInit.inputAlphabet.symm false)
            (.push (.r1 tmInit.tm.k₀) (fun _ => tmInit.inputAlphabet.symm true)
              (.goto (fun _ => .inl .encInit)))))
        (.load (fun _ => .inr (.inl tmInit.tm.initialState))
          (.goto (fun _ => .inr (.inl tmInit.tm.main)))))
  | .retInit =>
    .pop (.r1 tmInit.tm.k₁) (fun _ o => .inl (o.map tmInit.outputAlphabet))
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .retInit)))
        (.goto (fun _ => .inl .revInitOut)))
  | .revInitOut =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s5 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .revInitOut)))
        (.goto (fun _ => .inl .foldLoop)))
  | .foldLoop =>
    .pop .s6 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push (.r2 tmStep.tm.k₀) (fun v => tmStep.inputAlphabet.symm ((readSσ tmInit tmStep tmOut v).getD false))
          (.push (.r2 tmStep.tm.k₀) (fun _ => tmStep.inputAlphabet.symm false)
            (.goto (fun _ => .inl .revState))))
        (.goto (fun _ => .inl .toOutRev)))
  | .revState =>
    .pop .s5 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .revState)))
        (.goto (fun _ => .inl .delStateToStep)))
  | .delStateToStep =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push (.r2 tmStep.tm.k₀) (fun v => tmStep.inputAlphabet.symm ((readSσ tmInit tmStep tmOut v).getD false))
          (.push (.r2 tmStep.tm.k₀) (fun _ => tmStep.inputAlphabet.symm true)
            (.goto (fun _ => .inl .delStateToStep))))
        (.load (fun _ => .inr (.inr (.inl tmStep.tm.initialState)))
          (.goto (fun _ => .inr (.inr (.inl tmStep.tm.main))))))
  | .retStep =>
    .pop (.r2 tmStep.tm.k₁) (fun _ o => .inl (o.map tmStep.outputAlphabet))
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .retStep)))
        (.goto (fun _ => .inl .revStepOut)))
  | .revStepOut =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s5 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .revStepOut)))
        (.goto (fun _ => .inl .foldLoop)))
  | .toOutRev =>
    .pop .s5 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push .s1 (fun v => (readSσ tmInit tmStep tmOut v).getD false)
          (.goto (fun _ => .inl .toOutRev)))
        (.goto (fun _ => .inl .toOutPush)))
  | .toOutPush =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.push (.r3 tmOut.tm.k₀) (fun v => tmOut.inputAlphabet.symm ((readSσ tmInit tmStep tmOut v).getD false))
          (.goto (fun _ => .inl .toOutPush)))
        (.load (fun _ => .inr (.inr (.inr tmOut.tm.initialState)))
          (.goto (fun _ => .inr (.inr (.inr tmOut.tm.main))))))
  | .retOut =>
    .pop (.r3 tmOut.tm.k₁) (fun _ o => .inl (o.map tmOut.outputAlphabet))
      (.push .out (fun v => (readSσ tmInit tmStep tmOut v).getD false)
        (.load (fun _ => .inl none) .halt))
  | .failClear =>
    .goto (fun _ => .inl .clrS1)
  | .clrS1 =>
    .pop .s1 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.goto (fun _ => .inl .clrS1))
        (.goto (fun _ => .inl .clrS2)))
  | .clrS2 =>
    .pop .s2 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.goto (fun _ => .inl .clrS2))
        (.goto (fun _ => .inl .clrS3)))
  | .clrS3 =>
    .pop .s3 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.goto (fun _ => .inl .clrS3))
        (.goto (fun _ => .inl .clrS4)))
  | .clrS4 =>
    .pop .s4 (fun _ o => .inl o)
      (.branch (fun v => (readSσ tmInit tmStep tmOut v).isSome)
        (.goto (fun _ => .inl .clrS4))
        (.push .out (fun _ => false) .halt))

private def simTM : FinTM2 where
  K := SimK tmInit tmStep tmOut
  k₀ := .inp
  k₁ := .out
  Γ := SimΓ tmInit tmStep tmOut
  Λ := SimΛ ⊕ (tmInit.tm.Λ ⊕ (tmStep.tm.Λ ⊕ tmOut.tm.Λ))
  main := .inl .parsePair
  σ := Simσ tmInit tmStep tmOut
  initialState := .inl none
  Γk₀Fin := by dsimp [SimΓ]; infer_instance
  kFin := inferInstance
  kDecidableEq := inferInstance
  ΛFin := by
    let _ := tmInit.tm.ΛFin
    let _ := tmStep.tm.ΛFin
    let _ := tmOut.tm.ΛFin
    infer_instance
  σFin := inferInstance
  m := fun
    | .inl l => simMainStmt tmInit tmStep tmOut l
    | .inr (.inl l) =>
      liftStmt tmInit.tm SimK.r1 (fun x => .inr (.inl x))
        (fun v => .inr (.inl v))
        (fun | .inr (.inl v) => v | _ => tmInit.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retInit) (.inl none) (tmInit.tm.m l)
    | .inr (.inr (.inl l)) =>
      liftStmt tmStep.tm SimK.r2 (fun x => .inr (.inr (.inl x)))
        (fun v => .inr (.inr (.inl v)))
        (fun | .inr (.inr (.inl v)) => v | _ => tmStep.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retStep) (.inl none) (tmStep.tm.m l)
    | .inr (.inr (.inr l)) =>
      liftStmt tmOut.tm SimK.r3 (fun x => .inr (.inr (.inr x)))
        (fun v => .inr (.inr (.inr v)))
        (fun | .inr (.inr (.inr v)) => v | _ => tmOut.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retOut) (.inl none) (tmOut.tm.m l)

private def simStk (a b c d e f g h : List Bool)
    (r1 : ∀ k, List (tmInit.tm.Γ k))
    (r2 : ∀ k, List (tmStep.tm.Γ k))
    (r3 : ∀ k, List (tmOut.tm.Γ k)) :
    ∀ k : SimK tmInit tmStep tmOut, List (SimΓ tmInit tmStep tmOut k)
  | .inp => a | .out => b | .s1 => c | .s2 => d | .s3 => e | .s4 => f | .s5 => g | .s6 => h
  | .r1 k => r1 k | .r2 k => r2 k | .r3 k => r3 k

private lemma simStk_inp (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .inp = a := rfl
private lemma simStk_out (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .out = b := rfl
private lemma simStk_s1 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s1 = c := rfl
private lemma simStk_s2 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s2 = d := rfl
private lemma simStk_s3 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s3 = e := rfl
private lemma simStk_s4 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s4 = f := rfl
private lemma simStk_s5 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s5 = g := rfl
private lemma simStk_s6 (a b c d e f g h r1 r2 r3) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 .s6 = h := rfl
private lemma simStk_r1 (a b c d e f g h r1 r2 r3) (k : tmInit.tm.K) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 (.r1 k) = r1 k := rfl
private lemma simStk_r2 (a b c d e f g h r1 r2 r3) (k : tmStep.tm.K) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 (.r2 k) = r2 k := rfl
private lemma simStk_r3 (a b c d e f g h r1 r2 r3) (k : tmOut.tm.K) : simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3 (.r3 k) = r3 k := rfl

private def z1 : ∀ k, List (tmInit.tm.Γ k) := fun _ => []
private def z2 : ∀ k, List (tmStep.tm.Γ k) := fun _ => []
private def z3 : ∀ k, List (tmOut.tm.Γ k) := fun _ => []

private def sng1 (k₀ : tmInit.tm.K) (l : List (tmInit.tm.Γ k₀)) : ∀ k, List (tmInit.tm.Γ k) :=
  Function.update (z1 tmInit) k₀ l
private def sng2 (k₀ : tmStep.tm.K) (l : List (tmStep.tm.Γ k₀)) : ∀ k, List (tmStep.tm.Γ k) :=
  Function.update (z2 tmStep) k₀ l
private def sng3 (k₀ : tmOut.tm.K) (l : List (tmOut.tm.Γ k₀)) : ∀ k, List (tmOut.tm.Γ k) :=
  Function.update (z3 tmOut) k₀ l

private lemma sng1_nil (k₀ : tmInit.tm.K) : sng1 tmInit k₀ [] = z1 tmInit := by
  funext k; dsimp [sng1]; by_cases h : k = k₀
  · subst h; simp [z1]
  · simp [h, z1]
private lemma sng2_nil (k₀ : tmStep.tm.K) : sng2 tmStep k₀ [] = z2 tmStep := by
  funext k; dsimp [sng2]; by_cases h : k = k₀
  · subst h; simp [z2]
  · simp [h, z2]
private lemma sng3_nil (k₀ : tmOut.tm.K) : sng3 tmOut k₀ [] = z3 tmOut := by
  funext k; dsimp [sng3]; by_cases h : k = k₀
  · subst h; simp [z3]
  · simp [h, z3]

private lemma simStk_upd_inp {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a a' b c d e f g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .inp a' =
      simStk tmInit tmStep tmOut a' b c d e f g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_out {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b b' c d e f g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .out b' =
      simStk tmInit tmStep tmOut a b' c d e f g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s1 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c c' d e f g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s1 c' =
      simStk tmInit tmStep tmOut a b c' d e f g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s2 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d d' e f g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s2 d' =
      simStk tmInit tmStep tmOut a b c d' e f g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s3 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e e' f g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s3 e' =
      simStk tmInit tmStep tmOut a b c d e' f g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s4 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f f' g h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s4 f' =
      simStk tmInit tmStep tmOut a b c d e f' g h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s5 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f g g' h r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s5 g' =
      simStk tmInit tmStep tmOut a b c d e f g' h r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_s6 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f g h h' r1 r2 r3) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) .s6 h' =
      simStk tmInit tmStep tmOut a b c d e f g h' r1 r2 r3 := by
  funext k; cases k <;> simp [simStk, Function.update_self, Function.update_of_ne, reduceCtorEq] <;> rfl
private lemma simStk_upd_r1 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f g h r1 r2 r3) (k : tmInit.tm.K) (v : List (tmInit.tm.Γ k)) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.r1 k) v =
      simStk tmInit tmStep tmOut a b c d e f g h (Function.update r1 k v) r2 r3 := by
  funext j; cases j <;> simp [simStk, Function.update, reduceCtorEq] <;> try rfl
  case r1 k' =>
    by_cases h' : k' = k
    · subst h'; simp <;> rfl
    · simp [h'] <;> rfl
private lemma simStk_upd_r2 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f g h r1 r2 r3) (k : tmStep.tm.K) (v : List (tmStep.tm.Γ k)) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.r2 k) v =
      simStk tmInit tmStep tmOut a b c d e f g h r1 (Function.update r2 k v) r3 := by
  funext j; cases j <;> simp [simStk, Function.update, reduceCtorEq] <;> try rfl
  case r2 k' =>
    by_cases h' : k' = k
    · subst h'; simp <;> rfl
    · simp [h'] <;> rfl
private lemma simStk_upd_r3 {instK : DecidableEq (SimK tmInit tmStep tmOut)} (a b c d e f g h r1 r2 r3) (k : tmOut.tm.K) (v : List (tmOut.tm.Γ k)) :
    @Function.update _ _ instK (simStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.r3 k) v =
      simStk tmInit tmStep tmOut a b c d e f g h r1 r2 (Function.update r3 k v) := by
  funext j; cases j <;> simp [simStk, Function.update, reduceCtorEq] <;> try rfl
  case r3 k' =>
    by_cases h' : k' = k
    · subst h'; simp <;> rfl
    · simp [h'] <;> rfl

private lemma simStep_inl (l : SimΛ) (v : Simσ tmInit tmStep tmOut)
    (S : ∀ k, List (SimΓ tmInit tmStep tmOut k)) :
    TM2.step (simTM tmInit tmStep tmOut).m ⟨some (.inl l), v, S⟩ =
      some (TM2.stepAux (simMainStmt tmInit tmStep tmOut l) v S) := rfl

private lemma reach_parsePair (l rest acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .parsePair), v,
        simStk tmInit tmStep tmOut (delimit l ++ rest) [] acc [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revPair), .inl (some false),
        simStk tmInit tmStep tmOut rest [] (l.reverse ++ acc) [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine reaches_step (tm := simTM tmInit tmStep tmOut) (by
      simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_inp, readSσ, delimit]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_inp, simStk_upd_s1, readSσ, delimit]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revPair (inp l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revPair), v,
        simStk tmInit tmStep tmOut inp [] l [] acc [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .decX), .inl none,
        simStk tmInit tmStep tmOut inp [] [] [] (l.reverse ++ acc) [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_decX (inp l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .decX), v,
        simStk tmInit tmStep tmOut inp [] acc [] (bitEncode l) [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .decW), .inl none,
        simStk tmInit tmStep tmOut inp [] (l.reverse ++ acc) [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by
      simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, readSσ]
      rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hbe : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [hbe]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some false))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_decW (s1 l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .decW), v,
        simStk tmInit tmStep tmOut (bitEncode l) [] s1 acc [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .cmp1), .inl none,
        simStk tmInit tmStep tmOut [] [] s1 (l.reverse ++ acc) [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by
      simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_inp, readSσ]
      rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hbe : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [hbe]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some false))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_inp, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_cmp_eq (a b acc1 acc2 : List Bool) (v : Simσ tmInit tmStep tmOut)
    (hlen : a.length = b.length) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .cmp1), v,
        simStk tmInit tmStep tmOut [] [] a b acc1 acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revW), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] (a.reverse ++ acc1) (b.reverse ++ acc2) [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (2 * a.length + 2) := by
  induction a generalizing b acc1 acc2 v with
  | nil =>
    cases b with
    | nil =>
      refine reaches_mono (reaches_step_trans (c₂ := ⟨some (Sum.inl SimΛ.cmp2None), (Sum.inl none : Simσ tmInit tmStep tmOut), simStk tmInit tmStep tmOut [] [] [] [] acc1 acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩) ?_ (reaches_step ?_)) (by omega)
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc,
        List.singleton_append, List.singleton_append]
      refine reaches_mono (reaches_step_trans (c₂ := ⟨some (Sum.inl SimΛ.cmp2Some), (Sum.inl (some x) : Simσ tmInit tmStep tmOut), simStk tmInit tmStep tmOut [] [] xs (y :: ys) (x :: acc1) acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩) ?_ (reaches_step_trans ?_ (ih ys (x :: acc1) (y :: acc2) (.inl (some y)) hlen)))
        (by simp only [List.length_cons]; omega)
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, simStk_upd_s4, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_clrS4 (l : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .clrS4), v,
        simStk tmInit tmStep tmOut [] [] [] [] [] l [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s4, simStk_upd_out, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s4, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_clrS3 (s3 s4 : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .clrS3), v,
        simStk tmInit tmStep tmOut [] [] [] [] s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (s3.length + s4.length + 2) := by
  induction s3 generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clrS4 tmInit tmStep tmOut s4 (.inl none))) (by simp only [List.length_nil]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_clrS2 (s2 s3 s4 : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .clrS2), v,
        simStk tmInit tmStep tmOut [] [] [] s2 s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (s2.length + s3.length + s4.length + 3) := by
  induction s2 generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clrS3 tmInit tmStep tmOut s3 s4 (.inl none))) (by simp only [List.length_nil]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_clrS1 (s1 s2 s3 s4 : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .clrS1), v,
        simStk tmInit tmStep tmOut [] [] s1 s2 s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (s1.length + s2.length + s3.length + s4.length + 4) := by
  induction s1 generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clrS2 tmInit tmStep tmOut s2 s3 s4 (.inl none))) (by simp only [List.length_nil]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_failClear (s1 s2 s3 s4 : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .failClear), v,
        simStk tmInit tmStep tmOut [] [] s1 s2 s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (s1.length + s2.length + s3.length + s4.length + 5) :=
  reaches_step_trans (by simp [simStep_inl, simMainStmt, TM2.stepAux]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
    (reach_clrS1 tmInit tmStep tmOut s1 s2 s3 s4 v)

private lemma reach_cmp_ne (a b acc1 acc2 : List Bool) (v : Simσ tmInit tmStep tmOut)
    (hlen : a.length ≠ b.length) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .cmp1), v,
        simStk tmInit tmStep tmOut [] [] a b acc1 acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none,
        simStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (3 * (a.length + b.length) + (acc1.length + acc2.length) + 10) := by
  induction a generalizing b acc1 acc2 v with
  | nil =>
    cases b with
    | nil => exact absurd rfl hlen
    | cons y ys =>
      refine reaches_mono (reaches_step_trans (c₂ := ⟨some (Sum.inl SimΛ.cmp2None), (Sum.inl none : Simσ tmInit tmStep tmOut), simStk tmInit tmStep tmOut [] [] [] (y :: ys) acc1 acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩) ?_ (reaches_step_trans ?_
        (reach_failClear tmInit tmStep tmOut [] ys acc1 acc2 (.inl (some y))))) (by simp only [List.length_cons]; omega)
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
  | cons x xs ih =>
    cases b with
    | nil =>
      refine reaches_mono (reaches_step_trans (c₂ := ⟨some (Sum.inl SimΛ.cmp2Some), (Sum.inl (some x) : Simσ tmInit tmStep tmOut), simStk tmInit tmStep tmOut [] [] xs [] (x :: acc1) acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩) ?_ (reaches_step_trans ?_
        (reach_failClear tmInit tmStep tmOut xs [] (x :: acc1) acc2 (.inl none)))) (by simp only [List.length_cons]; omega)
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
    | cons y ys =>
      have hne' : xs.length ≠ ys.length := by intro h; apply hlen; simp [h]
      refine reaches_mono (reaches_step_trans (c₂ := ⟨some (Sum.inl SimΛ.cmp2Some), (Sum.inl (some x) : Simσ tmInit tmStep tmOut), simStk tmInit tmStep tmOut [] [] xs (y :: ys) (x :: acc1) acc2 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩) ?_ (reaches_step_trans ?_
        (ih ys (x :: acc1) (y :: acc2) (.inl (some y)) hne'))) (by simp only [List.length_cons]; omega)
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))
      · simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, simStk_upd_s4, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revW (s3 l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revW), v,
        simStk tmInit tmStep tmOut [] [] [] acc s3 l [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .pushW), .inl none,
        simStk tmInit tmStep tmOut [] [] [] (l.reverse ++ acc) s3 [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s4, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s4, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_pushW (s3 l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .pushW), v,
        simStk tmInit tmStep tmOut [] [] [] l s3 [] [] acc (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revX), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] s3 [] [] (l.reverse ++ acc) (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, simStk_upd_s6, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revX (l acc acc5 s6 : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revX), v,
        simStk tmInit tmStep tmOut [] [] [] acc l [] acc5 s6 (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .pushX), .inl none,
        simStk tmInit tmStep tmOut [] [] [] (l.reverse ++ acc) [] [] (List.replicate l.length false ++ acc5) s6 (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc acc5 v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hrep : List.replicate (b :: t).length false ++ acc5 =
        List.replicate t.length false ++ (false :: acc5) := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (false :: acc5) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s3, simStk_upd_s2, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_pushX (l s5 acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .pushX), v,
        simStk tmInit tmStep tmOut [] [] [] l [] [] s5 acc (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .encInit), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] s5 (l.reverse ++ acc) (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s2, simStk_upd_s6, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_encInit (rem : List Bool) (l : List Bool)
    (acc : List (tmInit.tm.Γ tmInit.tm.k₀)) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .encInit), v,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] l rem (sng1 tmInit tmInit.tm.k₀ acc) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inr (.inl tmInit.tm.main)), .inr (.inl tmInit.tm.initialState),
        simStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem
          (sng1 tmInit tmInit.tm.k₀ (l.reverse.flatMap (fun _ => [tmInit.inputAlphabet.symm true,
            tmInit.inputAlphabet.symm false, tmInit.inputAlphabet.symm false]) ++ acc))
          (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    have hfm : (b :: t).reverse.flatMap (fun _ => [tmInit.inputAlphabet.symm true,
          tmInit.inputAlphabet.symm false, tmInit.inputAlphabet.symm false]) ++ acc =
        t.reverse.flatMap (fun _ => [tmInit.inputAlphabet.symm true,
          tmInit.inputAlphabet.symm false, tmInit.inputAlphabet.symm false]) ++
          (tmInit.inputAlphabet.symm true :: tmInit.inputAlphabet.symm false ::
            tmInit.inputAlphabet.symm false :: acc) := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    refine reaches_mono (reaches_step_trans ?_
      (ih (tmInit.inputAlphabet.symm true :: tmInit.inputAlphabet.symm false ::
        tmInit.inputAlphabet.symm false :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s5, simStk_upd_r1, sng1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_retInit (rem l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .retInit), v,
        simStk tmInit tmStep tmOut [] [] acc [] [] [] [] rem (sng1 tmInit tmInit.tm.k₁ (l.map tmInit.outputAlphabet.symm)) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revInitOut), .inl none,
        simStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    have hru : Function.update (z1 tmInit) tmInit.tm.k₁ [] = z1 tmInit := sng1_nil tmInit tmInit.tm.k₁
    have hz : z1 tmInit tmInit.tm.k₁ = [] := rfl
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_r1, sng1, readSσ, hru, hz]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_r1, sng1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revInitOut (rem l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revInitOut), v,
        simStk tmInit tmStep tmOut [] [] l [] [] [] acc rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .foldLoop), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] (l.reverse ++ acc) rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revState (rem l acc : List Bool) (r2 : ∀ k, List (tmStep.tm.Γ k))
    (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revState), v,
        simStk tmInit tmStep tmOut [] [] acc [] [] [] l rem (z1 tmInit) r2 (z3 tmOut)⟩
      ⟨some (.inl .delStateToStep), .inl none,
        simStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] rem (z1 tmInit) r2 (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_delStateToStep (rem l : List Bool) (tail : List (tmStep.tm.Γ tmStep.tm.k₀))
    (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .delStateToStep), v,
        simStk tmInit tmStep tmOut [] [] l [] [] [] [] rem (z1 tmInit) (sng2 tmStep tmStep.tm.k₀ tail) (z3 tmOut)⟩
      ⟨some (.inr (.inr (.inl tmStep.tm.main))), .inr (.inr (.inl tmStep.tm.initialState)),
        simStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem (z1 tmInit)
          (sng2 tmStep tmStep.tm.k₀ (l.reverse.flatMap (fun c => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm c]) ++ tail)) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing tail v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons c u ih =>
    have hfm : (c :: u).reverse.flatMap (fun d => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm d]) ++ tail =
        u.reverse.flatMap (fun d => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm d]) ++
          (tmStep.inputAlphabet.symm true :: tmStep.inputAlphabet.symm c :: tail) := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    refine reaches_mono (reaches_step_trans ?_ (ih (tmStep.inputAlphabet.symm true :: tmStep.inputAlphabet.symm c :: tail) (.inl (some c))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_r2, sng2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_retStep (rem l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .retStep), v,
        simStk tmInit tmStep tmOut [] [] acc [] [] [] [] rem (z1 tmInit) (sng2 tmStep tmStep.tm.k₁ (l.map tmStep.outputAlphabet.symm)) (z3 tmOut)⟩
      ⟨some (.inl .revStepOut), .inl none,
        simStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    have hru : Function.update (z2 tmStep) tmStep.tm.k₁ [] = z2 tmStep := sng2_nil tmStep tmStep.tm.k₁
    have hz : z2 tmStep tmStep.tm.k₁ = [] := rfl
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_r2, sng2, readSσ, hru, hz]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_r2, sng2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_revStepOut (rem l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .revStepOut), v,
        simStk tmInit tmStep tmOut [] [] l [] [] [] acc rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .foldLoop), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] (l.reverse ++ acc) rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_toOutRev (l acc : List Bool) (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .toOutRev), v,
        simStk tmInit tmStep tmOut [] [] acc [] [] [] l [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .toOutPush), .inl none,
        simStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_s5, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_toOutPush (l : List Bool) (acc : List (tmOut.tm.Γ tmOut.tm.k₀))
    (v : Simσ tmInit tmStep tmOut) :
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .toOutPush), v,
        simStk tmInit tmStep tmOut [] [] l [] [] [] [] [] (z1 tmInit) (z2 tmStep) (sng3 tmOut tmOut.tm.k₀ acc)⟩
      ⟨some (.inr (.inr (.inr tmOut.tm.main))), .inr (.inr (.inr tmOut.tm.initialState)),
        simStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
          (sng3 tmOut tmOut.tm.k₀ (l.reverse.map tmOut.inputAlphabet.symm ++ acc))⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
  | cons b t ih =>
    have hmp : (b :: t).reverse.map tmOut.inputAlphabet.symm ++ acc =
        t.reverse.map tmOut.inputAlphabet.symm ++ (tmOut.inputAlphabet.symm b :: acc) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hmp]
    refine reaches_mono (reaches_step_trans ?_ (ih (tmOut.inputAlphabet.symm b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s1, simStk_upd_r3, sng3, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl)))

private lemma reach_foldLoop {n : ℕ}
    (hBound : ∀ (m : ℕ) (v : List Bool), v.length ≤ 2 * m →
      (v.foldl (fun q b => step (q, b)) (init (List.replicate m false))).length ≤ 4 * m + 2)
    (rem : List Bool) (pref : List Bool)
    (hlen : pref.length + rem.length ≤ 2 * n) :
    let q := pref.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    let qf := rem.foldl (fun s b => step (s, b)) q
    let Q := 4 * n + 2
    Reaches (simTM tmInit tmStep tmOut)
      ⟨some (.inl .foldLoop), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode q) rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .toOutRev), .inl none,
        simStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode qf) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (rem.length * (tmStep.time.eval (6 * Q + 2) + 12 * Q + 10) + 1) := by
  intro q qf Q
  induction rem generalizing pref with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.foldl_nil]
    exact reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s6, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq] <;> rfl))
  | cons b t ih =>
    set q0 := pref.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    set q1 := step (q0, b)
    have hq0 : q0.length ≤ Q := hBound n pref (by simp only [List.length_cons] at *; omega)
    have hq1 : q1.length ≤ Q := by
      have := hBound n (pref ++ [b]) (by simp [List.length_append] at *; omega)
      simpa [List.foldl_append, q0, q1] using this
    have hb0 : (bitEncode q0).length ≤ 3 * Q := by rw [len_bitEncode_list]; omega
    have hb1 : (bitEncode q1).length ≤ 3 * Q := by rw [len_bitEncode_list]; omega
    have hb_in : (bitEncode (q0, b)).length ≤ 6 * Q + 2 := by
      change (delimit (bitEncode q0) ++ [b]).length ≤ 6 * Q + 2
      rw [List.length_append, len_delimit, List.length_singleton]; omega
    have h1 : Reaches (simTM tmInit tmStep tmOut)
        ⟨some (.inl .foldLoop), .inl none,
          simStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode q0) (b :: t) (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .revState), .inl (some b),
          simStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode q0) t (z1 tmInit)
            (sng2 tmStep tmStep.tm.k₀ [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b]) (z3 tmOut)⟩ 1 :=
      reaches_step (by simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_s6, simStk_upd_r2, sng2, readSσ]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
    have h2 := reach_revState tmInit tmStep tmOut t (bitEncode q0) []
      (sng2 tmStep tmStep.tm.k₀ [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b]) (.inl (some b))
    rw [List.append_nil] at h2
    have h3 := reach_delStateToStep tmInit tmStep tmOut t (bitEncode q0).reverse
      [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b] (.inl none)
    rw [List.reverse_reverse] at h3
    have hpush : (bitEncode q0).flatMap (fun c => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm c]) ++
        [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b] =
        (bitEncode (q0, b)).map tmStep.inputAlphabet.symm := by
      change _ = (delimit (bitEncode q0) ++ [b]).map tmStep.inputAlphabet.symm
      rw [delimit_eq_flatMap, List.append_assoc, List.map_append, List.map_flatMap]
      simp [List.map_cons, List.flatMap_assoc]
    rw [hpush] at h3
    obtain ⟨⟨steps_s, hev_s⟩, hle_s⟩ := tmStep.outputsFun (q0, b)
    have hstk_s : StkMatch (simTM tmInit tmStep tmOut) tmStep.tm SimK.r2 (fun _ => Equiv.refl _)
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] t (z1 tmInit)
          (sng2 tmStep tmStep.tm.k₀ ((bitEncode (q0, b)).map tmStep.inputAlphabet.symm)) (z3 tmOut))
        (initList tmStep.tm ((bitEncode (q0, b)).map tmStep.inputAlphabet.symm)).stk
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] t (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k
        let _ := tmStep.tm.kDecidableEq
        simp [simStk, sng2, z2, initList]
        by_cases hk : k = tmStep.tm.k₀
        · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
        · simp only [Function.update, hk, dite_false] <;> rfl
      · intro k' hk'; cases k' <;> simp [simStk, z1, z2, z3] <;> first | rfl | (rename_i k; exact absurd rfl (hk' k))
    have hk2Inj : Function.Injective (SimK.r2 : tmStep.tm.K → SimK tmInit tmStep tmOut) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_M', hm_s, h4⟩ := sub_reaches (simTM tmInit tmStep tmOut) tmStep.tm
      SimK.r2 (fun x => .inr (.inr (.inl x)))
      (fun v => .inr (.inr (.inl v)))
      (fun | .inr (.inr (.inl v)) => v | _ => tmStep.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retStep) (.inl none) hk2Inj (fun _ => rfl) (fun _ => rfl)
      steps_s tmStep.tm.main tmStep.tm.initialState _ _ _ rfl hev_s hstk_s
    have hSM'_eq : S_M' = simStk tmInit tmStep tmOut [] [] [] [] [] [] [] t (z1 tmInit)
        (sng2 tmStep tmStep.tm.k₁ ((bitEncode q1).map tmStep.outputAlphabet.symm)) (z3 tmOut) := by
      funext k
      let _ := tmStep.tm.kDecidableEq
      cases k with
      | r2 k' =>
        have h1' := hm_s.1 k'
        change (List.map id _) = _ at h1'; rw [List.map_id] at h1'
        by_cases hk : k' = tmStep.tm.k₁
        · subst hk; simp [simStk, sng2, z2, haltList, Function.update, q1] at h1' ⊢; exact h1'
        · simp [simStk, sng2, z2, haltList, Function.update, hk, q1] at h1' ⊢; exact h1'
      | inp => exact hm_s.2 .inp (fun _ h => by cases h)
      | out => exact hm_s.2 .out (fun _ h => by cases h)
      | s1 => exact hm_s.2 .s1 (fun _ h => by cases h)
      | s2 => exact hm_s.2 .s2 (fun _ h => by cases h)
      | s3 => exact hm_s.2 .s3 (fun _ h => by cases h)
      | s4 => exact hm_s.2 .s4 (fun _ h => by cases h)
      | s5 => exact hm_s.2 .s5 (fun _ h => by cases h)
      | s6 => exact hm_s.2 .s6 (fun _ h => by cases h)
      | r1 k' => exact hm_s.2 (.r1 k') (fun _ h => by cases h)
      | r3 k' => exact hm_s.2 (.r3 k') (fun _ h => by cases h)
    rw [hSM'_eq] at h4
    have h5 := reach_retStep tmInit tmStep tmOut t (bitEncode q1) [] (.inl none)
    rw [List.append_nil] at h5
    have h6 := reach_revStepOut tmInit tmStep tmOut t (bitEncode q1).reverse [] (.inl none)
    rw [List.reverse_reverse, List.append_nil] at h6
    have hrec := ih (pref ++ [b]) (by simp [List.length_append] at *; omega)
    have hq_eq : (pref ++ [b]).foldl (fun s b => step (s, b)) (init (List.replicate n false)) = q1 := by
      simp [List.foldl_append, q0, q1]
    have hqf_eq : t.foldl (fun s b => step (s, b)) q1 = (b :: t).foldl (fun s b => step (s, b)) q0 := rfl
    simp only [hq_eq, hqf_eq] at hrec
    have ht_le : tmStep.time.eval (bitEncode (q0, b)).length ≤ tmStep.time.eval (6 * Q + 2) :=
      eval_mono_nat tmStep.time hb_in
    refine reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans h1 h2) h3) h4) h5) h6) hrec) ?_
    dsimp only at hle_s
    have hsteps_s : steps_s ≤ tmStep.time.eval (6 * Q + 2) := hle_s.trans ht_le
    simp only [List.length_cons, List.length_reverse] at *
    nlinarith

private lemma simTM_reaches
    (hBound : ∀ (n : ℕ) (v : List Bool), v.length ≤ 2 * n →
      (v.foldl (fun q b => step (q, b)) (init (List.replicate n false))).length ≤ 4 * n + 2)
    (x w : List Bool) :
    let L := (bitEncode (x, w)).length
    let Q := 4 * L + 2
    let budget :=
      tmInit.time.eval (3 * L) +
        2 * L * (tmStep.time.eval (6 * Q + 2) + 12 * Q + 10) +
        tmOut.time.eval (3 * Q) +
        12 * Q + 30 * L + 50
    Reaches (simTM tmInit tmStep tmOut)
      (initList (simTM tmInit tmStep tmOut) (bitEncode (x, w)))
      (haltList (simTM tmInit tmStep tmOut) [simFn init step out (x, w)])
      budget := by
  intro L Q budget
  have hhalt_eq : ∀ b : Bool,
      simStk tmInit tmStep tmOut [] [b] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut) =
      (haltList (simTM tmInit tmStep tmOut) [b]).stk := by
    intro b; funext k; cases k <;> simp [simStk, haltList, simTM, z1, z2, z3] <;> rfl
  have hL : L = 6 * x.length + 1 + 3 * w.length := len_bitEncode_pair x w
  have hxL : x.length ≤ L := by omega
  have hwL : w.length ≤ L := by omega
  have h1 := reach_parsePair tmInit tmStep tmOut (bitEncode x) (bitEncode w) [] (.inl none)
  rw [List.append_nil] at h1
  have h2 := reach_revPair tmInit tmStep tmOut (bitEncode w) (bitEncode x).reverse [] (.inl (some false))
  rw [List.reverse_reverse, List.append_nil] at h2
  have h3 := reach_decX tmInit tmStep tmOut (bitEncode w) x [] (.inl none)
  rw [List.append_nil] at h3
  have h4 := reach_decW tmInit tmStep tmOut x.reverse w [] (.inl none)
  rw [List.append_nil] at h4
  have hprefix := reaches_trans (reaches_trans (reaches_trans h1 h2) h3) h4
  have hinit_eq : initList (simTM tmInit tmStep tmOut) (bitEncode (x, w)) =
      ⟨some (.inl .parsePair), .inl none,
        simStk tmInit tmStep tmOut (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] [] []
          (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
    simp only [initList, simTM]
    congr 1; funext k; cases k <;> simp [simStk, z1, z2, z3] <;> rfl
  rw [← hinit_eq] at hprefix
  by_cases heq : w.length = x.length
  · -- Valid equal-length case
    have hsim : simFn init step out (x, w) =
        out ((x ++ w).foldl (fun q b => step (q, b)) (init (List.replicate x.length false))) := by
      simp [simFn, heq]
    have h5 := reach_cmp_eq tmInit tmStep tmOut x.reverse w.reverse [] [] (.inl none) (by simp [heq])
    rw [List.reverse_reverse, List.reverse_reverse, List.append_nil, List.append_nil] at h5
    have h6 := reach_revW tmInit tmStep tmOut x w [] (.inl none)
    rw [List.append_nil] at h6
    have h7 := reach_pushW tmInit tmStep tmOut x w.reverse [] (.inl none)
    rw [List.reverse_reverse, List.append_nil] at h7
    have h8 := reach_revX tmInit tmStep tmOut x [] [] w (.inl none)
    rw [List.append_nil, List.append_nil] at h8
    have h9 := reach_pushX tmInit tmStep tmOut x.reverse (List.replicate x.length false) w (.inl none)
    rw [List.reverse_reverse] at h9
    have h10 := reach_encInit tmInit tmStep tmOut (x ++ w) (List.replicate x.length false) [] (.inl none)
    have hrep_enc : (List.replicate x.length false).reverse.flatMap (fun _ => [tmInit.inputAlphabet.symm true,
        tmInit.inputAlphabet.symm false, tmInit.inputAlphabet.symm false]) ++ [] =
        (bitEncode (List.replicate x.length false)).map tmInit.inputAlphabet.symm := by
      rw [List.append_nil, List.reverse_replicate, ← flatMap_delimit_eq]
      rw [List.map_flatMap]
      have : ∀ (k : ℕ), (List.replicate k false).flatMap (fun _ => [tmInit.inputAlphabet.symm true,
          tmInit.inputAlphabet.symm false, tmInit.inputAlphabet.symm false]) =
          (List.replicate k false).flatMap (fun b => [tmInit.inputAlphabet.symm true,
          tmInit.inputAlphabet.symm b, tmInit.inputAlphabet.symm false]) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp [List.replicate_succ, List.flatMap_cons, ihk]
      exact this x.length
    rw [hrep_enc] at h10
    set q0 := init (List.replicate x.length false)
    set qf := (x ++ w).foldl (fun q b => step (q, b)) q0
    have hQ_le : 4 * x.length + 2 ≤ Q := by dsimp only [Q]; omega
    have hq0_le : q0.length ≤ Q := (hBound x.length [] (by simp)).trans hQ_le
    have hqf_le : qf.length ≤ Q := (hBound x.length (x ++ w) (by simp [heq]; omega)).trans hQ_le
    have hb0 : (bitEncode q0).length ≤ 3 * Q := by rw [len_bitEncode_list]; omega
    have hbf : (bitEncode qf).length ≤ 3 * Q := by rw [len_bitEncode_list]; omega
    -- Call tmInit
    obtain ⟨⟨steps_i, hev_i⟩, hle_i⟩ := tmInit.outputsFun (List.replicate x.length false)
    have hstk_i : StkMatch (simTM tmInit tmStep tmOut) tmInit.tm SimK.r1 (fun _ => Equiv.refl _)
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] (x ++ w)
          (sng1 tmInit tmInit.tm.k₀ ((bitEncode (List.replicate x.length false)).map tmInit.inputAlphabet.symm))
          (z2 tmStep) (z3 tmOut))
        (initList tmInit.tm ((bitEncode (List.replicate x.length false)).map tmInit.inputAlphabet.symm)).stk
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] (x ++ w) (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k
        let _ := tmInit.tm.kDecidableEq
        simp [simStk, sng1, z1, initList]
        by_cases hk : k = tmInit.tm.k₀
        · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
        · simp only [Function.update, hk, dite_false] <;> rfl
      · intro k' hk'; cases k' <;> simp [simStk, z1, z2, z3] <;> first | rfl | (rename_i k; exact absurd rfl (hk' k))
    have hk1Inj : Function.Injective (SimK.r1 : tmInit.tm.K → SimK tmInit tmStep tmOut) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_Mi', hm_i, h11⟩ := sub_reaches (simTM tmInit tmStep tmOut) tmInit.tm
      SimK.r1 (fun x => .inr (.inl x))
      (fun v => .inr (.inl v))
      (fun | .inr (.inl v) => v | _ => tmInit.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retInit) (.inl none) hk1Inj (fun _ => rfl) (fun _ => rfl)
      steps_i tmInit.tm.main tmInit.tm.initialState _ _ _ rfl hev_i hstk_i
    have hSMi'_eq : S_Mi' = simStk tmInit tmStep tmOut [] [] [] [] [] [] [] (x ++ w)
        (sng1 tmInit tmInit.tm.k₁ ((bitEncode q0).map tmInit.outputAlphabet.symm)) (z2 tmStep) (z3 tmOut) := by
      funext k
      let _ := tmInit.tm.kDecidableEq
      cases k with
      | r1 k' =>
        have h1' := hm_i.1 k'
        change (List.map id _) = _ at h1'; rw [List.map_id] at h1'
        by_cases hk : k' = tmInit.tm.k₁
        · subst hk; simp [simStk, sng1, z1, haltList, Function.update, q0] at h1' ⊢; exact h1'
        · simp [simStk, sng1, z1, haltList, Function.update, hk, q0] at h1' ⊢; exact h1'
      | inp => exact hm_i.2 .inp (fun _ h => by cases h)
      | out => exact hm_i.2 .out (fun _ h => by cases h)
      | s1 => exact hm_i.2 .s1 (fun _ h => by cases h)
      | s2 => exact hm_i.2 .s2 (fun _ h => by cases h)
      | s3 => exact hm_i.2 .s3 (fun _ h => by cases h)
      | s4 => exact hm_i.2 .s4 (fun _ h => by cases h)
      | s5 => exact hm_i.2 .s5 (fun _ h => by cases h)
      | s6 => exact hm_i.2 .s6 (fun _ h => by cases h)
      | r2 k' => exact hm_i.2 (.r2 k') (fun _ h => by cases h)
      | r3 k' => exact hm_i.2 (.r3 k') (fun _ h => by cases h)
    rw [hSMi'_eq] at h11
    have h12 := reach_retInit tmInit tmStep tmOut (x ++ w) (bitEncode q0) [] (.inl none)
    rw [List.append_nil] at h12
    have h13 := reach_revInitOut tmInit tmStep tmOut (x ++ w) (bitEncode q0).reverse [] (.inl none)
    rw [List.reverse_reverse, List.append_nil] at h13
    have h14 := reach_foldLoop tmInit tmStep tmOut (n := x.length) hBound (x ++ w) [] (by simp [heq]; omega)
    have h14' := reaches_mono h14 (by
      have hsub : tmStep.time.eval (6 * (4 * x.length + 2) + 2) ≤ tmStep.time.eval (6 * Q + 2) :=
        eval_mono_nat tmStep.time (by simp only [List.length_cons] at *; omega)
      have : (x ++ w).length ≤ 2 * L := by simp [heq]; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul this (Nat.add_le_add_right (Nat.add_le_add hsub (Nat.mul_le_mul_left 12 hQ_le)) 10)) 1)
    have h15 := reach_toOutRev tmInit tmStep tmOut (bitEncode qf) [] (.inl none)
    rw [List.append_nil] at h15
    have h16 := reach_toOutPush tmInit tmStep tmOut (bitEncode qf).reverse [] (.inl none)
    rw [List.reverse_reverse, List.append_nil] at h16
    -- Call tmOut
    obtain ⟨⟨steps_o, hev_o⟩, hle_o⟩ := tmOut.outputsFun qf
    have hstk_o : StkMatch (simTM tmInit tmStep tmOut) tmOut.tm SimK.r3 (fun _ => Equiv.refl _)
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
          (sng3 tmOut tmOut.tm.k₀ ((bitEncode qf).map tmOut.inputAlphabet.symm)))
        (initList tmOut.tm ((bitEncode qf).map tmOut.inputAlphabet.symm)).stk
        (simStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k
        let _ := tmOut.tm.kDecidableEq
        simp [simStk, sng3, z3, initList]
        by_cases hk : k = tmOut.tm.k₀
        · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
        · simp only [Function.update, hk, dite_false] <;> rfl
      · intro k' hk'; cases k' <;> simp [simStk, z1, z2, z3] <;> first | rfl | (rename_i k; exact absurd rfl (hk' k))
    have hk3Inj : Function.Injective (SimK.r3 : tmOut.tm.K → SimK tmInit tmStep tmOut) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_Mo', hm_o, h17⟩ := sub_reaches (simTM tmInit tmStep tmOut) tmOut.tm
      SimK.r3 (fun x => .inr (.inr (.inr x)))
      (fun v => .inr (.inr (.inr v)))
      (fun | .inr (.inr (.inr v)) => v | _ => tmOut.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retOut) (.inl none) hk3Inj (fun _ => rfl) (fun _ => rfl)
      steps_o tmOut.tm.main tmOut.tm.initialState _ _ _ rfl hev_o hstk_o
    have hSMo'_eq : S_Mo' = simStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
        (sng3 tmOut tmOut.tm.k₁ [tmOut.outputAlphabet.symm (out qf)]) := by
      funext k
      let _ := tmOut.tm.kDecidableEq
      cases k with
      | r3 k' =>
        have h1' := hm_o.1 k'
        change (List.map id _) = _ at h1'; rw [List.map_id] at h1'
        by_cases hk : k' = tmOut.tm.k₁
        · subst hk; simp [simStk, sng3, z3, haltList, Function.update, bitEncode] at h1' ⊢; exact h1'
        · simp [simStk, sng3, z3, haltList, Function.update, hk, bitEncode] at h1' ⊢; exact h1'
      | inp => exact hm_o.2 .inp (fun _ h => by cases h)
      | out => exact hm_o.2 .out (fun _ h => by cases h)
      | s1 => exact hm_o.2 .s1 (fun _ h => by cases h)
      | s2 => exact hm_o.2 .s2 (fun _ h => by cases h)
      | s3 => exact hm_o.2 .s3 (fun _ h => by cases h)
      | s4 => exact hm_o.2 .s4 (fun _ h => by cases h)
      | s5 => exact hm_o.2 .s5 (fun _ h => by cases h)
      | s6 => exact hm_o.2 .s6 (fun _ h => by cases h)
      | r1 k' => exact hm_o.2 (.r1 k') (fun _ h => by cases h)
      | r2 k' => exact hm_o.2 (.r2 k') (fun _ h => by cases h)
    rw [hSMo'_eq] at h17
    have h18 : Reaches (simTM tmInit tmStep tmOut)
        ⟨some (.inl .retOut), .inl none,
          simStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
            (sng3 tmOut tmOut.tm.k₁ [tmOut.outputAlphabet.symm (out qf)])⟩
        ⟨none, .inl none,
          simStk tmInit tmStep tmOut [] [out qf] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ 1 := by
      have hru : Function.update (z3 tmOut) tmOut.tm.k₁ [] = z3 tmOut := sng3_nil tmOut tmOut.tm.k₁
      exact reaches_step (by
        simp [simStep_inl, simMainStmt, TM2.stepAux, Function.update, List.head?, List.tail, Option.map, Option.isSome, Option.getD, cond, Bool.cond_true, Bool.cond_false, simStk_inp, simStk_out, simStk_s1, simStk_s2, simStk_s3, simStk_s4, simStk_s5, simStk_s6, simStk_r1, simStk_r2, simStk_r3, simStk_upd_r3, simStk_upd_out, sng3, readSσ, hru]; first | rfl | (apply congrArg some; congr 1; funext k; cases k <;> simp [simStk, Function.update, reduceCtorEq, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> (try rfl) <;> (try (split_ifs with h <;> (try cases h) <;> simp_all [Function.update, SimK.r1.injEq, SimK.r2.injEq, SimK.r3.injEq] <;> try rfl))))
    have ht_i_le : tmInit.time.eval (bitEncode (List.replicate x.length false)).length ≤ tmInit.time.eval (3 * L) :=
      eval_mono_nat tmInit.time (by rw [len_bitEncode_list, List.length_replicate]; omega)
    have ht_o_le : tmOut.time.eval (bitEncode qf).length ≤ tmOut.time.eval (3 * Q) :=
      eval_mono_nat tmOut.time hbf
    rw [hsim]
    change Reaches _ _ ⟨none, (Sum.inl none : Simσ tmInit tmStep tmOut), (haltList (simTM tmInit tmStep tmOut) [out qf]).stk⟩ _
    rw [← hhalt_eq (out qf)]
    have h10' := h10; rw [sng1_nil] at h10'
    have h16' := h16; rw [sng3_nil] at h16'
    have hall := reaches_trans hprefix
      (reaches_trans h5 (reaches_trans h6 (reaches_trans h7 (reaches_trans h8
        (reaches_trans h9 (reaches_trans h10' (reaches_trans h11 (reaches_trans h12
          (reaches_trans h13 (reaches_trans h14' (reaches_trans h15 (reaches_trans h16'
            (reaches_trans h17 h18)))))))))))))
    refine reaches_mono hall ?_
    have hsi : steps_i ≤ tmInit.time.eval (3 * L) := hle_i.trans ht_i_le
    have hso : steps_o ≤ tmOut.time.eval (3 * Q) := hle_o.trans ht_o_le
    simp only [len_bitEncode_list, List.length_reverse, List.length_replicate] at *
    dsimp only [budget]
    omega
  · -- Unequal-length case: failClear clears scratch stacks and outputs [false]
    have hsim : simFn init step out (x, w) = false := by simp [simFn, heq]
    have h5 := reach_cmp_ne tmInit tmStep tmOut x.reverse w.reverse [] [] (.inl none) (by intro h; simp at h; exact heq h.symm)
    rw [hsim]
    change Reaches _ _ ⟨none, (Sum.inl none : Simσ tmInit tmStep tmOut), (haltList (simTM tmInit tmStep tmOut) [false]).stk⟩ _
    rw [← hhalt_eq false]
    refine reaches_mono (reaches_trans hprefix h5) ?_
    simp only [len_bitEncode_list, List.length_reverse, List.length_nil] at *
    dsimp only [budget]
    omega

end SimTM

private lemma isPolyTime_simFn
    {init : List Bool → List Bool} {step : List Bool × Bool → List Bool}
    {out : List Bool → Bool}
    (hInit : IsPolyTime init) (hStep : IsPolyTime step) (hOut : IsPolyTime out)
    (hBound : ∀ (n : ℕ) (v : List Bool), v.length ≤ 2 * n →
      (v.foldl (fun q b => step (q, b)) (init (List.replicate n false))).length ≤ 4 * n + 2) :
    IsPolyTime (simFn init step out) := by
  obtain ⟨tmInit⟩ := hInit
  obtain ⟨tmStep⟩ := hStep
  obtain ⟨tmOut⟩ := hOut
  let Q : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
  let P_total : Polynomial ℕ :=
    tmInit.time.comp (Polynomial.C 3 * Polynomial.X) +
      Polynomial.C 2 * Polynomial.X * (tmStep.time.comp (Polynomial.C 6 * Q + Polynomial.C 2) +
        Polynomial.C 12 * Q + Polynomial.C 10) +
      tmOut.time.comp (Polynomial.C 3 * Q) +
      Polynomial.C 12 * Q + Polynomial.C 30 * Polynomial.X + Polynomial.C 50
  refine ⟨{
    tm := simTM tmInit tmStep tmOut
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := P_total
    outputsFun := fun p => by
      rcases p with ⟨x, w⟩
      have hr := simTM_reaches tmInit tmStep tmOut hBound x w
      have hQ : ∀ m : ℕ, Q.eval m = 4 * m + 2 := fun m => by simp [Q]
      have hpol : P_total.eval (bitEncode (x, w)).length =
          tmInit.time.eval (3 * (bitEncode (x, w)).length) +
            2 * (bitEncode (x, w)).length *
              (tmStep.time.eval (6 * (4 * (bitEncode (x, w)).length + 2) + 2) +
                12 * (4 * (bitEncode (x, w)).length + 2) + 10) +
            tmOut.time.eval (3 * (4 * (bitEncode (x, w)).length + 2)) +
            12 * (4 * (bitEncode (x, w)).length + 2) +
            30 * (bitEncode (x, w)).length + 50 := by
        simp [P_total, Polynomial.eval_comp, hQ]
      have hm1 : (bitEncode (x, w)).map
          (Equiv.refl ((simTM tmInit tmStep tmOut).Γ (simTM tmInit tmStep tmOut).k₀)).symm =
          bitEncode (x, w) := List.map_id _
      have hm2 : (bitEncode (simFn init step out (x, w))).map
          (Equiv.refl ((simTM tmInit tmStep tmOut).Γ (simTM tmInit tmStep tmOut).k₁)).symm =
          [simFn init step out (x, w)] := List.map_id _
      show TM2OutputsInTime (simTM tmInit tmStep tmOut)
        ((bitEncode (x, w)).map (Equiv.refl _).symm)
        (some ((bitEncode (simFn init step out (x, w))).map (Equiv.refl _).symm))
        (P_total.eval (bitEncode (x, w)).length)
      rw [hm1, hm2, hpol]
      exact Classical.choice hr
  }⟩


end PNeNPR2H3R4H1R2H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2.H1 := by
  intro init step out hi hs ho hbound
  refine ⟨PNeNPR2H3R4H1R2H1.simFn init step out,
    PNeNPR2H3R4H1R2H1.isPolyTime_simFn hi hs ho hbound, ?_⟩
  intro x w _
  simp [PNeNPR2H3R4H1R2H1.simFn]
