import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3

-- Step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3
-- Credit: @open-math-agents

open Computability Turing ComplexityTheory StateTransition
open BitstringEncoding

namespace PNeNPR2H3R4H1R3H1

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
    · subst hk; simp [hm.1 k₁]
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

private lemma len_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp only [List.length_singleton]
    omega

private lemma len_bitEncode_pair_ll (a b : List Bool) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = 6 * a.length + 1 + 3 * b.length
  rw [List.length_append, length_delimit, len_bitEncode_list, len_bitEncode_list]
  omega

private lemma len_bitEncode_pack_in (T P x y : List Bool) :
    (bitEncode (((T, P), x), y)).length =
      24 * T.length + 12 * P.length + 6 * x.length + 3 * y.length + 7 := by
  change (delimit (bitEncode ((T, P), x)) ++ bitEncode y).length = _
  rw [List.length_append, length_delimit]
  change 2 * ((delimit (bitEncode (T, P)) ++ bitEncode x).length) + 1 + (bitEncode y).length = _
  rw [List.length_append, length_delimit, len_bitEncode_pair_ll, len_bitEncode_list, len_bitEncode_list]
  omega

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-! ### Section 3: The `pack` function and its polynomial-time TM2 -/

private def packFn (inp : ((List Bool × List Bool) × List Bool) × List Bool) :
    (List Bool × List Bool) × List Bool :=
  let T := inp.1.1.1
  let P := inp.1.1.2
  let x := inp.1.2
  let y := inp.2
  ((T ++ T, P.flatMap (fun _ => P)), delimit x ++ y)

private inductive PackK
  | inp | out | sT | sP | sP2 | sX | sY | sTmp | sOut1 | sOut2
  deriving DecidableEq

private instance : Fintype PackK :=
  let e : PackK ≃ Fin 10 := {
    toFun
      | .inp => 0 | .out => 1 | .sT => 2 | .sP => 3 | .sP2 => 4
      | .sX => 5 | .sY => 6 | .sTmp => 7 | .sOut1 => 8 | .sOut2 => 9
    invFun i := match i.val with
      | 0 => .inp | 1 => .out | 2 => .sT | 3 => .sP | 4 => .sP2
      | 5 => .sX | 6 => .sY | 7 => .sTmp | 8 => .sOut1 | _ => .sOut2
    left_inv := fun k => by cases k <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl
  }
  Fintype.ofEquiv _ e.symm

private inductive PackΛ
  | uTop | revTop | uMid | revMid | uT | decT
  | decP | decX | decY
  | revY | emitY | revX | emitX | emitXDel
  | revP | dupOuter | dupInner | dupRestore
  | revT | emitT1 | emitT2 | revT2 | emitT2b
  | delTP | encTP
  | fail
  deriving DecidableEq

private instance : Fintype PackΛ :=
  let e : PackΛ ≃ Fin 26 := {
    toFun
      | .uTop => 0 | .revTop => 1 | .uMid => 2 | .revMid => 3 | .uT => 4 | .decT => 5
      | .decP => 6 | .decX => 7 | .decY => 8
      | .revY => 9 | .emitY => 10 | .revX => 11 | .emitX => 12 | .emitXDel => 13
      | .revP => 14 | .dupOuter => 15 | .dupInner => 16 | .dupRestore => 17
      | .revT => 18 | .emitT1 => 19 | .emitT2 => 20 | .revT2 => 21 | .emitT2b => 22
      | .delTP => 23 | .encTP => 24 | .fail => 25
    invFun i := match i.val with
      | 0 => .uTop | 1 => .revTop | 2 => .uMid | 3 => .revMid | 4 => .uT | 5 => .decT
      | 6 => .decP | 7 => .decX | 8 => .decY
      | 9 => .revY | 10 => .emitY | 11 => .revX | 12 => .emitX | 13 => .emitXDel
      | 14 => .revP | 15 => .dupOuter | 16 => .dupInner | 17 => .dupRestore
      | 18 => .revT | 19 => .emitT1 | 20 => .emitT2 | 21 => .revT2 | 22 => .emitT2b
      | 23 => .delTP | 24 => .encTP | _ => .fail
    left_inv := fun l => by cases l <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl
  }
  Fintype.ofEquiv _ e.symm

-- Let's make PackTM super clean: only parse bitEncode (((T,P),x),y) directly into:
-- sT := T.reverse, sP := P.reverse, sX := x.reverse, sY := y.reverse
-- Then emit bitEncode ((T ++ T, P.flatMap (fun _ => P)), delimit x ++ y) directly onto .out!
-- Because we push from the RIGHT end of bitEncode:
--   1. bitEncode y (from sY = y.reverse: pop b, push false, b, true)
--   2. bitEncode (delimit x) (push [true, false, false] first, then from sX = x.reverse:
--        pop b, push false, b, true, false, true, true)
--      Wait: delimit x = x.flatMap (fun b => [true, b]) ++ [false]
--      So bitEncode (delimit x) = x.flatMap (fun b => [true, true, false, true, b, false]) ++ [true, false, false]
--      From right to left: first push [true, false, false], then for each b in x.reverse:
--      push false, b, true, false, true, true!
--   3. bitEncode (P.flatMap (fun _ => P))
--      Push bitEncode (P.flatMap (fun _ => P))!
--      Wait: to emit bitEncode (T ++ T, P.flatMap (fun _ => P)) inside delimit (...):
--      We can first build `bitEncode (T ++ T, P.flatMap (fun _ => P))` in REVERSE on `sOut1`
--      (i.e. `sOut1` holds `(bitEncode (T ++ T, P.flatMap (fun _ => P))).reverse`!).
--      WAIT: Pushing from left to right onto `sOut1` builds it in reverse!
--      Then popping from `sOut1` and pushing `b, true` onto `.out` prepends `delimit (bitEncode (T ++ T, P.flatMap (fun _ => P)))`!
--      Even simpler: push `false` onto `.out` BEFORE popping `sOut1`!
--      Then `.out` has `delimit (bitEncode (T ++ T, P.flatMap (fun _ => P))) ++ bitEncode (delimit x ++ y)`
--      = `bitEncode ((T ++ T, P.flatMap (fun _ => P)), delimit x ++ y)`!
--   WAIT: that avoids ANY extra reversal for the outer `delimit`!

private def packStmt (l : PackΛ) : TM2.Stmt (fun _ : PackK => Bool) PackΛ (Option Bool) :=
  match l with
  -- Un-delimit outer block bitEncode ((T, P), x) from .inp into .sTmp (reversed)
  | .uTop =>
    .pop .inp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop .inp (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push .sTmp (fun v => v.getD false) (.goto (fun _ => .uTop)))
              (.goto (fun _ => .fail))))
          (.goto (fun _ => .revTop)))
        (.goto (fun _ => .fail)))
  -- Reverse .sTmp into .sOut1 (forward order of bitEncode ((T, P), x))
  | .revTop =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sOut1 (fun v => v.getD false) (.goto (fun _ => .revTop)))
        (.goto (fun _ => .uMid)))
  -- Un-delimit bitEncode (T, P) from .sOut1 into .sTmp (reversed), leaving bitEncode x on .sOut1
  | .uMid =>
    .pop .sOut1 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop .sOut1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push .sTmp (fun v => v.getD false) (.goto (fun _ => .uMid)))
              (.goto (fun _ => .fail))))
          (.goto (fun _ => .revMid)))
        (.goto (fun _ => .fail)))
  -- Reverse .sTmp into .sOut2 (forward order of bitEncode (T, P))
  | .revMid =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sOut2 (fun v => v.getD false) (.goto (fun _ => .revMid)))
        (.goto (fun _ => .uT)))
  -- Un-delimit bitEncode T from .sOut2 into .sTmp (reversed), leaving bitEncode P on .sOut2
  | .uT =>
    .pop .sOut2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop .sOut2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push .sTmp (fun v => v.getD false) (.goto (fun _ => .uT)))
              (.goto (fun _ => .fail))))
          (.goto (fun _ => .decT)))
        (.goto (fun _ => .fail)))
  -- Decode reversed bitEncode T from .sTmp into .sT (forward order of T!)
  -- In reverse, each bitEncode b = [true, b, false] appears as [false, b, true]
  | .decT =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop .sTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push .sT (fun v => v.getD false)
              (.pop .sTmp (fun _ _ => none) (.goto (fun _ => .decT))))
            (.goto (fun _ => .fail))))
        (.goto (fun _ => .decP)))
  -- Decode bitEncode P from .sOut2 into .sP (reversed order of P)
  | .decP =>
    .pop .sOut2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop .sOut2 (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push .sP (fun v => v.getD false)
              (.pop .sOut2 (fun _ _ => none) (.goto (fun _ => .decP))))
            (.goto (fun _ => .fail))))
        (.goto (fun _ => .decX)))
  -- Decode bitEncode x from .sOut1 into .sX (reversed order of x)
  | .decX =>
    .pop .sOut1 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop .sOut1 (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push .sX (fun v => v.getD false)
              (.pop .sOut1 (fun _ _ => none) (.goto (fun _ => .decX))))
            (.goto (fun _ => .fail))))
        (.goto (fun _ => .decY)))
  -- Decode bitEncode y from .inp into .sY (reversed order of y)
  | .decY =>
    .pop .inp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop .inp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push .sY (fun v => v.getD false)
              (.pop .inp (fun _ _ => none) (.goto (fun _ => .decY))))
            (.goto (fun _ => .fail))))
        (.goto (fun _ => .emitY)))
  -- State here:
  --   .inp = [], .out = [], .sT = T, .sP = P.reverse, .sP2 = [],
  --   .sX = x.reverse, .sY = y.reverse, .sTmp = [], .sOut1 = [], .sOut2 = []
  -- Step A: emit bitEncode y onto .out by popping .sY (y.reverse)
  | .emitY =>
    .pop .sY (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .out (fun _ => false)
          (.push .out (fun v => v.getD false)
            (.push .out (fun _ => true) (.goto (fun _ => .emitY)))))
        (.push .out (fun _ => false)
          (.push .out (fun _ => false)
            (.push .out (fun _ => true) (.goto (fun _ => .emitX))))))
  -- Step B: emit bitEncode (delimit x) onto .out (terminator [true, false, false] already pushed!)
  | .emitX =>
    .pop .sX (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .out (fun _ => false)
          (.push .out (fun v => v.getD false)
            (.push .out (fun _ => true)
              (.push .out (fun _ => false)
                (.push .out (fun _ => true)
                  (.push .out (fun _ => true) (.goto (fun _ => .emitX))))))))
        (.goto (fun _ => .revP)))
  -- Unused labels (kept simple)
  | .revY => .goto (fun _ => .emitY)
  | .revX => .goto (fun _ => .emitX)
  | .emitXDel => .goto (fun _ => .revP)
  -- Step C: reverse .sP (= P.reverse) into .sP2 (= P)
  -- Wait: we want .sOut1 to hold (bitEncode (T ++ T, P.flatMap (fun _ => P))).reverse!
  -- Pushing left-to-right onto .sOut1 gives reverse order!
  -- So FIRST push delimit (bitEncode (T ++ T)), THEN push bitEncode (P.flatMap (fun _ => P))!
  | .revP =>
    .pop .sP (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sP2 (fun v => v.getD false) (.goto (fun _ => .revP)))
        (.goto (fun _ => .emitT1)))
  -- Emit delimit (bitEncode (T ++ T)) onto .sOut1 (left-to-right, so .sOut1 holds it reversed!)
  -- Each bit b of T contributes [true, true, false, true, b, false] to delimit (bitEncode T)
  -- As we pop .sT (= T), save to .sTmp so we can do T a second time!
  | .emitT1 =>
    .pop .sT (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sTmp (fun v => v.getD false)
          (.push .sOut1 (fun _ => true)
            (.push .sOut1 (fun _ => true)
              (.push .sOut1 (fun _ => true)
                (.push .sOut1 (fun v => v.getD false)
                  (.push .sOut1 (fun _ => true)
                    (.push .sOut1 (fun _ => false) (.goto (fun _ => .emitT1)))))))))
        (.goto (fun _ => .revT)))
  -- Reverse .sTmp (= T.reverse) back into .sT (= T)
  | .revT =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sT (fun v => v.getD false) (.goto (fun _ => .revT)))
        (.goto (fun _ => .emitT2)))
  -- Emit second copy of T onto .sOut1, then terminate delimit with `false`
  | .emitT2 =>
    .pop .sT (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sOut1 (fun _ => true)
          (.push .sOut1 (fun _ => true)
            (.push .sOut1 (fun _ => true)
              (.push .sOut1 (fun v => v.getD false)
                (.push .sOut1 (fun _ => true)
                  (.push .sOut1 (fun _ => false) (.goto (fun _ => .emitT2))))))))
        (.push .sOut1 (fun _ => false) (.goto (fun _ => .dupOuter))))
  | .revT2 => .goto (fun _ => .dupOuter)
  | .emitT2b => .goto (fun _ => .dupOuter)
  | .delTP => .goto (fun _ => .dupOuter)
  -- Step D: emit bitEncode (P.flatMap (fun _ => P)) onto .sOut1 (left-to-right)!
  -- We have .sP2 = P (wait: each bit of P in the inner loop is emitted from .sP2!)
  -- Use .sOut2 as the outer counter (copy of P), .sP2 as the inner P, .sTmp to restore .sP2.
  -- First copy .sP2 (= P) to .sP (= P.reverse) so we have a separate outer counter!
  -- Wait: simpler! Just make .revP copy each bit of .sP (= P.reverse) to BOTH .sP2 AND .sOut2?
  -- No, we can do `dupOuter` popping from .sP2 (= P) and pushing to .sP?
  -- Even simpler: let's just have `dupOuter` count `P.length` using `sOut2`?
  -- In `revP` we didn't populate `sOut2`. Let's use `emitT2b` to copy `sP2` to `sOut2`?
  -- Actually `dupOuter` runs with `sOut2 = P` (no, just `sOut2` as counter):
  -- Let's make `revT2` copy `sP2` -> `sOut2`? No, we just pop `sP2` -> `sTmp` -> push to `sP2` and `sOut2`!
  | .dupOuter =>
    -- Here .sP2 = P, .sP = [], .sTmp = [], .sOut2 = []
    -- Actually, we can just keep a copy in .sP!
    -- Wait: let's use .sP as the outer loop counter!
    -- At `dupOuter`: if .sP is nonempty, pop one bit from .sP, emit .sP2 (saving to .sTmp), restore .sP2!
    -- To avoid touching `revP`, just jump `emitT2 -> delTP`, where `delTP` copies `sP2 -> sTmp`,
    -- and `revT2` copies `sTmp -> sP2 & sP`!
    .pop .sP (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.goto (fun _ => .dupInner))
        (.push .out (fun _ => false) (.goto (fun _ => .encTP))))
  | .dupInner =>
    .pop .sP2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sTmp (fun v => v.getD false)
          (.push .sOut1 (fun _ => true)
            (.push .sOut1 (fun v => v.getD false)
              (.push .sOut1 (fun _ => false) (.goto (fun _ => .dupInner))))))
        (.goto (fun _ => .dupRestore)))
  | .dupRestore =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sP2 (fun v => v.getD false) (.goto (fun _ => .dupRestore)))
        (.goto (fun _ => .dupOuter)))
  -- Step E: pop .sOut1 (which is (bitEncode (T++T, P.flatMap (fun _ => P))).reverse)
  -- and push b, true onto .out (terminator false already pushed by dupOuter!)
  | .encTP =>
    .pop .sOut1 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .out (fun v => v.getD false)
          (.push .out (fun _ => true) (.goto (fun _ => .encTP))))
        (.goto (fun _ => .fail)))
  -- Clean halt on .fail: clear all scratch stacks? For valid inputs we never hit .fail except
  -- wait: encTP jumps to .fail when .sOut1 is empty! Let's make encTP clear .sP2 and halt!
  | .fail =>
    .pop .sP2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.goto (fun _ => .fail))
        (.load (fun _ => none) .halt))

-- Fix: make emitT2 jump to .delTP, delTP copy sP2->sTmp, revT2 copy sTmp->sP2 & sP -> dupOuter!
private def packStmt' (l : PackΛ) : TM2.Stmt (fun _ : PackK => Bool) PackΛ (Option Bool) :=
  match l with
  | .emitT2 =>
    .pop .sT (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sOut1 (fun _ => true)
          (.push .sOut1 (fun _ => true)
            (.push .sOut1 (fun _ => true)
              (.push .sOut1 (fun v => v.getD false)
                (.push .sOut1 (fun _ => true)
                  (.push .sOut1 (fun _ => false) (.goto (fun _ => .emitT2))))))))
        (.push .sOut1 (fun _ => false) (.goto (fun _ => .delTP))))
  | .delTP =>
    .pop .sP2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sTmp (fun v => v.getD false) (.goto (fun _ => .delTP)))
        (.goto (fun _ => .revT2)))
  | .revT2 =>
    .pop .sTmp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push .sP2 (fun v => v.getD false)
          (.push .sP (fun _ => false) (.goto (fun _ => .revT2))))
        (.goto (fun _ => .dupOuter)))
  | l => packStmt l

private def packTM : FinTM2 where
  K := PackK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := PackΛ
  main := .uTop
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  kFin := inferInstance
  kDecidableEq := inferInstance
  ΛFin := inferInstance
  σFin := inferInstance
  m := packStmt'

private def pStk (inp out sT sP sP2 sX sY sTmp sOut1 sOut2 : List Bool) : PackK → List Bool
  | .inp => inp | .out => out | .sT => sT | .sP => sP | .sP2 => sP2
  | .sX => sX | .sY => sY | .sTmp => sTmp | .sOut1 => sOut1 | .sOut2 => sOut2

private lemma pack_step_eq (l : PackΛ) (v : Option Bool) (S : PackK → List Bool) :
    packTM.step ⟨some l, v, S⟩ = some (TM2.stepAux (packStmt' l) v S) := rfl

private lemma pStk_ext {f g : PackK → List Bool}
    (h0 : f .inp = g .inp) (h1 : f .out = g .out) (h2 : f .sT = g .sT)
    (h3 : f .sP = g .sP) (h4 : f .sP2 = g .sP2) (h5 : f .sX = g .sX)
    (h6 : f .sY = g .sY) (h7 : f .sTmp = g .sTmp) (h8 : f .sOut1 = g .sOut1)
    (h9 : f .sOut2 = g .sOut2) : f = g := by
  funext k; cases k <;> assumption



private lemma reach_uTop (l rest acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .uTop, v, pStk (delimit l ++ rest) [] [] [] [] [] [] acc [] []⟩
      ⟨some .revTop, some false, pStk rest [] [] [] [] [] [] (l.reverse ++ acc) [] []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_revTop (inp l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .revTop, v, pStk inp [] [] [] [] [] [] l acc []⟩
      ⟨some .uMid, none, pStk inp [] [] [] [] [] [] [] (l.reverse ++ acc) []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma bitEncode_append (p q : List Bool) :
    bitEncode (p ++ q) = bitEncode p ++ bitEncode q := by
  induction p with
  | nil => rfl
  | cons a u ih =>
    change delimit [a] ++ bitEncode (u ++ q) = (delimit [a] ++ bitEncode u) ++ bitEncode q
    rw [ih, List.append_assoc]

private lemma bitEncode_delimit_eq (l : List Bool) :
    bitEncode (delimit l) = bitEncode (l.flatMap fun c => [true, c]) ++ [true, false, false] := by
  have hd : delimit l = (l.flatMap fun c => [true, c]) ++ [false] := by
    induction l with
    | nil => rfl
    | cons a u ih => simp [delimit, ih, List.flatMap_cons]
  rw [hd, bitEncode_append]; rfl

private lemma reach_uMid (inp l rest acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .uMid, v, pStk inp [] [] [] [] [] [] acc (delimit l ++ rest) []⟩
      ⟨some .revMid, some false, pStk inp [] [] [] [] [] [] (l.reverse ++ acc) rest []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_revMid (inp sOut1 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .revMid, v, pStk inp [] [] [] [] [] [] l sOut1 acc⟩
      ⟨some .uT, none, pStk inp [] [] [] [] [] [] [] sOut1 (l.reverse ++ acc)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_uT (inp sOut1 l rest acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .uT, v, pStk inp [] [] [] [] [] [] acc sOut1 (delimit l ++ rest)⟩
      ⟨some .decT, some false, pStk inp [] [] [] [] [] [] (l.reverse ++ acc) sOut1 rest⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_decT (inp sOut1 sOut2 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .decT, v, pStk inp [] acc [] [] [] [] (bitEncode l).reverse sOut1 sOut2⟩
      ⟨some .decP, none, pStk inp [] (l ++ acc) [] [] [] [] [] sOut1 sOut2⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | append_singleton t b ih =>
    have hrev : (bitEncode (t ++ [b])).reverse = false :: b :: true :: (bitEncode t).reverse := by
      rw [bitEncode_append, List.reverse_append]; rfl
    rw [hrev, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) none)) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_decP (inp sT sOut1 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .decP, v, pStk inp [] sT acc [] [] [] [] sOut1 (bitEncode l)⟩
      ⟨some .decX, none, pStk inp [] sT (l.reverse ++ acc) [] [] [] [] sOut1 []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) none)) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_decX (inp sT sP l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .decX, v, pStk inp [] sT sP [] acc [] [] (bitEncode l) []⟩
      ⟨some .decY, none, pStk inp [] sT sP [] (l.reverse ++ acc) [] [] [] []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) none)) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_decY (sT sP sX l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .decY, v, pStk (bitEncode l) [] sT sP [] sX acc [] [] []⟩
      ⟨some .emitY, none, pStk [] [] sT sP [] sX (l.reverse ++ acc) [] [] []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) none)) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_emitY (sT sP sX l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .emitY, v, pStk [] acc sT sP [] sX l.reverse [] [] []⟩
      ⟨some .emitX, none, pStk [] ([true, false, false] ++ bitEncode l ++ acc) sT sP [] sX [] [] [] []⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, bitEncode_append]
    have hbe_b : bitEncode [b] = [true, b, false] := rfl
    rw [hbe_b]
    have hassoc : [true, false, false] ++ (bitEncode t ++ [true, b, false]) ++ acc =
        [true, false, false] ++ bitEncode t ++ (true :: b :: false :: acc) := by
      simp [List.append_assoc]
    rw [hassoc]
    refine reaches_mono (reaches_step_trans ?_ (ih (true :: b :: false :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_emitX (sT sP l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .emitX, v, pStk [] acc sT sP [] l.reverse [] [] [] []⟩
      ⟨some .revP, none, pStk [] (bitEncode (l.flatMap fun c => [true, c]) ++ acc) sT sP [] [] [] [] [] []⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_append,
        bitEncode_append]
    have hsingle : bitEncode ([b].flatMap fun c => [true, c]) = [true, true, false, true, b, false] := rfl
    rw [hsingle, List.append_assoc]
    refine reaches_mono
      (reaches_step_trans ?_ (ih (true :: true :: false :: true :: b :: false :: acc) (some b)))
      (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_revP (out sT l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .revP, v, pStk [] out sT l acc [] [] [] [] []⟩
      ⟨some .emitT1, none, pStk [] out sT [] (l.reverse ++ acc) [] [] [] [] []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_emitT1 (out sP2 l tmp acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .emitT1, v, pStk [] out l [] sP2 [] [] tmp acc []⟩
      ⟨some .revT, none, pStk [] out [] [] sP2 [] [] (l.reverse ++ tmp)
        (((bitEncode l).flatMap fun c => [true, c]).reverse ++ acc) []⟩
      (l.length + 1) := by
  induction l generalizing tmp acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hbe : bitEncode (b :: t) = [true, b, false] ++ bitEncode t := rfl
    rw [hbe, List.flatMap_append, List.reverse_append, List.append_assoc]
    have hsingle : ([true, b, false].flatMap fun c => [true, c]).reverse = [false, true, b, true, true, true] := rfl
    rw [hsingle]
    refine reaches_mono
      (reaches_step_trans ?_ (ih (b :: tmp) (false :: true :: b :: true :: true :: true :: acc) (some b)))
      (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_revT (out sP2 sOut1 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .revT, v, pStk [] out acc [] sP2 [] [] l sOut1 []⟩
      ⟨some .emitT2, none, pStk [] out (l.reverse ++ acc) [] sP2 [] [] [] sOut1 []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_emitT2 (out sP2 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .emitT2, v, pStk [] out l [] sP2 [] [] [] acc []⟩
      ⟨some .delTP, none, pStk [] out [] [] sP2 [] [] []
        (false :: ((bitEncode l).flatMap fun c => [true, c]).reverse ++ acc) []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    have hbe : bitEncode (b :: t) = [true, b, false] ++ bitEncode t := rfl
    rw [hbe, List.flatMap_append, List.reverse_append]
    have hsingle : ([true, b, false].flatMap fun c => [true, c]).reverse = [false, true, b, true, true, true] := rfl
    rw [hsingle]
    have hassoc : false :: (((bitEncode t).flatMap fun c => [true, c]).reverse ++
        [false, true, b, true, true, true]) ++ acc =
        false :: ((bitEncode t).flatMap fun c => [true, c]).reverse ++
          (false :: true :: b :: true :: true :: true :: acc) := by
      simp [List.append_assoc]
    rw [hassoc]
    refine reaches_mono
      (reaches_step_trans ?_ (ih (false :: true :: b :: true :: true :: true :: acc) (some b)))
      (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_delTP (out sOut1 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .delTP, v, pStk [] out [] [] l [] [] acc sOut1 []⟩
      ⟨some .revT2, none, pStk [] out [] [] [] [] [] (l.reverse ++ acc) sOut1 []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_revT2 (out sOut1 l acc cnt : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .revT2, v, pStk [] out [] cnt acc [] [] l sOut1 []⟩
      ⟨some .dupOuter, none, pStk [] out [] (List.replicate l.length false ++ cnt) (l.reverse ++ acc) [] [] [] sOut1 []⟩
      (l.length + 1) := by
  induction l generalizing acc cnt v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hrep : List.replicate (b :: t).length false ++ cnt =
        List.replicate t.length false ++ (false :: cnt) := by
      simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (false :: cnt) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_dupInner (out cnt l tmp acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .dupInner, v, pStk [] out [] cnt l [] [] tmp acc []⟩
      ⟨some .dupRestore, none, pStk [] out [] cnt [] [] [] (l.reverse ++ tmp)
        ((bitEncode l).reverse ++ acc) []⟩
      (l.length + 1) := by
  induction l generalizing tmp acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hbe : (bitEncode (b :: t)).reverse = (bitEncode t).reverse ++ [false, b, true] := by
      change (delimit [b] ++ bitEncode t).reverse = _
      rw [List.reverse_append]; rfl
    rw [hbe, List.append_assoc]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: tmp) (false :: b :: true :: acc) (some b)))
      (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_dupRestore (out cnt sOut1 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .dupRestore, v, pStk [] out [] cnt acc [] [] l sOut1 []⟩
      ⟨some .dupOuter, none, pStk [] out [] cnt (l.reverse ++ acc) [] [] [] sOut1 []⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_dupOuter (out P : List Bool) (k : ℕ) (acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .dupOuter, v, pStk [] out [] (List.replicate k false) P [] [] [] acc []⟩
      ⟨some .encTP, none, pStk [] (false :: out) [] [] P [] [] []
        (((List.replicate k false).flatMap (fun _ => bitEncode P)).reverse ++ acc) []⟩
      (k * (2 * P.length + 3) + 1) := by
  induction k generalizing acc v with
  | zero =>
    simp only [List.replicate_zero, List.flatMap_nil, List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.zero_add]
    exact reaches_step (by
      rw [pack_step_eq]
      simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map,
        Option.isSome, Option.getD, cond, Bool.cond_false]
      apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])
  | succ k ih =>
    have hstep1 : Reaches packTM
        ⟨some .dupOuter, v, pStk [] out [] (List.replicate (k + 1) false) P [] [] [] acc []⟩
        ⟨some .dupInner, some false, pStk [] out [] (List.replicate k false) P [] [] [] acc []⟩ 1 := by
      rw [List.replicate_succ]; exact reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
    have hstep2 := reach_dupInner out (List.replicate k false) P [] acc (some false)
    rw [List.append_nil] at hstep2
    have hstep3 := reach_dupRestore out (List.replicate k false) ((bitEncode P).reverse ++ acc) P.reverse [] none
    rw [List.reverse_reverse, List.append_nil] at hstep3
    have hstep4 := ih ((bitEncode P).reverse ++ acc) none
    have hflat : ((List.replicate (k + 1) false).flatMap (fun _ => bitEncode P)).reverse ++ acc =
        ((List.replicate k false).flatMap (fun _ => bitEncode P)).reverse ++ ((bitEncode P).reverse ++ acc) := by
      rw [List.replicate_succ, List.flatMap_cons, List.reverse_append, List.append_assoc]
    rw [hflat]
    refine reaches_mono (reaches_trans hstep1 (reaches_trans hstep2 (reaches_trans hstep3 hstep4))) ?_
    simp only [List.length_reverse]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma reach_encTP (sP2 l acc : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .encTP, v, pStk [] acc [] [] sP2 [] [] [] l.reverse []⟩
      ⟨some .fail, none, pStk [] (l.flatMap (fun c => [true, c]) ++ acc) [] [] sP2 [] [] [] [] []⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    refine reaches_mono (reaches_step_trans ?_ (ih (true :: b :: acc) (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma reach_fail (out l : List Bool) (v : Option Bool) :
    Reaches packTM
      ⟨some .fail, v, pStk [] out [] [] l [] [] [] [] []⟩
      ⟨none, none, pStk [] out [] [] [] [] [] [] [] []⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => refine reaches_step (by (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update]))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (some b))) (by simp; try omega)
    (rw [pack_step_eq] <;> simp only [packStmt', packStmt, TM2.stepAux, pStk, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, reduceCtorEq, dite_true, dite_false, ite_true, ite_false] <;> (first | rfl | (apply congrArg some; congr 1; apply pStk_ext <;> simp [pStk, Function.update])))

private lemma flatMap_const_eq (l P : List Bool) :
    l.flatMap (fun _ => bitEncode P) = bitEncode (l.flatMap fun _ => P) := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [List.flatMap_cons, bitEncode_append, ih]

private lemma flatMap_const_replicate (l P : List Bool) :
    l.flatMap (fun _ => P) = (List.replicate l.length false).flatMap (fun _ => P) := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [List.replicate_succ, List.flatMap_cons, ih]

private lemma isPolyTime_packFn : IsPolyTime packFn := by
  refine ⟨{
    tm := packTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 10 * Polynomial.X * Polynomial.X + Polynomial.C 50 * Polynomial.X + Polynomial.C 50
    outputsFun := fun inp => by
      rcases inp with ⟨⟨⟨T, P⟩, x⟩, y⟩
      have hlen : (bitEncode (((T, P), x), y)).length =
          24 * T.length + 12 * P.length + 6 * x.length + 3 * y.length + 7 :=
        len_bitEncode_pack_in T P x y
      set L := (bitEncode (((T, P), x), y)).length
      have h1 := reach_uTop (bitEncode ((T, P), x)) (bitEncode y) [] none
      -- Step 1..9: parse input
      have h_parse1 : Reaches packTM
          ⟨some .uTop, none, pStk (bitEncode (((T, P), x), y)) [] [] [] [] [] [] [] [] []⟩
          ⟨some .revTop, some false, pStk (bitEncode y) [] [] [] [] [] [] (bitEncode ((T, P), x)).reverse [] []⟩
          ((bitEncode ((T, P), x)).length + 1) := by
        rw [List.append_nil] at h1
        exact h1
      have h2 := reach_revTop (bitEncode y) (bitEncode ((T, P), x)).reverse [] (some false)
      rw [List.reverse_reverse, List.append_nil] at h2
      have h3 := reach_uMid (bitEncode y) (bitEncode (T, P)) (bitEncode x) [] none
      rw [List.append_nil] at h3
      have h4 := reach_revMid (bitEncode y) (bitEncode x) (bitEncode (T, P)).reverse [] (some false)
      rw [List.reverse_reverse, List.append_nil] at h4
      have h5 := reach_uT (bitEncode y) (bitEncode x) (bitEncode T) (bitEncode P) [] none
      rw [List.append_nil] at h5
      have h6 := reach_decT (bitEncode y) (bitEncode x) (bitEncode P) T [] (some false)
      rw [List.append_nil] at h6
      have h7 := reach_decP (bitEncode y) T (bitEncode x) P [] none
      rw [List.append_nil] at h7
      have h8 := reach_decX (bitEncode y) T P.reverse x [] none
      rw [List.append_nil] at h8
      have h9 := reach_decY T P.reverse x.reverse y [] none
      rw [List.append_nil] at h9
      have h10 := reach_emitY T P.reverse x.reverse y [] none
      rw [List.append_nil] at h10
      have h11 := reach_emitX T P.reverse x ([true, false, false] ++ bitEncode y) none
      have hout_z : bitEncode (x.flatMap fun c => [true, c]) ++ ([true, false, false] ++ bitEncode y) =
          bitEncode (delimit x ++ y) := by
        rw [← List.append_assoc, ← bitEncode_delimit_eq, ← bitEncode_append]
      rw [hout_z] at h11
      have h12 := reach_revP (bitEncode (delimit x ++ y)) T P.reverse [] none
      rw [List.reverse_reverse, List.append_nil] at h12
      have h13 := reach_emitT1 (bitEncode (delimit x ++ y)) P T [] [] none
      rw [List.append_nil, List.append_nil] at h13
      have h14 := reach_revT (bitEncode (delimit x ++ y)) P
        ((bitEncode T).flatMap fun c => [true, c]).reverse T.reverse [] none
      rw [List.reverse_reverse, List.append_nil] at h14
      have h15 := reach_emitT2 (bitEncode (delimit x ++ y)) P T
        ((bitEncode T).flatMap fun c => [true, c]).reverse none
      have hTT : false :: ((bitEncode T).flatMap fun c => [true, c]).reverse ++
          ((bitEncode T).flatMap fun c => [true, c]).reverse =
          (delimit (bitEncode (T ++ T))).reverse := by
        have hd1 : ∀ l : List Bool, delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
          intro l; induction l with
          | nil => rfl
          | cons a u ih => simp [delimit, ih, List.flatMap_cons]
        rw [hd1 (bitEncode (T ++ T)), bitEncode_append, List.flatMap_append,
            List.reverse_append, List.reverse_append]
        simp [List.append_assoc]
      rw [hTT] at h15
      have h16 := reach_delTP (bitEncode (delimit x ++ y)) (delimit (bitEncode (T ++ T))).reverse P [] none
      rw [List.append_nil] at h16
      have h17 := reach_revT2 (bitEncode (delimit x ++ y)) (delimit (bitEncode (T ++ T))).reverse P.reverse [] [] none
      rw [List.reverse_reverse, List.append_nil, List.append_nil, List.length_reverse] at h17
      have h18 := reach_dupOuter (bitEncode (delimit x ++ y)) P P.length (delimit (bitEncode (T ++ T))).reverse none
      have hTP : ((List.replicate P.length false).flatMap fun _ => bitEncode P).reverse ++
          (delimit (bitEncode (T ++ T))).reverse =
          (bitEncode (T ++ T, P.flatMap fun _ => P)).reverse := by
        rw [flatMap_const_eq, ← flatMap_const_replicate, ← List.reverse_append]
        rfl
      rw [hTP] at h18
      have h19 := reach_encTP P (bitEncode (T ++ T, P.flatMap fun _ => P))
        (false :: bitEncode (delimit x ++ y)) none
      have hOutEq : (bitEncode (T ++ T, P.flatMap fun _ => P)).flatMap (fun c => [true, c]) ++
          (false :: bitEncode (delimit x ++ y)) = bitEncode (packFn (((T, P), x), y)) := by
        have hd1 : ∀ l : List Bool, delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
          intro l; induction l with
          | nil => rfl
          | cons a u ih => simp [delimit, ih, List.flatMap_cons]
        show _ = delimit (bitEncode (T ++ T, P.flatMap fun _ => P)) ++ bitEncode (delimit x ++ y)
        rw [hd1 (bitEncode (T ++ T, P.flatMap fun _ => P)), List.append_assoc]; rfl
      rw [hOutEq] at h19
      have h20 := reach_fail (bitEncode (packFn (((T, P), x), y))) P none
      have hhalt : pStk [] (bitEncode (packFn (((T, P), x), y))) [] [] [] [] [] [] [] [] =
          (haltList packTM (bitEncode (packFn (((T, P), x), y)))).stk := by
        funext k; cases k <;> simp [pStk, haltList, Function.update, packTM] <;> rfl
      rw [hhalt] at h20
      have hall := reaches_trans h_parse1 (reaches_trans h2 (reaches_trans h3 (reaches_trans h4
        (reaches_trans h5 (reaches_trans h6 (reaches_trans h7 (reaches_trans h8
          (reaches_trans h9 (reaches_trans h10 (reaches_trans h11 (reaches_trans h12
            (reaches_trans h13 (reaches_trans h14 (reaches_trans h15 (reaches_trans h16
              (reaches_trans h17 (reaches_trans h18 (reaches_trans h19 h20))))))))))))))))))
      have hbound : Reaches packTM
          ⟨some .uTop, none, pStk (bitEncode (((T, P), x), y)) [] [] [] [] [] [] [] [] []⟩
          ⟨none, none, (haltList packTM (bitEncode (packFn (((T, P), x), y)))).stk⟩
          (10 * L * L + 50 * L + 50) := by
        refine reaches_mono hall ?_
        have hl_be : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := len_bitEncode_list
        have hl_tp : (bitEncode (T, P)).length = 6 * T.length + 1 + 3 * P.length := len_bitEncode_pair_ll T P
        have hl_tpx : (bitEncode ((T, P), x)).length = 12 * T.length + 6 * P.length + 3 * x.length + 3 := by
          change (delimit (bitEncode (T, P)) ++ bitEncode x).length = _
          rw [List.length_append, length_delimit, hl_tp, hl_be]; omega
        have hl_out : (bitEncode (T ++ T, P.flatMap fun _ => P)).length =
            12 * T.length + 3 * (P.length * P.length) + 1 := by
          rw [len_bitEncode_pair_ll, List.length_append, List.length_flatMap]
          simp [List.map_const', List.sum_replicate]
          omega
        have hPL : P.length ≤ L := by omega
        have hP2 : P.length * P.length ≤ L * L := Nat.mul_le_mul hPL hPL
        have hL2 : 10 * L * L = 10 * (L * L) := Nat.mul_assoc 10 L L
        rw [hL2]
        have hP_step : P.length * (2 * P.length + 3) = 2 * (P.length * P.length) + 3 * P.length := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P.length 2, Nat.mul_assoc, Nat.mul_comm P.length 3]
        have hP_step2 : P.length * (6 * P.length + 3) = 6 * (P.length * P.length) + 3 * P.length := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P.length 6, Nat.mul_assoc, Nat.mul_comm P.length 3]
        simp only [List.length_reverse, List.length_append, List.length_flatMap,
          hl_be, hl_tp, hl_tpx, hl_out]
        try rw [hP_step]
        try rw [hP_step2]
        clear h1 h_parse1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 hall hhalt hout_z hTT hTP hOutEq
        clear hl_be hl_tp hl_tpx hl_out hL2 hP_step hP_step2
        have hstep_sum :
            12 * T.length + 6 * P.length + 3 * x.length + 3 + 1 +
              (12 * T.length + 6 * P.length + 3 * x.length + 3 + 1 +
                (6 * T.length + 1 + 3 * P.length + 1 +
                  (6 * T.length + 1 + 3 * P.length + 1 +
                    (3 * T.length + 1 +
                      (T.length + 1 +
                        (P.length + 1 +
                          (x.length + 1 +
                            (y.length + 1 +
                              (y.length + 1 +
                                (x.length + 1 +
                                  (P.length + 1 +
                                    (T.length + 1 +
                                      (T.length + 1 +
                                        (T.length + 1 +
                                          (P.length + 1 +
                                            (P.length + 1 +
                                              (2 * (P.length * P.length) + 3 * P.length + 1 +
                                                (12 * T.length + 3 * (P.length * P.length) + 1 + 1 +
                                                  (P.length + 1))))))))))))))))))) =
            55 * T.length + 26 * P.length + 8 * x.length + 2 * y.length + 5 * (P.length * P.length) + 29 := by
          ring
        rw [hstep_sum]
        have h5P : 5 * (P.length * P.length) ≤ 10 * (L * L) := by omega
        have hlin : 55 * T.length + 26 * P.length + 8 * x.length + 2 * y.length + 29 ≤ 50 * L + 50 := by omega
        omega
      have hPeval : (Polynomial.C 10 * Polynomial.X * Polynomial.X + Polynomial.C 50 * Polynomial.X + Polynomial.C 50).eval L =
          10 * L * L + 50 * L + 50 := by simp
      have hinit : initList packTM (bitEncode (((T, P), x), y)) =
          ⟨some .uTop, none, pStk (bitEncode (((T, P), x), y)) [] [] [] [] [] [] [] [] []⟩ := by
        dsimp only [initList, packTM]
        congr 1; funext k; cases k <;> simp [pStk, Function.update] <;> rfl
      have hhalt_cfg : haltList packTM (bitEncode (packFn (((T, P), x), y))) =
          ⟨none, none, (haltList packTM (bitEncode (packFn (((T, P), x), y)))).stk⟩ := rfl
      have hret : EvalsToInTime packTM.step
          (initList packTM (bitEncode (((T, P), x), y)))
          (Option.map (haltList packTM) (some (bitEncode (packFn (((T, P), x), y)))))
          (10 * L * L + 50 * L + 50) := by
        show EvalsToInTime packTM.step (initList packTM (bitEncode (((T, P), x), y)))
          (some (haltList packTM (bitEncode (packFn (((T, P), x), y))))) (10 * L * L + 50 * L + 50)
        rw [hinit, hhalt_cfg]
        exact Classical.choice hbound
      change EvalsToInTime packTM.step
        (initList packTM ((bitEncode (((T, P), x), y)).map (Equiv.refl Bool).symm))
        (Option.map (haltList packTM) (some ((bitEncode (packFn (((T, P), x), y))).map (Equiv.refl Bool).symm)))
        ((Polynomial.C 10 * Polynomial.X * Polynomial.X + Polynomial.C 50 * Polynomial.X + Polynomial.C 50).eval L)
      rw [hPeval]
      have hm : ∀ l : List Bool, List.map (⇑(Equiv.refl Bool).symm) l = l := fun l => by dsimp; exact List.map_id l
      convert hret using 1
      · congr 1; exact hm _
      · congr 2; exact hm _
  }⟩

/-! ### Section 5: Generic TM2 output length bound (`maxPush`) -/

private def stmtPush {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPush q + 1
  | .peek _ _ q => stmtPush q
  | .pop _ _ q => stmtPush q
  | .load _ q => stmtPush q
  | .branch _ q₁ q₂ => max (stmtPush q₁) (stmtPush q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPush]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp at h1; omega
    · simp [hk] at h1; omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPush]; exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPush]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      simp at h1; omega
    · simp [hk] at h1; exact h1
  | load f q ih =>
    simp only [TM2.stepAux, stmtPush]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPush]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, stmtPush]
  | halt => simp [TM2.stepAux, stmtPush]

private def maxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l => stmtPush (tm.m l))

private lemma steps_len_le (tm : FinTM2) (steps : ℕ) (c c_end : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K)
    (hev : (flip bind (TM2.step tm.m))^[steps] (some c) = some c_end) :
    (c_end.stk k).length ≤ (c.stk k).length + steps * maxPush tm := by
  induction steps generalizing c with
  | zero =>
    simp at hev; subst hev; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hev
    cases hl : c.l with
    | none =>
      have : (flip bind (TM2.step tm.m)) (some c) = none := by
        cases c; cases hl; rfl
      rw [this] at hev
      have hnone : ∀ m, (flip bind (TM2.step tm.m))^[m] (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at hev; cases hev
    | some l =>
      have hstep : (flip bind (TM2.step tm.m)) (some c) =
          some (@TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq (tm.m l) c.var c.stk) := by
        cases c; cases hl; rfl
      rw [hstep] at hev
      have h1 := ih _ hev
      have h2 := @stepAux_len_le tm.K tm.kDecidableEq tm.Γ tm.Λ tm.σ (tm.m l) c.var c.stk k
      have h3 : stmtPush (tm.m l) ≤ maxPush tm := by
        letI := tm.ΛFin
        exact Finset.le_sup (f := fun l => stmtPush (tm.m l)) (Finset.mem_univ l)
      rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma tm2_output_len_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (tm : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := β)).encode f) (a : α) :
    (bitEncode (f a)).length ≤ (bitEncode a).length + tm.time.eval (bitEncode a).length * maxPush tm.tm := by
  obtain ⟨⟨steps, hev⟩, hle⟩ := tm.outputsFun a
  have h := steps_len_le tm.tm steps (initList tm.tm ((bitEncode a).map tm.inputAlphabet.symm))
    (haltList tm.tm ((bitEncode (f a)).map tm.outputAlphabet.symm)) tm.tm.k₁ hev
  have hout : ((haltList tm.tm ((bitEncode (f a)).map tm.outputAlphabet.symm)).stk tm.tm.k₁).length =
      (bitEncode (f a)).length := by
    simp [haltList]
  have hin : ((initList tm.tm ((bitEncode a).map tm.inputAlphabet.symm)).stk tm.tm.k₁).length ≤
      (bitEncode a).length := by
    letI := tm.tm.kDecidableEq
    unfold initList
    by_cases hk : tm.tm.k₁ = tm.tm.k₀
    · rw [hk]; simp
    · simp [hk]
  rw [hout] at h
  exact h.trans (Nat.add_le_add hin (Nat.mul_le_mul_right _ hle))

/-! ### Section 4: The verifier relation `R` and its polynomial-time TM2 -/

private def rFn (F : List Bool → List Bool) (zw : List Bool × List Bool) : Bool :=
  match undelimit zw.1 with
  | none => false
  | some (x, y) =>
    decide ((y ++ zw.2).length = x.length ∧ F (y ++ zw.2) = x)

section RTM

variable {F : List Bool → List Bool}
variable (tmF : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode F)

private inductive RK
  | inp | out | sZ | sW | sX | sTmp | sCmp
  | r1 : tmF.tm.K → RK

private instance : DecidableEq (RK tmF) := by
  intro a b
  let _ := tmF.tm.kDecidableEq
  cases a <;> cases b
  case inp.inp => exact isTrue rfl
  case out.out => exact isTrue rfl
  case sZ.sZ => exact isTrue rfl
  case sW.sW => exact isTrue rfl
  case sX.sX => exact isTrue rfl
  case sTmp.sTmp => exact isTrue rfl
  case sCmp.sCmp => exact isTrue rfl
  case r1.r1 x y =>
    exact if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  all_goals exact isFalse (by intro h; cases h)

private instance : Fintype (RK tmF) := by
  let _ := tmF.tm.kFin
  let e : RK tmF ≃ Fin 7 ⊕ tmF.tm.K := {
    toFun
      | .inp => .inl 0 | .out => .inl 1 | .sZ => .inl 2 | .sW => .inl 3
      | .sX => .inl 4 | .sTmp => .inl 5 | .sCmp => .inl 6 | .r1 k => .inr k
    invFun
      | .inl 0 => .inp | .inl 1 => .out | .inl 2 => .sZ | .inl 3 => .sW
      | .inl 4 => .sX | .inl 5 => .sTmp | .inl 6 => .sCmp | .inr k => .r1 k
    left_inv := fun k => by cases k <;> rfl
    right_inv := fun x => by
      rcases x with f | k
      · fin_cases f <;> rfl
      · rfl
  }
  exact Fintype.ofEquiv _ e.symm

private inductive RΛ
  | uZ | revZ | decW | decZ | revZ2 | uX | revY
  | encW | encY | cmpLen | cmpLen2 | cmpLenNone
  | retF | revF | cmpF | cmpF2 | cmpFNone
  | clrFail | clrZ | clrW | clrX | clrTmp | clrCmp
  deriving DecidableEq

private instance : Fintype RΛ :=
  let e : RΛ ≃ Fin 23 := {
    toFun
      | .uZ => 0 | .revZ => 1 | .decW => 2 | .decZ => 3 | .revZ2 => 4 | .uX => 5 | .revY => 6
      | .encW => 7 | .encY => 8 | .cmpLen => 9 | .cmpLen2 => 10 | .cmpLenNone => 11
      | .retF => 12 | .revF => 13 | .cmpF => 14 | .cmpF2 => 15 | .cmpFNone => 16
      | .clrFail => 17 | .clrZ => 18 | .clrW => 19 | .clrX => 20 | .clrTmp => 21 | .clrCmp => 22
    invFun i := match i.val with
      | 0 => .uZ | 1 => .revZ | 2 => .decW | 3 => .decZ | 4 => .revZ2 | 5 => .uX | 6 => .revY
      | 7 => .encW | 8 => .encY | 9 => .cmpLen | 10 => .cmpLen2 | 11 => .cmpLenNone
      | 12 => .retF | 13 => .revF | 14 => .cmpF | 15 => .cmpF2 | 16 => .cmpFNone
      | 17 => .clrFail | 18 => .clrZ | 19 => .clrW | 20 => .clrX | 21 => .clrTmp | _ => .clrCmp
    left_inv := fun l => by cases l <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl
  }
  Fintype.ofEquiv _ e.symm

private abbrev Rσ := Option Bool ⊕ tmF.tm.σ

private instance : Fintype (Rσ tmF) := by
  let _ := tmF.tm.σFin
  dsimp only [Rσ]; infer_instance

private instance : Inhabited (Rσ tmF) := ⟨.inl none⟩

private def RΓ : RK tmF → Type
  | .inp | .out | .sZ | .sW | .sX | .sTmp | .sCmp => Bool
  | .r1 k => tmF.tm.Γ k

private def readRσ : Rσ tmF → Option Bool
  | .inl o => o
  | .inr _ => none

private def rMainStmt (l : RΛ) : TM2.Stmt (RΓ tmF) (RΛ ⊕ tmF.tm.Λ) (Rσ tmF) :=
  match l with
  | .uZ =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.branch (fun v => (readRσ tmF v).getD false)
          (.pop .inp (fun _ o => .inl o)
            (.branch (fun v => (readRσ tmF v).isSome)
              (.push .sTmp (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .uZ)))
              (.goto (fun _ => .inl .clrFail))))
          (.goto (fun _ => .inl .revZ)))
        (.goto (fun _ => .inl .clrFail)))
  | .revZ =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sZ (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .revZ)))
        (.goto (fun _ => .inl .decW)))
  | .decW =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.pop .inp (fun _ o => .inl o)
          (.branch (fun v => (readRσ tmF v).isSome)
            (.push .sW (fun v => (readRσ tmF v).getD false)
              (.pop .inp (fun _ _ => .inl none) (.goto (fun _ => .inl .decW))))
            (.goto (fun _ => .inl .clrFail))))
        (.goto (fun _ => .inl .decZ)))
  | .decZ =>
    .pop .sZ (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.pop .sZ (fun _ o => .inl o)
          (.branch (fun v => (readRσ tmF v).isSome)
            (.push .sTmp (fun v => (readRσ tmF v).getD false)
              (.pop .sZ (fun _ _ => .inl none) (.goto (fun _ => .inl .decZ))))
            (.goto (fun _ => .inl .clrFail))))
        (.goto (fun _ => .inl .revZ2)))
  | .revZ2 =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sZ (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .revZ2)))
        (.goto (fun _ => .inl .uX)))
  | .uX =>
    .pop .sZ (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.branch (fun v => (readRσ tmF v).getD false)
          (.pop .sZ (fun _ o => .inl o)
            (.branch (fun v => (readRσ tmF v).isSome)
              (.push .sX (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .uX)))
              (.goto (fun _ => .inl .clrFail))))
          (.goto (fun _ => .inl .revY)))
        (.goto (fun _ => .inl .clrFail)))
  | .revY =>
    .pop .sZ (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sTmp (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .revY)))
        (.goto (fun _ => .inl .encW)))
  -- sW = w.reverse, sTmp = y.reverse, sX = x.reverse, sZ = []
  -- Push bitEncode w then bitEncode y onto r1 k₀, and count length in sZ
  | .encW =>
    .pop .sW (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sZ (fun _ => false)
          (.push (.r1 tmF.tm.k₀) (fun _ => tmF.inputAlphabet.symm false)
            (.push (.r1 tmF.tm.k₀) (fun v => tmF.inputAlphabet.symm ((readRσ tmF v).getD false))
              (.push (.r1 tmF.tm.k₀) (fun _ => tmF.inputAlphabet.symm true)
                (.goto (fun _ => .inl .encW))))))
        (.goto (fun _ => .inl .encY)))
  | .encY =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sZ (fun _ => false)
          (.push (.r1 tmF.tm.k₀) (fun _ => tmF.inputAlphabet.symm false)
            (.push (.r1 tmF.tm.k₀) (fun v => tmF.inputAlphabet.symm ((readRσ tmF v).getD false))
              (.push (.r1 tmF.tm.k₀) (fun _ => tmF.inputAlphabet.symm true)
                (.goto (fun _ => .inl .encY))))))
        (.goto (fun _ => .inl .cmpLen)))
  -- Check sZ.length = sX.length while reversing sX (= x.reverse) into sCmp (= x)
  | .cmpLen =>
    .pop .sZ (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .cmpLen2))
        (.goto (fun _ => .inl .cmpLenNone)))
  | .cmpLen2 =>
    .pop .sX (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sCmp (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .cmpLen)))
        (.goto (fun _ => .inl .clrFail)))
  | .cmpLenNone =>
    .pop .sX (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .clrFail))
        (.load (fun _ => .inr tmF.tm.initialState) (.goto (fun _ => .inr tmF.tm.main))))
  -- Decode bitEncode (F (y ++ w)) from r1 k₁ into sTmp (reversed)
  | .retF =>
    .pop (.r1 tmF.tm.k₁) (fun _ o => .inl (o.map tmF.outputAlphabet))
      (.branch (fun v => (readRσ tmF v).isSome)
        (.pop (.r1 tmF.tm.k₁) (fun _ o => .inl (o.map tmF.outputAlphabet))
          (.branch (fun v => (readRσ tmF v).isSome)
            (.push .sTmp (fun v => (readRσ tmF v).getD false)
              (.pop (.r1 tmF.tm.k₁) (fun _ _ => .inl none) (.goto (fun _ => .inl .retF))))
            (.goto (fun _ => .inl .clrFail))))
        (.goto (fun _ => .inl .revF)))
  -- Reverse sTmp (= (F (y++w)).reverse) into sW (= F (y++w))
  | .revF =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.push .sW (fun v => (readRσ tmF v).getD false) (.goto (fun _ => .inl .revF)))
        (.goto (fun _ => .inl .cmpF)))
  -- Compare sW (= F (y++w)) with sCmp (= x) bit-by-bit
  | .cmpF =>
    .pop .sW (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .cmpF2))
        (.goto (fun _ => .inl .cmpFNone)))
  | .cmpF2 =>
    .pop .sCmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .clrFail))
        (.goto (fun _ => .inl .clrFail)))
  | .cmpFNone =>
    .pop .sCmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .clrFail))
        (.push .out (fun _ => true) (.load (fun _ => .inl none) .halt)))
  -- Clear scratch stacks and output [false]
  | .clrFail => .goto (fun _ => .inl .clrZ)
  | .clrZ =>
    .pop .sZ (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome) (.goto (fun _ => .inl .clrZ)) (.goto (fun _ => .inl .clrW)))
  | .clrW =>
    .pop .sW (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome) (.goto (fun _ => .inl .clrW)) (.goto (fun _ => .inl .clrX)))
  | .clrX =>
    .pop .sX (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome) (.goto (fun _ => .inl .clrX)) (.goto (fun _ => .inl .clrTmp)))
  | .clrTmp =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome) (.goto (fun _ => .inl .clrTmp)) (.goto (fun _ => .inl .clrCmp)))
  | .clrCmp =>
    .pop .sCmp (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome) (.goto (fun _ => .inl .clrCmp))
        (.push .out (fun _ => false) (.load (fun _ => .inl none) .halt)))

-- Fix cmpF/cmpF2 to actually compare the two bits using peek on sCmp!
private def rMainStmt' (l : RΛ) : TM2.Stmt (RΓ tmF) (RΛ ⊕ tmF.tm.Λ) (Rσ tmF) :=
  match l with
  | .cmpF =>
    .pop .sW (fun _ o => .inl o)
      (.branch (fun v => (readRσ tmF v).isSome)
        (.branch (fun v => (readRσ tmF v).getD false)
          (.pop .sCmp (fun _ o => .inl o)
            (.branch (fun v => (readRσ tmF v).isSome && (readRσ tmF v).getD false)
              (.goto (fun _ => .inl .cmpF))
              (.goto (fun _ => .inl .clrFail))))
          (.pop .sCmp (fun _ o => .inl o)
            (.branch (fun v => (readRσ tmF v).isSome && !(readRσ tmF v).getD true)
              (.goto (fun _ => .inl .cmpF))
              (.goto (fun _ => .inl .clrFail)))))
        (.goto (fun _ => .inl .cmpFNone)))
  -- Also if cmpLen fails, r1 k₀ might be non-empty! Clear r1 k₀ in clrFail?
  -- No, better: call tmF first? No, we can just have clrFail clear r1 k₀ too!
  | .clrFail =>
    .pop (.r1 tmF.tm.k₀) (fun _ o => .inl (o.map tmF.inputAlphabet))
      (.branch (fun v => (readRσ tmF v).isSome)
        (.goto (fun _ => .inl .clrFail))
        (.goto (fun _ => .inl .clrZ)))
  | l => rMainStmt tmF l

private def rTM : FinTM2 where
  K := RK tmF
  k₀ := .inp
  k₁ := .out
  Γ := RΓ tmF
  Λ := RΛ ⊕ tmF.tm.Λ
  main := .inl .uZ
  σ := Rσ tmF
  initialState := .inl none
  Γk₀Fin := by dsimp [RΓ]; infer_instance
  kFin := inferInstance
  kDecidableEq := inferInstance
  ΛFin := by
    let _ := tmF.tm.ΛFin
    infer_instance
  σFin := inferInstance
  m := fun
    | .inl l => rMainStmt' tmF l
    | .inr l =>
      liftStmt tmF.tm RK.r1 Sum.inr Sum.inr
        (fun | .inr v => v | _ => tmF.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retF) (.inl none) (tmF.tm.m l)

private def rStk (inp out sZ sW sX sTmp sCmp : List Bool)
    (r1 : ∀ k, List (tmF.tm.Γ k)) : ∀ k : RK tmF, List (RΓ tmF k)
  | .inp => inp | .out => out | .sZ => sZ | .sW => sW | .sX => sX | .sTmp => sTmp | .sCmp => sCmp
  | .r1 k => r1 k

private def zF : ∀ k, List (tmF.tm.Γ k) := fun _ => []
private def sngF (k₀ : tmF.tm.K) (l : List (tmF.tm.Γ k₀)) : ∀ k, List (tmF.tm.Γ k) :=
  Function.update (zF tmF) k₀ l

private lemma sngF_nil (k₀ : tmF.tm.K) : sngF tmF k₀ [] = zF tmF := by
  funext k; dsimp [sngF]; by_cases h : k = k₀
  · subst h; simp [zF]
  · simp [h, zF]

private lemma rStk_ext {f g : ∀ k : RK tmF, List (RΓ tmF k)}
    (h0 : f .inp = g .inp) (h1 : f .out = g .out) (h2 : f .sZ = g .sZ)
    (h3 : f .sW = g .sW) (h4 : f .sX = g .sX) (h5 : f .sTmp = g .sTmp)
    (h6 : f .sCmp = g .sCmp) (h7 : ∀ k, f (.r1 k) = g (.r1 k)) : f = g := by
  funext k; cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7 _

private lemma rStep_inl (l : RΛ) (v : Rσ tmF) (S : ∀ k, List (RΓ tmF k)) :
    (rTM tmF).step ⟨some (.inl l), v, S⟩ = some (TM2.stepAux (rMainStmt' tmF l) v S) := rfl



private lemma r_clrCmp (out l : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrCmp), v, rStk tmF [] out [] [] [] [] l (zF tmF)⟩
      ⟨none, .inl none, rStk tmF [] (false :: out) [] [] [] [] [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_clrTmp (out l cmp : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrTmp), v, rStk tmF [] out [] [] [] l cmp (zF tmF)⟩
      ⟨some (.inl .clrCmp), .inl none, rStk tmF [] out [] [] [] [] cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_clrX (out l tmp cmp : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrX), v, rStk tmF [] out [] [] l tmp cmp (zF tmF)⟩
      ⟨some (.inl .clrTmp), .inl none, rStk tmF [] out [] [] [] tmp cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_clrW (out l x tmp cmp : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrW), v, rStk tmF [] out [] l x tmp cmp (zF tmF)⟩
      ⟨some (.inl .clrX), .inl none, rStk tmF [] out [] [] x tmp cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_clrZ (out l w x tmp cmp : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrZ), v, rStk tmF [] out l w x tmp cmp (zF tmF)⟩
      ⟨some (.inl .clrW), .inl none, rStk tmF [] out [] w x tmp cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_clrFail_r1 (out z w x tmp cmp : List Bool) (l : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrFail), v, rStk tmF [] out z w x tmp cmp (sngF tmF tmF.tm.k₀ (l.map tmF.inputAlphabet.symm))⟩
      ⟨some (.inl .clrZ), .inl none, rStk tmF [] out z w x tmp cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil =>
    simp only [List.map_nil, sngF_nil]
    refine reaches_step ?_
    rw [rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, zF, List.head?, List.tail,
      Option.map, Option.isSome, Function.update, cond, Bool.cond_false, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, zF] <;> (try rfl)
    intro k; by_cases hk : k = tmF.tm.k₀
    · subst hk; simp; rfl
    · simp [hk]; rfl
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    rw [rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, sngF, zF, List.map_cons,
      List.head?, List.tail, Option.map, Option.isSome, Function.update,
      Equiv.apply_symm_apply, cond, Bool.cond_true, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, sngF, zF] <;> (try rfl)
    · intro k; by_cases hk : k = tmF.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl

private lemma r_clrAll (z w x tmp cmp r1l : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .clrFail), v, rStk tmF [] [] z w x tmp cmp (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
      ⟨none, .inl none, rStk tmF [] [false] [] [] [] [] [] (zF tmF)⟩
      (r1l.length + z.length + w.length + x.length + tmp.length + cmp.length + 6) := by
  have h1 := r_clrFail_r1 tmF [] z w x tmp cmp r1l v
  have h2 := r_clrZ tmF [] z w x tmp cmp (.inl none)
  have h3 := r_clrW tmF [] w x tmp cmp (.inl none)
  have h4 := r_clrX tmF [] x tmp cmp (.inl none)
  have h5 := r_clrTmp tmF [] tmp cmp (.inl none)
  have h6 := r_clrCmp tmF [] cmp (.inl none)
  exact reaches_mono (reaches_trans h1 (reaches_trans h2 (reaches_trans h3
    (reaches_trans h4 (reaches_trans h5 h6))))) (by omega)

private lemma r_uZ (l rest acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .uZ), v, rStk tmF (delimit l ++ rest) [] [] [] [] acc [] (zF tmF)⟩
      ⟨some (.inl .revZ), .inl (some false), rStk tmF rest [] [] [] [] (l.reverse ++ acc) [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_revZ (inp l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .revZ), v, rStk tmF inp [] acc [] [] l [] (zF tmF)⟩
      ⟨some (.inl .decW), .inl none, rStk tmF inp [] (l.reverse ++ acc) [] [] [] [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_decW (sZ l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .decW), v, rStk tmF (bitEncode l) [] sZ acc [] [] [] (zF tmF)⟩
      ⟨some (.inl .decZ), .inl none, rStk tmF [] [] sZ (l.reverse ++ acc) [] [] [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl none))) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_decZ (sW l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .decZ), v, rStk tmF [] [] (bitEncode l) sW [] acc [] (zF tmF)⟩
      ⟨some (.inl .revZ2), .inl none, rStk tmF [] [] [] sW [] (l.reverse ++ acc) [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl none))) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_revZ2 (sW l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .revZ2), v, rStk tmF [] [] acc sW [] l [] (zF tmF)⟩
      ⟨some (.inl .uX), .inl none, rStk tmF [] [] (l.reverse ++ acc) sW [] [] [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_uX_ok (sW l rest acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .uX), v, rStk tmF [] [] (delimit l ++ rest) sW acc [] [] (zF tmF)⟩
      ⟨some (.inl .revY), .inl (some false), rStk tmF [] [] rest sW (l.reverse ++ acc) [] [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_uX_fail_aux (sW : List Bool) : ∀ (n : ℕ) (z x : List Bool) (v : Rσ tmF),
    z.length ≤ n → undelimit z = none →
    Reaches (rTM tmF)
      ⟨some (.inl .uX), v, rStk tmF [] [] z sW x [] [] (zF tmF)⟩
      ⟨none, .inl none, rStk tmF [] [false] [] [] [] [] [] (zF tmF)⟩
      (2 * z.length + sW.length + x.length + 10) := by
  intro n
  induction n with
  | zero =>
    intro z x v hz hnone
    cases z with
    | nil =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .uX), v, rStk tmF [] [] [] sW x [] [] (zF tmF)⟩
          ⟨some (.inl .clrFail), .inl none, rStk tmF [] [] [] sW x [] [] (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 := r_clrAll tmF [] sW x [] [] [] (.inl none)
      simp only [List.map_nil, sngF_nil] at h2
      exact reaches_mono (reaches_trans h1 h2) (by omega)
    | cons _ _ => simp at hz
  | succ n ih =>
    intro z x v hz hnone
    match z with
    | [] =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .uX), v, rStk tmF [] [] [] sW x [] [] (zF tmF)⟩
          ⟨some (.inl .clrFail), .inl none, rStk tmF [] [] [] sW x [] [] (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 := r_clrAll tmF [] sW x [] [] [] (.inl none)
      simp only [List.map_nil, sngF_nil, List.length_nil] at h2
      exact reaches_mono (reaches_trans h1 h2) (by simp at *; omega)
    | false :: _ => simp [undelimit] at hnone
    | [true] =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .uX), v, rStk tmF [] [] [true] sW x [] [] (zF tmF)⟩
          ⟨some (.inl .clrFail), .inl none, rStk tmF [] [] [] sW x [] [] (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 := r_clrAll tmF [] sW x [] [] [] (.inl none)
      simp only [List.map_nil, sngF_nil, List.length_nil] at h2
      exact reaches_mono (reaches_trans h1 h2) (by simp at *; omega)
    | true :: b :: rest =>
      have hrest : undelimit rest = none := by
        simp only [undelimit, Option.map_eq_none_iff] at hnone
        exact hnone
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .uX), v, rStk tmF [] [] (true :: b :: rest) sW x [] [] (zF tmF)⟩
          ⟨some (.inl .uX), .inl (some b), rStk tmF [] [] rest sW (b :: x) [] [] (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 := ih rest (b :: x) (.inl (some b)) (by simp at hz; omega) hrest
      exact reaches_mono (reaches_trans h1 h2) (by simp; try omega)

private lemma r_revY (sW sX l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .revY), v, rStk tmF [] [] l sW sX acc [] (zF tmF)⟩
      ⟨some (.inl .encW), .inl none, rStk tmF [] [] [] sW sX (l.reverse ++ acc) [] (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_encW (sX sTmp l zacc r1acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .encW), v, rStk tmF [] [] zacc l.reverse sX sTmp [] (sngF tmF tmF.tm.k₀ (r1acc.map tmF.inputAlphabet.symm))⟩
      ⟨some (.inl .encY), .inl none, rStk tmF [] [] (List.replicate l.length false ++ zacc) [] sX sTmp []
        (sngF tmF tmF.tm.k₀ ((bitEncode l ++ r1acc).map tmF.inputAlphabet.symm))⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing zacc r1acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hbe : bitEncode (t ++ [b]) ++ r1acc = bitEncode t ++ (true :: b :: false :: r1acc) := by
      rw [bitEncode_append]; have : bitEncode [b] = [true, b, false] := rfl; rw [this, List.append_assoc]; rfl
    have hrep : List.replicate (t ++ [b]).length false ++ zacc =
        List.replicate t.length false ++ (false :: zacc) := by
      simp only [List.length_append, List.length_singleton, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hbe, hrep]
    refine reaches_mono (reaches_step_trans ?_ (ih (false :: zacc) (true :: b :: false :: r1acc) (.inl (some b))))
      (by simp; try omega)
    rw [rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, sngF, zF, List.map_cons,
      List.head?, List.tail, Option.map, Option.isSome, Option.getD, Function.update,
      cond, Bool.cond_true, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, sngF, zF] <;> (try rfl)
    · intro k; by_cases hk : k = tmF.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl

private lemma r_encY (sX l zacc r1acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .encY), v, rStk tmF [] [] zacc [] sX l.reverse [] (sngF tmF tmF.tm.k₀ (r1acc.map tmF.inputAlphabet.symm))⟩
      ⟨some (.inl .cmpLen), .inl none, rStk tmF [] [] (List.replicate l.length false ++ zacc) [] sX [] []
        (sngF tmF tmF.tm.k₀ ((bitEncode l ++ r1acc).map tmF.inputAlphabet.symm))⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing zacc r1acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hbe : bitEncode (t ++ [b]) ++ r1acc = bitEncode t ++ (true :: b :: false :: r1acc) := by
      rw [bitEncode_append]; have : bitEncode [b] = [true, b, false] := rfl; rw [this, List.append_assoc]; rfl
    have hrep : List.replicate (t ++ [b]).length false ++ zacc =
        List.replicate t.length false ++ (false :: zacc) := by
      simp only [List.length_append, List.length_singleton, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hbe, hrep]
    refine reaches_mono (reaches_step_trans ?_ (ih (false :: zacc) (true :: b :: false :: r1acc) (.inl (some b))))
      (by simp; try omega)
    rw [rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, sngF, zF, List.map_cons,
      List.head?, List.tail, Option.map, Option.isSome, Option.getD, Function.update,
      cond, Bool.cond_true, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, sngF, zF] <;> (try rfl)
    · intro k; by_cases hk : k = tmF.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl

private lemma r_cmpLen_eq (l acc r1l : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .cmpLen), v, rStk tmF [] [] (List.replicate l.length false) [] l.reverse [] acc
        (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
      ⟨some (.inr tmF.tm.main), .inr tmF.tm.initialState, rStk tmF [] [] [] [] [] [] (l ++ acc)
        (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
      (2 * l.length + 2) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil =>
    have h1 : Reaches (rTM tmF)
        ⟨some (.inl .cmpLen), v, rStk tmF [] [] [] [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
        ⟨some (.inl .cmpLenNone), .inl none, rStk tmF [] [] [] [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    have h2 : Reaches (rTM tmF)
        ⟨some (.inl .cmpLenNone), .inl none, rStk tmF [] [] [] [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
        ⟨some (.inr tmF.tm.main), .inr tmF.tm.initialState, rStk tmF [] [] [] [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    exact reaches_mono (reaches_trans h1 h2) (by omega)
  | append_singleton t b ih =>
    rw [List.length_append, List.length_singleton, List.replicate_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.append_assoc, List.singleton_append]
    have h1 : Reaches (rTM tmF)
        ⟨some (.inl .cmpLen), v, rStk tmF [] [] (false :: List.replicate t.length false) [] (b :: t.reverse) [] acc
          (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
        ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate t.length false) [] (b :: t.reverse) [] acc
          (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    have h2 : Reaches (rTM tmF)
        ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate t.length false) [] (b :: t.reverse) [] acc
          (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
        ⟨some (.inl .cmpLen), .inl (some b), rStk tmF [] [] (List.replicate t.length false) [] t.reverse [] (b :: acc)
          (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    have h3 := ih (b :: acc) (.inl (some b))
    exact reaches_mono (reaches_trans h1 (reaches_trans h2 h3)) (by omega)

private lemma r_cmpLen_ne (k : ℕ) (x acc r1l : List Bool) (v : Rσ tmF) (hne : k ≠ x.length) :
    Reaches (rTM tmF)
      ⟨some (.inl .cmpLen), v, rStk tmF [] [] (List.replicate k false) [] x [] acc
        (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
      ⟨none, .inl none, rStk tmF [] [false] [] [] [] [] [] (zF tmF)⟩
      (2 * (k + x.length) + acc.length + r1l.length + 10) := by
  induction k generalizing x acc v with
  | zero =>
    cases x with
    | nil => exact absurd rfl hne
    | cons b t =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLen), v, rStk tmF [] [] [] [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .cmpLenNone), .inl none, rStk tmF [] [] [] [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLenNone), .inl none, rStk tmF [] [] [] [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .clrFail), .inl (some b), rStk tmF [] [] [] [] t [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h3 := r_clrAll tmF [] [] t [] acc r1l (.inl (some b))
      exact reaches_mono (reaches_trans h1 (reaches_trans h2 h3)) (by simp only [List.length_cons, List.length_nil] at *; omega)
  | succ k ih =>
    cases x with
    | nil =>
      rw [List.replicate_succ]
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLen), v, rStk tmF [] [] (false :: List.replicate k false) [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate k false) [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate k false) [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .clrFail), .inl none, rStk tmF [] [] (List.replicate k false) [] [] [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h3 := r_clrAll tmF (List.replicate k false) [] [] [] acc r1l (.inl none)
      exact reaches_mono (reaches_trans h1 (reaches_trans h2 h3)) (by simp only [List.length_replicate, List.length_nil] at *; omega)
    | cons b t =>
      rw [List.replicate_succ]
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLen), v, rStk tmF [] [] (false :: List.replicate k false) [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate k false) [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 : Reaches (rTM tmF)
          ⟨some (.inl .cmpLen2), .inl (some false), rStk tmF [] [] (List.replicate k false) [] (b :: t) [] acc (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩
          ⟨some (.inl .cmpLen), .inl (some b), rStk tmF [] [] (List.replicate k false) [] t [] (b :: acc) (sngF tmF tmF.tm.k₀ (r1l.map tmF.inputAlphabet.symm))⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h3 := ih t (b :: acc) (.inl (some b)) (by simp at hne; omega)
      exact reaches_mono (reaches_trans h1 (reaches_trans h2 h3)) (by simp; try omega)

private lemma r_retF (cmp l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .retF), v, rStk tmF [] [] [] [] [] acc cmp (sngF tmF tmF.tm.k₁ ((bitEncode l).map tmF.outputAlphabet.symm))⟩
      ⟨some (.inl .revF), .inl none, rStk tmF [] [] [] [] [] (l.reverse ++ acc) cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    simp only [bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, sngF_nil,
      List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine reaches_step ?_
    rw [rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, zF, List.head?, List.tail,
      Option.map, Option.isSome, Option.getD, Function.update, cond, Bool.cond_false, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, zF] <;> (try rfl)
    intro k; by_cases hk : k = tmF.tm.k₁
    · subst hk; simp; rfl
    · simp [hk]; rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl none))) (by simp; try omega)
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h, rStep_inl]
    let _ := tmF.tm.kDecidableEq
    simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, sngF, zF, List.map_cons,
      List.head?, List.tail, Option.map, Option.isSome, Option.getD, Function.update,
      Equiv.apply_symm_apply, cond, Bool.cond_true, ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1; apply rStk_ext <;> simp only [rStk, Function.update, sngF, zF] <;> (try rfl)
    · intro k; by_cases hk : k = tmF.tm.k₁
      · subst hk; simp; rfl
      · simp [hk]; rfl

private lemma r_revF (cmp l acc : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .revF), v, rStk tmF [] [] [] acc [] l cmp (zF tmF)⟩
      ⟨some (.inl .cmpF), .inl none, rStk tmF [] [] [] (l.reverse ++ acc) [] [] cmp (zF tmF)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil => exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp; try omega)
    (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_cmpF_eq (l : List Bool) (v : Rσ tmF) :
    Reaches (rTM tmF)
      ⟨some (.inl .cmpF), v, rStk tmF [] [] [] l [] [] l (zF tmF)⟩
      ⟨none, .inl none, rStk tmF [] [true] [] [] [] [] [] (zF tmF)⟩
      (l.length + 2) := by
  induction l generalizing v with
  | nil =>
    have h1 : Reaches (rTM tmF)
        ⟨some (.inl .cmpF), v, rStk tmF [] [] [] [] [] [] [] (zF tmF)⟩
        ⟨some (.inl .cmpFNone), .inl none, rStk tmF [] [] [] [] [] [] [] (zF tmF)⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    have h2 : Reaches (rTM tmF)
        ⟨some (.inl .cmpFNone), .inl none, rStk tmF [] [] [] [] [] [] [] (zF tmF)⟩
        ⟨none, .inl none, rStk tmF [] [true] [] [] [] [] [] (zF tmF)⟩ 1 :=
      reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
    exact reaches_mono (reaches_trans h1 h2) (by omega)
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp; try omega)
    cases b <;> (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl))))

private lemma r_cmpF_ne (a b : List Bool) (v : Rσ tmF) (hne : a ≠ b) :
    Reaches (rTM tmF)
      ⟨some (.inl .cmpF), v, rStk tmF [] [] [] a [] [] b (zF tmF)⟩
      ⟨none, .inl none, rStk tmF [] [false] [] [] [] [] [] (zF tmF)⟩
      (2 * (a.length + b.length) + 10) := by
  induction a generalizing b v with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons y ys =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .cmpF), v, rStk tmF [] [] [] [] [] [] (y :: ys) (zF tmF)⟩
          ⟨some (.inl .cmpFNone), .inl none, rStk tmF [] [] [] [] [] [] (y :: ys) (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 : Reaches (rTM tmF)
          ⟨some (.inl .cmpFNone), .inl none, rStk tmF [] [] [] [] [] [] (y :: ys) (zF tmF)⟩
          ⟨some (.inl .clrFail), .inl (some y), rStk tmF [] [] [] [] [] [] ys (zF tmF)⟩ 1 :=
        reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h3 := r_clrAll tmF [] [] [] [] ys [] (.inl (some y))
      simp only [List.map_nil, sngF_nil] at h3
      exact reaches_mono (reaches_trans h1 (reaches_trans h2 h3)) (by simp; try omega)
  | cons x xs ih =>
    cases b with
    | nil =>
      have h1 : Reaches (rTM tmF)
          ⟨some (.inl .cmpF), v, rStk tmF [] [] [] (x :: xs) [] [] [] (zF tmF)⟩
          ⟨some (.inl .clrFail), .inl none, rStk tmF [] [] [] xs [] [] [] (zF tmF)⟩ 1 := by
        cases x <;> exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
      have h2 := r_clrAll tmF [] xs [] [] [] [] (.inl none)
      simp only [List.map_nil, sngF_nil] at h2
      exact reaches_mono (reaches_trans h1 h2) (by simp; try omega)
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        have h1 : Reaches (rTM tmF)
            ⟨some (.inl .cmpF), v, rStk tmF [] [] [] (x :: xs) [] [] (x :: ys) (zF tmF)⟩
            ⟨some (.inl .cmpF), .inl (some x), rStk tmF [] [] [] xs [] [] ys (zF tmF)⟩ 1 := by
          cases x <;> exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
        have h2 := ih ys (.inl (some x)) (fun h => hne (by rw [h]))
        exact reaches_mono (reaches_trans h1 h2) (by simp; try omega)
      · have h1 : Reaches (rTM tmF)
            ⟨some (.inl .cmpF), v, rStk tmF [] [] [] (x :: xs) [] [] (y :: ys) (zF tmF)⟩
            ⟨some (.inl .clrFail), .inl (some y), rStk tmF [] [] [] xs [] [] ys (zF tmF)⟩ 1 := by
          cases x <;> cases y <;> first | exact absurd rfl hxy | exact reaches_step (by (rw [rStep_inl] <;> simp only [rMainStmt', rMainStmt, TM2.stepAux, rStk, readRσ, List.head?, List.tail, Option.map, Option.isSome, Option.getD, delimit, bitEncode, BitstringEncoding.toEncoding, List.map_nil, List.flatten_nil, Function.update, cond, Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.reverse_nil, List.reverse_cons, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Equiv.apply_symm_apply, reduceCtorEq, ↓reduceDIte, ↓reduceIte, dite_true, dite_false, ite_true, ite_false, zF] <;> (first | rfl | (apply congrArg some; congr 1; apply rStk_ext <;> simp [rStk, Function.update, sngF, zF] <;> (try intro k) <;> (try (split <;> simp)) <;> (try rfl)))))
        have h2 := r_clrAll tmF [] xs [] [] ys [] (.inl (some y))
        simp only [List.map_nil, sngF_nil] at h2
        exact reaches_mono (reaches_trans h1 h2) (by simp; try omega)

private lemma isPolyTime_rFn {F : List Bool → List Bool} (hF : IsPolyTime F) :
    IsPolyTime (rFn F) := by
  obtain ⟨tmF⟩ := hF
  let M := maxPush tmF.tm
  let P_time : Polynomial ℕ := Polynomial.C (3 * M + 1) * tmF.time.comp (Polynomial.C 3 * Polynomial.X) +
    Polynomial.C 40 * Polynomial.X + Polynomial.C 80
  refine ⟨{
    tm := rTM tmF
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := P_time
    outputsFun := fun p => by
      rcases p with ⟨z, w⟩
      set L := (bitEncode (z, w)).length
      have hL : L = 6 * z.length + 1 + 3 * w.length := len_bitEncode_pair_ll z w
      have h1 := r_uZ tmF (bitEncode z) (bitEncode w) [] (.inl none)
      rw [List.append_nil] at h1
      have h2 := r_revZ tmF (bitEncode w) (bitEncode z).reverse [] (.inl (some false))
      rw [List.reverse_reverse, List.append_nil] at h2
      have h3 := r_decW tmF (bitEncode z) w [] (.inl none)
      rw [List.append_nil] at h3
      have h4 := r_decZ tmF w.reverse z [] (.inl none)
      rw [List.append_nil] at h4
      have h5 := r_revZ2 tmF w.reverse z.reverse [] (.inl none)
      rw [List.reverse_reverse, List.append_nil] at h5
      have hprefix := reaches_trans h1 (reaches_trans h2 (reaches_trans h3 (reaches_trans h4 h5)))
      have hinit : initList (rTM tmF) (bitEncode (z, w)) =
          ⟨some (.inl .uZ), .inl none, rStk tmF (bitEncode (z, w)) [] [] [] [] [] [] (zF tmF)⟩ := by
        dsimp only [initList, rTM]
        congr 1; apply rStk_ext <;> simp [rStk, Function.update, zF] <;> (try intro k) <;> rfl
      have hhalt_eq : ∀ b : Bool, rStk tmF [] [b] [] [] [] [] [] (zF tmF) =
          (haltList (rTM tmF) [b]).stk := fun b => by
        apply rStk_ext <;> simp [rStk, haltList, Function.update, rTM, zF] <;> (try intro k) <;> rfl
      have hPeval : P_time.eval L = (3 * M + 1) * tmF.time.eval (3 * L) + 40 * L + 80 := by
        simp [P_time, Polynomial.eval_comp]
      have hmain : Reaches (rTM tmF)
          ⟨some (.inl .uZ), .inl none, rStk tmF (bitEncode (z, w)) [] [] [] [] [] [] (zF tmF)⟩
          ⟨none, .inl none, (haltList (rTM tmF) [rFn F (z, w)]).stk⟩
          (P_time.eval L) := by
        rw [hPeval]
        cases hux : undelimit z with
        | none =>
          have hr : rFn F (z, w) = false := by simp [rFn, hux]
          rw [hr, ← hhalt_eq false]
          have h6 := r_uX_fail_aux tmF w.reverse z.length z [] (.inl none) le_rfl hux
          exact reaches_mono (reaches_trans hprefix h6) (by
            simp only [len_bitEncode_list, List.length_reverse, List.length_nil, List.length_append] at *; omega)
        | some xy =>
          rcases xy with ⟨x, y⟩
          have hz_eq : z = delimit x ++ y := by
            have hd : ∀ n : ℕ, ∀ a : List Bool, a.length ≤ n → ∀ x' y' : List Bool,
                undelimit a = some (x', y') → a = delimit x' ++ y' := by
              clear hux
              intro n; induction n with
              | zero => intro a ha _ _ h; cases a with | nil => simp [undelimit] at h | cons _ _ => simp at ha
              | succ n ih =>
                intro a ha x' y' h
                match a with
                | [] => simp [undelimit] at h
                | false :: r => simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩; rfl
                | [true] => simp [undelimit] at h
                | true :: d :: u =>
                  simp only [undelimit] at h
                  cases hu : undelimit u with
                  | none => simp [hu] at h
                  | some p =>
                    simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have := ih u (by simp at ha; omega) p.1 p.2 hu
                    simp [delimit, this]
            exact hd z.length z le_rfl x y hux
          have h6 := r_uX_ok tmF w.reverse x y [] (.inl none)
          rw [List.append_nil, ← hz_eq] at h6
          have h7 := r_revY tmF w.reverse x.reverse y [] (.inl (some false))
          rw [List.append_nil] at h7
          have h8 := r_encW tmF x.reverse y.reverse w [] [] (.inl none)
          simp only [List.append_nil, List.map_nil, sngF_nil] at h8
          have h9 := r_encY tmF x.reverse y (List.replicate w.length false) (bitEncode w) (.inl none)
          have hyw_len : List.replicate y.length false ++ List.replicate w.length false =
              List.replicate (y ++ w).length false := by
            rw [List.length_append, List.replicate_add]
          rw [hyw_len, ← bitEncode_append] at h9
          have hp2 := reaches_trans hprefix (reaches_trans h6 (reaches_trans h7 (reaches_trans h8 h9)))
          by_cases hlen : (y ++ w).length = x.length
          · have h10 := r_cmpLen_eq tmF x [] (bitEncode (y ++ w)) (.inl none)
            rw [List.append_nil, ← hlen] at h10
            -- Call tmF
            obtain ⟨⟨steps_f, hev_f⟩, hle_f⟩ := tmF.outputsFun (y ++ w)
            have hstk_f : StkMatch (rTM tmF) tmF.tm RK.r1 (fun _ => Equiv.refl _)
                (rStk tmF [] [] [] [] [] [] x (sngF tmF tmF.tm.k₀ ((bitEncode (y ++ w)).map tmF.inputAlphabet.symm)))
                (initList tmF.tm ((bitEncode (y ++ w)).map tmF.inputAlphabet.symm)).stk
                (rStk tmF [] [] [] [] [] [] x (zF tmF)) := by
              constructor
              · intro k
                let _ := tmF.tm.kDecidableEq
                simp [rStk, sngF, zF, initList]
                by_cases hk : k = tmF.tm.k₀
                · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
                · simp only [Function.update, hk, dite_false] <;> rfl
              · intro k' hk'; cases k' <;> simp [rStk, zF] <;> first | rfl | (rename_i k; exact absurd rfl (hk' k))
            have hkInj : Function.Injective (RK.r1 : tmF.tm.K → RK tmF) := fun _ _ h => by cases h; rfl
            obtain ⟨S_Mf', hm_f, h11⟩ := sub_reaches (rTM tmF) tmF.tm
              RK.r1 Sum.inr Sum.inr (fun | .inr v => v | _ => tmF.tm.initialState)
              (fun _ => Equiv.refl _) (.inl .retF) (.inl none) hkInj (fun _ => rfl) (fun _ => rfl)
              steps_f tmF.tm.main tmF.tm.initialState _ _ _ rfl hev_f hstk_f
            have hSMf'_eq : S_Mf' = rStk tmF [] [] [] [] [] [] x
                (sngF tmF tmF.tm.k₁ ((bitEncode (F (y ++ w))).map tmF.outputAlphabet.symm)) := by
              funext k
              let _ := tmF.tm.kDecidableEq
              cases k with
              | r1 k' =>
                have h1' := hm_f.1 k'
                change List.map id _ = _ at h1'; rw [List.map_id] at h1'
                by_cases hk : k' = tmF.tm.k₁
                · subst hk; simp [rStk, sngF, zF, haltList, Function.update] at h1' ⊢; exact h1'
                · simp [rStk, sngF, zF, haltList, Function.update, hk] at h1' ⊢; exact h1'
              | inp => exact hm_f.2 .inp (fun _ h => by cases h)
              | out => exact hm_f.2 .out (fun _ h => by cases h)
              | sZ => exact hm_f.2 .sZ (fun _ h => by cases h)
              | sW => exact hm_f.2 .sW (fun _ h => by cases h)
              | sX => exact hm_f.2 .sX (fun _ h => by cases h)
              | sTmp => exact hm_f.2 .sTmp (fun _ h => by cases h)
              | sCmp => exact hm_f.2 .sCmp (fun _ h => by cases h)
            rw [hSMf'_eq] at h11
            have h12 := r_retF tmF x (F (y ++ w)) [] (.inl none)
            rw [List.append_nil] at h12
            have h13 := r_revF tmF x (F (y ++ w)).reverse [] (.inl none)
            rw [List.reverse_reverse, List.append_nil] at h13
            have ht_f_le : tmF.time.eval (bitEncode (y ++ w)).length ≤ tmF.time.eval (3 * L) :=
              eval_mono_nat tmF.time (by
                rw [len_bitEncode_list, List.length_append]
                have : z.length = 2 * x.length + 1 + y.length := by rw [hz_eq, List.length_append, length_delimit]
                omega)
            by_cases hFx : F (y ++ w) = x
            · have hr : rFn F (z, w) = true := by simp [rFn, hux, hlen, hFx]
              rw [hr, ← hhalt_eq true]
              have h14 := r_cmpF_eq tmF x (.inl none)
              rw [hFx] at h11 h12 h13
              exact reaches_mono (reaches_trans hp2 (reaches_trans h10
                (reaches_trans h11 (reaches_trans h12 (reaches_trans h13 h14))))) (by
                have : z.length = 2 * x.length + 1 + y.length := by rw [hz_eq, List.length_append, length_delimit]
                have hMT : (3 * M + 1) * tmF.time.eval (3 * L) = 3 * (M * tmF.time.eval (3 * L)) + tmF.time.eval (3 * L) := by ring
                simp only [len_bitEncode_list, List.length_reverse, List.length_append]
                have hsf : steps_f ≤ tmF.time.eval (3 * L) := hle_f.trans ht_f_le
                have hM0 : 0 ≤ M * tmF.time.eval (3 * L) := Nat.zero_le _
                omega)
            · have hr : rFn F (z, w) = false := by simp [rFn, hux, hlen, hFx]
              rw [hr, ← hhalt_eq false]
              have h14 := r_cmpF_ne tmF (F (y ++ w)) x (.inl none) hFx
              have hFlen : 4 * (F (y ++ w)).length ≤ 2 * (M * tmF.time.eval (3 * L)) + 2 * L := by
                have hlen_be := tm2_output_len_le tmF (y ++ w)
                rw [len_bitEncode_list, len_bitEncode_list] at hlen_be
                have hyw_le : 3 * (y ++ w).length ≤ L := by
                  rw [List.length_append]
                  have : z.length = 2 * x.length + 1 + y.length := by rw [hz_eq, List.length_append, length_delimit]
                  omega
                have hmul : tmF.time.eval (3 * (y ++ w).length) * M ≤ M * tmF.time.eval (3 * L) := by
                  rw [Nat.mul_comm]
                  rw [← len_bitEncode_list (y ++ w)]
                  exact Nat.mul_le_mul_left M ht_f_le
                have hlen_be' : 3 * (F (y ++ w)).length ≤ 3 * (y ++ w).length + M * tmF.time.eval (3 * L) := by
                  exact hlen_be.trans (Nat.add_le_add_left hmul _)
                omega
              exact reaches_mono (reaches_trans hp2 (reaches_trans h10
                (reaches_trans h11 (reaches_trans h12 (reaches_trans h13 h14))))) (by
                have : z.length = 2 * x.length + 1 + y.length := by rw [hz_eq, List.length_append, length_delimit]
                have hMT : (3 * M + 1) * tmF.time.eval (3 * L) = 3 * (M * tmF.time.eval (3 * L)) + tmF.time.eval (3 * L) := by ring
                have hsf : steps_f ≤ tmF.time.eval (3 * L) := hle_f.trans ht_f_le
                simp only [len_bitEncode_list, List.length_reverse, List.length_append] at *
                omega)
          · have hr : rFn F (z, w) = false := by simp only [rFn, hux, decide_eq_false_iff_not, not_and]; exact fun h => absurd h hlen
            rw [hr, ← hhalt_eq false]
            have h10 := r_cmpLen_ne tmF (y ++ w).length x.reverse [] (bitEncode (y ++ w)) (.inl none)
              (by simpa [List.length_reverse] using hlen)
            exact reaches_mono (reaches_trans hp2 h10) (by
              have : z.length = 2 * x.length + 1 + y.length := by rw [hz_eq, List.length_append, length_delimit]
              simp only [len_bitEncode_list, List.length_reverse, List.length_append, List.length_nil] at *
              have hMT0 : 0 ≤ (3 * M + 1) * tmF.time.eval (3 * L) := Nat.zero_le _
              omega)
      change TM2OutputsInTime (rTM tmF)
        ((bitEncode (z, w)).map (Equiv.refl Bool).symm)
        (some ((bitEncode (rFn F (z, w))).map (Equiv.refl Bool).symm))
        (P_time.eval L)
      rw [TM2OutputsInTime]
      have hm : ∀ l : List Bool, List.map (⇑(Equiv.refl Bool).symm) l = l := fun l => by dsimp; exact List.map_id l
      have hmain' := Classical.choice hmain
      rw [← hinit] at hmain'
      convert hmain' using 1
      · congr 1; exact hm _
      · congr 1
  }⟩

end RTM

end PNeNPR2H3R4H1R3H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H1 := by
  intro F hF
  refine ⟨PNeNPR2H3R4H1R3H1.rFn F, PNeNPR2H3R4H1R3H1.packFn,
    PNeNPR2H3R4H1R3H1.isPolyTime_rFn hF, PNeNPR2H3R4H1R3H1.isPolyTime_packFn, ?_⟩
  intro t ht x y hx hy
  refine ⟨BitstringEncoding.delimit x ++ y, ?_, ?_, ?_⟩
  · rw [List.length_append, BitstringEncoding.length_delimit]
    have h16 : (2 * t) ^ 4 = 16 * t ^ 4 := by ring
    have h1 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t (by omega)
    omega
  · dsimp only [PNeNPR2H3R4H1R3H1.packFn]
    have hT : List.replicate t false ++ List.replicate t false = List.replicate (2 * t) false := by
      rw [← List.replicate_add]; congr 1; omega
    have hP : (List.replicate (2 ^ t) false).flatMap (fun _ => List.replicate (2 ^ t) false) =
        List.replicate (2 ^ (2 * t)) false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [List.length_flatMap]
        simp only [List.map_const', List.length_replicate, List.sum_replicate, smul_eq_mul]
        rw [← pow_add]; congr 1; omega
      · intro b hb
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨_, _, hb2⟩
        exact List.eq_of_mem_replicate hb2
    rw [hT, hP]
  · simp only [PNeNPR2H3R4H1R3H1.rFn, BitstringEncoding.undelimit_delimit, decide_eq_true_eq]
    constructor
    · rintro ⟨w, _, hw⟩
      exact ⟨w, hw⟩
    · rintro ⟨u, hlen, hFu⟩
      refine ⟨u, ?_, hlen, hFu⟩
      rw [List.length_append, BitstringEncoding.length_delimit]
      have : u.length ≤ (y ++ u).length := by simp
      omega




