import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4
-- Step ComplexityTheory.P_ne_NP.R2.H3.R4.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R4
-- Credit: @walterreade

/-! Proof of ComplexityTheory.P_ne_NP.R2.H3.R4.H2. -/

open Computability Turing ComplexityTheory StateTransition
open BitstringEncoding

namespace PNeNPR2H3R4H2

/- ### Section 1: Generic TM2 reachability and subroutine embedding -/

def Reaches (tm : FinTM2) (c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime tm.step c₁ (some c₂) m)

lemma reaches_refl (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : Reaches tm c c 0 :=
  ⟨EvalsToInTime.refl tm.step c⟩

lemma reaches_mono {tm : FinTM2} {c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m₁ m₂ : ℕ}
    (h : Reaches tm c₁ c₂ m₁) (hle : m₁ ≤ m₂) : Reaches tm c₁ c₂ m₂ := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans hle⟩⟩

lemma reaches_trans {tm : FinTM2} {c₁ c₂ c₃ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m₁ m₂ : ℕ}
    (h₁ : Reaches tm c₁ c₂ m₁) (h₂ : Reaches tm c₂ c₃ m₂) :
    Reaches tm c₁ c₃ (m₁ + m₂) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have e := EvalsToInTime.trans tm.step m₁ m₂ c₁ c₂ (some c₃) e₁ e₂
  rw [Nat.add_comm] at e
  exact ⟨e⟩

lemma reaches_step {tm : FinTM2} {c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ} (h : tm.step c₁ = some c₂) :
    Reaches tm c₁ c₂ 1 :=
  ⟨⟨⟨1, h⟩, le_refl 1⟩⟩

lemma reaches_step_trans {tm : FinTM2} {c₁ c₂ c₃ : TM2.Cfg tm.Γ tm.Λ tm.σ} {m : ℕ}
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

def liftStmt {K_M : Type} {Γ_M : K_M → Type} {Λ_M σ_M : Type} (sub : FinTM2)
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

def StkMatch (S_M : ∀ k, List (M.Γ k)) (S_sub : ∀ k, List (sub.Γ k))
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

lemma sub_reaches (kInj : Function.Injective kMap)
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

/- ### Section 2: Specification of `evalFn` and table equivalence -/

def addrVal (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2 * j + cond b 1 0) 0

def evalFn (R : (List Bool × List Bool) → Bool) : (List Bool × List Bool) → Bool
  | (code, addr) =>
    match undelimit code with
    | none => false
    | some (x, w) =>
      if addrVal addr = 0 then
        decide (w.length ≤ x.length) && R (x, w)
      else
        ((delimit x)[addrVal addr - 1]?).getD false

lemma addrVal_append (l₁ l₂ : List Bool) :
    addrVal (l₁ ++ l₂) = addrVal l₁ * 2 ^ l₂.length + addrVal l₂ := by
  have hgen : ∀ (acc : ℕ) (l : List Bool),
      l.foldl (fun j b => 2 * j + cond b 1 0) acc = acc * 2 ^ l.length + addrVal l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [addrVal]
    | cons b t ih =>
      simp only [addrVal, List.foldl_cons, List.length_cons]
      rw [ih (2 * acc + cond b 1 0), ih (2 * 0 + cond b 1 0)]
      ring
  simp only [addrVal, List.foldl_append]
  exact hgen (addrVal l₁) l₂

lemma addrVal_replicate_false (n : ℕ) : addrVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show false :: List.replicate n false = [false] ++ List.replicate n false from rfl,
      addrVal_append, ih]
    simp [addrVal]

lemma addrVal_lt (addr : List Bool) : addrVal addr < 2 ^ addr.length := by
  induction addr with
  | nil => decide
  | cons b t ih =>
    rw [show b :: t = [b] ++ t from rfl, addrVal_append, List.length_append, List.length_singleton,
      Nat.add_comm 1 t.length, pow_succ]
    have hb : addrVal [b] ≤ 1 := by cases b <;> decide
    nlinarith

lemma exists_addr_of_lt : ∀ (n j : ℕ), j < 2 ^ n →
    ∃ addr : List Bool, addr.length = n ∧ addrVal addr = j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    exact ⟨[], rfl, by simp [addrVal]; omega⟩
  | succ n ih =>
    intro j hj
    obtain ⟨addr, hlen, hval⟩ := ih (j / 2) (by rw [pow_succ] at hj; omega)
    refine ⟨addr ++ [decide (j % 2 = 1)], by simp [hlen], ?_⟩
    rw [addrVal_append, hval]
    simp only [List.length_singleton, pow_one, addrVal, List.foldl_cons, List.foldl_nil]
    by_cases hmod : j % 2 = 1 <;> simp [hmod] <;> omega

lemma delimit_inj_of_getD (x : List Bool) :
    ∀ x' : List Bool,
      (∀ i < (delimit x).length, ((delimit x')[i]?).getD false = ((delimit x)[i]?).getD false) →
      x' = x := by
  induction x with
  | nil =>
    intro x' h
    have h0 := h 0 (by simp [delimit])
    cases x' with
    | nil => rfl
    | cons b t => simp [delimit] at h0
  | cons b t ih =>
    intro x' h
    have h0 := h 0 (by simp [delimit])
    have h1 := h 1 (by simp [delimit])
    cases x' with
    | nil => simp [delimit] at h0
    | cons b' t' =>
      simp only [delimit, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h1
      have ht : t' = t := ih t' fun i hi => by
        have hi' := h (i + 2) (by simp only [delimit, List.length_cons]; omega)
        simpa [delimit] using hi'
      rw [h1, ht]

lemma pow_four_le_two_pow (t : ℕ) (ht : 16 ≤ t) : t ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 : 16 * n ≤ n ^ 2 := by nlinarith
    have h3 : 16 * n ^ 2 ≤ n ^ 3 := by
      calc 16 * n ^ 2 = n * (16 * n) := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n h2
      _ = n ^ 3 := by ring
    have h4 : 16 * n ^ 3 ≤ n ^ 4 := by
      calc 16 * n ^ 3 = n * (16 * n ^ 2) := by ring
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_left n h3
      _ = n ^ 4 := by ring
    have hexp : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    have hstep : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by omega
    calc
      (n + 1) ^ 4 ≤ 2 * n ^ 4 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

lemma two_mul_add_two_lt_pow {t m : ℕ} (ht : 16 ≤ t) (hm : 3 * m ≤ t ^ 4) :
    2 * m + 2 < 2 ^ t := by
  have h1 : t ^ 4 ≤ 2 ^ t := pow_four_le_two_pow t ht
  have h2 : 16 ^ 4 ≤ 2 ^ t := le_trans (by decide : 16 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) ht)
  omega

def makeTable (t : ℕ) (x : List Bool) : List Bool :=
  (true :: delimit x ++ List.replicate (2 ^ t) false).take (2 ^ t)

lemma makeTable_length (t : ℕ) (x : List Bool) : (makeTable t x).length = 2 ^ t := by
  simp only [makeTable, List.length_take, List.length_append, List.length_cons, List.length_replicate]
  omega

lemma makeTable_getD_zero (t : ℕ) (x : List Bool) :
    ((makeTable t x)[0]?).getD false = true := by
  simp [makeTable]

lemma makeTable_getD_succ {t j : ℕ} {x : List Bool} (_ht : 16 ≤ t) (_hx : 3 * x.length ≤ t ^ 4)
    (hj : j + 1 < 2 ^ t) :
    ((makeTable t x)[j + 1]?).getD false = ((delimit x)[j]?).getD false := by
  rw [makeTable, List.getElem?_take_of_lt hj]
  simp only [List.cons_append, List.getElem?_cons_succ]
  by_cases hjd : j < (delimit x).length
  · rw [List.getElem?_append_left hjd]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hjd),
      List.getElem?_eq_none (Nat.le_of_not_lt hjd), Option.getD_none]
    simp [List.getElem?_replicate]
    split_ifs <;> rfl

lemma evalFn_iff (R : (List Bool × List Bool) → Bool) {t : ℕ} {x : List Bool}
    (ht : 16 ≤ t) (hx : 3 * x.length ≤ t ^ 4) :
    (∃ code : List Bool, code.length ≤ (t + 1) ^ 4 ∧
      ∀ addr : List Bool, addr.length = t →
        evalFn R (code, addr) = ((makeTable t x)[addrVal addr]?).getD false) ↔
    (∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) := by
  constructor
  · rintro ⟨code, _, hcode⟩
    have h0 := hcode (List.replicate t false) (List.length_replicate)
    rw [addrVal_replicate_false, makeTable_getD_zero] at h0
    simp only [evalFn, addrVal_replicate_false, ↓reduceIte] at h0
    cases hund : undelimit code with
    | none => rw [hund] at h0; cases h0
    | some p =>
      rcases p with ⟨x', w⟩
      rw [hund] at h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      have hx' : x' = x := by
        apply delimit_inj_of_getD x x'
        intro i hi
        have hlt : i + 1 < 2 ^ t := by
          have := two_mul_add_two_lt_pow ht hx
          simp only [length_delimit] at hi
          omega
        obtain ⟨addr, hlen, hval⟩ := exists_addr_of_lt t (i + 1) hlt
        have ha := hcode addr hlen
        rw [hval, makeTable_getD_succ ht hx hlt] at ha
        simp only [evalFn, hund, hval, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at ha
        exact ha
      subst hx'
      exact ⟨w, h0.1, h0.2⟩
  · rintro ⟨w, hwlen, hRw⟩
    refine ⟨delimit x ++ w, ?_, ?_⟩
    · simp only [List.length_append, length_delimit]
      have : (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 := by ring
      omega
    · intro addr hlen
      simp only [evalFn, undelimit_delimit]
      by_cases h0 : addrVal addr = 0
      · rw [if_pos h0, h0, makeTable_getD_zero]
        simp [hwlen, hRw]
      · rw [if_neg h0]
        have hlt : addrVal addr < 2 ^ t := by rw [← hlen]; exact addrVal_lt addr
        obtain ⟨j, hj⟩ : ∃ j, addrVal addr = j + 1 := ⟨addrVal addr - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, makeTable_getD_succ ht hx (by omega)]

/- ### Section 3: Pure list helpers for BitstringEncoding, binary decrement, and halving -/

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

lemma bitEncode_listBool_length (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_listBool_cons, ih]; omega

lemma bitEncode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool_eq (b : Bool) : bitEncode b = [b] := rfl

def valLE : List Bool → ℕ
  | [] => 0
  | b :: t => cond b 1 0 + 2 * valLE t

def decLE : List Bool → List Bool
  | [] => []
  | false :: t => true :: decLE t
  | true :: t => false :: t

lemma valLE_reverse (l : List Bool) : valLE l.reverse = addrVal l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hrev : ∀ (l₁ : List Bool) (c : Bool),
        valLE (l₁ ++ [c]) = valLE l₁ + cond c 1 0 * 2 ^ l₁.length := by
      intro l₁ c
      induction l₁ with
      | nil => simp [valLE]
      | cons a s ihs =>
        simp only [List.cons_append, valLE, List.length_cons, ihs, pow_succ]
        ring
    rw [List.reverse_cons, hrev, ih, List.length_reverse,
      show b :: t = [b] ++ t from rfl, addrVal_append]
    simp only [addrVal, List.foldl_cons, List.foldl_nil]
    ring

lemma valLE_eq_zero_iff (l : List Bool) : valLE l = 0 ↔ l.all (· == false) = true := by
  induction l with
  | nil => simp [valLE]
  | cons b t ih =>
    cases b <;> simp [valLE, ih]

lemma valLE_decLE {l : List Bool} (hpos : 0 < valLE l) :
    valLE (decLE l) = valLE l - 1 ∧ (decLE l).length = l.length := by
  induction l with
  | nil => simp [valLE] at hpos
  | cons b t ih =>
    cases b with
    | false =>
      simp only [valLE, cond_false, zero_add] at hpos
      have ht : 0 < valLE t := by omega
      obtain ⟨hv, hl⟩ := ih ht
      refine ⟨?_, by simp [decLE, hl]⟩
      simp only [decLE, valLE, cond_true, cond_false, zero_add, hv]
      omega
    | true =>
      refine ⟨?_, by simp [decLE]⟩
      simp only [decLE, valLE, cond_true, cond_false, zero_add]
      omega

def halveList : List Bool → Option (List Bool)
  | [] => some []
  | _ :: _ :: t => (halveList t).map (false :: ·)
  | [_] => none

def isPowTwoLen : List Bool → List Bool → Bool
  | [], pad => decide (pad.length = 1)
  | _ :: u', pad =>
    match halveList pad with
    | none => false
    | some pad' => isPowTwoLen u' pad'

lemma halveList_some_iff : ∀ (pad pad' : List Bool),
    halveList pad = some pad' ↔
      pad.length = 2 * pad'.length ∧ pad' = List.replicate pad'.length false
  | [], pad' => by
    constructor
    · intro h; simp [halveList] at h; subst h; simp
    · rintro ⟨hlen, _⟩
      cases pad' with
      | nil => rfl
      | cons _ _ => simp at hlen
  | [_], pad' => by
    constructor
    · intro h; simp [halveList] at h
    · rintro ⟨hlen, _⟩; simp at hlen; omega
  | _ :: _ :: t, pad' => by
    constructor
    · intro h
      simp only [halveList, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨hl, hrep⟩ := (halveList_some_iff t r).mp hr
      refine ⟨by simp [hl]; omega, ?_⟩
      rw [List.length_cons, List.replicate_succ, ← hrep]
    · rintro ⟨hlen, hrep⟩
      cases pad' with
      | nil => simp at hlen
      | cons b r =>
        simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at hlen hrep
        rcases hrep with ⟨rfl, hr⟩
        have ht : halveList t = some r := (halveList_some_iff t r).mpr ⟨by omega, hr⟩
        simp [halveList, ht]

lemma isPowTwoLen_iff (u : List Bool) : ∀ pad : List Bool,
    isPowTwoLen u pad = true ↔ pad.length = 2 ^ u.length := by
  induction u with
  | nil =>
    intro pad
    simp [isPowTwoLen]
  | cons _ u' ih =>
    intro pad
    simp only [isPowTwoLen, List.length_cons, pow_succ]
    cases h : halveList pad with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hlen
      have hhalf : halveList pad = some (List.replicate (2 ^ u'.length) false) :=
        (halveList_some_iff pad _).mpr ⟨by simp [hlen, mul_comm], by simp⟩
      rw [h] at hhalf
      cases hhalf
    | some pad' =>
      obtain ⟨hl, _⟩ := (halveList_some_iff pad pad').mp h
      rw [ih pad', hl, mul_comm (2 ^ u'.length) 2]
      exact ⟨fun h' => by rw [h'], fun h' => by omega⟩

/- ### Section 4: Poly-time FinTM2 for `evalFn R` -/

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma undelimit_length : ∀ {code x w : List Bool}, undelimit code = some (x, w) →
    2 * x.length + 1 + w.length = code.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, x, w, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp; omega
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: rest, x, w, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', w'⟩, h', heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hih := undelimit_length h'
    simp only [List.length_cons] at hih ⊢
    omega

section EvalTM

inductive EvalK
  | inp | out | s1 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

instance : Fintype EvalK :=
  Fintype.ofList [.inp, .out, .s1, .s2, .s3, .s4, .s5, .s6] (fun k => by cases k <;> decide)

inductive EvalΛ
  | parseCodeEnc
  | revCodeEnc
  | decCode
  | revCode
  | decAddr
  | undelCode
  | checkZeroTrue
  | checkZeroFalse
  | clearS4Zero
  | cmpLen
  | finishXRev
  | encW
  | encXToS5
  | pushDelEnd
  | delXToR
  | retR
  | revAddrPos
  | clearWPos
  | buildDelXInit
  | buildDelX
  | decPop
  | decCopy
  | idxLoop
  | idxZeroTrue
  | idxZeroFalse
  | idxHit
  | idxMiss
  | idxMissRev
  | failClear
  | clearS1 | clearS2 | clearS3 | clearS4 | clearS5 | clearS6
  deriving DecidableEq

instance : Fintype EvalΛ :=
  Fintype.ofList
    [.parseCodeEnc, .revCodeEnc, .decCode, .revCode, .decAddr, .undelCode,
     .checkZeroTrue, .checkZeroFalse, .clearS4Zero, .cmpLen, .finishXRev,
     .encW, .encXToS5, .pushDelEnd, .delXToR, .retR,
     .revAddrPos, .clearWPos, .buildDelXInit, .buildDelX, .decPop, .decCopy,
     .idxLoop, .idxZeroTrue, .idxZeroFalse, .idxHit, .idxMiss, .idxMissRev,
     .failClear, .clearS1, .clearS2, .clearS3, .clearS4, .clearS5, .clearS6]
    (fun l => by cases l <;> decide)

variable {R : (List Bool × List Bool) → Bool}
variable (tmR : TM2ComputableInPolyTime
  (bitEncode : List Bool × List Bool → List Bool) (bitEncode : Bool → List Bool) R)

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin

abbrev evalΓ : EvalK ⊕ tmR.tm.K → Type
  | .inl _ => Bool
  | .inr k => tmR.tm.Γ k

abbrev Evalσ (sub : FinTM2) := Option Bool ⊕ sub.σ

def readEσ {sub : FinTM2} : Evalσ sub → Option Bool
  | .inl o => o
  | .inr _ => none

def evalMainStmt (l : EvalΛ) : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm) :=
  let popV (k : EvalK) (q : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.pop (.inl k) (fun _ o => .inl o) q
  let brSome (qSome qNone : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.branch (fun v => (readEσ v).isSome) qSome qNone
  let brBit (qT qF : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.branch (fun v => (readEσ v).getD false) qT qF
  let go (l' : EvalΛ) : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm) :=
    TM2.Stmt.goto (fun _ => .inl l')
  let pushBit (k : EvalK) (q : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.push (.inl k) (fun v => (readEσ v).getD false) q
  let pushC (k : EvalK) (b : Bool) (q : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.push (.inl k) (fun _ => b) q
  let pushR (f : Evalσ tmR.tm → Bool) (q : TM2.Stmt (evalΓ tmR) (EvalΛ ⊕ tmR.tm.Λ) (Evalσ tmR.tm)) :=
    TM2.Stmt.push (.inr tmR.tm.k₀) (fun v => tmR.inputAlphabet.symm (f v)) q
  match l with
  | .parseCodeEnc =>
    popV .inp <| brSome
      (brBit (popV .inp <| pushBit .s1 <| go .parseCodeEnc) (go .revCodeEnc))
      (go .revCodeEnc)
  | .revCodeEnc =>
    popV .s1 <| brSome (pushBit .s2 <| go .revCodeEnc) (go .decCode)
  | .decCode =>
    popV .s2 <| brSome (popV .s2 <| pushBit .s1 <| popV .s2 <| go .decCode) (go .revCode)
  | .revCode =>
    popV .s1 <| brSome (pushBit .s2 <| go .revCode) (go .decAddr)
  | .decAddr =>
    popV .inp <| brSome (popV .inp <| pushBit .s3 <| popV .inp <| go .decAddr) (go .undelCode)
  | .undelCode =>
    popV .s2 <| brSome
      (brBit
        (popV .s2 <| brSome (pushBit .s1 <| go .undelCode) (go .failClear))
        (go .checkZeroTrue))
      (go .failClear)
  | .checkZeroTrue =>
    popV .s3 <| brSome
      (brBit (pushC .s4 true <| go .checkZeroFalse) (pushC .s4 false <| go .checkZeroTrue))
      (go .clearS4Zero)
  | .checkZeroFalse =>
    popV .s3 <| brSome (pushBit .s4 <| go .checkZeroFalse) (go .revAddrPos)
  | .clearS4Zero =>
    popV .s4 <| brSome (go .clearS4Zero) (go .cmpLen)
  | .cmpLen =>
    popV .s2 <| brSome
      (pushBit .s4 <| popV .s1 <| brSome (pushBit .s3 <| go .cmpLen) (go .failClear))
      (go .finishXRev)
  | .finishXRev =>
    popV .s1 <| brSome (pushBit .s3 <| go .finishXRev) (go .encW)
  | .encW =>
    popV .s4 <| brSome
      (pushR (fun _ => false) <| pushR (fun v => (readEσ v).getD false) <|
        pushR (fun _ => true) <| go .encW)
      (go .encXToS5)
  | .encXToS5 =>
    popV .s3 <| brSome
      (pushC .s5 true <| pushBit .s5 <| pushC .s5 false <| go .encXToS5)
      (go .pushDelEnd)
  | .pushDelEnd =>
    pushR (fun _ => false) <| go .delXToR
  | .delXToR =>
    popV .s5 <| brSome
      (pushR (fun v => (readEσ v).getD false) <| pushR (fun _ => true) <| go .delXToR)
      (TM2.Stmt.load (fun _ => .inr tmR.tm.initialState) <| TM2.Stmt.goto (fun _ => .inr tmR.tm.main))
  | .retR =>
    TM2.Stmt.pop (.inr tmR.tm.k₁) (fun _ o => .inl (o.map tmR.outputAlphabet)) <|
      pushBit .out <| TM2.Stmt.load (fun _ => .inl none) <| TM2.Stmt.halt
  | .revAddrPos =>
    popV .s4 <| brSome (pushBit .s3 <| go .revAddrPos) (go .clearWPos)
  | .clearWPos =>
    popV .s2 <| brSome (go .clearWPos) (go .buildDelXInit)
  | .buildDelXInit =>
    pushC .s5 false <| go .buildDelX
  | .buildDelX =>
    popV .s1 <| brSome (pushBit .s5 <| pushC .s5 true <| go .buildDelX) (go .decPop)
  | .decPop =>
    popV .s3 <| brSome
      (brBit (pushC .s4 false <| go .decCopy) (pushC .s4 true <| go .decPop))
      (go .decCopy)
  | .decCopy =>
    popV .s4 <| brSome (pushBit .s3 <| go .decCopy) (go .idxLoop)
  | .idxLoop =>
    popV .s5 <| brSome (pushBit .s6 <| go .idxZeroTrue) (go .failClear)
  | .idxZeroTrue =>
    popV .s3 <| brSome
      (brBit (pushC .s4 true <| go .idxZeroFalse) (pushC .s4 false <| go .idxZeroTrue))
      (go .idxHit)
  | .idxZeroFalse =>
    popV .s3 <| brSome (pushBit .s4 <| go .idxZeroFalse) (go .idxMiss)
  | .idxHit =>
    popV .s6 <| pushBit .out <| go .clearS1
  | .idxMiss =>
    popV .s6 <| go .idxMissRev
  | .idxMissRev =>
    popV .s4 <| brSome (pushBit .s3 <| go .idxMissRev) (go .decPop)
  | .failClear =>
    pushC .out false <| go .clearS1
  | .clearS1 => popV .s1 <| brSome (go .clearS1) (go .clearS2)
  | .clearS2 => popV .s2 <| brSome (go .clearS2) (go .clearS3)
  | .clearS3 => popV .s3 <| brSome (go .clearS3) (go .clearS4)
  | .clearS4 => popV .s4 <| brSome (go .clearS4) (go .clearS5)
  | .clearS5 => popV .s5 <| brSome (go .clearS5) (go .clearS6)
  | .clearS6 => popV .s6 <| brSome (go .clearS6) (TM2.Stmt.load (fun _ => .inl none) <| TM2.Stmt.halt)

def evalTM : FinTM2 where
  K := EvalK ⊕ tmR.tm.K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := evalΓ tmR
  Λ := EvalΛ ⊕ tmR.tm.Λ
  main := .inl .parseCodeEnc
  ΛFin := inferInstance
  σ := Evalσ tmR.tm
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := fun
    | .inl l => evalMainStmt tmR l
    | .inr l =>
      liftStmt (Γ_M := evalΓ tmR) tmR.tm Sum.inr Sum.inr Sum.inr
        (fun | .inr s => s | .inl _ => tmR.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retR) (.inl none) (tmR.tm.m l)

def evalStk (a b c d e f g h : List Bool) (r : ∀ k, List (tmR.tm.Γ k)) :
    ∀ k : EvalK ⊕ tmR.tm.K, List (evalΓ tmR k)
  | .inl .inp => a
  | .inl .out => b
  | .inl .s1 => c
  | .inl .s2 => d
  | .inl .s3 => e
  | .inl .s4 => f
  | .inl .s5 => g
  | .inl .s6 => h
  | .inr k => r k

private lemma evalStk_upd_inp (a a' b c d e f g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .inp) a' =
      evalStk tmR a' b c d e f g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_out (a b b' c d e f g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .out) b' =
      evalStk tmR a b' c d e f g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s1 (a b c c' d e f g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s1) c' =
      evalStk tmR a b c' d e f g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s2 (a b c d d' e f g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s2) d' =
      evalStk tmR a b c d' e f g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s3 (a b c d e e' f g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s3) e' =
      evalStk tmR a b c d e' f g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s4 (a b c d e f f' g h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s4) f' =
      evalStk tmR a b c d e f' g h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s5 (a b c d e f g g' h r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s5) g' =
      evalStk tmR a b c d e f g' h r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_s6 (a b c d e f g h h' r) :
    Function.update (evalStk tmR a b c d e f g h r) (.inl .s6) h' =
      evalStk tmR a b c d e f g h' r := by
  funext k; rcases k with k | k <;> [cases k <;> rfl; rfl]

private lemma evalStk_upd_r (a b c d e f g h r) (k : tmR.tm.K) (v : List (tmR.tm.Γ k)) :
    Function.update (evalStk tmR a b c d e f g h r) (.inr k) v =
      evalStk tmR a b c d e f g h (Function.update r k v) := by
  funext x
  rcases x with x | x
  · cases x <;> rfl
  · by_cases hx : x = k
    · subst hx; simp [Function.update, evalStk]
    · simp [Function.update, evalStk, hx]

private def rZero : ∀ k, List (tmR.tm.Γ k) := fun _ => []

private def rSingle (k₀ : tmR.tm.K) (l : List (tmR.tm.Γ k₀)) : ∀ k, List (tmR.tm.Γ k) :=
  Function.update (rZero tmR) k₀ l

private lemma rSingle_nil (k₀ : tmR.tm.K) : rSingle tmR k₀ [] = rZero tmR := by
  funext k
  by_cases hk : k = k₀
  · subst hk; simp [rSingle, rZero]
  · simp [rSingle, rZero, hk]

private lemma evalStep_inl (l : EvalΛ) (v : Evalσ tmR.tm) (S : ∀ k, List (evalΓ tmR k)) :
    TM2.step (evalTM tmR).m ⟨some (.inl l), v, S⟩ =
      some (TM2.stepAux (evalMainStmt tmR l) v S) := rfl

private lemma reach_clearS6 (b h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS6), v, evalStk tmR [] b [] [] [] [] [] h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (h.length + 1) := by
  induction h generalizing v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s6, readEσ]; rfl)
  | cons x t ih =>
    refine reaches_step_trans ?_ (ih (.inl (some x)))
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s6, readEσ]; rfl

private lemma reach_clearS5 (b g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS5), v, evalStk tmR [] b [] [] [] [] g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (g.length + h.length + 2) := by
  induction g generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clearS6 tmR b h (.inl none))) (by omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, readEσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, readEσ]; rfl

private lemma reach_clearS4 (b f g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS4), v, evalStk tmR [] b [] [] [] f g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (f.length + g.length + h.length + 3) := by
  induction f generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clearS5 tmR b g h (.inl none))) (by omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl

private lemma reach_clearS3 (b e f g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS3), v, evalStk tmR [] b [] [] e f g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (e.length + f.length + g.length + h.length + 4) := by
  induction e generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clearS4 tmR b f g h (.inl none))) (by omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl

private lemma reach_clearS2 (b d e f g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS2), v, evalStk tmR [] b [] d e f g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (d.length + e.length + f.length + g.length + h.length + 5) := by
  induction d generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clearS3 tmR b e f g h (.inl none))) (by omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl

private lemma reach_clearS1 (b c d e f g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS1), v, evalStk tmR [] b c d e f g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] b [] [] [] [] [] [] (rZero tmR)⟩
      (c.length + d.length + e.length + f.length + g.length + h.length + 6) := by
  induction c generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_clearS2 tmR b d e f g h (.inl none))) (by omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl

private lemma reach_failClear (c d e f g h : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .failClear), v, evalStk tmR [] [] c d e f g h (rZero tmR)⟩
      ⟨none, .inl none, evalStk tmR [] [false] [] [] [] [] [] [] (rZero tmR)⟩
      (c.length + d.length + e.length + f.length + g.length + h.length + 7) := by
  refine reaches_mono (reaches_step_trans ?_ (reach_clearS1 tmR [false] c d e f g h v)) (by omega)
  simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_out]; rfl

private lemma reach_parseCodeEnc (l rest acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .parseCodeEnc), v, evalStk tmR (delimit l ++ rest) [] acc [] [] [] [] [] (rZero tmR)⟩
      ⟨some (.inl .revCodeEnc), .inl (some false),
        evalStk tmR rest [] (l.reverse ++ acc) [] [] [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, delimit, evalStk, evalStk_upd_inp, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, delimit, evalStk, evalStk_upd_inp, evalStk_upd_s1, readEσ]; rfl

private lemma reach_revCodeEnc (inp l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .revCodeEnc), v, evalStk tmR inp [] l acc [] [] [] [] (rZero tmR)⟩
      ⟨some (.inl .decCode), .inl none,
        evalStk tmR inp [] [] (l.reverse ++ acc) [] [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, readEσ]; rfl

private lemma reach_decCode (inp l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .decCode), v, evalStk tmR inp [] acc (bitEncode l) [] [] [] [] (rZero tmR)⟩
      ⟨some (.inl .revCode), .inl none,
        evalStk tmR inp [] (l.reverse ++ acc) [] [] [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, bitEncode_listBool_nil, evalStk, evalStk_upd_s2, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some false)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, bitEncode_listBool_cons, evalStk, evalStk_upd_s1, evalStk_upd_s2, readEσ]; rfl

private lemma reach_revCode (inp l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .revCode), v, evalStk tmR inp [] l acc [] [] [] [] (rZero tmR)⟩
      ⟨some (.inl .decAddr), .inl none,
        evalStk tmR inp [] [] (l.reverse ++ acc) [] [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, readEσ]; rfl

private lemma reach_decAddr (code l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .decAddr), v, evalStk tmR (bitEncode l) [] [] code acc [] [] [] (rZero tmR)⟩
      ⟨some (.inl .undelCode), .inl none,
        evalStk tmR [] [] [] code (l.reverse ++ acc) [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, bitEncode_listBool_nil, evalStk, evalStk_upd_inp, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some false)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, bitEncode_listBool_cons, evalStk, evalStk_upd_inp, evalStk_upd_s3, readEσ]; rfl

private lemma reach_undelCode_some :
    ∀ (code x w acc s3 : List Bool) (v : Evalσ tmR.tm),
      undelimit code = some (x, w) →
      ∃ v', Reaches (evalTM tmR)
        ⟨some (.inl .undelCode), v, evalStk tmR [] [] acc code s3 [] [] [] (rZero tmR)⟩
        ⟨some (.inl .checkZeroTrue), v',
          evalStk tmR [] [] (x.reverse ++ acc) w s3 [] [] [] (rZero tmR)⟩
        (code.length + 1)
  | [], _, _, _, _, _, h => by simp [undelimit] at h
  | false :: rest, x, w, acc, s3, v, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨.inl (some false), reaches_mono (reaches_step ?_) (by simp)⟩
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl
  | [true], _, _, _, _, _, h => by simp [undelimit] at h
  | true :: b :: rest, x, w, acc, s3, v, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', w'⟩, h', heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨v', hr⟩ := reach_undelCode_some rest x' w' (b :: acc) s3 (.inl (some b)) h'
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ⟨v', reaches_mono (reaches_step_trans ?_ hr) (by simp only [List.length_cons]; omega)⟩
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, readEσ]; rfl

private lemma reach_undelCode_none :
    ∀ (code acc s3 : List Bool) (v : Evalσ tmR.tm),
      undelimit code = none →
      Reaches (evalTM tmR)
        ⟨some (.inl .undelCode), v, evalStk tmR [] [] acc code s3 [] [] [] (rZero tmR)⟩
        ⟨none, .inl none, evalStk tmR [] [false] [] [] [] [] [] [] (rZero tmR)⟩
        (acc.length + 2 * code.length + s3.length + 10)
  | [], acc, s3, v, _ => by
    refine reaches_mono (reaches_step_trans ?_ (reach_failClear tmR acc [] s3 [] [] [] (.inl none))) (by simp only [List.length_nil]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl
  | false :: _, _, _, _, h => by simp [undelimit] at h
  | [true], acc, s3, v, _ => by
    refine reaches_mono (reaches_step_trans ?_ (reach_failClear tmR acc [] s3 [] [] [] (.inl none))) (by simp only [List.length_cons, List.length_nil]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl
  | true :: b :: rest, acc, s3, v, h => by
    simp only [undelimit, Option.map_eq_none_iff] at h
    have hr := reach_undelCode_none rest (b :: acc) s3 (.inl (some b)) h
    refine reaches_mono (reaches_step_trans ?_ hr) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, readEσ]; rfl

private lemma reach_checkZeroFalse (c d l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .checkZeroFalse), v, evalStk tmR [] [] c d l acc [] [] (rZero tmR)⟩
      ⟨some (.inl .revAddrPos), .inl none,
        evalStk tmR [] [] c d [] (l.reverse ++ acc) [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_checkZeroTrue (c d l acc : List Bool) (v : Evalσ tmR.tm) :
    (l.all (· == false) = true →
      Reaches (evalTM tmR)
        ⟨some (.inl .checkZeroTrue), v, evalStk tmR [] [] c d l acc [] [] (rZero tmR)⟩
        ⟨some (.inl .clearS4Zero), .inl none,
          evalStk tmR [] [] c d [] (l.reverse ++ acc) [] [] (rZero tmR)⟩
        (l.length + 1)) ∧
    (l.all (· == false) = false →
      Reaches (evalTM tmR)
        ⟨some (.inl .checkZeroTrue), v, evalStk tmR [] [] c d l acc [] [] (rZero tmR)⟩
        ⟨some (.inl .revAddrPos), .inl none,
          evalStk tmR [] [] c d [] (l.reverse ++ acc) [] [] (rZero tmR)⟩
        (l.length + 1)) := by
  induction l generalizing acc v with
  | nil =>
    constructor
    · intro _
      exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl)
    · intro h; simp at h
  | cons b t ih =>
    cases b with
    | false =>
      have hih := ih (false :: acc) (.inl (some false))
      constructor
      · intro hall
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hall
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (hih.1 hall)) (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl
      · intro hall
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hall
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (hih.2 hall)) (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl
    | true =>
      constructor
      · intro h; simp at h
      · intro _
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (reach_checkZeroFalse tmR c d t (true :: acc) (.inl (some true))))
          (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_clearS4Zero (c d f : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearS4Zero), v, evalStk tmR [] [] c d [] f [] [] (rZero tmR)⟩
      ⟨some (.inl .cmpLen), .inl none, evalStk tmR [] [] c d [] [] [] [] (rZero tmR)⟩
      (f.length + 1) := by
  induction f generalizing v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl)
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl

private lemma reach_finishXRev (xs xr wr : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .finishXRev), v, evalStk tmR [] [] xs [] xr wr [] [] (rZero tmR)⟩
      ⟨some (.inl .encW), .inl none,
        evalStk tmR [] [] [] [] (xs.reverse ++ xr) wr [] [] (rZero tmR)⟩
      (xs.length + 1) := by
  induction xs generalizing xr v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: xr) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s3, readEσ]; rfl

private lemma reach_cmpLen_le (ws : List Bool) :
    ∀ (xs xr wr : List Bool) (v : Evalσ tmR.tm),
      ws.length ≤ xs.length →
      Reaches (evalTM tmR)
        ⟨some (.inl .cmpLen), v, evalStk tmR [] [] xs ws xr wr [] [] (rZero tmR)⟩
        ⟨some (.inl .encW), .inl none,
          evalStk tmR [] [] [] [] (xs.reverse ++ xr) (ws.reverse ++ wr) [] [] (rZero tmR)⟩
        (xs.length + ws.length + 2) := by
  induction ws with
  | nil =>
    intro xs xr wr v _
    refine reaches_mono (reaches_step_trans ?_ (reach_finishXRev tmR xs xr wr (.inl none))) (by simp only [List.length_nil]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl
  | cons bw wt ih =>
    intro xs xr wr v hle
    cases xs with
    | nil => simp at hle
    | cons bx xt =>
      simp only [List.length_cons] at hle
      have hih := ih xt (bx :: xr) (bw :: wr) (.inl (some bx)) (by omega)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
      simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, evalStk_upd_s3,
        evalStk_upd_s4, readEσ]; rfl

private lemma reach_cmpLen_gt (ws : List Bool) :
    ∀ (xs xr wr : List Bool) (v : Evalσ tmR.tm),
      xs.length < ws.length →
      Reaches (evalTM tmR)
        ⟨some (.inl .cmpLen), v, evalStk tmR [] [] xs ws xr wr [] [] (rZero tmR)⟩
        ⟨none, .inl none, evalStk tmR [] [false] [] [] [] [] [] [] (rZero tmR)⟩
        (2 * xs.length + ws.length + xr.length + wr.length + 10) := by
  induction ws with
  | nil => intro xs _ _ _ hlt; simp at hlt
  | cons bw wt ih =>
    intro xs xr wr v hlt
    cases xs with
    | nil =>
      refine reaches_mono (reaches_step_trans ?_ (reach_failClear tmR [] wt xr (bw :: wr) [] [] (.inl none)))
        (by simp only [List.length_cons, List.length_nil]; omega)
      simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, evalStk_upd_s4, readEσ]; rfl
    | cons bx xt =>
      simp only [List.length_cons] at hlt
      have hih := ih xt (bx :: xr) (bw :: wr) (.inl (some bx)) (by omega)
      refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
      simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s2, evalStk_upd_s3,
        evalStk_upd_s4, readEσ]; rfl

private lemma reach_encW (x l : List Bool) (acc : List (tmR.tm.Γ tmR.tm.k₀)) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .encW), v, evalStk tmR [] [] [] [] x l [] [] (rSingle tmR tmR.tm.k₀ acc)⟩
      ⟨some (.inl .encXToS5), .inl none,
        evalStk tmR [] [] [] [] x [] [] []
          (rSingle tmR tmR.tm.k₀ ((bitEncode l.reverse).map tmR.inputAlphabet.symm ++ acc))⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ, bitEncode_listBool_nil]; rfl)
  | cons b t ih =>
    have hbit : bitEncode (b :: t).reverse = bitEncode t.reverse ++ [true, b, false] := by
      have hgen : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => rfl
        | cons a s ihs => simp [bitEncode_listBool_cons, ihs]
      rw [List.reverse_cons, hgen]
      rfl
    have hih := ih (tmR.inputAlphabet.symm true :: tmR.inputAlphabet.symm b :: tmR.inputAlphabet.symm false :: acc)
      (.inl (some b))
    rw [hbit, List.map_append, List.append_assoc]
    refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, evalStk_upd_r, rSingle, readEσ]; rfl

private lemma reach_encXToS5 (l acc : List Bool) (r : ∀ k, List (tmR.tm.Γ k)) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .encXToS5), v, evalStk tmR [] [] [] [] l [] acc [] r⟩
      ⟨some (.inl .pushDelEnd), .inl none,
        evalStk tmR [] [] [] [] [] [] ((bitEncode l).reverse ++ acc) [] r⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ, bitEncode_listBool_nil]; rfl)
  | cons b t ih =>
    have hih := ih (false :: b :: true :: acc) (.inl (some b))
    have hrev : (bitEncode (b :: t)).reverse ++ acc = (bitEncode t).reverse ++ (false :: b :: true :: acc) := by
      simp [bitEncode_listBool_cons, List.reverse_cons, List.append_assoc]
    rw [hrev]
    refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s5, readEσ]; rfl

private lemma reach_delXToR (l : List Bool) (acc : List (tmR.tm.Γ tmR.tm.k₀)) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .delXToR), v, evalStk tmR [] [] [] [] [] [] l []
        (rSingle tmR tmR.tm.k₀ (tmR.inputAlphabet.symm false :: acc))⟩
      ⟨some (.inr tmR.tm.main), .inr tmR.tm.initialState,
        evalStk tmR [] [] [] [] [] [] [] []
          (rSingle tmR tmR.tm.k₀ ((delimit l.reverse).map tmR.inputAlphabet.symm ++ acc))⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, readEσ, delimit]; rfl)
  | cons b t ih =>
    have hgen : ∀ (s : List Bool) (tail : List (tmR.tm.Γ tmR.tm.k₀)),
        Reaches (evalTM tmR)
          ⟨some (.inl .delXToR), v, evalStk tmR [] [] [] [] [] [] s [] (rSingle tmR tmR.tm.k₀ tail)⟩
          ⟨some (.inr tmR.tm.main), .inr tmR.tm.initialState,
            evalStk tmR [] [] [] [] [] [] [] []
              (rSingle tmR tmR.tm.k₀ (s.reverse.flatMap (fun c => [tmR.inputAlphabet.symm true, tmR.inputAlphabet.symm c]) ++ tail))⟩
          (s.length + 1) := by
      intro s
      induction s generalizing v with
      | nil =>
        intro tail
        exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, readEσ]; rfl)
      | cons c u ihu =>
        intro tail
        have hstep := ihu (.inl (some c)) (tmR.inputAlphabet.symm true :: tmR.inputAlphabet.symm c :: tail)
        have hfm : (c :: u).reverse.flatMap (fun d => [tmR.inputAlphabet.symm true, tmR.inputAlphabet.symm d]) ++ tail =
            u.reverse.flatMap (fun d => [tmR.inputAlphabet.symm true, tmR.inputAlphabet.symm d]) ++
              (tmR.inputAlphabet.symm true :: tmR.inputAlphabet.symm c :: tail) := by
          simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
        rw [hfm]
        refine reaches_mono (reaches_step_trans ?_ hstep) (by simp only [List.length_cons]; omega)
        let _ := tmR.tm.kDecidableEq
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, evalStk_upd_r, rSingle, readEσ]; rfl
    have hdel_eq : ∀ s : List Bool,
        (delimit s).map tmR.inputAlphabet.symm =
          s.flatMap (fun c => [tmR.inputAlphabet.symm true, tmR.inputAlphabet.symm c]) ++ [tmR.inputAlphabet.symm false] := by
      intro s
      induction s with
      | nil => rfl
      | cons c u ihu => simp [delimit, ihu]
    have hmain := hgen (b :: t) (tmR.inputAlphabet.symm false :: acc)
    rw [hdel_eq (b :: t).reverse, List.append_assoc]
    simpa using hmain

private lemma reach_revAddrPos (xrev w l acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .revAddrPos), v, evalStk tmR [] [] xrev w acc l [] [] (rZero tmR)⟩
      ⟨some (.inl .clearWPos), .inl none,
        evalStk tmR [] [] xrev w (l.reverse ++ acc) [] [] [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_clearWPos (xrev w s3 : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .clearWPos), v, evalStk tmR [] [] xrev w s3 [] [] [] (rZero tmR)⟩
      ⟨some (.inl .buildDelXInit), .inl none,
        evalStk tmR [] [] xrev [] s3 [] [] [] (rZero tmR)⟩
      (w.length + 1) := by
  induction w generalizing v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl)
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s2, readEσ]; rfl

private lemma reach_buildDelX (l s3 acc : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .buildDelX), v, evalStk tmR [] [] l [] s3 [] acc [] (rZero tmR)⟩
      ⟨some (.inl .decPop), .inl none,
        evalStk tmR [] [] [] [] s3 [] (l.reverse.flatMap (fun b => [true, b]) ++ acc) [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, readEσ]; rfl)
  | cons b t ih =>
    have hfm : (b :: t).reverse.flatMap (fun c => [true, c]) ++ acc =
        t.reverse.flatMap (fun c => [true, c]) ++ (true :: b :: acc) := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    refine reaches_mono (reaches_step_trans ?_ (ih (true :: b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s1, evalStk_upd_s5, readEσ]; rfl

private lemma flatMap_delimit_eq (x : List Bool) :
    x.flatMap (fun b => [true, b]) ++ [false] = delimit x := by
  induction x with
  | nil => rfl
  | cons b t ih => simp [delimit, ih]

private lemma reach_decCopy (s3 s4 dx : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .decCopy), v, evalStk tmR [] [] [] [] s3 s4 dx [] (rZero tmR)⟩
      ⟨some (.inl .idxLoop), .inl none,
        evalStk tmR [] [] [] [] (s4.reverse ++ s3) [] dx [] (rZero tmR)⟩
      (s4.length + 1) := by
  induction s4 generalizing s3 v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: s3) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_decPop (s3 s4 dx : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .decPop), v, evalStk tmR [] [] [] [] s3 s4 dx [] (rZero tmR)⟩
      ⟨some (.inl .idxLoop), .inl none,
        evalStk tmR [] [] [] [] (s4.reverse ++ decLE s3) [] dx [] (rZero tmR)⟩
      (2 * s3.length + s4.length + 2) := by
  induction s3 generalizing s4 v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_decCopy tmR [] s4 dx (.inl none))) (by simp only [List.length_nil]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl
  | cons b t ih =>
    cases b with
    | false =>
      have hih := ih (true :: s4) (.inl (some false))
      have heq : (true :: s4).reverse ++ decLE t = s4.reverse ++ decLE (false :: t) := by
        simp [decLE, List.reverse_cons, List.append_assoc]
      rw [heq] at hih
      refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
      simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl
    | true =>
      have hcp := reach_decCopy tmR t (false :: s4) dx (.inl (some true))
      have heq : (false :: s4).reverse ++ t = s4.reverse ++ decLE (true :: t) := by
        simp [decLE, List.reverse_cons, List.append_assoc]
      rw [heq] at hcp
      refine reaches_mono (reaches_step_trans ?_ hcp) (by simp only [List.length_cons]; omega)
      simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_idxZeroFalse (l acc dx s6 : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .idxZeroFalse), v, evalStk tmR [] [] [] [] l acc dx s6 (rZero tmR)⟩
      ⟨some (.inl .idxMiss), .inl none,
        evalStk tmR [] [] [] [] [] (l.reverse ++ acc) dx s6 (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_idxZeroTrue (l acc dx s6 : List Bool) (v : Evalσ tmR.tm) :
    (l.all (· == false) = true →
      Reaches (evalTM tmR)
        ⟨some (.inl .idxZeroTrue), v, evalStk tmR [] [] [] [] l acc dx s6 (rZero tmR)⟩
        ⟨some (.inl .idxHit), .inl none,
          evalStk tmR [] [] [] [] [] (l.reverse ++ acc) dx s6 (rZero tmR)⟩
        (l.length + 1)) ∧
    (l.all (· == false) = false →
      Reaches (evalTM tmR)
        ⟨some (.inl .idxZeroTrue), v, evalStk tmR [] [] [] [] l acc dx s6 (rZero tmR)⟩
        ⟨some (.inl .idxMiss), .inl none,
          evalStk tmR [] [] [] [] [] (l.reverse ++ acc) dx s6 (rZero tmR)⟩
        (l.length + 1)) := by
  induction l generalizing acc v with
  | nil =>
    constructor
    · intro _; exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, readEσ]; rfl)
    · intro h; simp at h
  | cons b t ih =>
    cases b with
    | false =>
      have hih := ih (false :: acc) (.inl (some false))
      constructor
      · intro hall
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hall
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (hih.1 hall)) (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl
      · intro hall
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hall
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (hih.2 hall)) (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl
    | true =>
      constructor
      · intro h; simp at h
      · intro _
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        refine reaches_mono (reaches_step_trans ?_ (reach_idxZeroFalse tmR t (true :: acc) dx s6 (.inl (some true))))
          (by simp only [List.length_cons]; omega)
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_idxMissRev (l acc dx : List Bool) (v : Evalσ tmR.tm) :
    Reaches (evalTM tmR)
      ⟨some (.inl .idxMissRev), v, evalStk tmR [] [] [] [] acc l dx [] (rZero tmR)⟩
      ⟨some (.inl .decPop), .inl none,
        evalStk tmR [] [] [] [] (l.reverse ++ acc) [] dx [] (rZero tmR)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s4, readEσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s3, evalStk_upd_s4, readEσ]; rfl

private lemma reach_idxLoop (dx : List Bool) :
    ∀ (s3 : List Bool) (v : Evalσ tmR.tm),
      Reaches (evalTM tmR)
        ⟨some (.inl .idxLoop), v, evalStk tmR [] [] [] [] s3 [] dx [] (rZero tmR)⟩
        ⟨none, .inl none, evalStk tmR [] [(dx[valLE s3]?).getD false] [] [] [] [] [] [] (rZero tmR)⟩
        ((dx.length + 1) * (4 * s3.length + 10) + dx.length + s3.length + 10) := by
  induction dx with
  | nil =>
    intro s3 v
    refine reaches_mono (reaches_step_trans ?_ (reach_failClear tmR [] [] s3 [] [] [] (.inl none))) (by simp only [List.length_nil]; omega)
    simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, readEσ]; rfl
  | cons c dx' ih =>
    intro s3 v
    by_cases h0 : valLE s3 = 0
    · have hall : s3.all (· == false) = true := (valLE_eq_zero_iff s3).mp h0
      have h1 : (evalTM tmR).step ⟨some (.inl .idxLoop), v, evalStk tmR [] [] [] [] s3 [] (c :: dx') [] (rZero tmR)⟩ =
          some ⟨some (.inl .idxZeroTrue), .inl (some c), evalStk tmR [] [] [] [] s3 [] dx' [c] (rZero tmR)⟩ := by
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, evalStk_upd_s6, readEσ]; rfl
      have h2 := (reach_idxZeroTrue tmR s3 [] dx' [c] (.inl (some c))).1 hall
      simp only [List.append_nil] at h2
      have h3 : (evalTM tmR).step ⟨some (.inl .idxHit), .inl none, evalStk tmR [] [] [] [] [] s3.reverse dx' [c] (rZero tmR)⟩ =
          some ⟨some (.inl .clearS1), .inl (some c), evalStk tmR [] [c] [] [] [] s3.reverse dx' [] (rZero tmR)⟩ := by
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s6, evalStk_upd_out, readEσ]; rfl
      have h4 := reach_clearS1 tmR [c] [] [] [] s3.reverse dx' [] (.inl (some c))
      rw [h0]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      refine reaches_mono (reaches_step_trans h1 (reaches_trans h2 (reaches_step_trans h3 h4))) ?_
      simp only [List.length_nil, List.length_reverse, List.length_cons]
      nlinarith
    · have hpos : 0 < valLE s3 := Nat.pos_of_ne_zero h0
      have hall : s3.all (· == false) = false := by
        cases h : s3.all (· == false)
        · rfl
        · exact absurd ((valLE_eq_zero_iff s3).mpr h) h0
      have h1 : (evalTM tmR).step ⟨some (.inl .idxLoop), v, evalStk tmR [] [] [] [] s3 [] (c :: dx') [] (rZero tmR)⟩ =
          some ⟨some (.inl .idxZeroTrue), .inl (some c), evalStk tmR [] [] [] [] s3 [] dx' [c] (rZero tmR)⟩ := by
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5, evalStk_upd_s6, readEσ]; rfl
      have h2 := (reach_idxZeroTrue tmR s3 [] dx' [c] (.inl (some c))).2 hall
      simp only [List.append_nil] at h2
      have h3 : (evalTM tmR).step ⟨some (.inl .idxMiss), .inl none, evalStk tmR [] [] [] [] [] s3.reverse dx' [c] (rZero tmR)⟩ =
          some ⟨some (.inl .idxMissRev), .inl (some c), evalStk tmR [] [] [] [] [] s3.reverse dx' [] (rZero tmR)⟩ := by
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s6]; rfl
      have h4 := reach_idxMissRev tmR s3.reverse [] dx' (.inl (some c))
      simp only [List.append_nil, List.reverse_reverse] at h4
      have h5 := reach_decPop tmR s3 [] dx' (.inl none)
      simp only [List.reverse_nil, List.nil_append] at h5
      obtain ⟨hv, hlen⟩ := valLE_decLE hpos
      have h6 := ih (decLE s3) (.inl none)
      have hget : ((c :: dx')[valLE s3]?).getD false = (dx'[valLE (decLE s3)]?).getD false := by
        obtain ⟨k, hk⟩ : ∃ k, valLE s3 = k + 1 := ⟨valLE s3 - 1, by omega⟩
        rw [hv, hk, Nat.add_sub_cancel]
        rfl
      rw [hget]
      refine reaches_mono
        (reaches_step_trans h1 (reaches_trans h2 (reaches_step_trans h3 (reaches_trans h4 (reaches_trans h5 h6))))) ?_
      simp only [List.length_reverse, List.length_cons, List.length_nil, hlen]
      nlinarith

lemma evalTM_reaches (code addr : List Bool) :
    let L := (bitEncode (code, addr)).length
    Reaches (evalTM tmR)
      (initList (evalTM tmR) (bitEncode (code, addr)))
      (haltList (evalTM tmR) [evalFn R (code, addr)])
      (tmR.time.eval L + 20 * (L + 1) ^ 2 + 100) := by
  intro L
  have hL : L = 6 * code.length + 3 * addr.length + 1 := by
    simp only [L, bitEncode_prod_eq, List.length_append, length_delimit, bitEncode_listBool_length]
    omega
  have hinit : initList (evalTM tmR) (bitEncode (code, addr)) =
      ⟨some (.inl .parseCodeEnc), .inl none,
        evalStk tmR (delimit (bitEncode code) ++ bitEncode addr) [] [] [] [] [] [] [] (rZero tmR)⟩ := by
    simp only [initList, evalTM, bitEncode_prod_eq]
    congr 1
    funext k
    rcases k with k | k
    · cases k <;> rfl
    · rfl
  have hhalt : ∀ ans : Bool, haltList (evalTM tmR) [ans] =
      ⟨none, .inl none, evalStk tmR [] [ans] [] [] [] [] [] [] (rZero tmR)⟩ := by
    intro ans
    simp only [haltList, evalTM]
    congr 1
    funext k
    rcases k with k | k
    · cases k <;> rfl
    · rfl
  rw [hinit, hhalt]
  have hp1 := reach_parseCodeEnc tmR (bitEncode code) (bitEncode addr) [] (.inl none)
  simp only [List.append_nil] at hp1
  have hp2 := reach_revCodeEnc tmR (bitEncode addr) (bitEncode code).reverse [] (.inl (some false))
  simp only [List.append_nil, List.reverse_reverse] at hp2
  have hp3 := reach_decCode tmR (bitEncode addr) code [] (.inl none)
  simp only [List.append_nil] at hp3
  have hp4 := reach_revCode tmR (bitEncode addr) code.reverse [] (.inl none)
  simp only [List.append_nil, List.reverse_reverse] at hp4
  have hp5 := reach_decAddr tmR code addr [] (.inl none)
  simp only [List.append_nil] at hp5
  have hpre := reaches_trans hp1 (reaches_trans hp2 (reaches_trans hp3 (reaches_trans hp4 hp5)))
  cases hund : undelimit code with
  | none =>
    simp only [evalFn, hund]
    have hfail := reach_undelCode_none tmR code [] addr.reverse (.inl none) hund
    refine reaches_mono (reaches_trans hpre hfail) ?_
    simp only [bitEncode_listBool_length, List.length_reverse, List.length_nil]
    nlinarith [hL]
  | some p =>
    rcases p with ⟨x, w⟩
    have hxw := undelimit_length hund
    obtain ⟨v₁, hu⟩ := reach_undelCode_some tmR code x w [] addr.reverse (.inl none) hund
    simp only [List.append_nil] at hu
    by_cases haddr0 : addrVal addr = 0
    · have hall : addr.reverse.all (· == false) = true :=
        (valLE_eq_zero_iff addr.reverse).mp (by rw [valLE_reverse, haddr0])
      have hcz := (reach_checkZeroTrue tmR x.reverse w addr.reverse [] v₁).1 hall
      simp only [List.append_nil, List.reverse_reverse] at hcz
      have hcl := reach_clearS4Zero tmR x.reverse w addr (.inl none)
      by_cases hwle : w.length ≤ x.length
      · have hcmp := reach_cmpLen_le tmR w x.reverse [] [] (.inl none) (by simpa using hwle)
        simp only [List.append_nil, List.reverse_reverse] at hcmp
        have hew := reach_encW tmR x w.reverse [] (.inl none)
        simp only [List.reverse_reverse, List.append_nil, rSingle_nil] at hew
        have hex := reach_encXToS5 tmR x [] (rSingle tmR tmR.tm.k₀ ((bitEncode w).map tmR.inputAlphabet.symm)) (.inl none)
        simp only [List.append_nil] at hex
        have hpd : (evalTM tmR).step ⟨some (.inl .pushDelEnd), .inl none,
            evalStk tmR [] [] [] [] [] [] (bitEncode x).reverse []
              (rSingle tmR tmR.tm.k₀ ((bitEncode w).map tmR.inputAlphabet.symm))⟩ =
          some ⟨some (.inl .delXToR), .inl none,
            evalStk tmR [] [] [] [] [] [] (bitEncode x).reverse []
              (rSingle tmR tmR.tm.k₀ (tmR.inputAlphabet.symm false :: (bitEncode w).map tmR.inputAlphabet.symm))⟩ := by
          simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_r, rSingle]; rfl
        have hdx := reach_delXToR tmR (bitEncode x).reverse ((bitEncode w).map tmR.inputAlphabet.symm) (.inl none)
        simp only [List.reverse_reverse, ← List.map_append] at hdx
        -- Call tmR via sub_reaches!
        have houtR := tmR.outputsFun (x, w)
        have hsub_match : StkMatch (evalTM tmR) tmR.tm Sum.inr (fun _ => Equiv.refl _)
            (evalStk tmR [] [] [] [] [] [] [] []
              (rSingle tmR tmR.tm.k₀ ((bitEncode (x, w)).map tmR.inputAlphabet.symm)))
            (initList tmR.tm ((bitEncode (x, w)).map tmR.inputAlphabet.symm)).stk
            (evalStk tmR [] [] [] [] [] [] [] [] (rZero tmR)) := by
          constructor
          · intro k
            simp only [evalStk, rSingle, initList]
            by_cases hk : k = tmR.tm.k₀
            · subst hk
              simp only [Function.update_self, dif_pos]
              change ((bitEncode (x, w)).map tmR.inputAlphabet.symm).map id = _
              exact List.map_id _
            · simp [hk, rZero]
              rfl
          · intro k' hk'
            rcases k' with k' | k'
            · cases k' <;> rfl
            · exact absurd rfl (hk' k')
        have hM_sub : ∀ l : tmR.tm.Λ, (evalTM tmR).m (.inr l) =
            liftStmt tmR.tm Sum.inr Sum.inr Sum.inr
              (fun | .inr s => s | .inl _ => tmR.tm.initialState)
              (fun _ => Equiv.refl _) (.inl .retR) (.inl none) (tmR.tm.m l) := fun _ => rfl
        obtain ⟨S_M', hmatch', hsub_reach⟩ := sub_reaches (evalTM tmR) tmR.tm Sum.inr Sum.inr Sum.inr
          (fun | .inr s => s | .inl _ => tmR.tm.initialState) (fun _ => Equiv.refl _)
          (.inl .retR) (.inl none) Sum.inr_injective (fun _ => rfl) hM_sub
          houtR.steps tmR.tm.main tmR.tm.initialState _ _
          (haltList tmR.tm ((bitEncode (R (x, w))).map tmR.outputAlphabet.symm))
          rfl houtR.evals_in_steps hsub_match
        have hSM'_eq : S_M' = evalStk tmR [] [] [] [] [] [] [] []
            (rSingle tmR tmR.tm.k₁ [tmR.outputAlphabet.symm (R (x, w))]) := by
          funext k
          rcases k with k | k
          · rw [hmatch'.2 (.inl k) (fun _ h => by cases h)]
            cases k <;> rfl
          · have hk := hmatch'.1 k
            change (S_M' (.inr k)).map id = _ at hk
            simp only [List.map_id, haltList, bitEncode_bool_eq, List.map_cons, List.map_nil] at hk
            rw [hk]
            by_cases hkk : k = tmR.tm.k₁
            · subst hkk; simp [evalStk, rSingle]; rfl
            · simp [evalStk, rSingle, hkk, rZero]; rfl
        rw [hSM'_eq] at hsub_reach
        have hret : (evalTM tmR).step ⟨some (.inl .retR), .inl none,
            evalStk tmR [] [] [] [] [] [] [] []
              (rSingle tmR tmR.tm.k₁ [tmR.outputAlphabet.symm (R (x, w))])⟩ =
          some ⟨none, .inl none, evalStk tmR [] [R (x, w)] [] [] [] [] [] [] (rZero tmR)⟩ := by
          have hru : Function.update (rZero tmR) tmR.tm.k₁ [] = rZero tmR := rSingle_nil tmR tmR.tm.k₁
          simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_r, evalStk_upd_out, rSingle,
            readEσ, hru]; rfl
        simp only [evalFn, hund, haddr0, ↓reduceIte, hwle, decide_true, Bool.true_and]
        have hR_le : houtR.steps ≤ tmR.time.eval L := by
          refine houtR.steps_le_m.trans (poly_eval_mono tmR.time ?_)
          simp only [bitEncode_prod_eq, List.length_append, length_delimit, bitEncode_listBool_length]
          omega
        refine reaches_mono
          (reaches_trans hpre (reaches_trans hu (reaches_trans hcz (reaches_trans hcl
            (reaches_trans hcmp (reaches_trans hew (reaches_trans hex (reaches_step_trans hpd
              (reaches_trans hdx (reaches_trans hsub_reach (reaches_step hret))))))))))) ?_
        simp only [bitEncode_listBool_length, List.length_reverse]
        have hsq : L ≤ (L + 1) ^ 2 := by nlinarith
        omega
      · have hwgt : x.reverse.length < w.length := by simp; omega
        have hcmp := reach_cmpLen_gt tmR w x.reverse [] [] (.inl none) hwgt
        simp only [evalFn, hund, haddr0, ↓reduceIte, hwle, decide_false, Bool.false_and]
        refine reaches_mono (reaches_trans hpre (reaches_trans hu (reaches_trans hcz (reaches_trans hcl hcmp)))) ?_
        simp only [bitEncode_listBool_length, List.length_reverse, List.length_nil]
        have hsq : L ≤ (L + 1) ^ 2 := by nlinarith
        omega
    · have hpos : 0 < valLE addr.reverse := by rw [valLE_reverse]; omega
      have hall : addr.reverse.all (· == false) = false := by
        cases h : addr.reverse.all (· == false)
        · rfl
        · exact absurd ((valLE_eq_zero_iff addr.reverse).mpr h) (by omega)
      have hcz := (reach_checkZeroTrue tmR x.reverse w addr.reverse [] v₁).2 hall
      simp only [List.append_nil, List.reverse_reverse] at hcz
      have hrv := reach_revAddrPos tmR x.reverse w addr [] (.inl none)
      simp only [List.append_nil] at hrv
      have hcw := reach_clearWPos tmR x.reverse w addr.reverse (.inl none)
      have hdi : (evalTM tmR).step ⟨some (.inl .buildDelXInit), .inl none,
          evalStk tmR [] [] x.reverse [] addr.reverse [] [] [] (rZero tmR)⟩ =
        some ⟨some (.inl .buildDelX), .inl none,
          evalStk tmR [] [] x.reverse [] addr.reverse [] [false] [] (rZero tmR)⟩ := by
        simp [evalStep_inl, evalMainStmt, TM2.stepAux, evalStk, evalStk_upd_s5]; rfl
      have hbd := reach_buildDelX tmR x.reverse addr.reverse [false] (.inl none)
      simp only [List.reverse_reverse, flatMap_delimit_eq] at hbd
      have hdc := reach_decPop tmR addr.reverse [] (delimit x) (.inl none)
      simp only [List.reverse_nil, List.nil_append] at hdc
      have hidx := reach_idxLoop tmR (delimit x) (decLE addr.reverse) (.inl none)
      obtain ⟨hv, hlen⟩ := valLE_decLE hpos
      rw [valLE_reverse] at hv
      simp only [evalFn, hund, haddr0, ↓reduceIte, ← hv]
      refine reaches_mono
        (reaches_trans hpre (reaches_trans hu (reaches_trans hcz (reaches_trans hrv
          (reaches_trans hcw (reaches_step_trans hdi (reaches_trans hbd (reaches_trans hdc hidx)))))))) ?_
      simp only [bitEncode_listBool_length, List.length_reverse, List.length_nil, length_delimit, hlen]
      have h1 : 2 * x.length + 1 + 1 ≤ L + 1 := by omega
      have h2 : 4 * addr.length + 10 ≤ 2 * (L + 1) + 10 := by omega
      have hmul : (2 * x.length + 1 + 1) * (4 * addr.length + 10) ≤ (L + 1) * (2 * (L + 1) + 10) :=
        Nat.mul_le_mul h1 h2
      have hsq : (L + 1) * (2 * (L + 1) + 10) + 10 * L ≤ 20 * (L + 1) ^ 2 + 50 := by nlinarith
      omega

lemma isPolyTime_evalFn (hR : IsPolyTime R) : IsPolyTime (evalFn R) := by
  obtain ⟨tmR⟩ := hR
  refine ⟨{
    tm := evalTM tmR
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := tmR.time + Polynomial.C 20 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100
    outputsFun := fun p => by
      rcases p with ⟨code, addr⟩
      have hr := evalTM_reaches tmR code addr
      have hpol : (tmR.time + Polynomial.C 20 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100).eval
          (bitEncode (code, addr)).length =
          tmR.time.eval (bitEncode (code, addr)).length +
            20 * ((bitEncode (code, addr)).length + 1) ^ 2 + 100 := by
        simp
      have hm1 : (bitEncode (code, addr)).map (Equiv.refl ((evalTM tmR).Γ (evalTM tmR).k₀)).symm =
          bitEncode (code, addr) := by
        change (bitEncode (code, addr)).map id = _
        exact List.map_id _
      have hm2 : (bitEncode (evalFn R (code, addr))).map (Equiv.refl ((evalTM tmR).Γ (evalTM tmR).k₁)).symm =
          [evalFn R (code, addr)] := by
        change [evalFn R (code, addr)].map id = _
        exact List.map_id _
      show TM2OutputsInTime (evalTM tmR)
        ((bitEncode (code, addr)).map (Equiv.refl ((evalTM tmR).Γ (evalTM tmR).k₀)).symm)
        (some ((bitEncode (evalFn R (code, addr))).map (Equiv.refl ((evalTM tmR).Γ (evalTM tmR).k₁)).symm))
        ((tmR.time + Polynomial.C 20 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100).eval
          (bitEncode (code, addr)).length)
      rw [hm1, hm2, hpol]
      exact Classical.choice hr
  }⟩

end EvalTM

/- ### Section 5: Poly-time FinTM2 for `testFn` and final proof of `H2` -/

def testFn (init : List Bool → List Bool) (step : (List Bool × Bool) → List Bool)
    (out : List Bool → Bool) : ((List Bool × List Bool) × List Bool) → Bool
  | ((u, pad), x) =>
    if isPowTwoLen u pad then
      let table := (true :: delimit x ++ List.replicate pad.length false).take pad.length
      out (table.foldl (fun s b => step (s, b)) (init (List.replicate u.length false)))
    else
      false

private lemma take_append_replicate (src : List Bool) {n m : ℕ} (h : n ≤ m) :
    (src ++ List.replicate m false).take n = (src ++ List.replicate n false).take n := by
  rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]
  simp [Nat.min_eq_left (by omega : n - src.length ≤ m)]

private lemma replicate_append_cons_false (n : ℕ) (acc : List Bool) :
    List.replicate n false ++ false :: acc = List.replicate (n + 1) false ++ acc := by
  rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

section TestTM

inductive TestK
  | inp | out | s1 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

instance : Fintype TestK :=
  Fintype.ofList [.inp, .out, .s1, .s2, .s3, .s4, .s5, .s6] (fun k => by cases k <;> decide)

inductive TestΛ
  | parsePair
  | revPair
  | parseUEnc
  | countU
  | decPad
  | decX
  | powLoop
  | halve
  | halveBack
  | checkOne
  | buildDelXInit
  | buildDelX
  | takeRev
  | clearS1Take
  | revTable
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
  | clearS1 | clearS2 | clearS3 | clearS4 | clearS5 | clearS6
  deriving DecidableEq

instance : Fintype TestΛ :=
  Fintype.ofList
    [.parsePair, .revPair, .parseUEnc, .countU, .decPad, .decX,
     .powLoop, .halve, .halveBack, .checkOne,
     .buildDelXInit, .buildDelX, .takeRev, .clearS1Take, .revTable,
     .encInit, .retInit, .revInitOut,
     .foldLoop, .revState, .delStateToStep, .retStep, .revStepOut,
     .toOutRev, .toOutPush, .retOut,
     .failClear, .clearS1, .clearS2, .clearS3, .clearS4, .clearS5, .clearS6]
    (fun l => by cases l <;> decide)

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin

abbrev SubK (t1 t2 t3 : FinTM2) := t1.K ⊕ (t2.K ⊕ t3.K)
abbrev SubΛ (t1 t2 t3 : FinTM2) := t1.Λ ⊕ (t2.Λ ⊕ t3.Λ)
abbrev Subσ (t1 t2 t3 : FinTM2) := t1.σ ⊕ (t2.σ ⊕ t3.σ)

abbrev testΓ (t1 t2 t3 : FinTM2) : TestK ⊕ SubK t1 t2 t3 → Type
  | .inl _ => Bool
  | .inr (.inl k) => t1.Γ k
  | .inr (.inr (.inl k)) => t2.Γ k
  | .inr (.inr (.inr k)) => t3.Γ k

abbrev Testσ (t1 t2 t3 : FinTM2) := Option Bool ⊕ Subσ t1 t2 t3

def readTσ {t1 t2 t3 : FinTM2} : Testσ t1 t2 t3 → Option Bool
  | .inl o => o
  | .inr _ => none

variable {init : List Bool → List Bool}
variable {step : (List Bool × Bool) → List Bool}
variable {out : List Bool → Bool}
variable (tmInit : TM2ComputableInPolyTime
  (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool) init)
variable (tmStep : TM2ComputableInPolyTime
  (bitEncode : List Bool × Bool → List Bool) (bitEncode : List Bool → List Bool) step)
variable (tmOut : TM2ComputableInPolyTime
  (bitEncode : List Bool → List Bool) (bitEncode : Bool → List Bool) out)

def testMainStmt (l : TestΛ) :
    TM2.Stmt (testΓ tmInit.tm tmStep.tm tmOut.tm)
      (TestΛ ⊕ SubΛ tmInit.tm tmStep.tm tmOut.tm)
      (Testσ tmInit.tm tmStep.tm tmOut.tm) :=
  let popV (k : TestK) q :=
    TM2.Stmt.pop (.inl k) (fun _ o => .inl o) q
  let brSome qSome qNone :=
    TM2.Stmt.branch (fun v => (readTσ v).isSome) qSome qNone
  let brBit qT qF :=
    TM2.Stmt.branch (fun v => (readTσ v).getD false) qT qF
  let go (l' : TestΛ) :=
    TM2.Stmt.goto (fun _ => .inl l')
  let pushBit (k : TestK) q :=
    TM2.Stmt.push (.inl k) (fun v => (readTσ v).getD false) q
  let pushC (k : TestK) (b : Bool) q :=
    TM2.Stmt.push (.inl k) (fun _ => b) q
  let pushInit (f : Testσ tmInit.tm tmStep.tm tmOut.tm → Bool) q :=
    TM2.Stmt.push (.inr (.inl tmInit.tm.k₀)) (fun v => tmInit.inputAlphabet.symm (f v)) q
  let pushStep (f : Testσ tmInit.tm tmStep.tm tmOut.tm → Bool) q :=
    TM2.Stmt.push (.inr (.inr (.inl tmStep.tm.k₀))) (fun v => tmStep.inputAlphabet.symm (f v)) q
  let pushOut (f : Testσ tmInit.tm tmStep.tm tmOut.tm → Bool) q :=
    TM2.Stmt.push (.inr (.inr (.inr tmOut.tm.k₀))) (fun v => tmOut.inputAlphabet.symm (f v)) q
  match l with
  | .parsePair =>
    popV .inp <| brSome
      (brBit (popV .inp <| pushBit .s1 <| go .parsePair) (go .revPair))
      (go .revPair)
  | .revPair =>
    popV .s1 <| brSome (pushBit .s2 <| go .revPair) (go .parseUEnc)
  | .parseUEnc =>
    popV .s2 <| brSome
      (brBit (popV .s2 <| pushBit .s1 <| go .parseUEnc) (go .countU))
      (go .countU)
  | .countU =>
    popV .s1 <| brSome (popV .s1 <| popV .s1 <| pushC .s3 false <| go .countU) (go .decPad)
  | .decPad =>
    popV .s2 <| brSome
      (popV .s2 <| popV .s2 <| pushC .s1 false <| pushC .s4 false <| go .decPad)
      (go .decX)
  | .decX =>
    popV .inp <| brSome (popV .inp <| pushBit .s2 <| popV .inp <| go .decX) (go .powLoop)
  | .powLoop =>
    popV .s3 <| brSome (pushC .s5 false <| go .halve) (go .checkOne)
  | .halve =>
    popV .s1 <| brSome
      (popV .s1 <| brSome (pushC .s6 false <| go .halve) (go .failClear))
      (go .halveBack)
  | .halveBack =>
    popV .s6 <| brSome (pushBit .s1 <| go .halveBack) (go .powLoop)
  | .checkOne =>
    popV .s1 <| brSome (popV .s1 <| brSome (go .failClear) (go .buildDelXInit)) (go .failClear)
  | .buildDelXInit =>
    pushC .s1 false <| go .buildDelX
  | .buildDelX =>
    popV .s2 <| brSome (pushBit .s1 <| pushC .s1 true <| go .buildDelX)
      (pushC .s1 true <| go .takeRev)
  | .takeRev =>
    popV .s4 <| brSome
      (popV .s1 <| brSome (pushBit .s3 <| go .takeRev) (pushC .s3 false <| go .takeRev))
      (go .clearS1Take)
  | .clearS1Take =>
    popV .s1 <| brSome (go .clearS1Take) (go .revTable)
  | .revTable =>
    popV .s3 <| brSome (pushBit .s6 <| go .revTable) (go .encInit)
  | .encInit =>
    popV .s5 <| brSome
      (pushInit (fun _ => false) <| pushInit (fun v => (readTσ v).getD false) <|
        pushInit (fun _ => true) <| go .encInit)
      (TM2.Stmt.load (fun _ => .inr (.inl tmInit.tm.initialState)) <|
        TM2.Stmt.goto (fun _ => .inr (.inl tmInit.tm.main)))
  | .retInit =>
    TM2.Stmt.pop (.inr (.inl tmInit.tm.k₁)) (fun _ o => .inl (o.map tmInit.outputAlphabet)) <|
      brSome (pushBit .s1 <| go .retInit) (go .revInitOut)
  | .revInitOut =>
    popV .s1 <| brSome (pushBit .s5 <| go .revInitOut) (go .foldLoop)
  | .foldLoop =>
    popV .s6 <| brSome
      (pushStep (fun v => (readTσ v).getD false) <| pushStep (fun _ => false) <| go .revState)
      (go .toOutRev)
  | .revState =>
    popV .s5 <| brSome (pushBit .s1 <| go .revState) (go .delStateToStep)
  | .delStateToStep =>
    popV .s1 <| brSome
      (pushStep (fun v => (readTσ v).getD false) <| pushStep (fun _ => true) <| go .delStateToStep)
      (TM2.Stmt.load (fun _ => .inr (.inr (.inl tmStep.tm.initialState))) <|
        TM2.Stmt.goto (fun _ => .inr (.inr (.inl tmStep.tm.main))))
  | .retStep =>
    TM2.Stmt.pop (.inr (.inr (.inl tmStep.tm.k₁))) (fun _ o => .inl (o.map tmStep.outputAlphabet)) <|
      brSome (pushBit .s1 <| go .retStep) (go .revStepOut)
  | .revStepOut =>
    popV .s1 <| brSome (pushBit .s5 <| go .revStepOut) (go .foldLoop)
  | .toOutRev =>
    popV .s5 <| brSome (pushBit .s1 <| go .toOutRev) (go .toOutPush)
  | .toOutPush =>
    popV .s1 <| brSome
      (pushOut (fun v => (readTσ v).getD false) <| go .toOutPush)
      (TM2.Stmt.load (fun _ => .inr (.inr (.inr tmOut.tm.initialState))) <|
        TM2.Stmt.goto (fun _ => .inr (.inr (.inr tmOut.tm.main))))
  | .retOut =>
    TM2.Stmt.pop (.inr (.inr (.inr tmOut.tm.k₁))) (fun _ o => .inl (o.map tmOut.outputAlphabet)) <|
      pushBit .out <| TM2.Stmt.load (fun _ => .inl none) <| TM2.Stmt.halt
  | .failClear =>
    pushC .out false <| go .clearS1
  | .clearS1 => popV .s1 <| brSome (go .clearS1) (go .clearS2)
  | .clearS2 => popV .s2 <| brSome (go .clearS2) (go .clearS3)
  | .clearS3 => popV .s3 <| brSome (go .clearS3) (go .clearS4)
  | .clearS4 => popV .s4 <| brSome (go .clearS4) (go .clearS5)
  | .clearS5 => popV .s5 <| brSome (go .clearS5) (go .clearS6)
  | .clearS6 => popV .s6 <| brSome (go .clearS6) (TM2.Stmt.load (fun _ => .inl none) <| TM2.Stmt.halt)

def testTM : FinTM2 where
  K := TestK ⊕ SubK tmInit.tm tmStep.tm tmOut.tm
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := testΓ tmInit.tm tmStep.tm tmOut.tm
  Λ := TestΛ ⊕ SubΛ tmInit.tm tmStep.tm tmOut.tm
  main := .inl .parsePair
  ΛFin := inferInstance
  σ := Testσ tmInit.tm tmStep.tm tmOut.tm
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := fun
    | .inl l => testMainStmt tmInit tmStep tmOut l
    | .inr (.inl l) =>
      liftStmt (Γ_M := testΓ tmInit.tm tmStep.tm tmOut.tm) tmInit.tm
        (fun k => .inr (.inl k)) (fun l => .inr (.inl l)) (fun s => .inr (.inl s))
        (fun | .inr (.inl s) => s | _ => tmInit.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retInit) (.inl none) (tmInit.tm.m l)
    | .inr (.inr (.inl l)) =>
      liftStmt (Γ_M := testΓ tmInit.tm tmStep.tm tmOut.tm) tmStep.tm
        (fun k => .inr (.inr (.inl k))) (fun l => .inr (.inr (.inl l))) (fun s => .inr (.inr (.inl s)))
        (fun | .inr (.inr (.inl s)) => s | _ => tmStep.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retStep) (.inl none) (tmStep.tm.m l)
    | .inr (.inr (.inr l)) =>
      liftStmt (Γ_M := testΓ tmInit.tm tmStep.tm tmOut.tm) tmOut.tm
        (fun k => .inr (.inr (.inr k))) (fun l => .inr (.inr (.inr l))) (fun s => .inr (.inr (.inr s)))
        (fun | .inr (.inr (.inr s)) => s | _ => tmOut.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retOut) (.inl none) (tmOut.tm.m l)

def testStk (a b c d e f g h : List Bool)
    (r1 : ∀ k, List (tmInit.tm.Γ k))
    (r2 : ∀ k, List (tmStep.tm.Γ k))
    (r3 : ∀ k, List (tmOut.tm.Γ k)) :
    ∀ k : TestK ⊕ SubK tmInit.tm tmStep.tm tmOut.tm,
      List (testΓ tmInit.tm tmStep.tm tmOut.tm k)
  | .inl .inp => a
  | .inl .out => b
  | .inl .s1 => c
  | .inl .s2 => d
  | .inl .s3 => e
  | .inl .s4 => f
  | .inl .s5 => g
  | .inl .s6 => h
  | .inr (.inl k) => r1 k
  | .inr (.inr (.inl k)) => r2 k
  | .inr (.inr (.inr k)) => r3 k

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
  funext k; by_cases h : k = k₀
  · subst h; simp [sng1, z1]
  · simp [sng1, z1, h]

private lemma sng2_nil (k₀ : tmStep.tm.K) : sng2 tmStep k₀ [] = z2 tmStep := by
  funext k; by_cases h : k = k₀
  · subst h; simp [sng2, z2]
  · simp [sng2, z2, h]

private lemma sng3_nil (k₀ : tmOut.tm.K) : sng3 tmOut k₀ [] = z3 tmOut := by
  funext k; by_cases h : k = k₀
  · subst h; simp [sng3, z3]
  · simp [sng3, z3, h]

private lemma testStk_upd_inp (a a' b c d e f g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .inp) a' =
      testStk tmInit tmStep tmOut a' b c d e f g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_out (a b b' c d e f g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .out) b' =
      testStk tmInit tmStep tmOut a b' c d e f g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s1 (a b c c' d e f g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s1) c' =
      testStk tmInit tmStep tmOut a b c' d e f g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s2 (a b c d d' e f g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s2) d' =
      testStk tmInit tmStep tmOut a b c d' e f g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s3 (a b c d e e' f g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s3) e' =
      testStk tmInit tmStep tmOut a b c d e' f g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s4 (a b c d e f f' g h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s4) f' =
      testStk tmInit tmStep tmOut a b c d e f' g h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s5 (a b c d e f g g' h r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s5) g' =
      testStk tmInit tmStep tmOut a b c d e f g' h r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_s6 (a b c d e f g h h' r1 r2 r3) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inl .s6) h' =
      testStk tmInit tmStep tmOut a b c d e f g h' r1 r2 r3 := by
  funext k; rcases k with k | k | k | k
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl

private lemma testStk_upd_r1 (a b c d e f g h r1 r2 r3) (k : tmInit.tm.K) (v : List (tmInit.tm.Γ k)) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inr (.inl k)) v =
      testStk tmInit tmStep tmOut a b c d e f g h (Function.update r1 k v) r2 r3 := by
  funext x; rcases x with x | x | x | x
  · cases x <;> rfl
  · by_cases hx : x = k
    · subst hx; simp [Function.update, testStk]
    · simp [Function.update, testStk, hx]
  · rfl
  · rfl

private lemma testStk_upd_r2 (a b c d e f g h r1 r2 r3) (k : tmStep.tm.K) (v : List (tmStep.tm.Γ k)) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inr (.inr (.inl k))) v =
      testStk tmInit tmStep tmOut a b c d e f g h r1 (Function.update r2 k v) r3 := by
  funext x; rcases x with x | x | x | x
  · cases x <;> rfl
  · rfl
  · by_cases hx : x = k
    · subst hx; simp [Function.update, testStk]
    · simp [Function.update, testStk, hx]
  · rfl

private lemma testStk_upd_r3 (a b c d e f g h r1 r2 r3) (k : tmOut.tm.K) (v : List (tmOut.tm.Γ k)) :
    Function.update (testStk tmInit tmStep tmOut a b c d e f g h r1 r2 r3) (.inr (.inr (.inr k))) v =
      testStk tmInit tmStep tmOut a b c d e f g h r1 r2 (Function.update r3 k v) := by
  funext x; rcases x with x | x | x | x
  · cases x <;> rfl
  · rfl
  · rfl
  · by_cases hx : x = k
    · subst hx; simp [Function.update, testStk]
    · simp [Function.update, testStk, hx]

private lemma testStep_inl (l : TestΛ) (v : Testσ tmInit.tm tmStep.tm tmOut.tm)
    (S : ∀ k, List (testΓ tmInit.tm tmStep.tm tmOut.tm k)) :
    TM2.step (testTM tmInit tmStep tmOut).m ⟨some (.inl l), v, S⟩ =
      some (TM2.stepAux (testMainStmt tmInit tmStep tmOut l) v S) := rfl

private lemma reach_tClearS6 (b h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS6), v, testStk tmInit tmStep tmOut [] b [] [] [] [] [] h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (h.length + 1) := by
  induction h generalizing v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s6, readTσ]; rfl)
  | cons x t ih =>
    refine reaches_step_trans ?_ (ih (.inl (some x)))
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s6, readTσ]; rfl

private lemma reach_tClearS5 (b g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS5), v, testStk tmInit tmStep tmOut [] b [] [] [] [] g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (g.length + h.length + 2) := by
  induction g generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_tClearS6 tmInit tmStep tmOut b h (.inl none))) (by omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, readTσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, readTσ]; rfl

private lemma reach_tClearS4 (b f g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS4), v, testStk tmInit tmStep tmOut [] b [] [] [] f g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (f.length + g.length + h.length + 3) := by
  induction f generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_tClearS5 tmInit tmStep tmOut b g h (.inl none))) (by omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s4, readTσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s4, readTσ]; rfl

private lemma reach_tClearS3 (b e f g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS3), v, testStk tmInit tmStep tmOut [] b [] [] e f g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (e.length + f.length + g.length + h.length + 4) := by
  induction e generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_tClearS4 tmInit tmStep tmOut b f g h (.inl none))) (by omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, readTσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, readTσ]; rfl

private lemma reach_tClearS2 (b d e f g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS2), v, testStk tmInit tmStep tmOut [] b [] d e f g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (d.length + e.length + f.length + g.length + h.length + 5) := by
  induction d generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_tClearS3 tmInit tmStep tmOut b e f g h (.inl none))) (by omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s2, readTσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s2, readTσ]; rfl

private lemma reach_tClearS1 (b c d e f g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS1), v, testStk tmInit tmStep tmOut [] b c d e f g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] b [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (c.length + d.length + e.length + f.length + g.length + h.length + 6) := by
  induction c generalizing v with
  | nil =>
    refine reaches_mono (reaches_step_trans ?_ (reach_tClearS2 tmInit tmStep tmOut b d e f g h (.inl none))) (by omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl
  | cons x t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some x)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl

private lemma reach_tFailClear (c d e f g h : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .failClear), v, testStk tmInit tmStep tmOut [] [] c d e f g h (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (c.length + d.length + e.length + f.length + g.length + h.length + 7) := by
  refine reaches_mono (reaches_step_trans ?_ (reach_tClearS1 tmInit tmStep tmOut [false] c d e f g h v)) (by omega)
  simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_out]; rfl

private lemma reach_parsePair (l rest acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .parsePair), v, testStk tmInit tmStep tmOut (delimit l ++ rest) [] acc [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revPair), .inl (some false),
        testStk tmInit tmStep tmOut rest [] (l.reverse ++ acc) [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, delimit, testStk, testStk_upd_inp, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, delimit, testStk, testStk_upd_inp, testStk_upd_s1, readTσ]; rfl

private lemma reach_revPair (inp l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .revPair), v, testStk tmInit tmStep tmOut inp [] l acc [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .parseUEnc), .inl none,
        testStk tmInit tmStep tmOut inp [] [] (l.reverse ++ acc) [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s2, readTσ]; rfl

private lemma reach_parseUEnc (inp l rest acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .parseUEnc), v, testStk tmInit tmStep tmOut inp [] acc (delimit l ++ rest) [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .countU), .inl (some false),
        testStk tmInit tmStep tmOut inp [] (l.reverse ++ acc) rest [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, delimit, testStk, testStk_upd_s2, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, delimit, testStk, testStk_upd_s1, testStk_upd_s2, readTσ]; rfl

private lemma reach_countU (inp s2 : List Bool) :
    ∀ (n : ℕ) (l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      l.length = 3 * n →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .countU), v, testStk tmInit tmStep tmOut inp [] l s2 acc [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .decPad), .inl none,
          testStk tmInit tmStep tmOut inp [] [] s2 (List.replicate n false ++ acc) [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro l acc v hlen
    cases l with
    | nil =>
      exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l acc v hlen
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [List.length_cons] at hlen
      have hih := ih t (false :: acc) (.inl (some c)) (by omega)
      rw [replicate_append_cons_false] at hih
      refine reaches_mono (reaches_step_trans ?_ hih) (by omega)
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s3, readTσ]; rfl

private lemma reach_decPad (inp s3 : List Bool) :
    ∀ (n : ℕ) (l acc1 acc4 : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      l.length = 3 * n →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .decPad), v, testStk tmInit tmStep tmOut inp [] acc1 l s3 acc4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .decX), .inl none,
          testStk tmInit tmStep tmOut inp [] (List.replicate n false ++ acc1) [] s3 (List.replicate n false ++ acc4) [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro l acc1 acc4 v hlen
    cases l with
    | nil =>
      exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s2, readTσ]; rfl)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l acc1 acc4 v hlen
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [List.length_cons] at hlen
      have hih := ih t (false :: acc1) (false :: acc4) (.inl (some c)) (by omega)
      rw [replicate_append_cons_false, replicate_append_cons_false] at hih
      refine reaches_mono (reaches_step_trans ?_ hih) (by omega)
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s2, testStk_upd_s4, readTσ]; rfl

private lemma reach_decX (s1 s3 s4 : List Bool) (l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .decX), v, testStk tmInit tmStep tmOut (bitEncode l) [] s1 acc s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .powLoop), .inl none,
        testStk tmInit tmStep tmOut [] [] s1 (l.reverse ++ acc) s3 s4 [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, bitEncode_listBool_nil, testStk, testStk_upd_inp, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some false)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, bitEncode_listBool_cons, testStk, testStk_upd_inp, testStk_upd_s2, readTσ]; rfl

private lemma reach_halve_some (s2 s3 s4 s5 : List Bool) :
    ∀ (p p' acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      halveList p = some p' →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .halve), v, testStk tmInit tmStep tmOut [] [] p s2 s3 s4 s5 acc (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .halveBack), .inl none,
          testStk tmInit tmStep tmOut [] [] [] s2 s3 s4 s5 (p' ++ acc) (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (p.length + 1)
  | [], p', acc, v, h => by
    simp only [halveList, Option.some.injEq] at h
    subst h
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | [_], _, _, _, h => by simp [halveList] at h
  | a :: b :: t, p', acc, v, h => by
    simp only [halveList, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨_, hrep⟩ := (halveList_some_iff t r).mp hr
    have hih := reach_halve_some s2 s3 s4 s5 t r (false :: acc) (.inl (some b)) hr
    have hcat : r ++ false :: acc = false :: r ++ acc := by
      conv_lhs => rw [hrep]
      conv_rhs => rw [hrep]
      rw [replicate_append_cons_false, List.replicate_succ, List.cons_append]
    rw [hcat] at hih
    refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s6, readTσ]; rfl

private lemma reach_halve_none (s2 s3 s4 s5 : List Bool) :
    ∀ (p acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      halveList p = none →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .halve), v, testStk tmInit tmStep tmOut [] [] p s2 s3 s4 s5 acc (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨none, .inl none, testStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (2 * p.length + s2.length + s3.length + s4.length + s5.length + acc.length + 10)
  | [], _, _, h => by simp [halveList] at h
  | [a], acc, v, _ => by
    refine reaches_mono (reaches_step_trans ?_ (reach_tFailClear tmInit tmStep tmOut [] s2 s3 s4 s5 acc (.inl none)))
      (by simp only [List.length_cons, List.length_nil]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl
  | a :: b :: t, acc, v, h => by
    simp only [halveList, Option.map_eq_none_iff] at h
    have hih := reach_halve_none s2 s3 s4 s5 t (false :: acc) (.inl (some b)) h
    refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s6, readTσ]; rfl

private lemma reach_halveBack (s2 s3 s4 s5 l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .halveBack), v, testStk tmInit tmStep tmOut [] [] acc s2 s3 s4 s5 l (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .powLoop), .inl none,
        testStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) s2 s3 s4 s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s6, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s6, readTσ]; rfl

private lemma reach_powLoop_true (s2 s4 : List Bool) (u : List Bool) :
    ∀ (p acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      isPowTwoLen u p = true →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] p s2 u s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .buildDelXInit), .inl none,
          testStk tmInit tmStep tmOut [] [] [] s2 [] s4 (List.replicate u.length false ++ acc) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ((u.length + 1) * (2 * p.length + 6)) := by
  induction u with
  | nil =>
    intro p acc v hpow
    simp only [isPowTwoLen, decide_eq_true_eq] at hpow
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hpow
    · have h1 : (testTM tmInit tmStep tmOut).step
          ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] [a] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
          some ⟨some (.inl .checkOne), .inl none,
            testStk tmInit tmStep tmOut [] [] [a] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
        simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, readTσ]; rfl
      have h2 : (testTM tmInit tmStep tmOut).step
          ⟨some (.inl .checkOne), .inl none,
            testStk tmInit tmStep tmOut [] [] [a] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
          some ⟨some (.inl .buildDelXInit), .inl none,
            testStk tmInit tmStep tmOut [] [] [] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
        simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl
      refine reaches_mono (reaches_step_trans h1 (reaches_step h2)) (by simp)
    · simp at hpow
  | cons a u' ih =>
    intro p acc v hpow
    simp only [isPowTwoLen] at hpow
    cases hhalf : halveList p with
    | none => rw [hhalf] at hpow; cases hpow
    | some p' =>
      rw [hhalf] at hpow
      obtain ⟨hlen, hrep⟩ := (halveList_some_iff p p').mp hhalf
      have h1 : (testTM tmInit tmStep tmOut).step
          ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] p s2 (a :: u') s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
          some ⟨some (.inl .halve), .inl (some a),
            testStk tmInit tmStep tmOut [] [] p s2 u' s4 (false :: acc) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
        simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, testStk_upd_s5, readTσ]; rfl
      have h2 := reach_halve_some tmInit tmStep tmOut s2 u' s4 (false :: acc) p p' [] (.inl (some a)) hhalf
      simp only [List.append_nil] at h2
      have h3 := reach_halveBack tmInit tmStep tmOut s2 u' s4 (false :: acc) p' [] (.inl none)
      have hrev : p'.reverse = p' := by rw [hrep, List.reverse_replicate]
      simp only [List.append_nil, hrev] at h3
      have h4 := ih p' (false :: acc) (.inl none) hpow
      rw [replicate_append_cons_false] at h4
      refine reaches_mono (reaches_step_trans h1 (reaches_trans h2 (reaches_trans h3 h4))) ?_
      simp only [List.length_cons]
      have hle : p'.length ≤ p.length := by omega
      have hmul : (u'.length + 1) * (2 * p'.length + 6) ≤ (u'.length + 1) * (2 * p.length + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (u'.length + 1 + 1) * (2 * p.length + 6) =
          (u'.length + 1) * (2 * p.length + 6) + (2 * p.length + 6) := by ring
      omega

private lemma reach_powLoop_false (s2 s4 : List Bool) (u : List Bool) :
    ∀ (p acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      isPowTwoLen u p = false →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] p s2 u s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨none, .inl none, testStk tmInit tmStep tmOut [] [false] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ((u.length + 1) * (2 * p.length + 6) + 2 * p.length + s2.length + u.length + s4.length + acc.length + 15) := by
  induction u with
  | nil =>
    intro p acc v hpow
    simp only [isPowTwoLen, decide_eq_false_iff_not] at hpow
    have h1 : (testTM tmInit tmStep tmOut).step
        ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] p s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
        some ⟨some (.inl .checkOne), .inl none,
          testStk tmInit tmStep tmOut [] [] p s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, readTσ]; rfl
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · have h2 : (testTM tmInit tmStep tmOut).step
          ⟨some (.inl .checkOne), .inl none,
            testStk tmInit tmStep tmOut [] [] [] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
          some ⟨some (.inl .failClear), .inl none,
            testStk tmInit tmStep tmOut [] [] [] s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
        simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl
      have h3 := reach_tFailClear tmInit tmStep tmOut [] s2 [] s4 acc [] (.inl none)
      refine reaches_mono (reaches_step_trans h1 (reaches_step_trans h2 h3)) (by simp only [List.length_nil]; omega)
    · exact absurd rfl hpow
    · have h2 : (testTM tmInit tmStep tmOut).step
          ⟨some (.inl .checkOne), .inl none,
            testStk tmInit tmStep tmOut [] [] (a :: b :: t) s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
          some ⟨some (.inl .failClear), .inl (some b),
            testStk tmInit tmStep tmOut [] [] t s2 [] s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
        simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl
      have h3 := reach_tFailClear tmInit tmStep tmOut t s2 [] s4 acc [] (.inl (some b))
      refine reaches_mono (reaches_step_trans h1 (reaches_step_trans h2 h3)) (by simp only [List.length_cons, List.length_nil]; omega)
  | cons a u' ih =>
    intro p acc v hpow
    simp only [isPowTwoLen] at hpow
    have h1 : (testTM tmInit tmStep tmOut).step
        ⟨some (.inl .powLoop), v, testStk tmInit tmStep tmOut [] [] p s2 (a :: u') s4 acc [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
        some ⟨some (.inl .halve), .inl (some a),
          testStk tmInit tmStep tmOut [] [] p s2 u' s4 (false :: acc) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, testStk_upd_s5, readTσ]; rfl
    cases hhalf : halveList p with
    | none =>
      have h2 := reach_halve_none tmInit tmStep tmOut s2 u' s4 (false :: acc) p [] (.inl (some a)) hhalf
      refine reaches_mono (reaches_step_trans h1 h2) ?_
      simp only [List.length_cons, List.length_nil]
      have : 0 ≤ (u'.length + 1 + 1) * (2 * p.length + 6) := Nat.zero_le _
      omega
    | some p' =>
      rw [hhalf] at hpow
      obtain ⟨hlen, hrep⟩ := (halveList_some_iff p p').mp hhalf
      have h2 := reach_halve_some tmInit tmStep tmOut s2 u' s4 (false :: acc) p p' [] (.inl (some a)) hhalf
      simp only [List.append_nil] at h2
      have h3 := reach_halveBack tmInit tmStep tmOut s2 u' s4 (false :: acc) p' [] (.inl none)
      have hrev : p'.reverse = p' := by rw [hrep, List.reverse_replicate]
      simp only [List.append_nil, hrev] at h3
      have h4 := ih p' (false :: acc) (.inl none) hpow
      refine reaches_mono (reaches_step_trans h1 (reaches_trans h2 (reaches_trans h3 h4))) ?_
      simp only [List.length_cons]
      have hle : p'.length ≤ p.length := by omega
      have hmul : (u'.length + 1) * (2 * p'.length + 6) ≤ (u'.length + 1) * (2 * p.length + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (u'.length + 1 + 1) * (2 * p.length + 6) =
          (u'.length + 1) * (2 * p.length + 6) + (2 * p.length + 6) := by ring
      omega

private lemma reach_tBuildDelX (s4 s5 l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .buildDelX), v, testStk tmInit tmStep tmOut [] [] acc l [] s4 s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .takeRev), .inl none,
        testStk tmInit tmStep tmOut [] [] (true :: (l.reverse.flatMap (fun b => [true, b]) ++ acc)) [] [] s4 s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s2, readTσ]; rfl)
  | cons b t ih =>
    have hfm : (b :: t).reverse.flatMap (fun c => [true, c]) ++ acc =
        t.reverse.flatMap (fun c => [true, c]) ++ (true :: b :: acc) := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    refine reaches_mono (reaches_step_trans ?_ (ih (true :: b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s2, readTσ]; rfl

private lemma reach_takeRev (s5 : List Bool) (budget : List Bool) :
    ∀ (src acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .takeRev), v, testStk tmInit tmStep tmOut [] [] src [] acc budget s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .clearS1Take), .inl none,
          testStk tmInit tmStep tmOut [] [] (src.drop budget.length) []
            (((src ++ List.replicate budget.length false).take budget.length).reverse ++ acc) [] s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (budget.length + 1) := by
  induction budget with
  | nil =>
    intro src acc v
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s4, readTσ]; rfl)
  | cons _ b' ih =>
    intro src acc v
    cases src with
    | nil =>
      have hih := ih [] (false :: acc) (.inl none)
      simp only [List.drop_nil] at hih
      have htk : (([] ++ List.replicate (b'.length + 1) false).take (b'.length + 1)).reverse ++ acc =
          (([] ++ List.replicate b'.length false).take b'.length).reverse ++ (false :: acc) := by
        simp [List.replicate_succ, List.reverse_cons, List.append_assoc]
      simp only [List.length_cons, List.drop_nil]
      rw [htk]
      refine reaches_mono (reaches_step_trans ?_ hih) (by omega)
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s3, testStk_upd_s4, readTσ]; rfl
    | cons c src' =>
      have hih := ih src' (c :: acc) (.inl (some c))
      have htk : (((c :: src') ++ List.replicate (b'.length + 1) false).take (b'.length + 1)).reverse ++ acc =
          ((src' ++ List.replicate b'.length false).take b'.length).reverse ++ (c :: acc) := by
        rw [List.cons_append, List.take_succ_cons, take_append_replicate src' (Nat.le_succ _),
          List.reverse_cons, List.append_assoc, List.singleton_append]
      simp only [List.length_cons, List.drop_succ_cons, htk]
      refine reaches_mono (reaches_step_trans ?_ hih) (by omega)
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s3, testStk_upd_s4, readTσ]; rfl

private lemma reach_clearS1Take (s3 s5 s1 : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .clearS1Take), v, testStk tmInit tmStep tmOut [] [] s1 [] s3 [] s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revTable), .inl none,
        testStk tmInit tmStep tmOut [] [] [] [] s3 [] s5 [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (s1.length + 1) := by
  induction s1 generalizing v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl

private lemma reach_revTable (s5 l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .revTable), v, testStk tmInit tmStep tmOut [] [] [] [] l [] s5 acc (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .encInit), .inl none,
        testStk tmInit tmStep tmOut [] [] [] [] [] [] s5 (l.reverse ++ acc) (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s3, testStk_upd_s6, readTσ]; rfl

private lemma reach_encInit (tbl l : List Bool) (acc : List (tmInit.tm.Γ tmInit.tm.k₀))
    (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .encInit), v, testStk tmInit tmStep tmOut [] [] [] [] [] [] l tbl (sng1 tmInit tmInit.tm.k₀ acc) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inr (.inl tmInit.tm.main)), .inr (.inl tmInit.tm.initialState),
        testStk tmInit tmStep tmOut [] [] [] [] [] [] [] tbl
          (sng1 tmInit tmInit.tm.k₀ ((bitEncode l.reverse).map tmInit.inputAlphabet.symm ++ acc)) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, readTσ, bitEncode_listBool_nil]; rfl)
  | cons b t ih =>
    have hbit : bitEncode (b :: t).reverse = bitEncode t.reverse ++ [true, b, false] := by
      have hgen : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => rfl
        | cons a s ihs => simp [bitEncode_listBool_cons, ihs]
      rw [List.reverse_cons, hgen]
      rfl
    have hih := ih (tmInit.inputAlphabet.symm true :: tmInit.inputAlphabet.symm b :: tmInit.inputAlphabet.symm false :: acc)
      (.inl (some b))
    rw [hbit, List.map_append, List.append_assoc]
    refine reaches_mono (reaches_step_trans ?_ hih) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, testStk_upd_r1, sng1, readTσ]; rfl

private lemma reach_retInit (tbl l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .retInit), v, testStk tmInit tmStep tmOut [] [] acc [] [] [] [] tbl (sng1 tmInit tmInit.tm.k₁ (l.map tmInit.outputAlphabet.symm)) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .revInitOut), .inl none,
        testStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] tbl (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    have hru : Function.update (z1 tmInit) tmInit.tm.k₁ [] = z1 tmInit := sng1_nil tmInit tmInit.tm.k₁
    have hz : z1 tmInit tmInit.tm.k₁ = [] := rfl
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_r1, sng1, readTσ, hru, hz]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_r1, sng1, readTσ]; rfl

private lemma reach_revInitOut (tbl l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .revInitOut), v, testStk tmInit tmStep tmOut [] [] l [] [] [] acc tbl (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .foldLoop), .inl none,
        testStk tmInit tmStep tmOut [] [] [] [] [] [] (l.reverse ++ acc) tbl (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s5, readTσ]; rfl

private lemma reach_revState (rem l acc : List Bool) (r2 : ∀ k, List (tmStep.tm.Γ k))
    (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .revState), v, testStk tmInit tmStep tmOut [] [] acc [] [] [] l rem (z1 tmInit) r2 (z3 tmOut)⟩
      ⟨some (.inl .delStateToStep), .inl none,
        testStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] rem (z1 tmInit) r2 (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s5, readTσ]; rfl

private lemma reach_delStateToStep (rem l : List Bool) (tail : List (tmStep.tm.Γ tmStep.tm.k₀))
    (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .delStateToStep), v, testStk tmInit tmStep tmOut [] [] l [] [] [] [] rem (z1 tmInit) (sng2 tmStep tmStep.tm.k₀ tail) (z3 tmOut)⟩
      ⟨some (.inr (.inr (.inl tmStep.tm.main))), .inr (.inr (.inl tmStep.tm.initialState)),
        testStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem (z1 tmInit)
          (sng2 tmStep tmStep.tm.k₀ (l.reverse.flatMap (fun c => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm c]) ++ tail)) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing tail v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons c u ih =>
    have hfm : (c :: u).reverse.flatMap (fun d => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm d]) ++ tail =
        u.reverse.flatMap (fun d => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm d]) ++
          (tmStep.inputAlphabet.symm true :: tmStep.inputAlphabet.symm c :: tail) := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    refine reaches_mono (reaches_step_trans ?_ (ih (tmStep.inputAlphabet.symm true :: tmStep.inputAlphabet.symm c :: tail) (.inl (some c))))
      (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_r2, sng2, readTσ]; rfl

private lemma reach_retStep (rem l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .retStep), v, testStk tmInit tmStep tmOut [] [] acc [] [] [] [] rem (z1 tmInit) (sng2 tmStep tmStep.tm.k₁ (l.map tmStep.outputAlphabet.symm)) (z3 tmOut)⟩
      ⟨some (.inl .revStepOut), .inl none,
        testStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    have hru : Function.update (z2 tmStep) tmStep.tm.k₁ [] = z2 tmStep := sng2_nil tmStep tmStep.tm.k₁
    have hz : z2 tmStep tmStep.tm.k₁ = [] := rfl
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_r2, sng2, readTσ, hru, hz]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_r2, sng2, readTσ]; rfl

private lemma reach_revStepOut (rem l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .revStepOut), v, testStk tmInit tmStep tmOut [] [] l [] [] [] acc rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .foldLoop), .inl none,
        testStk tmInit tmStep tmOut [] [] [] [] [] [] (l.reverse ++ acc) rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s5, readTσ]; rfl

private lemma reach_toOutRev (l acc : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .toOutRev), v, testStk tmInit tmStep tmOut [] [] acc [] [] [] l [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      ⟨some (.inl .toOutPush), .inl none,
        testStk tmInit tmStep tmOut [] [] (l.reverse ++ acc) [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s5, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_s5, readTσ]; rfl

private lemma reach_toOutPush (l : List Bool) (acc : List (tmOut.tm.Γ tmOut.tm.k₀))
    (v : Testσ tmInit.tm tmStep.tm tmOut.tm) :
    Reaches (testTM tmInit tmStep tmOut)
      ⟨some (.inl .toOutPush), v, testStk tmInit tmStep tmOut [] [] l [] [] [] [] [] (z1 tmInit) (z2 tmStep) (sng3 tmOut tmOut.tm.k₀ acc)⟩
      ⟨some (.inr (.inr (.inr tmOut.tm.main))), .inr (.inr (.inr tmOut.tm.initialState)),
        testStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
          (sng3 tmOut tmOut.tm.k₀ (l.reverse.map tmOut.inputAlphabet.symm ++ acc))⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, readTσ]; rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (tmOut.inputAlphabet.symm b :: acc) (.inl (some b))))
      (by simp only [List.length_cons]; omega)
    simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1, testStk_upd_r3, sng3, readTσ]; rfl

private lemma reach_foldLoop {k n : ℕ}
    (hBound : ∀ (m : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ m →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate m false))).length ≤ (m + 1) ^ k + k)
    (rem : List Bool) :
    let B := (n + 1) ^ k + k
    ∀ (pref : List Bool) (v : Testσ tmInit.tm tmStep.tm tmOut.tm),
      pref.length + rem.length ≤ 2 ^ n →
      Reaches (testTM tmInit tmStep tmOut)
        ⟨some (.inl .foldLoop), v,
          testStk tmInit tmStep tmOut [] [] [] [] [] []
            (bitEncode (pref.foldl (fun s b => step (s, b)) (init (List.replicate n false))))
            rem (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        ⟨some (.inl .toOutRev), .inl none,
          testStk tmInit tmStep tmOut [] [] [] [] [] []
            (bitEncode ((pref ++ rem).foldl (fun s b => step (s, b)) (init (List.replicate n false))))
            [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩
        (rem.length * (tmStep.time.eval (6 * B + 2) + 15 * B + 10) + 1) := by
  intro B
  induction rem with
  | nil =>
    intro pref v _
    simp only [List.append_nil, List.length_nil, zero_mul, zero_add]
    exact reaches_step (by simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s6, readTσ]; rfl)
  | cons b rem' ih =>
    intro pref v hlen
    set s := pref.foldl (fun s c => step (s, c)) (init (List.replicate n false))
    have hsB : s.length ≤ B := hBound n pref (by simp only [List.length_cons] at hlen; omega)
    have hsbB : (step (s, b)).length ≤ B := by
      have := hBound n (pref ++ [b]) (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      simpa [s, List.foldl_append] using this
    have h1 : (testTM tmInit tmStep tmOut).step
        ⟨some (.inl .foldLoop), v,
          testStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode s) (b :: rem') (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
        some ⟨some (.inl .revState), .inl (some b),
          testStk tmInit tmStep tmOut [] [] [] [] [] [] (bitEncode s) rem' (z1 tmInit)
            (sng2 tmStep tmStep.tm.k₀ [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b]) (z3 tmOut)⟩ := by
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s6, testStk_upd_r2, sng2, readTσ]; rfl
    have h2 := reach_revState tmInit tmStep tmOut rem' (bitEncode s) []
      (sng2 tmStep tmStep.tm.k₀ [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b]) (.inl (some b))
    simp only [List.append_nil] at h2
    have h3 := reach_delStateToStep tmInit tmStep tmOut rem' (bitEncode s).reverse
      [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b] (.inl none)
    have hdel_map : (bitEncode s).reverse.reverse.flatMap
        (fun c => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm c]) ++
          [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b] =
        (bitEncode (s, b)).map tmStep.inputAlphabet.symm := by
      rw [List.reverse_reverse, bitEncode_prod_eq, bitEncode_bool_eq, List.map_append, List.map_singleton]
      have hfm : ∀ l : List Bool,
          l.flatMap (fun c => [tmStep.inputAlphabet.symm true, tmStep.inputAlphabet.symm c]) ++
            [tmStep.inputAlphabet.symm false, tmStep.inputAlphabet.symm b] =
          (delimit l).map tmStep.inputAlphabet.symm ++ [tmStep.inputAlphabet.symm b] := by
        intro l
        induction l with
        | nil => rfl
        | cons c u ihu => simp [delimit, ihu]
      exact hfm (bitEncode s)
    rw [hdel_map] at h3
    have houtS := tmStep.outputsFun (s, b)
    have hsub_match : StkMatch (testTM tmInit tmStep tmOut) tmStep.tm
        (fun k => .inr (.inr (.inl k))) (fun _ => Equiv.refl _)
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem' (z1 tmInit)
          (sng2 tmStep tmStep.tm.k₀ ((bitEncode (s, b)).map tmStep.inputAlphabet.symm)) (z3 tmOut))
        (initList tmStep.tm ((bitEncode (s, b)).map tmStep.inputAlphabet.symm)).stk
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem' (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k'
        simp only [testStk, sng2, initList]
        by_cases hk' : k' = tmStep.tm.k₀
        · subst hk'
          simp only [Function.update_self, dif_pos]
          change ((bitEncode (s, b)).map tmStep.inputAlphabet.symm).map id = _
          exact List.map_id _
        · simp [hk', z2]; rfl
      · intro k' hk'
        rcases k' with k' | k' | k' | k'
        · cases k' <;> rfl
        · rfl
        · exact absurd rfl (hk' k')
        · rfl
    have hM_sub : ∀ l : tmStep.tm.Λ, (testTM tmInit tmStep tmOut).m (.inr (.inr (.inl l))) =
        liftStmt tmStep.tm (fun k => .inr (.inr (.inl k))) (fun l => .inr (.inr (.inl l)))
          (fun s => .inr (.inr (.inl s))) (fun | .inr (.inr (.inl s)) => s | _ => tmStep.tm.initialState)
          (fun _ => Equiv.refl _) (.inl .retStep) (.inl none) (tmStep.tm.m l) := fun _ => rfl
    have hkInj : Function.Injective (fun k : tmStep.tm.K =>
        (.inr (.inr (.inl k)) : TestK ⊕ SubK tmInit.tm tmStep.tm tmOut.tm)) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_M', hmatch', hsub_reach⟩ := sub_reaches (testTM tmInit tmStep tmOut) tmStep.tm
      (fun k => .inr (.inr (.inl k))) (fun l => .inr (.inr (.inl l)))
      (fun s => .inr (.inr (.inl s))) (fun | .inr (.inr (.inl s)) => s | _ => tmStep.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retStep) (.inl none) hkInj (fun _ => rfl) hM_sub
      houtS.steps tmStep.tm.main tmStep.tm.initialState _ _
      (haltList tmStep.tm ((bitEncode (step (s, b))).map tmStep.outputAlphabet.symm))
      rfl houtS.evals_in_steps hsub_match
    have hSM'_eq : S_M' = testStk tmInit tmStep tmOut [] [] [] [] [] [] [] rem' (z1 tmInit)
        (sng2 tmStep tmStep.tm.k₁ ((bitEncode (step (s, b))).map tmStep.outputAlphabet.symm)) (z3 tmOut) := by
      funext k'
      rcases k' with k' | k' | k' | k'
      · rw [hmatch'.2 (.inl k') (fun _ h => by cases h)]; cases k' <;> rfl
      · rw [hmatch'.2 (.inr (.inl k')) (fun _ h => by cases h)]; rfl
      · have hk := hmatch'.1 k'
        change (S_M' (.inr (.inr (.inl k')))).map id = _ at hk
        simp only [List.map_id, haltList] at hk
        rw [hk]
        by_cases hkk : k' = tmStep.tm.k₁
        · subst hkk; simp [testStk, sng2]; rfl
        · simp [testStk, sng2, hkk, z2]; rfl
      · rw [hmatch'.2 (.inr (.inr (.inr k'))) (fun _ h => by cases h)]; rfl
    rw [hSM'_eq] at hsub_reach
    have h4 := reach_retStep tmInit tmStep tmOut rem' (bitEncode (step (s, b))) [] (.inl none)
    simp only [List.append_nil] at h4
    have h5 := reach_revStepOut tmInit tmStep tmOut rem' (bitEncode (step (s, b))).reverse [] (.inl none)
    simp only [List.append_nil, List.reverse_reverse] at h5
    have h6 := ih (pref ++ [b]) (.inl none) (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
    have hfold : (pref ++ [b]).foldl (fun s c => step (s, c)) (init (List.replicate n false)) = step (s, b) := by
      simp [s, List.foldl_append]
    have hfold2 : pref ++ [b] ++ rem' = pref ++ b :: rem' := by simp [List.append_assoc]
    rw [hfold, hfold2] at h6
    have hstep_le : houtS.steps ≤ tmStep.time.eval (6 * B + 2) := by
      refine houtS.steps_le_m.trans (poly_eval_mono tmStep.time ?_)
      simp only [bitEncode_prod_eq, bitEncode_bool_eq, List.length_append, length_delimit,
        bitEncode_listBool_length, List.length_singleton]
      omega
    refine reaches_mono
      (reaches_step_trans h1 (reaches_trans h2 (reaches_trans h3 (reaches_trans hsub_reach
        (reaches_trans h4 (reaches_trans h5 h6)))))) ?_
    simp only [List.length_cons, List.length_reverse, bitEncode_listBool_length]
    have hexp : (rem'.length + 1) * (tmStep.time.eval (6 * B + 2) + 15 * B + 10) =
        rem'.length * (tmStep.time.eval (6 * B + 2) + 15 * B + 10) +
          (tmStep.time.eval (6 * B + 2) + 15 * B + 10) := by ring
    omega

lemma testTM_reaches {k : ℕ}
    (hBound : ∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤ (n + 1) ^ k + k)
    (u pad x : List Bool) :
    let L := (bitEncode ((u, pad), x)).length
    let B := (L + 1) ^ k + k
    Reaches (testTM tmInit tmStep tmOut)
      (initList (testTM tmInit tmStep tmOut) (bitEncode ((u, pad), x)))
      (haltList (testTM tmInit tmStep tmOut) [testFn init step out ((u, pad), x)])
      (tmInit.time.eval (3 * L) +
        L * (tmStep.time.eval (6 * B + 2) + 15 * B + 10) +
        tmOut.time.eval (3 * B) + 15 * B + 20 * (L + 1) ^ 2 + 100) := by
  intro L B
  have hL : L = 12 * u.length + 6 * pad.length + 3 * x.length + 3 := by
    simp only [L, bitEncode_prod_eq, List.length_append, length_delimit, bitEncode_listBool_length]
    omega
  have hinit : initList (testTM tmInit tmStep tmOut) (bitEncode ((u, pad), x)) =
      ⟨some (.inl .parsePair), .inl none,
        testStk tmInit tmStep tmOut (delimit (delimit (bitEncode u) ++ bitEncode pad) ++ bitEncode x)
          [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
    simp only [initList, testTM, bitEncode_prod_eq]
    congr 1
    funext k'
    rcases k' with k' | k' | k' | k'
    · cases k' <;> rfl
    · rfl
    · rfl
    · rfl
  have hhalt : ∀ ans : Bool, haltList (testTM tmInit tmStep tmOut) [ans] =
      ⟨none, .inl none, testStk tmInit tmStep tmOut [] [ans] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
    intro ans
    simp only [haltList, testTM]
    congr 1
    funext k'
    rcases k' with k' | k' | k' | k'
    · cases k' <;> rfl
    · rfl
    · rfl
    · rfl
  rw [hinit, hhalt]
  have hp1 := reach_parsePair tmInit tmStep tmOut (delimit (bitEncode u) ++ bitEncode pad) (bitEncode x) [] (.inl none)
  simp only [List.append_nil] at hp1
  have hp2 := reach_revPair tmInit tmStep tmOut (bitEncode x) (delimit (bitEncode u) ++ bitEncode pad).reverse [] (.inl (some false))
  simp only [List.append_nil, List.reverse_reverse] at hp2
  have hp3 := reach_parseUEnc tmInit tmStep tmOut (bitEncode x) (bitEncode u) (bitEncode pad) [] (.inl none)
  simp only [List.append_nil] at hp3
  have hp4 := reach_countU tmInit tmStep tmOut (bitEncode x) (bitEncode pad) u.length (bitEncode u).reverse [] (.inl (some false))
    (by simp [bitEncode_listBool_length])
  simp only [List.append_nil] at hp4
  have hp5 := reach_decPad tmInit tmStep tmOut (bitEncode x) (List.replicate u.length false) pad.length (bitEncode pad) [] [] (.inl none)
    (by simp [bitEncode_listBool_length])
  simp only [List.append_nil] at hp5
  have hp6 := reach_decX tmInit tmStep tmOut (List.replicate pad.length false) (List.replicate u.length false)
    (List.replicate pad.length false) x [] (.inl none)
  simp only [List.append_nil] at hp6
  have hpre := reaches_trans hp1 (reaches_trans hp2 (reaches_trans hp3 (reaches_trans hp4 (reaches_trans hp5 hp6))))
  cases hpow : isPowTwoLen u pad with
  | false =>
    simp only [testFn, hpow, Bool.false_eq_true, ↓reduceIte]
    have hpow' : isPowTwoLen (List.replicate u.length false) (List.replicate pad.length false) = false := by
      cases h : isPowTwoLen (List.replicate u.length false) (List.replicate pad.length false)
      · rfl
      · have h1 := (isPowTwoLen_iff _ _).mp h
        simp only [List.length_replicate] at h1
        have h2 := (isPowTwoLen_iff u pad).mpr h1
        rw [hpow] at h2; cases h2
    have hfail := reach_powLoop_false tmInit tmStep tmOut x.reverse (List.replicate pad.length false)
      (List.replicate u.length false) (List.replicate pad.length false) [] (.inl none) hpow'
    refine reaches_mono (reaches_trans hpre hfail) ?_
    simp only [List.length_append, length_delimit, bitEncode_listBool_length, List.length_reverse,
      List.length_replicate, List.length_nil]
    have h1 : u.length + 1 ≤ L + 1 := by omega
    have h2 : 2 * pad.length + 6 ≤ 2 * (L + 1) + 6 := by omega
    have hmul : (u.length + 1) * (2 * pad.length + 6) ≤ (L + 1) * (2 * (L + 1) + 6) := Nat.mul_le_mul h1 h2
    have hsq : (L + 1) * (2 * (L + 1) + 6) + 10 * L ≤ 20 * (L + 1) ^ 2 + 50 := by nlinarith
    omega
  | true =>
    simp only [testFn, hpow, ↓reduceIte]
    have hpad_pow : pad.length = 2 ^ u.length := (isPowTwoLen_iff u pad).mp hpow
    have hpow' : isPowTwoLen (List.replicate u.length false) (List.replicate pad.length false) = true :=
      (isPowTwoLen_iff _ _).mpr (by simp [hpad_pow])
    have hpl := reach_powLoop_true tmInit tmStep tmOut x.reverse (List.replicate pad.length false)
      (List.replicate u.length false) (List.replicate pad.length false) [] (.inl none) hpow'
    simp only [List.append_nil, List.length_replicate] at hpl
    have hdi : (testTM tmInit tmStep tmOut).step
        ⟨some (.inl .buildDelXInit), .inl none,
          testStk tmInit tmStep tmOut [] [] [] x.reverse [] (List.replicate pad.length false)
            (List.replicate u.length false) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ =
        some ⟨some (.inl .buildDelX), .inl none,
          testStk tmInit tmStep tmOut [] [] [false] x.reverse [] (List.replicate pad.length false)
            (List.replicate u.length false) [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_s1]; rfl
    have hbd := reach_tBuildDelX tmInit tmStep tmOut (List.replicate pad.length false)
      (List.replicate u.length false) x.reverse [false] (.inl none)
    simp only [List.reverse_reverse, flatMap_delimit_eq] at hbd
    set table := (true :: delimit x ++ List.replicate pad.length false).take pad.length
    have htr := reach_takeRev tmInit tmStep tmOut (List.replicate u.length false)
      (List.replicate pad.length false) (true :: delimit x) [] (.inl none)
    simp only [List.length_replicate, List.append_nil] at htr
    have hcs := reach_clearS1Take tmInit tmStep tmOut table.reverse (List.replicate u.length false)
      ((true :: delimit x).drop pad.length) (.inl none)
    have hrt := reach_revTable tmInit tmStep tmOut (List.replicate u.length false) table.reverse [] (.inl none)
    simp only [List.append_nil, List.reverse_reverse] at hrt
    have hei := reach_encInit tmInit tmStep tmOut table (List.replicate u.length false) [] (.inl none)
    simp only [List.reverse_replicate, List.append_nil, sng1_nil] at hei
    -- Call tmInit
    have houtI := tmInit.outputsFun (List.replicate u.length false)
    have hsub_matchI : StkMatch (testTM tmInit tmStep tmOut) tmInit.tm
        (fun k => .inr (.inl k)) (fun _ => Equiv.refl _)
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] table
          (sng1 tmInit tmInit.tm.k₀ ((bitEncode (List.replicate u.length false)).map tmInit.inputAlphabet.symm))
          (z2 tmStep) (z3 tmOut))
        (initList tmInit.tm ((bitEncode (List.replicate u.length false)).map tmInit.inputAlphabet.symm)).stk
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] table (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k'
        simp only [testStk, sng1, initList]
        by_cases hk' : k' = tmInit.tm.k₀
        · subst hk'
          simp only [Function.update_self, dif_pos]
          change ((bitEncode (List.replicate u.length false)).map tmInit.inputAlphabet.symm).map id = _
          exact List.map_id _
        · simp [hk', z1]; rfl
      · intro k' hk'
        rcases k' with k' | k' | k' | k'
        · cases k' <;> rfl
        · exact absurd rfl (hk' k')
        · rfl
        · rfl
    have hM_subI : ∀ l : tmInit.tm.Λ, (testTM tmInit tmStep tmOut).m (.inr (.inl l)) =
        liftStmt tmInit.tm (fun k => .inr (.inl k)) (fun l => .inr (.inl l))
          (fun s => .inr (.inl s)) (fun | .inr (.inl s) => s | _ => tmInit.tm.initialState)
          (fun _ => Equiv.refl _) (.inl .retInit) (.inl none) (tmInit.tm.m l) := fun _ => rfl
    have hkInjI : Function.Injective (fun k : tmInit.tm.K =>
        (.inr (.inl k) : TestK ⊕ SubK tmInit.tm tmStep.tm tmOut.tm)) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_I', hmatchI', hsubI⟩ := sub_reaches (testTM tmInit tmStep tmOut) tmInit.tm
      (fun k => .inr (.inl k)) (fun l => .inr (.inl l))
      (fun s => .inr (.inl s)) (fun | .inr (.inl s) => s | _ => tmInit.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retInit) (.inl none) hkInjI (fun _ => rfl) hM_subI
      houtI.steps tmInit.tm.main tmInit.tm.initialState _ _
      (haltList tmInit.tm ((bitEncode (init (List.replicate u.length false))).map tmInit.outputAlphabet.symm))
      rfl houtI.evals_in_steps hsub_matchI
    have hSI'_eq : S_I' = testStk tmInit tmStep tmOut [] [] [] [] [] [] [] table
        (sng1 tmInit tmInit.tm.k₁ ((bitEncode (init (List.replicate u.length false))).map tmInit.outputAlphabet.symm))
        (z2 tmStep) (z3 tmOut) := by
      funext k'
      rcases k' with k' | k' | k' | k'
      · rw [hmatchI'.2 (.inl k') (fun _ h => by cases h)]; cases k' <;> rfl
      · have hk := hmatchI'.1 k'
        change (S_I' (.inr (.inl k'))).map id = _ at hk
        simp only [List.map_id, haltList] at hk
        rw [hk]
        by_cases hkk : k' = tmInit.tm.k₁
        · subst hkk; simp [testStk, sng1]; rfl
        · simp [testStk, sng1, hkk, z1]; rfl
      · rw [hmatchI'.2 (.inr (.inr (.inl k'))) (fun _ h => by cases h)]; rfl
      · rw [hmatchI'.2 (.inr (.inr (.inr k'))) (fun _ h => by cases h)]; rfl
    rw [hSI'_eq] at hsubI
    have hri := reach_retInit tmInit tmStep tmOut table (bitEncode (init (List.replicate u.length false))) [] (.inl none)
    simp only [List.append_nil] at hri
    have hrio := reach_revInitOut tmInit tmStep tmOut table (bitEncode (init (List.replicate u.length false))).reverse [] (.inl none)
    simp only [List.append_nil, List.reverse_reverse] at hrio
    -- Fold loop
    have htbl_len : table.length = pad.length := by
      simp only [table, List.length_take, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hfl := reach_foldLoop (n := u.length) tmInit tmStep tmOut hBound table [] (.inl none) (by simp [htbl_len, hpad_pow])
    simp only [List.foldl_nil, List.nil_append] at hfl
    -- Call tmOut
    set s_fin := table.foldl (fun s b => step (s, b)) (init (List.replicate u.length false))
    have htor := reach_toOutRev tmInit tmStep tmOut (bitEncode s_fin) [] (.inl none)
    simp only [List.append_nil] at htor
    have htop := reach_toOutPush tmInit tmStep tmOut (bitEncode s_fin).reverse [] (.inl none)
    simp only [List.reverse_reverse, List.append_nil, sng3_nil] at htop
    have houtO := tmOut.outputsFun s_fin
    have hsub_matchO : StkMatch (testTM tmInit tmStep tmOut) tmOut.tm
        (fun k => .inr (.inr (.inr k))) (fun _ => Equiv.refl _)
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
          (sng3 tmOut tmOut.tm.k₀ ((bitEncode s_fin).map tmOut.inputAlphabet.symm)))
        (initList tmOut.tm ((bitEncode s_fin).map tmOut.inputAlphabet.symm)).stk
        (testStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)) := by
      constructor
      · intro k'
        simp only [testStk, sng3, initList]
        by_cases hk' : k' = tmOut.tm.k₀
        · subst hk'
          simp only [Function.update_self, dif_pos]
          change ((bitEncode s_fin).map tmOut.inputAlphabet.symm).map id = _
          exact List.map_id _
        · simp [hk', z3]; rfl
      · intro k' hk'
        rcases k' with k' | k' | k' | k'
        · cases k' <;> rfl
        · rfl
        · rfl
        · exact absurd rfl (hk' k')
    have hM_subO : ∀ l : tmOut.tm.Λ, (testTM tmInit tmStep tmOut).m (.inr (.inr (.inr l))) =
        liftStmt tmOut.tm (fun k => .inr (.inr (.inr k))) (fun l => .inr (.inr (.inr l)))
          (fun s => .inr (.inr (.inr s))) (fun | .inr (.inr (.inr s)) => s | _ => tmOut.tm.initialState)
          (fun _ => Equiv.refl _) (.inl .retOut) (.inl none) (tmOut.tm.m l) := fun _ => rfl
    have hkInjO : Function.Injective (fun k : tmOut.tm.K =>
        (.inr (.inr (.inr k)) : TestK ⊕ SubK tmInit.tm tmStep.tm tmOut.tm)) :=
      fun _ _ h => by cases h; rfl
    obtain ⟨S_O', hmatchO', hsubO⟩ := sub_reaches (testTM tmInit tmStep tmOut) tmOut.tm
      (fun k => .inr (.inr (.inr k))) (fun l => .inr (.inr (.inr l)))
      (fun s => .inr (.inr (.inr s))) (fun | .inr (.inr (.inr s)) => s | _ => tmOut.tm.initialState)
      (fun _ => Equiv.refl _) (.inl .retOut) (.inl none) hkInjO (fun _ => rfl) hM_subO
      houtO.steps tmOut.tm.main tmOut.tm.initialState _ _
      (haltList tmOut.tm ((bitEncode (out s_fin)).map tmOut.outputAlphabet.symm))
      rfl houtO.evals_in_steps hsub_matchO
    have hSO'_eq : S_O' = testStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
        (sng3 tmOut tmOut.tm.k₁ [tmOut.outputAlphabet.symm (out s_fin)]) := by
      funext k'
      rcases k' with k' | k' | k' | k'
      · rw [hmatchO'.2 (.inl k') (fun _ h => by cases h)]; cases k' <;> rfl
      · rw [hmatchO'.2 (.inr (.inl k')) (fun _ h => by cases h)]; rfl
      · rw [hmatchO'.2 (.inr (.inr (.inl k'))) (fun _ h => by cases h)]; rfl
      · have hk := hmatchO'.1 k'
        change (S_O' (.inr (.inr (.inr k')))).map id = _ at hk
        simp only [List.map_id, haltList, bitEncode_bool_eq, List.map_cons, List.map_nil] at hk
        rw [hk]
        by_cases hkk : k' = tmOut.tm.k₁
        · subst hkk; simp [testStk, sng3]; rfl
        · simp [testStk, sng3, hkk, z3]; rfl
    rw [hSO'_eq] at hsubO
    have hretO : (testTM tmInit tmStep tmOut).step
        ⟨some (.inl .retOut), .inl none,
          testStk tmInit tmStep tmOut [] [] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep)
            (sng3 tmOut tmOut.tm.k₁ [tmOut.outputAlphabet.symm (out s_fin)])⟩ =
        some ⟨none, .inl none,
          testStk tmInit tmStep tmOut [] [out s_fin] [] [] [] [] [] [] (z1 tmInit) (z2 tmStep) (z3 tmOut)⟩ := by
      have hru : Function.update (z3 tmOut) tmOut.tm.k₁ [] = z3 tmOut := sng3_nil tmOut tmOut.tm.k₁
      simp [testStep_inl, testMainStmt, TM2.stepAux, testStk, testStk_upd_r3, testStk_upd_out, sng3,
        readTσ, hru]; rfl
    -- Step count bounds
    have hBu : (u.length + 1) ^ k + k ≤ B :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) k
    have hs0_le : (init (List.replicate u.length false)).length ≤ B :=
      (hBound u.length [] (Nat.zero_le _)).trans hBu
    have hsfin_le : s_fin.length ≤ B :=
      (hBound u.length table (by rw [htbl_len, hpad_pow])).trans hBu
    have hI_le : houtI.steps ≤ tmInit.time.eval (3 * L) :=
      houtI.steps_le_m.trans (poly_eval_mono tmInit.time (by simp [bitEncode_listBool_length]; omega))
    have hO_le : houtO.steps ≤ tmOut.time.eval (3 * B) :=
      houtO.steps_le_m.trans (poly_eval_mono tmOut.time (by simp [bitEncode_listBool_length]; omega))
    have hfl_le : table.length * (tmStep.time.eval (6 * ((u.length + 1) ^ k + k) + 2) +
          15 * ((u.length + 1) ^ k + k) + 10) ≤
        L * (tmStep.time.eval (6 * B + 2) + 15 * B + 10) := by
      refine Nat.mul_le_mul (by rw [htbl_len]; omega) ?_
      have hps : tmStep.time.eval (6 * ((u.length + 1) ^ k + k) + 2) ≤ tmStep.time.eval (6 * B + 2) :=
        poly_eval_mono tmStep.time (by omega)
      omega
    refine reaches_mono
      (reaches_trans hpre (reaches_trans hpl (reaches_step_trans hdi (reaches_trans hbd
        (reaches_trans htr (reaches_trans hcs (reaches_trans hrt (reaches_trans hei
          (reaches_trans hsubI (reaches_trans hri (reaches_trans hrio
            (reaches_trans hfl (reaches_trans htor (reaches_trans htop
              (reaches_trans hsubO (reaches_step hretO)))))))))))))))) ?_
    simp only [List.length_append, length_delimit, bitEncode_listBool_length, List.length_reverse,
      List.length_replicate, List.length_drop, List.length_cons, htbl_len]
    rw [htbl_len] at hfl_le
    have hdrop : 2 * x.length + 1 + 1 - pad.length ≤ 2 * x.length + 2 := Nat.sub_le _ _
    have h1 : u.length + 1 ≤ L + 1 := by omega
    have h2 : 2 * pad.length + 6 ≤ 2 * (L + 1) + 6 := by omega
    have hmul : (u.length + 1) * (2 * pad.length + 6) ≤ (L + 1) * (2 * (L + 1) + 6) := Nat.mul_le_mul h1 h2
    have hsq : (L + 1) * (2 * (L + 1) + 6) + 12 * L ≤ 20 * (L + 1) ^ 2 + 50 := by nlinarith
    omega

lemma isPolyTime_testFn {k : ℕ}
    (hInit : IsPolyTime init) (hStep : IsPolyTime step) (hOut : IsPolyTime out)
    (hBound : ∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤ (n + 1) ^ k + k) :
    IsPolyTime (testFn init step out) := by
  obtain ⟨tmInit⟩ := hInit
  obtain ⟨tmStep⟩ := hStep
  obtain ⟨tmOut⟩ := hOut
  let Q : Polynomial ℕ := (Polynomial.X + 1) ^ k + Polynomial.C k
  let P_total : Polynomial ℕ :=
    tmInit.time.comp (Polynomial.C 3 * Polynomial.X) +
      Polynomial.X * (tmStep.time.comp (Polynomial.C 6 * Q + Polynomial.C 2) +
        Polynomial.C 15 * Q + Polynomial.C 10) +
      tmOut.time.comp (Polynomial.C 3 * Q) +
      Polynomial.C 15 * Q + Polynomial.C 20 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100
  refine ⟨{
    tm := testTM tmInit tmStep tmOut
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := P_total
    outputsFun := fun p => by
      rcases p with ⟨⟨u, pad⟩, x⟩
      have hr := testTM_reaches tmInit tmStep tmOut hBound u pad x
      have hQ : ∀ m : ℕ, Q.eval m = (m + 1) ^ k + k := fun m => by simp [Q]
      have hpol : P_total.eval (bitEncode ((u, pad), x)).length =
          tmInit.time.eval (3 * (bitEncode ((u, pad), x)).length) +
            (bitEncode ((u, pad), x)).length *
              (tmStep.time.eval (6 * (((bitEncode ((u, pad), x)).length + 1) ^ k + k) + 2) +
                15 * (((bitEncode ((u, pad), x)).length + 1) ^ k + k) + 10) +
            tmOut.time.eval (3 * (((bitEncode ((u, pad), x)).length + 1) ^ k + k)) +
            15 * (((bitEncode ((u, pad), x)).length + 1) ^ k + k) +
            20 * ((bitEncode ((u, pad), x)).length + 1) ^ 2 + 100 := by
        simp [P_total, Polynomial.eval_comp, hQ]
      have hm1 : (bitEncode ((u, pad), x)).map
          (Equiv.refl ((testTM tmInit tmStep tmOut).Γ (testTM tmInit tmStep tmOut).k₀)).symm =
          bitEncode ((u, pad), x) := by
        change (bitEncode ((u, pad), x)).map id = _
        exact List.map_id _
      have hm2 : (bitEncode (testFn init step out ((u, pad), x))).map
          (Equiv.refl ((testTM tmInit tmStep tmOut).Γ (testTM tmInit tmStep tmOut).k₁)).symm =
          [testFn init step out ((u, pad), x)] := by
        change [testFn init step out ((u, pad), x)].map id = _
        exact List.map_id _
      show TM2OutputsInTime (testTM tmInit tmStep tmOut)
        ((bitEncode ((u, pad), x)).map (Equiv.refl ((testTM tmInit tmStep tmOut).Γ (testTM tmInit tmStep tmOut).k₀)).symm)
        (some ((bitEncode (testFn init step out ((u, pad), x))).map
          (Equiv.refl ((testTM tmInit tmStep tmOut).Γ (testTM tmInit tmStep tmOut).k₁)).symm))
        (P_total.eval (bitEncode ((u, pad), x)).length)
      rw [hm1, hm2, hpol]
      exact Classical.choice hr
  }⟩

end TestTM

theorem proof_H2 :
    ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ eval : (List Bool × List Bool) → Bool, IsPolyTime eval ∧
        ((∃ (init : List Bool → List Bool)
            (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
            IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
          (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
            (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
                (n + 1) ^ k + k) ∧
            ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
              (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
                ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
                  ∀ addr : List Bool, addr.length = n →
                    eval (code, addr) =
                      (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)) →
          ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
            ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
              (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
                ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true)) := by
  intro R hR
  refine ⟨evalFn R, isPolyTime_evalFn hR, ?_⟩
  rintro ⟨init, step, out, k, hInit, hStep, hOut, hBound, hSpec⟩
  refine ⟨testFn init step out, isPolyTime_testFn hInit hStep hOut hBound, ?_⟩
  intro t ht x hx
  have hpow : isPowTwoLen (List.replicate t false) (List.replicate (2 ^ t) false) = true :=
    (isPowTwoLen_iff _ _).mpr (by simp)
  simp only [testFn, hpow, ↓reduceIte, List.length_replicate]
  change out ((makeTable t x).foldl (fun s b => step (s, b)) (init (List.replicate t false))) = true ↔ _
  rw [hSpec t (makeTable t x) (makeTable_length t x)]
  exact evalFn_iff R ht hx

end PNeNPR2H3R4H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4.H2 :=
  PNeNPR2H3R4H2.proof_H2
