import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3

-- Step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3
-- Credit: @open-math-agents

open Computability Turing ComplexityTheory StateTransition
open BitstringEncoding

namespace PNeNPR2H3R4H1R3H2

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

/-! ### Section 2: Generic TM2 output length bound (`maxPush`) -/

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
    simp only [initList]
    by_cases hk : tm.tm.k₁ = tm.tm.k₀
    · rw [hk]; simp [cast_eq]
    · simp [hk]
  rw [hout] at h
  exact h.trans (Nat.add_le_add hin (Nat.mul_le_mul_right _ hle))

/-! ### Section 3: Encoding helpers -/

private lemma len_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp only [List.length_singleton]
    omega

private lemma bitEncode_append (p q : List Bool) :
    bitEncode (p ++ q) = bitEncode p ++ bitEncode q := by
  induction p with
  | nil => rfl
  | cons a u ih =>
    change delimit [a] ++ bitEncode (u ++ q) = (delimit [a] ++ bitEncode u) ++ bitEncode q
    rw [ih, List.append_assoc]

private lemma delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a u ih => simp [delimit, ih, List.flatMap_cons]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-! ### Section 4: The adaptive iteration TM2 -/

private abbrev QType := (List Bool × List Bool) × List Bool
private abbrev PIn := QType × List Bool
private abbrev POut := (List Bool × List Bool) × List Bool

section LoopTM

variable {pack : PIn → POut} {test : POut → Bool}
variable (tmP : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := PIn)).encode
  (BitstringEncoding.toEncoding (α := POut)).encode pack)
variable (tmT : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := POut)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode test)

private inductive LK (Kp Kt : Type)
  | inp | out | sQ | sCnt | sY | sTmp
  | p1 (k : Kp)
  | t1 (k : Kt)
  deriving DecidableEq

private instance instFintypeLK (Kp Kt : Type) [Fintype Kp] [Fintype Kt] : Fintype (LK Kp Kt) :=
  let e : LK Kp Kt ≃ (Fin 6 ⊕ (Kp ⊕ Kt)) := {
    toFun
      | .inp => .inl 0 | .out => .inl 1 | .sQ => .inl 2
      | .sCnt => .inl 3 | .sY => .inl 4 | .sTmp => .inl 5
      | .p1 k => .inr (.inl k) | .t1 k => .inr (.inr k)
    invFun
      | .inl i => match i.val with
        | 0 => .inp | 1 => .out | 2 => .sQ | 3 => .sCnt | 4 => .sY | _ => .sTmp
      | .inr (.inl k) => .p1 k
      | .inr (.inr k) => .t1 k
    left_inv := fun k => by cases k <;> rfl
    right_inv := fun x => by
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr y => cases y <;> rfl
  }
  Fintype.ofEquiv _ e.symm

private inductive LMain
  | uQ | decQ2 | loop | copyY | restY | copyQ | restQ
  | retP | feedT | retT | emitOut | clrQ
  deriving DecidableEq

private instance instFintypeLMain : Fintype LMain :=
  let e : LMain ≃ Fin 12 := {
    toFun
      | .uQ => 0 | .decQ2 => 1 | .loop => 2 | .copyY => 3 | .restY => 4
      | .copyQ => 5 | .restQ => 6 | .retP => 7 | .feedT => 8 | .retT => 9
      | .emitOut => 10 | .clrQ => 11
    invFun i := match i.val with
      | 0 => .uQ | 1 => .decQ2 | 2 => .loop | 3 => .copyY | 4 => .restY
      | 5 => .copyQ | 6 => .restQ | 7 => .retP | 8 => .feedT | 9 => .retT
      | 10 => .emitOut | _ => .clrQ
    left_inv := fun l => by cases l <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl
  }
  Fintype.ofEquiv _ e.symm

private def LΓ : LK tmP.tm.K tmT.tm.K → Type
  | .p1 k => tmP.tm.Γ k
  | .t1 k => tmT.tm.Γ k
  | _ => Bool

private abbrev LΛ := LMain ⊕ (tmP.tm.Λ ⊕ tmT.tm.Λ)
private abbrev Lσ := Option Bool ⊕ (tmP.tm.σ ⊕ tmT.tm.σ)

private def readLσ (v : Lσ tmP tmT) : Option Bool :=
  match v with
  | .inl o => o
  | .inr _ => none

private def lMainStmt (l : LMain) : TM2.Stmt (LΓ tmP tmT) (LΛ tmP tmT) (Lσ tmP tmT) :=
  match l with
  | .uQ =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.branch (fun v => (readLσ tmP tmT v).getD false)
          (.pop .inp (fun _ o => .inl o)
            (.branch (fun v => (readLσ tmP tmT v).isSome)
              (.push .sQ (fun _ => true)
                (.push .sQ (fun _ => true)
                  (.push .sQ (fun _ => true)
                    (.push .sQ (fun v => (readLσ tmP tmT v).getD false)
                      (.goto (fun _ => .inl .uQ))))))
              (.goto (fun _ => .inl .emitOut))))
          (.push .sQ (fun _ => true)
            (.push .sQ (fun _ => false)
              (.goto (fun _ => .inl .decQ2)))))
        (.goto (fun _ => .inl .emitOut)))
  | .decQ2 =>
    .pop .inp (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.pop .inp (fun _ o => .inl o)
          (.branch (fun v => (readLσ tmP tmT v).isSome)
            (.push .sCnt (fun _ => false)
              (.push .sQ (fun _ => true)
                (.push .sQ (fun _ => true)
                  (.push .sQ (fun _ => true)
                    (.push .sQ (fun v => (readLσ tmP tmT v).getD false)
                      (.push .sQ (fun _ => true)
                        (.push .sQ (fun _ => false)
                          (.pop .inp (fun _ _ => .inl none)
                            (.goto (fun _ => .inl .decQ2))))))))))
            (.goto (fun _ => .inl .emitOut))))
        (.push .sQ (fun _ => false)
          (.goto (fun _ => .inl .loop))))
  | .loop =>
    .pop .sCnt (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push (.p1 tmP.tm.k₀) (fun _ => tmP.inputAlphabet.symm false)
          (.push (.p1 tmP.tm.k₀) (fun _ => tmP.inputAlphabet.symm false)
            (.push (.p1 tmP.tm.k₀) (fun _ => tmP.inputAlphabet.symm true)
              (.goto (fun _ => .inl .copyY)))))
        (.goto (fun _ => .inl .emitOut)))
  | .copyY =>
    .pop .sY (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sTmp (fun v => (readLσ tmP tmT v).getD false)
          (.push (.p1 tmP.tm.k₀) (fun _ => tmP.inputAlphabet.symm false)
            (.push (.p1 tmP.tm.k₀) (fun v => tmP.inputAlphabet.symm ((readLσ tmP tmT v).getD false))
              (.push (.p1 tmP.tm.k₀) (fun _ => tmP.inputAlphabet.symm true)
                (.goto (fun _ => .inl .copyY))))))
        (.goto (fun _ => .inl .restY)))
  | .restY =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sY (fun v => (readLσ tmP tmT v).getD false)
          (.goto (fun _ => .inl .restY)))
        (.goto (fun _ => .inl .copyQ)))
  | .copyQ =>
    .pop .sQ (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sTmp (fun v => (readLσ tmP tmT v).getD false)
          (.push (.p1 tmP.tm.k₀) (fun v => tmP.inputAlphabet.symm ((readLσ tmP tmT v).getD false))
            (.goto (fun _ => .inl .copyQ))))
        (.goto (fun _ => .inl .restQ)))
  | .restQ =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sQ (fun v => (readLσ tmP tmT v).getD false)
          (.goto (fun _ => .inl .restQ)))
        (.load (fun _ => .inr (.inl tmP.tm.initialState))
          (.goto (fun _ => .inr (.inl tmP.tm.main)))))
  | .retP =>
    .pop (.p1 tmP.tm.k₁) (fun _ o => .inl (o.map tmP.outputAlphabet))
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sTmp (fun v => (readLσ tmP tmT v).getD false)
          (.goto (fun _ => .inl .retP)))
        (.goto (fun _ => .inl .feedT)))
  | .feedT =>
    .pop .sTmp (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push (.t1 tmT.tm.k₀) (fun v => tmT.inputAlphabet.symm ((readLσ tmP tmT v).getD false))
          (.goto (fun _ => .inl .feedT)))
        (.load (fun _ => .inr (.inr tmT.tm.initialState))
          (.goto (fun _ => .inr (.inr tmT.tm.main)))))
  | .retT =>
    .pop (.t1 tmT.tm.k₁) (fun _ o => .inl (o.map tmT.outputAlphabet))
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .sY (fun v => !((readLσ tmP tmT v).getD false))
          (.goto (fun _ => .inl .loop)))
        (.goto (fun _ => .inl .loop)))
  | .emitOut =>
    .pop .sY (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.push .out (fun _ => false)
          (.push .out (fun v => (readLσ tmP tmT v).getD false)
            (.push .out (fun _ => true)
              (.goto (fun _ => .inl .emitOut)))))
        (.goto (fun _ => .inl .clrQ)))
  | .clrQ =>
    .pop .sQ (fun _ o => .inl o)
      (.branch (fun v => (readLσ tmP tmT v).isSome)
        (.goto (fun _ => .inl .clrQ))
        (.load (fun _ => .inl none) .halt))

private def lTM : FinTM2 where
  K := LK tmP.tm.K tmT.tm.K
  k₀ := .inp
  k₁ := .out
  Γ := LΓ tmP tmT
  Λ := LΛ tmP tmT
  main := .inl .uQ
  σ := Lσ tmP tmT
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  kFin := by letI := tmP.tm.kFin; letI := tmT.tm.kFin; exact inferInstance
  kDecidableEq := by letI := tmP.tm.kDecidableEq; letI := tmT.tm.kDecidableEq; exact inferInstance
  ΛFin := by letI := tmP.tm.ΛFin; letI := tmT.tm.ΛFin; exact inferInstance
  σFin := by letI := tmP.tm.σFin; letI := tmT.tm.σFin; exact inferInstance
  m
    | .inl l => lMainStmt tmP tmT l
    | .inr (.inl l) =>
      liftStmt tmP.tm LK.p1 (fun l' => .inr (.inl l'))
        (fun s => .inr (.inl s))
        (fun | .inr (.inl s) => s | _ => tmP.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retP) (.inl none) (tmP.tm.m l)
    | .inr (.inr l) =>
      liftStmt tmT.tm LK.t1 (fun l' => .inr (.inr l'))
        (fun s => .inr (.inr s))
        (fun | .inr (.inr s) => s | _ => tmT.tm.initialState)
        (fun _ => Equiv.refl _) (.inl .retT) (.inl none) (tmT.tm.m l)

private def lStk (inp out sQ sCnt sY sTmp : List Bool)
    (sp : ∀ k : tmP.tm.K, List (tmP.tm.Γ k))
    (st : ∀ k : tmT.tm.K, List (tmT.tm.Γ k)) : ∀ k, List (LΓ tmP tmT k)
  | .inp => inp | .out => out | .sQ => sQ | .sCnt => sCnt | .sY => sY | .sTmp => sTmp
  | .p1 k => sp k | .t1 k => st k

private def zP : ∀ k : tmP.tm.K, List (tmP.tm.Γ k) := fun _ => []
private def zT : ∀ k : tmT.tm.K, List (tmT.tm.Γ k) := fun _ => []

private def sngP (k0 : tmP.tm.K) (l : List (tmP.tm.Γ k0)) : ∀ k : tmP.tm.K, List (tmP.tm.Γ k) :=
  letI := tmP.tm.kDecidableEq
  Function.update (zP tmP) k0 l

private def sngT (k0 : tmT.tm.K) (l : List (tmT.tm.Γ k0)) : ∀ k : tmT.tm.K, List (tmT.tm.Γ k) :=
  letI := tmT.tm.kDecidableEq
  Function.update (zT tmT) k0 l

private lemma sngP_nil (k0 : tmP.tm.K) : sngP tmP k0 [] = zP tmP := by
  funext k; let := tmP.tm.kDecidableEq; by_cases hk : k = k0
  · subst hk; simp [sngP, zP, Function.update]
  · simp [sngP, zP, Function.update, hk]

private lemma sngT_nil (k0 : tmT.tm.K) : sngT tmT k0 [] = zT tmT := by
  funext k; let := tmT.tm.kDecidableEq; by_cases hk : k = k0
  · subst hk; simp [sngT, zT, Function.update]
  · simp [sngT, zT, Function.update, hk]

private lemma lStk_ext {f g : ∀ k, List (LΓ tmP tmT k)}
    (h0 : f .inp = g .inp) (h1 : f .out = g .out) (h2 : f .sQ = g .sQ)
    (h3 : f .sCnt = g .sCnt) (h4 : f .sY = g .sY) (h5 : f .sTmp = g .sTmp)
    (hp : ∀ k, f (.p1 k) = g (.p1 k)) (ht : ∀ k, f (.t1 k) = g (.t1 k)) : f = g := by
  funext k; cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact hp _ | exact ht _

private lemma lStep_inl (l : LMain) (v : Lσ tmP tmT) (S : ∀ k, List (LΓ tmP tmT k)) :
    (lTM tmP tmT).step ⟨some (.inl l), v, S⟩ =
      some (@TM2.stepAux (LK tmP.tm.K tmT.tm.K) (LΓ tmP tmT) (LΛ tmP tmT) (Lσ tmP tmT) (lTM tmP tmT).kDecidableEq
        (lMainStmt tmP tmT l) v S) := rfl

private lemma reach_uQ (l rest acc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .uQ), v, lStk tmP tmT (delimit l ++ rest) [] acc [] [] [] (zP tmP) (zT tmT)⟩
      ⟨some (.inl .decQ2), .inl (some false),
        lStk tmP tmT rest [] (((l.flatMap (fun c => [true, c]) ++ [false]).flatMap (fun c => [true, c])).reverse ++ acc) [] [] [] (zP tmP) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, delimit, List.flatMap_nil, List.nil_append,
      List.flatMap_cons, List.cons_append, List.reverse_cons, List.reverse_nil, List.head?, List.tail,
      Option.map, Option.isSome, Option.getD, Function.update, cond, Bool.cond_true, Bool.cond_false,
      ↓reduceDIte, ↓reduceIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)
  | cons b t ih =>
    have hacc : (((b :: t).flatMap (fun c => [true, c]) ++ [false]).flatMap (fun c => [true, c])).reverse ++ acc =
        ((t.flatMap (fun c => [true, c]) ++ [false]).flatMap (fun c => [true, c])).reverse ++
          (b :: true :: true :: true :: acc) := by
      simp [List.flatMap_cons, List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [hacc]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: true :: true :: true :: acc) (.inl (some b))))
      (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, delimit, List.cons_append, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)

private lemma reach_decQ2 (l acc cnt : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .decQ2), v, lStk tmP tmT (bitEncode l) [] acc cnt [] [] (zP tmP) (zT tmT)⟩
      ⟨some (.inl .loop), .inl none,
        lStk tmP tmT [] []
          (false :: ((bitEncode l).flatMap (fun c => [true, c])).reverse ++ acc)
          (List.replicate l.length false ++ cnt) [] [] (zP tmP) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing acc cnt v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, bitEncode, BitstringEncoding.toEncoding,
      List.map_nil, List.flatten_nil, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.length_nil, List.replicate_zero, List.head?, List.tail, Option.isSome,
      Option.getD, Function.update, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)
  | cons b t ih =>
    have hbe : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    have hq : false :: ((bitEncode (b :: t)).flatMap (fun c => [true, c])).reverse ++ acc =
        false :: ((bitEncode t).flatMap (fun c => [true, c])).reverse ++
          (false :: true :: b :: true :: true :: true :: acc) := by
      rw [hbe]; simp [List.flatMap_cons, List.reverse_cons, List.append_assoc]
    have hcnt : List.replicate (b :: t).length false ++ cnt =
        List.replicate t.length false ++ (false :: cnt) := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hq, hcnt, hbe]
    refine reaches_mono
      (reaches_step_trans ?_ (ih (false :: true :: b :: true :: true :: true :: acc) (false :: cnt) (.inl none)))
      (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)

private lemma reach_copyY (sQ sCnt l tmp pacc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .copyY), v,
        lStk tmP tmT [] [] sQ sCnt l.reverse tmp
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      ⟨some (.inl .restY), .inl none,
        lStk tmP tmT [] [] sQ sCnt [] (l ++ tmp)
          (sngP tmP tmP.tm.k₀ ((bitEncode l ++ pacc).map tmP.inputAlphabet.symm)) (zT tmT)⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing tmp pacc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, bitEncode, BitstringEncoding.toEncoding,
      List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append, List.head?, List.tail,
      Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.append_assoc, List.singleton_append]
    have hbe : bitEncode (t ++ [b]) ++ pacc = bitEncode t ++ (true :: b :: false :: pacc) := by
      rw [bitEncode_append]; have : bitEncode [b] = [true, b, false] := rfl; rw [this, List.append_assoc]; rfl
    rw [hbe]
    refine reaches_mono
      (reaches_step_trans ?_ (ih (b :: tmp) (true :: b :: false :: pacc) (.inl (some b))))
      (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngP, List.map_cons, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT
    all_goals simp only [lStk, Function.update, zP, zT]
    all_goals try rfl
    · intro k; by_cases hk : k = tmP.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl
    · intro k; rfl

private lemma reach_restY (sQ sCnt l acc pacc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .restY), v,
        lStk tmP tmT [] [] sQ sCnt acc l
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      ⟨some (.inl .copyQ), .inl none,
        lStk tmP tmT [] [] sQ sCnt (l.reverse ++ acc) []
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.reverse_nil, List.nil_append,
      List.head?, List.tail, Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)

private lemma reach_copyQ (sCnt sY l tmp pacc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .copyQ), v,
        lStk tmP tmT [] [] l.reverse sCnt sY tmp
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      ⟨some (.inl .restQ), .inl none,
        lStk tmP tmT [] [] [] sCnt sY (l ++ tmp)
          (sngP tmP tmP.tm.k₀ ((l ++ pacc).map tmP.inputAlphabet.symm)) (zT tmT)⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing tmp pacc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.reverse_nil, List.nil_append,
      List.head?, List.tail, Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: tmp) (b :: pacc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngP, List.map_cons, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT
    all_goals simp only [lStk, Function.update, zP, zT]
    all_goals try rfl
    · intro k; by_cases hk : k = tmP.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl
    · intro k; rfl

private lemma reach_restQ (sCnt sY l acc pacc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .restQ), v,
        lStk tmP tmT [] [] acc sCnt sY l
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      ⟨some (.inr (.inl tmP.tm.main)), .inr (.inl tmP.tm.initialState),
        lStk tmP tmT [] [] (l.reverse ++ acc) sCnt sY []
          (sngP tmP tmP.tm.k₀ (pacc.map tmP.inputAlphabet.symm)) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.reverse_nil, List.nil_append,
      List.head?, List.tail, Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zT] <;> (try intro k) <;> (try rfl)

private lemma reach_retP (sQ sCnt sY l acc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .retP), v,
        lStk tmP tmT [] [] sQ sCnt sY acc
          (sngP tmP tmP.tm.k₁ (l.map tmP.outputAlphabet.symm)) (zT tmT)⟩
      ⟨some (.inl .feedT), .inl none,
        lStk tmP tmT [] [] sQ sCnt sY (l.reverse ++ acc) (zP tmP) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    simp only [List.map_nil, sngP_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, zP, List.head?, List.tail, Option.map,
      Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT
    all_goals simp only [lStk, Function.update, zP, zT]
    all_goals try rfl
    · intro k; by_cases hk : k = tmP.tm.k₁
      · subst hk; simp; rfl
      · simp [hk]; rfl
    · intro k; rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: acc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngP, List.map_cons, List.head?, List.tail,
      Option.map, Option.isSome, Option.getD, Equiv.apply_symm_apply, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT
    all_goals simp only [lStk, Function.update, zP, zT]
    all_goals try rfl
    · intro k; by_cases hk : k = tmP.tm.k₁
      · subst hk; simp; rfl
      · simp [hk]; rfl
    · intro k; rfl

private lemma reach_feedT (sQ sCnt sY l tacc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .feedT), v,
        lStk tmP tmT [] [] sQ sCnt sY l.reverse (zP tmP)
          (sngT tmT tmT.tm.k₀ (tacc.map tmT.inputAlphabet.symm))⟩
      ⟨some (.inr (.inr tmT.tm.main)), .inr (.inr tmT.tm.initialState),
        lStk tmP tmT [] [] sQ sCnt sY [] (zP tmP)
          (sngT tmT tmT.tm.k₀ ((l ++ tacc).map tmT.inputAlphabet.symm))⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing tacc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.reverse_nil, List.nil_append,
      List.head?, List.tail, Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP] <;> (try intro k) <;> (try rfl)
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.append_assoc, List.singleton_append]
    refine reaches_mono (reaches_step_trans ?_ (ih (b :: tacc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngT, List.map_cons, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT
    all_goals simp only [lStk, Function.update, zP, zT]
    all_goals try rfl
    · intro k; rfl
    · intro k; by_cases hk : k = tmT.tm.k₀
      · subst hk; simp; rfl
      · simp [hk]; rfl

private lemma reach_retT (sQ sCnt sY : List Bool) (b : Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .retT), v,
        lStk tmP tmT [] [] sQ sCnt sY [] (zP tmP)
          (sngT tmT tmT.tm.k₁ ([b].map tmT.outputAlphabet.symm))⟩
      ⟨some (.inl .loop), .inl (some b),
        lStk tmP tmT [] [] sQ sCnt ((!b) :: sY) [] (zP tmP) (zT tmT)⟩
      1 := by
  refine reaches_step ?_
  rw [lStep_inl]
  let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
  simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngT, List.map_cons, List.map_nil,
    List.head?, List.tail, Option.map, Option.isSome, Option.getD, Equiv.apply_symm_apply,
    Function.update, cond, ↓reduceDIte]
  apply congrArg some; congr 1
  apply lStk_ext tmP tmT
  all_goals simp only [lStk, Function.update, zP, zT]
  all_goals try rfl
  · intro k; rfl
  · intro k; by_cases hk : k = tmT.tm.k₁
    · subst hk; simp; rfl
    · simp [hk]; rfl

private lemma reach_emitOut (sQ l acc : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .emitOut), v, lStk tmP tmT [] acc sQ [] l.reverse [] (zP tmP) (zT tmT)⟩
      ⟨some (.inl .clrQ), .inl none,
        lStk tmP tmT [] (bitEncode l ++ acc) sQ [] [] [] (zP tmP) (zT tmT)⟩
      (l.length + 1) := by
  induction l using List.reverseRecOn generalizing acc v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, bitEncode, BitstringEncoding.toEncoding,
      List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append, List.head?, List.tail,
      Option.isSome, Option.getD, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)
  | append_singleton t b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hbe : bitEncode (t ++ [b]) ++ acc = bitEncode t ++ (true :: b :: false :: acc) := by
      rw [bitEncode_append]; have : bitEncode [b] = [true, b, false] := rfl; rw [this, List.append_assoc]; rfl
    rw [hbe]
    refine reaches_mono (reaches_step_trans ?_ (ih (true :: b :: false :: acc) (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, Option.getD, Function.update, cond, ↓reduceDIte]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)

private lemma reach_clrQ (out l : List Bool) (v : Lσ tmP tmT) :
    Reaches (lTM tmP tmT)
      ⟨some (.inl .clrQ), v, lStk tmP tmT [] out l [] [] [] (zP tmP) (zT tmT)⟩
      ⟨none, .inl none, lStk tmP tmT [] out [] [] [] [] (zP tmP) (zT tmT)⟩
      (l.length + 1) := by
  induction l generalizing v with
  | nil =>
    refine reaches_step ?_
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)
  | cons b t ih =>
    refine reaches_mono (reaches_step_trans ?_ (ih (.inl (some b)))) (by simp)
    rw [lStep_inl]
    let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
    simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail,
      Option.isSome, cond]
    apply congrArg some; congr 1
    apply lStk_ext tmP tmT <;> simp [lStk, Function.update, zP, zT] <;> (try intro k) <;> (try rfl)

include tmP tmT in
private lemma isPolyTime_loopFn :
    IsPolyTime (fun q : QType => (fun y : List Bool => y ++ [!test (pack (q, y ++ [false]))])^[q.2.length] []) := by
  let MP := maxPush tmP.tm
  let B_P : Polynomial ℕ :=
    Polynomial.C 5 * Polynomial.X + Polynomial.C 1 +
      Polynomial.C MP * tmP.time.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C 1)
  let P_time : Polynomial ℕ :=
    Polynomial.X * (tmP.time.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C 1) +
      tmT.time.comp B_P + Polynomial.C 2 * B_P + Polynomial.C 6 * Polynomial.X + Polynomial.C 10) +
    Polynomial.C 5 * Polynomial.X + Polynomial.C 5
  refine ⟨{
    tm := lTM tmP tmT
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := P_time
    outputsFun := fun q => by
      let step := fun y : List Bool => y ++ [!test (pack (q, y ++ [false]))]
      set L := (bitEncode q).length
      have hq_enc : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
      have hL_eq : L = (delimit (bitEncode q.1)).length + (bitEncode q.2).length := by
        show (bitEncode q).length = _; rw [hq_enc, List.length_append]
      have hq2_le : q.2.length ≤ L := by rw [hL_eq, len_bitEncode_list]; omega
      have hsQ_len : (delimit (bitEncode q)).length = 2 * L + 1 := by
        rw [length_delimit]
      have hB_eval : B_P.eval L = (5 * L + 1) + MP * tmP.time.eval (5 * L + 1) := by
        simp [B_P, Polynomial.eval_comp]
      have hP_eval : P_time.eval L =
          L * (tmP.time.eval (5 * L + 1) + tmT.time.eval (B_P.eval L) + 2 * B_P.eval L + 6 * L + 10) +
            5 * L + 5 := by
        simp [P_time, Polynomial.eval_comp]
      -- Step 1: uQ and decQ2
      have h1 := reach_uQ tmP tmT (bitEncode q.1) (bitEncode q.2) [] (.inl none)
      rw [List.append_nil] at h1
      have h2 := reach_decQ2 tmP tmT q.2
        ((bitEncode q.1).flatMap (fun c => [true, c]) ++ [false] |>.flatMap (fun c => [true, c]) |>.reverse)
        [] (.inl (some false))
      rw [List.append_nil] at h2
      have hsQ_eq : false :: ((bitEncode q.2).flatMap (fun c => [true, c])).reverse ++
          (((bitEncode q.1).flatMap (fun c => [true, c]) ++ [false]).flatMap (fun c => [true, c])).reverse =
          (delimit (bitEncode q)).reverse := by
        rw [hq_enc, delimit_eq_flatMap (delimit (bitEncode q.1) ++ bitEncode q.2),
            delimit_eq_flatMap (bitEncode q.1)]
        simp [List.flatMap_append, List.reverse_append, List.append_assoc]
      rw [hsQ_eq] at h2
      have hsetup := reaches_trans h1 h2
      -- One iteration lemma
      let iterCost := tmP.time.eval (5 * L + 1) + tmT.time.eval (B_P.eval L) + 2 * B_P.eval L + 6 * L + 10
      have hiter : ∀ (k : ℕ) (y : List Bool) (v : Lσ tmP tmT),
          y.length + k + 1 ≤ L →
          Reaches (lTM tmP tmT)
            ⟨some (.inl .loop), v,
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate (k + 1) false)
                y.reverse [] (zP tmP) (zT tmT)⟩
            ⟨some (.inl .loop), .inl (some (test (pack (q, y ++ [false])))),
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false)
                (step y).reverse [] (zP tmP) (zT tmT)⟩
            iterCost := by
        intro k y v hbound
        have hstep_pop : Reaches (lTM tmP tmT)
            ⟨some (.inl .loop), v,
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate (k + 1) false)
                y.reverse [] (zP tmP) (zT tmT)⟩
            ⟨some (.inl .copyY), .inl (some false),
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false)
                y.reverse [] (sngP tmP tmP.tm.k₀ (([true, false, false]).map tmP.inputAlphabet.symm)) (zT tmT)⟩
            1 := by
          refine reaches_step ?_
          rw [lStep_inl, List.replicate_succ]
          let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
          simp only [lMainStmt, TM2.stepAux, lStk, readLσ, sngP, zP, List.map_cons, List.map_nil,
            List.head?, List.tail, Option.map, Option.isSome, Option.getD, Function.update, cond,
            Bool.cond_true, ↓reduceDIte, ↓reduceIte]
          apply congrArg some; congr 1
          apply lStk_ext tmP tmT
          all_goals simp only [lStk, Function.update, sngP, zP, zT]
          all_goals try rfl
          · intro kk; by_cases hk : kk = tmP.tm.k₀
            · subst hk; simp; rfl
            · simp [hk]; rfl
          · intro kk; rfl
        have hcy := reach_copyY tmP tmT (delimit (bitEncode q)).reverse (List.replicate k false) y [] [true, false, false] (.inl (some false))
        rw [List.append_nil] at hcy
        have hry := reach_restY tmP tmT (delimit (bitEncode q)).reverse (List.replicate k false) y [] (bitEncode y ++ [true, false, false]) (.inl none)
        rw [List.append_nil] at hry
        have hcq := reach_copyQ tmP tmT (List.replicate k false) y.reverse (delimit (bitEncode q)) [] (bitEncode y ++ [true, false, false]) (.inl none)
        rw [List.append_nil] at hcq
        have hrq := reach_restQ tmP tmT (List.replicate k false) y.reverse (delimit (bitEncode q)) [] (delimit (bitEncode q) ++ (bitEncode y ++ [true, false, false])) (.inl none)
        rw [List.append_nil] at hrq
        have hp_in_eq : delimit (bitEncode q) ++ (bitEncode y ++ [true, false, false]) = bitEncode (q, y ++ [false]) := by
          change _ = delimit (bitEncode q) ++ bitEncode (y ++ [false])
          rw [bitEncode_append]; rfl
        rw [hp_in_eq] at hcq hrq
        -- Call tmP
        obtain ⟨⟨steps_p, hev_p⟩, hle_p⟩ := tmP.outputsFun (q, y ++ [false])
        have hstk_p : StkMatch (lTM tmP tmT) tmP.tm LK.p1 (fun _ => Equiv.refl _)
            (lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse []
              (sngP tmP tmP.tm.k₀ ((bitEncode (q, y ++ [false])).map tmP.inputAlphabet.symm)) (zT tmT))
            (initList tmP.tm ((bitEncode (q, y ++ [false])).map tmP.inputAlphabet.symm)).stk
            (lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse [] (zP tmP) (zT tmT)) := by
          constructor
          · intro kk
            let _ := tmP.tm.kDecidableEq
            simp only [lStk, sngP, zP, initList]
            by_cases hk : kk = tmP.tm.k₀
            · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
            · simp only [Function.update, hk, dite_false]; rfl
          · intro kk' hk'; cases kk' <;> simp [lStk] <;> first | rfl | (rename_i kk; exact absurd rfl (hk' kk))
        have hpInj : Function.Injective (LK.p1 : tmP.tm.K → LK tmP.tm.K tmT.tm.K) := fun _ _ h => by cases h; rfl
        obtain ⟨SMp', hmp', hr_p⟩ := sub_reaches (lTM tmP tmT) tmP.tm
          LK.p1 (fun l' => .inr (.inl l')) (fun s => .inr (.inl s))
          (fun | .inr (.inl s) => s | _ => tmP.tm.initialState)
          (fun _ => Equiv.refl _) (.inl .retP) (.inl none) hpInj (fun _ => rfl) (fun _ => rfl)
          steps_p tmP.tm.main tmP.tm.initialState _ _ _ rfl hev_p hstk_p
        have hSMp'_eq : SMp' = lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse []
            (sngP tmP tmP.tm.k₁ ((bitEncode (pack (q, y ++ [false]))).map tmP.outputAlphabet.symm)) (zT tmT) := by
          apply lStk_ext tmP tmT
          · exact hmp'.2 .inp (fun _ h => by cases h)
          · exact hmp'.2 .out (fun _ h => by cases h)
          · exact hmp'.2 .sQ (fun _ h => by cases h)
          · exact hmp'.2 .sCnt (fun _ h => by cases h)
          · exact hmp'.2 .sY (fun _ h => by cases h)
          · exact hmp'.2 .sTmp (fun _ h => by cases h)
          · intro kk
            have h1' := hmp'.1 kk
            change List.map id _ = _ at h1'; rw [List.map_id] at h1'
            let _ := tmP.tm.kDecidableEq
            by_cases hk : kk = tmP.tm.k₁
            · subst hk; simp [lStk, sngP, zP, haltList, Function.update] at h1' ⊢; exact h1'
            · simp [lStk, sngP, zP, haltList, Function.update, hk] at h1' ⊢; exact h1'
          · intro kk; exact hmp'.2 (.t1 kk) (fun _ h => by cases h)
        rw [hSMp'_eq] at hr_p
        have hrp := reach_retP tmP tmT (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse
          (bitEncode (pack (q, y ++ [false]))) [] (.inl none)
        rw [List.append_nil] at hrp
        have hft := reach_feedT tmP tmT (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse
          (bitEncode (pack (q, y ++ [false]))) [] (.inl none)
        rw [List.append_nil, List.map_nil, sngT_nil] at hft
        -- Call tmT
        obtain ⟨⟨steps_t, hev_t⟩, hle_t⟩ := tmT.outputsFun (pack (q, y ++ [false]))
        have hstk_t : StkMatch (lTM tmP tmT) tmT.tm LK.t1 (fun _ => Equiv.refl _)
            (lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse [] (zP tmP)
              (sngT tmT tmT.tm.k₀ ((bitEncode (pack (q, y ++ [false]))).map tmT.inputAlphabet.symm)))
            (initList tmT.tm ((bitEncode (pack (q, y ++ [false]))).map tmT.inputAlphabet.symm)).stk
            (lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse [] (zP tmP) (zT tmT)) := by
          constructor
          · intro kk
            let _ := tmT.tm.kDecidableEq
            simp only [lStk, sngT, zT, initList]
            by_cases hk : kk = tmT.tm.k₀
            · subst hk; simp only [Function.update, dite_true]; exact List.map_id _
            · simp only [Function.update, hk, dite_false]; rfl
          · intro kk' hk'; cases kk' <;> simp [lStk] <;> first | rfl | (rename_i kk; exact absurd rfl (hk' kk))
        have htInj : Function.Injective (LK.t1 : tmT.tm.K → LK tmP.tm.K tmT.tm.K) := fun _ _ h => by cases h; rfl
        obtain ⟨SMt', hmt', hr_t⟩ := sub_reaches (lTM tmP tmT) tmT.tm
          LK.t1 (fun l' => .inr (.inr l')) (fun s => .inr (.inr s))
          (fun | .inr (.inr s) => s | _ => tmT.tm.initialState)
          (fun _ => Equiv.refl _) (.inl .retT) (.inl none) htInj (fun _ => rfl) (fun _ => rfl)
          steps_t tmT.tm.main tmT.tm.initialState _ _ _ rfl hev_t hstk_t
        have hSMt'_eq : SMt' = lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse [] (zP tmP)
            (sngT tmT tmT.tm.k₁ ([test (pack (q, y ++ [false]))].map tmT.outputAlphabet.symm)) := by
          apply lStk_ext tmP tmT
          · exact hmt'.2 .inp (fun _ h => by cases h)
          · exact hmt'.2 .out (fun _ h => by cases h)
          · exact hmt'.2 .sQ (fun _ h => by cases h)
          · exact hmt'.2 .sCnt (fun _ h => by cases h)
          · exact hmt'.2 .sY (fun _ h => by cases h)
          · exact hmt'.2 .sTmp (fun _ h => by cases h)
          · intro kk; exact hmt'.2 (.p1 kk) (fun _ h => by cases h)
          · intro kk
            have h1' := hmt'.1 kk
            change List.map id _ = _ at h1'; rw [List.map_id] at h1'
            let _ := tmT.tm.kDecidableEq
            by_cases hk : kk = tmT.tm.k₁
            · subst hk; simp [lStk, sngT, zT, haltList, Function.update] at h1' ⊢; exact h1'
            · simp [lStk, sngT, zT, haltList, Function.update, hk] at h1' ⊢; exact h1'
        rw [hSMt'_eq] at hr_t
        have hrt := reach_retT tmP tmT (delimit (bitEncode q)).reverse (List.replicate k false) y.reverse
          (test (pack (q, y ++ [false]))) (.inl none)
        have hstep_rev : (!test (pack (q, y ++ [false]))) :: y.reverse = (step y).reverse := by
          simp [step, List.reverse_append]
        rw [hstep_rev] at hrt
        have hpin_le : (bitEncode (q, y ++ [false])).length ≤ 5 * L + 1 := by
          change (delimit (bitEncode q) ++ bitEncode (y ++ [false])).length ≤ 5 * L + 1
          rw [List.length_append, length_delimit, len_bitEncode_list]
          simp only [List.length_append, List.length_singleton]
          omega
        have hsp_le : steps_p ≤ tmP.time.eval (5 * L + 1) :=
          hle_p.trans (eval_mono_nat tmP.time hpin_le)
        have hpout_le : (bitEncode (pack (q, y ++ [false]))).length ≤ B_P.eval L := by
          rw [hB_eval]
          have h1' := tm2_output_len_le tmP (q, y ++ [false])
          have h2' : tmP.time.eval (bitEncode (q, y ++ [false])).length ≤ tmP.time.eval (5 * L + 1) :=
            eval_mono_nat tmP.time hpin_le
          have h3' : tmP.time.eval (bitEncode (q, y ++ [false])).length * maxPush tmP.tm ≤ MP * tmP.time.eval (5 * L + 1) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left MP h2'
          omega
        have hst_le : steps_t ≤ tmT.time.eval (B_P.eval L) :=
          hle_t.trans (eval_mono_nat tmT.time hpout_le)
        have hall := reaches_trans hstep_pop (reaches_trans hcy (reaches_trans hry
          (reaches_trans hcq (reaches_trans hrq (reaches_trans hr_p
            (reaches_trans hrp (reaches_trans hft (reaches_trans hr_t hrt))))))))
        exact reaches_mono hall (by
          simp only [List.length_reverse] at *
          dsimp only [iterCost]
          omega)
      -- Induct over k remaining iterations
      have hloop : ∀ (k : ℕ) (y : List Bool) (v : Lσ tmP tmT),
          y.length + k ≤ L →
          ∃ v', Reaches (lTM tmP tmT)
            ⟨some (.inl .loop), v,
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse (List.replicate k false)
                y.reverse [] (zP tmP) (zT tmT)⟩
            ⟨some (.inl .loop), v',
              lStk tmP tmT [] [] (delimit (bitEncode q)).reverse []
                (step^[k] y).reverse [] (zP tmP) (zT tmT)⟩
            (k * iterCost) := by
        intro k
        induction k with
        | zero =>
          intro y v _
          exact ⟨v, by simpa using reaches_refl (lTM tmP tmT) _⟩
        | succ k ih =>
          intro y v hlen
          have h1' := hiter k y v (by omega)
          have hstep_len : (step y).length = y.length + 1 := by simp [step]
          obtain ⟨v', h2'⟩ := ih (step y) _ (by omega)
          refine ⟨v', ?_⟩
          rw [Function.iterate_succ_apply]
          have htot := reaches_trans h1' h2'
          exact reaches_mono htot (by rw [Nat.add_mul, Nat.one_mul]; omega)
      let v' : Lσ tmP tmT := Classical.choose (hloop q.2.length [] (.inl none) (by simp [hq2_le]))
      have hloop_done := Classical.choose_spec (hloop q.2.length [] (.inl none) (by simp [hq2_le]))
      have hloop_end : Reaches (lTM tmP tmT)
          ⟨some (.inl .loop), v',
            lStk tmP tmT [] [] (delimit (bitEncode q)).reverse [] (step^[q.2.length] []).reverse [] (zP tmP) (zT tmT)⟩
          ⟨some (.inl .emitOut), .inl none,
            lStk tmP tmT [] [] (delimit (bitEncode q)).reverse [] (step^[q.2.length] []).reverse [] (zP tmP) (zT tmT)⟩
          1 := by
        refine reaches_step ?_
        rw [lStep_inl]
        let _ := tmP.tm.kDecidableEq; let _ := tmT.tm.kDecidableEq
        simp only [lMainStmt, TM2.stepAux, lStk, readLσ, List.head?, List.tail, Option.map,
          Option.isSome, Option.getD, Function.update, cond, Bool.cond_false, ↓reduceDIte, ↓reduceIte]
        apply congrArg some; congr 1
        apply lStk_ext tmP tmT
        all_goals simp only [lStk, Function.update, zP, zT]
        all_goals try rfl
        all_goals intro kk; rfl
      have hem := reach_emitOut tmP tmT (delimit (bitEncode q)).reverse (step^[q.2.length] []) [] (.inl none)
      rw [List.append_nil] at hem
      have hclr := reach_clrQ tmP tmT (bitEncode (step^[q.2.length] [])) (delimit (bitEncode q)).reverse (.inl none)
      have hstep_iter_len : ∀ k, (step^[k] []).length = k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply']; simp [step, ih]
      have hall := reaches_trans hsetup (reaches_trans hloop_done (reaches_trans hloop_end (reaches_trans hem hclr)))
      have hmain : Reaches (lTM tmP tmT)
          ⟨some (.inl .uQ), .inl none, lStk tmP tmT (bitEncode q) [] [] [] [] [] (zP tmP) (zT tmT)⟩
          ⟨none, .inl none, lStk tmP tmT [] (bitEncode (step^[q.2.length] [])) [] [] [] [] (zP tmP) (zT tmT)⟩
          (P_time.eval L) := by
        refine reaches_mono hall ?_
        rw [hP_eval]
        have hlen_y : (step^[q.2.length] []).length = q.2.length := hstep_iter_len q.2.length
        have hlen_q2 : (bitEncode q.2).length = 3 * q.2.length := len_bitEncode_list q.2
        have hlen_q1 : (delimit (bitEncode q.1)).length ≤ L := by omega
        have hmul : q.2.length * iterCost ≤ L * iterCost := Nat.mul_le_mul_right iterCost hq2_le
        have hres : (step^[q.2.length] []).length ≤ L := by rw [hlen_y]; exact hq2_le
        have hlen_sQ : (delimit (bitEncode q)).reverse.length = 2 * L + 1 := by
          rw [List.length_reverse, hsQ_len]
        rw [length_delimit] at hlen_q1
        dsimp only [iterCost] at hmul ⊢
        omega
      have hinit : initList (lTM tmP tmT) ((bitEncode q).map (Equiv.refl Bool).symm) =
          ⟨some (.inl .uQ), .inl none, lStk tmP tmT (bitEncode q) [] [] [] [] [] (zP tmP) (zT tmT)⟩ := by
        dsimp only [initList, lTM]
        congr 1; apply lStk_ext tmP tmT
        all_goals (simp [lStk, zP, zT]; try (first | rfl | exact List.map_id _ | (intro k; rfl)))
      have hhalt : lStk tmP tmT [] (bitEncode (step^[q.2.length] [])) [] [] [] [] (zP tmP) (zT tmT) =
          (haltList (lTM tmP tmT) ((bitEncode (step^[q.2.length] [])).map (Equiv.refl Bool).symm)).stk := by
        apply lStk_ext tmP tmT
        all_goals (simp [lStk, haltList, lTM, zP, zT]; try (first | rfl | exact (List.map_id _).symm | (intro k; rfl)))
      change TM2OutputsInTime (lTM tmP tmT)
        ((bitEncode q).map (Equiv.refl Bool).symm)
        (some ((bitEncode (step^[q.2.length] [])).map (Equiv.refl Bool).symm))
        (P_time.eval L)
      rw [TM2OutputsInTime]
      have hmain' := Classical.choice hmain
      rw [← hinit, hhalt] at hmain'
      exact hmain'
  }⟩

end LoopTM

end PNeNPR2H3R4H1R3H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H2 := by
  intro pack test hpack htest
  obtain ⟨tmP⟩ := hpack
  obtain ⟨tmT⟩ := htest
  exact PNeNPR2H3R4H1R3H2.isPolyTime_loopFn tmP tmT
