import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3
open Bool renaming true_eq_false → 𝒽,false_eq_true → 𝒾
open Finset renaming range → 𝓉,univ → 𝓏,card_filter → 𝓙,sum_range_succ' → 𝓩,sum_congr → 𝓪,mem_univ → 𝓫,le_sup → 𝓬,card_filter_add_card_filter_not → 𝓭
open Function renaming update → 𝒥,iterate_zero_apply → 𝓁,iterate_succ_apply → 𝓅,update_of_ne → 𝓖,update_self → 𝓘
open List renaming replicate → 𝒜,head?_cons → 𝒞,tail_cons → 𝒢,head?_nil → 𝒪,tail_nil → 𝒬,append_nil → 𝒯,replicate_zero → 𝒱,nil_append → 𝒲,map → 𝒳,cons_append → 𝒵,reverse_nil → 𝒶,length_nil → 𝒸,replicate_succ → 𝒹,length_reverse → 𝒿,reverse_reverse → 𝓀,map_id → 𝓂,length_cons → 𝓌,reverse_cons → 𝓍,append_assoc → 𝓑,ofFn → 𝓒,length_append → 𝓛,flatMap_cons → 𝓢,singleton_append → 𝓮,replicate_succ' → 𝓯,length_tail → 𝓰
open Nat renaming add_zero → 𝒻,zero_add → 𝓆,add_le_add_right → 𝓐,mul_le_mul_right → 𝓚,zero_lt_succ → 𝓣,not_lt_zero → 𝓥,zero_mul → 𝓦
open Option renaming isSome_some → 𝒦,isSome_none → 𝒩,getD_some → 𝒴,map_some → 𝓎,map_eq_some_iff → 𝓗,map_none → 𝓠
open Option.some renaming injEq → 𝓊
open Polynomial renaming C → 𝒰,X → 𝒷,eval_add → 𝓃,eval_mul → 𝓇,eval_C → 𝓈,eval_X → 𝓋,induction_on' → 𝓓,eval_monomial → 𝓔,eval_comp → 𝓨


/-!
# Proof of `ComplexityTheory.P_eq_BPP.R3.H1` (PRG Majority Derandomization)

Proves `ComplexityTheory.P = ComplexityTheory.BPP` from the existence of polynomial-time
`< 1/6`-fooling pseudorandom generators with polynomially many seeds:

1. `P ⊆ BPP`: explicit linear-time `FinTM2` projection `tm2_projFst` composed with `L ∈ P`.
2. `BPP ⊆ P`: given a `BPP` verifier `V` with randomness `p(|x|)` and a `< 1/6`-fooling
   polynomial-time PRG `G(1^|x|, i)` over `q(|x|) > 0` seeds:
   - Exact integer majority arithmetic proves `L x = decide (q(|x|) < 2 * hits_G(x))`.
   - A self-contained `FinTM2` combinator library (`tm2_comp`, `tm2_mapSnd`, `unary_eval_poly`,
     `tm2_prepSeed`, `tm2_prepCount`, little-endian binary counter `incBin`, and `tm2_majorityLoop`)
     computes this majority vote in explicit polynomial time.
-/

namespace OMA.PEqBPPR3H1

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using 𝓓                        with
  | add f g ihf ihg =>
      simp only [𝓃                  ]
      exact Nat.add_le_add ihf ihg
  | monomial n c =>
      simp only [𝓔                       ]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [𝓅                          ]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := 𝓐                    hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [𝓅                          ]
      exact iterate_bind_none f n

private def pushList {K Λ σ : Type} (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) : TM2.Stmt (fun _ : K => Bool) Λ σ :=
  l.foldl (fun acc b => .push k (fun _ => b) acc) q

private lemma stepAux_pushList {K Λ σ : Type} [DecidableEq K] (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : ∀ _ : K, List Bool) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (𝒥               S k (l ++ S k)) := by
  induction l generalizing q with
  | nil =>
      simp [pushList]
  | cons b t ih =>
      change TM2.stepAux (pushList k t (.push k (fun _ => b) q)) v S = _
      rw [ih (.push k (fun _ => b) q)]
      simp [TM2.stepAux]

private def pairEnc {α β : Type} (eα : α → List Bool) (eβ : β → List Bool) :
    α × β → List Bool :=
  fun p => delimit (eα p.1) ++ eβ p.2

private def unaryEnc : ℕ → List Bool := fun n => 𝒜              n true

private def optEnc {α : Type} (eα : α → List Bool) : Option α → List Bool
  | none => []
  | some x => true :: eα x

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_listBool_length (w : List Bool) :
    (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
      rw [bitEncode_listBool_cons]
      simp only [𝓌               , ih]
      omega

private lemma delimit_append (u v : List Bool) :
    delimit (u ++ v) = (u.flatMap fun b => [true, b]) ++ delimit v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [delimit, ih]

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := by
  rw [bitEncode_listBool_cons]
  rfl

private lemma undelimit_eq_some_iff (z x w : List Bool) :
    undelimit z = some (x, w) ↔ z = delimit x ++ w := by
  constructor
  · intro h
    induction x generalizing z with
    | nil =>
        cases z with
        | nil => cases h
        | cons b rest =>
            cases b with
            | false =>
                simp only [undelimit, 𝓊                , Prod.mk.injEq] at h
                rcases h with ⟨_, rfl⟩
                rfl
            | true =>
                cases rest with
                | nil => cases h
                | cons b' rest' =>
                    simp only [undelimit, 𝓗                     , Prod.mk.injEq] at h
                    rcases h with ⟨⟨_, _⟩, _, hnil, _⟩
                    cases hnil
    | cons b x ih =>
        cases z with
        | nil => cases h
        | cons b0 rest =>
            cases b0 with
            | false =>
                simp only [undelimit, 𝓊                , Prod.mk.injEq] at h
                rcases h with ⟨hcons, _⟩
                cases hcons
            | true =>
                cases rest with
                | nil => cases h
                | cons b1 rest' =>
                    simp only [undelimit, 𝓗                     , Prod.mk.injEq] at h
                    rcases h with ⟨⟨x', w'⟩, hu, h1, h2⟩
                    injection h1 with hb hx
                    subst hb hx h2
                    simp only [delimit, 𝒵               ]
                    rw [ih rest' hu]
  · rintro rfl
    exact undelimit_delimit x w

end Helpers

section OutputLengthBound

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (𝒥               S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [𝓘                   , 𝓌               ] at h1
        omega
      · simp only [𝓖                     hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (𝒥               S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [𝓘                   , 𝓰               ] at h1
        omega
      · simp only [𝓖                     hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  𝓏.sup           fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact 𝓬             (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@𝓫               tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [𝓁                          , 𝓊                ] at h
      subst h
      simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [𝓅                          ] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                𝓐                    hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                𝓐                    (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  𝒷            + h.time * 𝒰            (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (𝒳        h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (𝒳        h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (𝒳        h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (𝒳        h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (𝒳        h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    𝓚                    _ hsteps
  simp only [outputPoly, 𝓃                  , 𝓋                , 𝓇                  ,
    𝓈                ]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

private def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

private lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    𝒥               (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (𝒥               S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, 𝒥              ]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, 𝒥              ]
      · simp [mkStk, 𝒥              , h]

private lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    𝒥               (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (𝒥               S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, 𝒥              ]
      · simp [mkStk, 𝒥              , h]
  | inr k' => simp [mkStk, 𝒥              ]

private def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

private lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (𝒥               S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (𝒥               S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

private lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [𝓁                          ] at h
      cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [𝓁                          , 𝓊                ] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

end SubroutineEmbedding

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    𝒥               (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (𝒥               S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, 𝒥              ]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, 𝒥              ]; rfl
      · simp [mkCompStk, 𝒥              , h]; rfl
  | right k' => simp [mkCompStk, 𝒥              ]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    𝒥               (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (𝒥               S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, 𝒥              ]; rfl
  | left k' => simp [mkCompStk, 𝒥              ]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, 𝒥              ]; rfl
      · simp [mkCompStk, 𝒥              , h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    𝒥               (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, 𝒥              ]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (𝒥               S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (𝒥               S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (𝒥               S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (𝒥               S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [𝓁                          ] at h
      cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [𝓁                          , 𝓊                ] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [𝓁                          ] at h
      cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [𝓅                          ] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [𝓁                          , 𝓊                ] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

private theorem tm2_comp
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun
          | .inl () => .scratch
          | .inr (.inl k) => .left k
          | .inr (.inr k) => .right k
        invFun := fun
          | .scratch => .inl ()
          | .left k => .inr (.inl k)
          | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1
          | .inl 1 => .rev2
          | .inl 2 => .done
          | .inr (.inl l) => .left l
          | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0
          | .rev2 => .inl 1
          | .done => .inl 2
          | .left l => .inr (.inl l)
          | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [𝒪             , 𝓠              , 𝒩                 , cond_false, 𝒬            ]
          congr 1; congr 1
          erw [update_mkCompStk_left]
          congr 1; funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [𝒞              , 𝓎              , 𝒦                 ,
            cond_true, 𝒴               , 𝒢             ]
          congr 1; congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [𝒪             , 𝒩                 , cond_false, 𝒬            ]
          congr 1; congr 1
          erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [𝒞              , 𝒦                 , cond_true, 𝒴               ,
            𝒢             ]
          congr 1; congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + 𝒰            2 * outputPoly h1 + 𝒰            3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (𝒳        h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (𝒳        h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (𝒳        h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (𝒳        h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by
        simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, 𝓀                   , 𝒯              , 𝒿                  ] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (𝒳        h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [𝓨                   ]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, 𝓃                  , 𝓇                  , 𝓈                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_comp_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime eα eβ f))
    (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact tm2_comp m1 m2

end Composition

section MapSecond

private def mkH3 (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

private lemma update_mkH3_0 (s0 s0' s1 s2 : List Bool) :
    𝒥               (mkH3 s0 s1 s2) 0 s0' = mkH3 s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_1 (s0 s1 s1' s2 : List Bool) :
    𝒥               (mkH3 s0 s1 s2) 1 s1' = mkH3 s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_2 (s0 s1 s2 s2' : List Bool) :
    𝒥               (mkH3 s0 s1 s2) 2 s2' = mkH3 s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

/-- Run a polynomial-time machine `hg` on the second component of a delimited pair, preserving
the first component verbatim. -/
private theorem tm2_mapSnd
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  let M := hg.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 3 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ : Fin 3 => Bool) M.Γ
      Λ := Fin 6 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 3 => Bool) (fun _ => (3 : Fin 6)) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 1) (fun _ => true)
                  (.pop (.inl 0) (fun s o => (o, s.2))
                    (.push (.inl 1) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0)))))
                (.push (.inl 1) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
        | .inl 1 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
        | .inl 2 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => hg.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (.inr M.k₁) (fun s o => (o.map hg.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hsave : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState), mkStk (mkH3 (delimit u ++ rest) acc []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH3 rest ((delimit u).reverse ++ acc) []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit [] ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH3 rest (false :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒵               , 𝒲              , mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , show (some false == some true) = false from rfl,
            cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        simp only [delimit, 𝓍                , 𝒶               , 𝒲              , 𝒵               ,
          𝒸              ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit (b :: u) ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit u ++ rest) (b :: true :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒵               , mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          dsimp only [mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒴               ]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        have hrest := ih rest (b :: true :: acc)
        have hrev : (delimit u).reverse ++ b :: true :: acc = (delimit (b :: u)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevToScr : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 acc) (fun _ => [])⟩
        (some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 (x :: xs) s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 (x :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_2]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState),
          mkStk (mkH3 [] s1 xs) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkH3 [] s1 []) (initList M ((xs.reverse ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: xs)) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 xs) (initList M ((x :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH3 [] s1 acc) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ([].map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map hg.outputAlphabet.invFun)).stk M.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [𝒪             , 𝒬            , 𝓠              , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inr]
          congr 1; funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: acc)) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk M.k₁ =
              hg.outputAlphabet.invFun x :: xs.map hg.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [𝒞              , 𝒢             , 𝓎              , 𝒦                 ,
            cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl, update_mkH3_2]
          congr 1
          · congr 1; exact congrArg (· :: acc) (hg.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 xs) (fun _ => [])⟩
        (some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) s1 []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 (x :: xs)) (fun _ => [])⟩ =
            some ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 (x :: acc) s1 xs) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestore : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc xs []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) [] []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc (x :: xs) []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (x :: acc) xs []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    𝒰            4 * 𝒷            + 𝒰            6 + hg.time + 𝒰            2 * outputPoly hg
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      let u := eα a
      let v := eβ b
      let y := eγ (g b)
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some (.inl 0), (none, M.initialState),
            mkStk (mkH3 (delimit u ++ v) [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, v]; try rfl)
        | inr j => rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eγ (a, g b))) =
          ⟨none, (none, M.initialState),
            mkStk (mkH3 (delimit u ++ y) [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, y]; try rfl)
        | inr j => rfl
      have hinit_nil : (initList M ([].map hg.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hp1 := hsave u v []
      rw [𝒯              ] at hp1
      have hp2 := hrevToScr v (delimit u).reverse []
      rw [𝒯              ] at hp2
      have hp3 := hloadM v.reverse (delimit u).reverse []
      rw [hinit_nil, 𝓀                   , 𝒯              , 𝒿                  ] at hp3
      have hp4_raw := hg.outputsFun b
      have hp4 : EvalsToInTime tm.step
          ⟨some (.inr M.main), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (initList M (v.map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.inl 3), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (haltList M (y.map hg.outputAlphabet.invFun)).stk⟩)
          (hg.time.eval v.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embed (Γ_H := fun _ : Fin 3 => Bool)
          (fun _ => (3 : Fin 6)) tm.m (fun _ => rfl) (none, M.initialState).1
          (mkH3 [] (delimit u).reverse []) hp4_raw.steps M.main M.initialState M.initialState
          _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 := hunloadM y (delimit u).reverse []
      rw [𝒯              ] at hp5
      have hp6 := hrevOut y.reverse (delimit u).reverse []
      rw [𝓀                   , 𝒯              , 𝒿                  ] at hp6
      have hp7 := hrestore (delimit u).reverse y
      rw [𝓀                   , 𝒿                  ] at hp7
      have hchain := (((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc eα eβ (a, b)).length
      have hn : n = 2 * u.length + 1 + v.length := by
        change (delimit u ++ v).length = _
        rw [𝓛                 , length_delimit]
      have hvle : v.length ≤ n := by omega
      have htime_le : hg.time.eval v.length ≤ hg.time.eval n := poly_eval_mono hg.time hvle
      have hyle : y.length ≤ (outputPoly hg).eval n :=
        (output_length_le_outputPoly hg b).trans (poly_eval_mono (outputPoly hg) hvle)
      have hdel : (delimit u).length = 2 * u.length + 1 := length_delimit u
      have hbound :
          ((delimit u).length + 1) + ((y.length + 1) + ((y.length + 1) +
            (hg.time.eval v.length + ((v.length + 1) + ((v.length + 1) + (u.length + 1)))))) ≤
            T.eval n := by
        simp only [T, 𝓃                  , 𝓇                  , 𝓈                , 𝓋                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_mapSnd_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  obtain ⟨m⟩ := hg
  exact tm2_mapSnd m

end MapSecond

section UnaryPoly

private def mkH2 (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
  | 0 => s0
  | 1 => s1

private lemma update_mkH2_0 (s0 s0' s1 : List Bool) :
    𝒥               (mkH2 s0 s1) 0 s0' = mkH2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH2_1 (s0 s1 s1' : List Bool) :
    𝒥               (mkH2 s0 s1) 1 s1' = mkH2 s0 s1' := by
  funext k; fin_cases k <;> rfl

private def mkH4 (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private lemma update_mkH4_0 (s0 s0' s1 s2 s3 : List Bool) :
    𝒥               (mkH4 s0 s1 s2 s3) 0 s0' = mkH4 s0' s1 s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_1 (s0 s1 s1' s2 s3 : List Bool) :
    𝒥               (mkH4 s0 s1 s2 s3) 1 s1' = mkH4 s0 s1' s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_2 (s0 s1 s2 s2' s3 : List Bool) :
    𝒥               (mkH4 s0 s1 s2 s3) 2 s2' = mkH4 s0 s1 s2' s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_3 (s0 s1 s2 s3 s3' : List Bool) :
    𝒥               (mkH4 s0 s1 s2 s3) 3 s3' = mkH4 s0 s1 s2 s3' := by
  funext k; fin_cases k <;> rfl

private theorem unary_const (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun _ : ℕ => c)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) (pushList () (𝒜              c true) .halt))) }
  have hrun : ∀ n : ℕ,
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => 𝒜              n true⟩
        (some ⟨none, none, fun _ => 𝒜              c true⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => 𝒜              c true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          rw [stepAux_pushList]
          simp only [TM2.stepAux]
          congr 1; congr 1; funext k; cases k; simp
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        have hstep : tm.step ⟨some (), none, fun _ => true :: 𝒜              n true⟩ =
            some ⟨some (), none, fun _ => 𝒜              n true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒷            + 𝒰            1
    outputsFun := fun n => by
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some (), none, fun _ => 𝒜              n true⟩ := by
        change initList tm (𝒳        id (𝒜              n true)) = _
        rw [𝓂          ]; rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc c)) =
          ⟨none, none, fun _ => 𝒜              c true⟩ := by
        change haltList tm (𝒳        id (𝒜              c true)) = _
        rw [𝓂          ]; rfl
      have h := hrun n
      rw [← hinit, ← hhalt] at h
      have hbound : n + 1 ≤ (𝒷            + 𝒰            1).eval (unaryEnc n).length := by
        simp [unaryEnc]
      exact evalsToInTime_mono h hbound }⟩

private theorem unary_dup :
    Nonempty (TM2ComputableInPolyTime unaryEnc (pairEnc unaryEnc unaryEnc) (fun n : ℕ => (n, n))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.push 2 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 1))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (n m : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (𝒜              n true) (𝒜              m true) (𝒜              m true)⟩
        (some ⟨some 1, none,
          mkH3 [] (𝒜              (n + m) true) (false :: 𝒜              (n + m) true)⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro m
        have hstep : tm.step
            ⟨some 0, none, mkH3 [] (𝒜              m true) (𝒜              m true)⟩ =
            some ⟨some 1, none,
              mkH3 [] (𝒜              m true) (false :: 𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_0, update_mkH3_2]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro m
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (true :: 𝒜              n true) (𝒜              m true) (𝒜              m true)⟩ =
            some ⟨some 0, none,
              mkH3 (𝒜              n true) (𝒜              (m + 1) true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH3_0, update_mkH3_1, update_mkH3_2,
            𝒹                  ]
          rfl
        have hrest := ih (m + 1)
        have hadd : n + (m + 1) = n + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (k : ℕ) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 [] (𝒜              k true) (delimit [] ++ acc)⟩
        (some ⟨none, none, mkH3 [] [] (delimit (𝒜              k true) ++ acc)⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH3 [] [] (delimit [] ++ acc)⟩ =
            some ⟨none, none, mkH3 [] [] (delimit [] ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro acc
        have hstep : tm.step
            ⟨some 1, none, mkH3 [] (true :: 𝒜              k true) (delimit [] ++ acc)⟩ =
            some ⟨some 1, none, mkH3 [] (𝒜              k true) (true :: true :: delimit [] ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH3_1, update_mkH3_2, 𝒵               ]
          rfl
        have hpush : ∀ (m : ℕ) (s : List Bool),
            EvalsToInTime tm.step
              ⟨some 1, none, mkH3 [] (𝒜              m true) s⟩
              (some ⟨none, none, mkH3 [] [] ((𝒜              m true).flatMap (fun b => [true, b]) ++ s)⟩)
              (m + 1) := by
          intro m
          induction m with
          | zero =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
                  𝒬            , 𝒩                 , cond_false, update_mkH3_1]
                rfl
              exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
          | succ m ihm =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] (true :: 𝒜              m true) s⟩ =
                  some ⟨some 1, none, mkH3 [] (𝒜              m true) (true :: true :: s)⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
                  𝒢             , 𝒦                 , cond_true, update_mkH3_1, update_mkH3_2]
                rfl
              have hr := ihm (true :: true :: s)
              have heq : (𝒜              m true).flatMap (fun b => [true, b]) ++ true :: true :: s =
                  (𝒜              (m + 1) true).flatMap (fun b => [true, b]) ++ s := by
                clear hs hr ihm
                induction m with
                | zero => rfl
                | succ m ih2 =>
                    simp only [𝒹                  , 𝓢                , 𝒵               ,
                      𝒲              ] at ih2 ⊢
                    rw [ih2]
              rw [heq] at hr
              exact evalsToInTime_step hs hr
        have h := hpush (k + 1) (delimit [] ++ acc)
        have hdel : (𝒜              (k + 1) true).flatMap (fun b => [true, b]) ++ (delimit [] ++ acc) =
            delimit (𝒜              (k + 1) true) ++ acc := by
          rw [← 𝓑                , ← delimit_append, 𝒯              ]
        rw [hdel] at h
        exact h
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒰            2 * 𝒷            + 𝒰            2
    outputsFun := fun n => by
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some 0, none, mkH3 (𝒜              n true) [] []⟩ := by
        change initList tm (𝒳        id (𝒜              n true)) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (n, n))) =
          ⟨none, none, mkH3 [] [] (delimit (𝒜              n true) ++ 𝒜              n true)⟩ := by
        change haltList tm (𝒳        id (delimit (𝒜              n true) ++ 𝒜              n true)) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 n 0
      simp only [𝒻           , 𝒱                  ] at h1
      have h2 := hp1 n (𝒜              n true)
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hbound : n + 1 + (n + 1) ≤
          (𝒰            2 * 𝒷            + 𝒰            2).eval (unaryEnc n).length := by
        simp [unaryEnc]; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_swap :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) (pairEnc unaryEnc unaryEnc)
      (fun p : ℕ × ℕ => (p.2, p.1))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.push 2 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit (𝒜              a true) ++ rest) (𝒜              m true) []⟩
        (some ⟨some 1, none, mkH3 rest (𝒜              (a + m) true) []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit [] ++ rest) (𝒜              m true) []⟩ =
            some ⟨some 1, none, mkH3 rest (𝒜              m true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               ,
            𝒲              , mkH3, 𝒞              , 𝒢             , 
            update_mkH3_0]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true) []⟩ =
            some ⟨some 0, none,
              mkH3 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               , mkH3,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH3_0,
            update_mkH3_1, 𝒹                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (a m : ℕ) (s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 (𝒜              a true) (𝒜              m true)⟩
        (some ⟨some 2, none, mkH3 s0 [] (false :: 𝒜              (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m s0
        have hstep : tm.step ⟨some 1, none, mkH3 s0 [] (𝒜              m true)⟩ =
            some ⟨some 2, none, mkH3 s0 [] (false :: 𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_1, update_mkH3_2]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m s0
        have hstep : tm.step
            ⟨some 1, none, mkH3 s0 (true :: 𝒜              a true) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH3 s0 (𝒜              a true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH3_1, update_mkH3_2, 𝒹                  ]
          rfl
        have hrest := ih (m + 1) s0
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (b : ℕ) (s : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 (𝒜              b true) [] s⟩
        (some ⟨none, none, mkH3 [] [] ((𝒜              b true).flatMap (fun x => [true, x]) ++ s)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH3_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 (true :: 𝒜              b true) [] s⟩ =
            some ⟨some 2, none, mkH3 (𝒜              b true) [] (true :: true :: s)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH3_0, update_mkH3_2]
          rfl
        have hrest := ih (true :: true :: s)
        have heq : (𝒜              b true).flatMap (fun x => [true, x]) ++ true :: true :: s =
            (𝒜              (b + 1) true).flatMap (fun x => [true, x]) ++ s := by
          clear hstep hrest ih
          induction b with
          | zero => rfl
          | succ b ih2 =>
              simp only [𝒹                  , 𝓢                , 𝒵               ,
                𝒲              ] at ih2 ⊢
              rw [ih2]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒰            2 * 𝒷            + 𝒰            3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH3 (delimit (𝒜              a true) ++ 𝒜              b true) [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (b, a))) =
          ⟨none, none, mkH3 [] [] (delimit (𝒜              b true) ++ 𝒜              a true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      have h2 := hp1 a 0 (𝒜              b true)
      simp only [𝒻           , 𝒱                  ] at h1 h2
      have h3 := hp2 b (false :: 𝒜              a true)
      have hdel : (𝒜              b true).flatMap (fun x => [true, x]) ++ (false :: 𝒜              a true) =
          delimit (𝒜              b true) ++ 𝒜              a true := by
        change _ ++ (delimit [] ++ 𝒜              a true) = _
        rw [← 𝓑                , ← delimit_append, 𝒯              ]
      rw [hdel] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1 + (a + 1)) ≤
          (𝒰            2 * 𝒷            + 𝒰            3).eval
            (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_add_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 + p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit (𝒜              a true) ++ rest) (𝒜              m true)⟩
        (some ⟨some 1, none, mkH2 rest (𝒜              (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit [] ++ rest) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH2 rest (𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               ,
            𝒲              , mkH2, 𝒞              , 𝒢             , 
            update_mkH2_0]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH2 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true)⟩ =
            some ⟨some 0, none,
              mkH2 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               , mkH2,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH2_0,
            update_mkH2_1, 𝒹                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (b m : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (𝒜              b true) (𝒜              m true)⟩
        (some ⟨none, none, mkH2 [] (𝒜              (b + m) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro m
        have hstep : tm.step ⟨some 1, none, mkH2 [] (𝒜              m true)⟩ =
            some ⟨none, none, mkH2 [] (𝒜              m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH2_0]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro m
        have hstep : tm.step
            ⟨some 1, none, mkH2 (true :: 𝒜              b true) (𝒜              m true)⟩ =
            some ⟨some 1, none, mkH2 (𝒜              b true) (𝒜              (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH2_0, update_mkH2_1, 𝒹                  ]
          rfl
        have hrest := ih (m + 1)
        have hadd : b + (m + 1) = b + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒷            + 𝒰            2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH2 (delimit (𝒜              a true) ++ 𝒜              b true) []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc (a + b))) =
          ⟨none, none, mkH2 [] (𝒜              (a + b) true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      simp only [𝒻           , 𝒱                  ] at h1
      have h2 := hp1 b a
      rw [Nat.add_comm b a] at h2
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1) ≤
          (𝒷            + 𝒰            2).eval (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_mul_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 * p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 2))
                (.load (fun _ => none) (.goto fun _ => 4)))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 4))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH4 (delimit (𝒜              a true) ++ rest) (𝒜              m true) [] []⟩
        (some ⟨some 1, none, mkH4 rest (𝒜              (a + m) true) [] []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH4 (delimit [] ++ rest) (𝒜              m true) [] []⟩ =
            some ⟨some 1, none, mkH4 rest (𝒜              m true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               ,
            𝒲              , mkH4, 𝒞              , 𝒢             , 
            update_mkH4_0]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH4 (delimit (true :: 𝒜              a true) ++ rest) (𝒜              m true) [] []⟩ =
            some ⟨some 0, none,
              mkH4 (delimit (𝒜              a true) ++ rest) (𝒜              (m + 1) true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               , mkH4,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, update_mkH4_0,
            update_mkH4_1, 𝒹                  ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyB : ∀ (b c acc : ℕ) (s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH4 (𝒜              b true) s1 (𝒜              c true) (𝒜              acc true)⟩
        (some ⟨some 3, none, mkH4 [] s1 (𝒜              (b + c) true) (𝒜              (b + acc) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none, mkH4 [] s1 (𝒜              c true) (𝒜              acc true)⟩ =
            some ⟨some 3, none, mkH4 [] s1 (𝒜              c true) (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_0]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none,
              mkH4 (true :: 𝒜              b true) s1 (𝒜              c true) (𝒜              acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (𝒜              b true) s1 (𝒜              (c + 1) true) (𝒜              (acc + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH4_0, update_mkH4_2, update_mkH4_3,
            𝒹                  ]
          rfl
        have hrest := ih (c + 1) (acc + 1) s1
        have h1 : b + (c + 1) = b + 1 + c := by omega
        have h2 : b + (acc + 1) = b + 1 + acc := by omega
        rw [h1, h2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestoreB : ∀ (b c : ℕ) (s1 s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH4 (𝒜              c true) s1 (𝒜              b true) s3⟩
        (some ⟨some 1, none, mkH4 (𝒜              (b + c) true) s1 [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c s1 s3
        have hstep : tm.step ⟨some 3, none, mkH4 (𝒜              c true) s1 [] s3⟩ =
            some ⟨some 1, none, mkH4 (𝒜              c true) s1 [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_2]
          rfl
        simp only [𝓆           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c s1 s3
        have hstep : tm.step
            ⟨some 3, none, mkH4 (𝒜              c true) s1 (true :: 𝒜              b true) s3⟩ =
            some ⟨some 3, none, mkH4 (𝒜              (c + 1) true) s1 (𝒜              b true) s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH4_2, update_mkH4_0, 𝒹                  ]
          rfl
        have hrest := ih (c + 1) s1 s3
        have h1 : b + (c + 1) = b + 1 + c := by omega
        rw [h1] at hrest
        exact evalsToInTime_step hstep hrest
  have houter : ∀ (a b acc : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH4 (𝒜              b true) (𝒜              a true) [] (𝒜              acc true)⟩
        (some ⟨some 4, none, mkH4 (𝒜              b true) [] [] (𝒜              (a * b + acc) true)⟩)
        (a * (2 * b + 3) + 1) := by
    intro a
    induction a with
    | zero =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none, mkH4 (𝒜              b true) [] [] (𝒜              acc true)⟩ =
            some ⟨some 4, none, mkH4 (𝒜              b true) [] [] (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_1]
          rfl
        simp only [𝓆           , 𝓦           ]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none,
              mkH4 (𝒜              b true) (true :: 𝒜              a true) [] (𝒜              acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (𝒜              b true) (𝒜              a true) [] (𝒜              acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH4_1]
          rfl
        have h1 := hcopyB b 0 acc (𝒜              a true)
        simp only [𝒻           , 𝒱                  ] at h1
        have h2 := hrestoreB b 0 (𝒜              a true) (𝒜              (b + acc) true)
        simp only [𝒻           , 𝒱                  ] at h2
        have h3 := ih b (b + acc)
        have hmul : a * b + (b + acc) = (a + 1) * b + acc := by ring
        rw [hmul] at h3
        have hchain := evalsToInTime_step hstep ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3)
        have hbound : a * (2 * b + 3) + 1 + (b + 1 + (b + 1)) + 1 ≤ (a + 1) * (2 * b + 3) + 1 := by
          ring_nf; omega
        exact evalsToInTime_mono hchain hbound
  have hdrain : ∀ (b : ℕ) (s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH4 (𝒜              b true) [] [] s3⟩
        (some ⟨none, none, mkH4 [] [] [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 [] [] [] s3⟩ =
            some ⟨none, none, mkH4 [] [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒪             , 𝒬            ,
            𝒩                 , cond_false, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 (true :: 𝒜              b true) [] [] s3⟩ =
            some ⟨some 4, none, mkH4 (𝒜              b true) [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, 𝒞              , 𝒢             ,
            𝒦                 , cond_true, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (ih s3)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒰            2 * 𝒷            ^ 2 + 𝒰            5 * 𝒷            + 𝒰            3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH4 (delimit (𝒜              a true) ++ 𝒜              b true) [] [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun (unaryEnc (a * b))) =
          ⟨none, none, mkH4 [] [] [] (𝒜              (a * b) true)⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (𝒜              b true)
      have h2 := houter a b 0
      simp only [𝒻           , 𝒱                  ] at h1 h2
      have h3 := hdrain b (𝒜              (a * b) true)
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc unaryEnc unaryEnc (a, b)).length
      have hn : n = 2 * a + 1 + b := by simp [n, pairEnc, unaryEnc, length_delimit]
      have ha : a ≤ n := by omega
      have hb : b ≤ n := by omega
      have hab : a * b ≤ n * n := Nat.mul_le_mul ha hb
      have hbound : b + 1 + (a * (2 * b + 3) + 1 + (a + 1)) ≤
          (𝒰            2 * 𝒷            ^ 2 + 𝒰            5 * 𝒷            + 𝒰            3).eval n := by
        simp only [𝓃                  , 𝓇                  , 
          𝓈                , 𝓋                , sq]
        have hstep1 : a * (2 * b + 3) = 2 * (a * b) + 3 * a := by ring
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_comb {f g : ℕ → ℕ} {op : ℕ × ℕ → ℕ}
    (hf : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc f))
    (hg : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc g))
    (hop : Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc op)) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n => op (f n, g n))) := by
  have h1 := tm2_comp_nonempty unary_dup (tm2_mapSnd_nonempty (eα := unaryEnc) hf)
  have h2 := tm2_comp_nonempty h1 unary_swap
  have h3 := tm2_comp_nonempty h2 (tm2_mapSnd_nonempty (eα := unaryEnc) hg)
  have h4 := tm2_comp_nonempty h3 hop
  exact h4

private theorem unary_pow (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n ^ k)) := by
  induction k with
  | zero => simpa using unary_const 1
  | succ k ih =>
      have hid : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n)) :=
        ⟨idComputableInPolyTime unaryEnc⟩
      have h := unary_comb ih hid unary_mul_pair
      simpa [pow_succ] using h

private theorem unary_eval_poly (p : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => p.eval n)) := by
  induction p using 𝓓                        with
  | add f g ihf ihg =>
      simpa only [𝓃                  ] using unary_comb ihf ihg unary_add_pair
  | monomial k c =>
      simpa only [𝓔                       ] using
        unary_comb (unary_const c) (unary_pow k) unary_mul_pair

end UnaryPoly

section ProjFstAndPSubsetBPP

/-- Linear-time `FinTM2` computing `Prod.fst` on any delimited pair encoding. -/
private theorem tm2_projFst
    {α β : Type} {eα : α → List Bool} {eβ : β → List Bool} :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) eα (Prod.fst : α × β → α)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 1))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit u ++ rest) acc⟩
        (some ⟨some 1, none, mkH2 rest (u.reverse ++ acc)⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit [] ++ rest) acc⟩ =
            some ⟨some 1, none, mkH2 rest acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               ,
            𝒲              , mkH2, 𝒞              , 𝒢             , update_mkH2_0]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit (b :: u) ++ rest) acc⟩ =
            some ⟨some 0, none, mkH2 (delimit u ++ rest) (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, 𝒵               ,
            mkH2, 𝒞              , 𝒢             , beq_self_eq_true, cond_true,
            update_mkH2_0, update_mkH2_1, 𝒴               ]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 rest acc⟩
        (some ⟨some 2, none, mkH2 [] acc⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH2 [] acc⟩ =
            some ⟨some 2, none, mkH2 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH2 (b :: rest) acc⟩ =
            some ⟨some 1, none, mkH2 rest acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (ih acc)
  have hp2 : ∀ (s acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH2 acc s⟩
        (some ⟨none, none, mkH2 (s.reverse ++ acc) []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkH2 acc []⟩ =
            some ⟨none, none, mkH2 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH2_1]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkH2 acc (b :: s)⟩ =
            some ⟨some 2, none, mkH2 (b :: acc) s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH2_1, update_mkH2_0]
          rfl
        have hrest := ih (b :: acc)
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒷            + 𝒰            2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      let u := eα a
      let v := eβ b
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some 0, none, mkH2 (delimit u ++ v) []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun u) =
          ⟨none, none, mkH2 u []⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 u v []
      simp only [𝒯              ] at h1
      have h2 := hp1 v u.reverse
      have h3 := hp2 u.reverse []
      simp only [𝓀                   , 𝒯              , 𝒿                  ] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc eα eβ (a, b)).length = 2 * u.length + 1 + v.length := by
        simp [pairEnc, u, v, length_delimit]
      have hbound : u.length + 1 + (v.length + 1 + (u.length + 1)) ≤
          (𝒷            + 𝒰            2).eval (pairEnc eα eβ (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private lemma p_subset_bpp : ComplexityTheory.P ⊆ ComplexityTheory.BPP := by
  intro L hL
  have hR : IsPolyTime (fun q : List Bool × List Bool => L q.1) :=
    tm2_comp_nonempty (tm2_projFst (eα := bitEncode) (eβ := bitEncode)) hL
  refine ⟨0, fun q => L q.1, hR, fun x => ?_⟩
  simp
  norm_num

end ProjFstAndPSubsetBPP

section PrepMachines

/-- Linear-time `FinTM2` mapping `(x, i)` to `(x, (List.replicate x.length true, i))`. -/
private theorem tm2_prepSeed :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc bitEncode bitEncode)
      (pairEnc bitEncode (pairEnc bitEncode bitEncode))
      (fun p : List Bool × ℕ => (p.1, (𝒜              p.1.length true, p.2)))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.pop 0 (fun _ _ => none)
                    (.pop 0 (fun _ o => o)
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun _ => true)
                              (.push 1 (fun _ => true)
                                (.push 1 (fun v => v.getD false)
                                  (.push 1 (fun _ => true)
                                    (.push 1 (fun _ => false)
                                      (.push 2 (fun _ => true)
                                        (.push 2 (fun _ => true)
                                          (.push 2 (fun _ => true)
                                            (.push 2 (fun _ => true)
                                              (.push 2 (fun _ => true)
                                                (.push 2 (fun _ => false)
                                                  (.load (fun _ => none) (.goto fun _ => 0)))))))))))))))))))
                (.push 1 (fun _ => false)
                  (.push 2 (fun _ => false)
                    (.load (fun _ => none) (.goto fun _ => 1)))))
        | 1 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (x rest acc1 acc2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit (bitEncode x) ++ rest) acc1 acc2⟩
        (some ⟨some 1, none,
          mkH3 rest
            ((delimit (bitEncode x)).reverse ++ acc1)
            ((delimit (bitEncode (𝒜              x.length true))).reverse ++ acc2)⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc1 acc2
        have hstep : tm.step ⟨some 0, none, mkH3 (delimit (bitEncode ([] : List Bool)) ++ rest) acc1 acc2⟩ =
            some ⟨some 1, none, mkH3 rest (false :: acc1) (false :: acc2)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, delimit,
            𝒵               , 𝒲              , mkH3, 𝒞              , 𝒢             ,
            update_mkH3_0, update_mkH3_1, update_mkH3_2]
          rfl
        simp only [bitEncode_listBool_nil, delimit, 𝓍                , 𝒶               , 𝒲              , 𝒵               , 𝒸              , 𝒱                  , 𝓆           ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc1 acc2
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit (bitEncode (b :: x)) ++ rest) acc1 acc2⟩ =
            some ⟨some 0, none,
              mkH3 (delimit (bitEncode x) ++ rest)
                (false :: true :: b :: true :: true :: true :: acc1)
                (false :: true :: true :: true :: true :: true :: acc2)⟩ := by
          rw [delimit_bitEncode_cons]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, 𝒵               , mkH3,
            𝒞              , 𝒢             , beq_self_eq_true, cond_true, 𝒴               ,
            update_mkH3_0, update_mkH3_1, update_mkH3_2]
          rfl
        have hrest := ih rest
          (false :: true :: b :: true :: true :: true :: acc1)
          (false :: true :: true :: true :: true :: true :: acc2)
        have hrev1 : (delimit (bitEncode x)).reverse ++
            (false :: true :: b :: true :: true :: true :: acc1) =
            (delimit (bitEncode (b :: x))).reverse ++ acc1 := by
          rw [delimit_bitEncode_cons]; simp
        have hrev2 : (delimit (bitEncode (𝒜              x.length true))).reverse ++
            (false :: true :: true :: true :: true :: true :: acc2) =
            (delimit (bitEncode (𝒜              (b :: x).length true))).reverse ++ acc2 := by
          simp only [𝓌               , 𝒹                  , delimit_bitEncode_cons]
          simp
        rw [hrev1, hrev2] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (s s0 s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 s1 s⟩
        (some ⟨some 2, none, mkH3 (s.reverse ++ s0) s1 []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 []⟩ =
            some ⟨some 2, none, mkH3 s0 s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH3_2]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 (b :: s)⟩ =
            some ⟨some 1, none, mkH3 (b :: s0) s1 s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH3_2, update_mkH3_0]
          rfl
        have hrest := ih (b :: s0) s1
        have hrev : s.reverse ++ b :: s0 = (b :: s).reverse ++ s0 := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (s s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 s0 s []⟩
        (some ⟨none, none, mkH3 (s.reverse ++ s0) [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 [] []⟩ =
            some ⟨none, none, mkH3 s0 [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH3_1]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 (b :: s) []⟩ =
            some ⟨some 2, none, mkH3 (b :: s0) s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH3_1, update_mkH3_0]
          rfl
        have hrest := ih (b :: s0)
        have hrev : s.reverse ++ b :: s0 = (b :: s).reverse ++ s0 := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒰            3 * 𝒷            + 𝒰            5
    outputsFun := fun p => by
      rcases p with ⟨x, i⟩
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc bitEncode bitEncode (x, i))) =
          ⟨some 0, none, mkH3 (delimit (bitEncode x) ++ bitEncode i) [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc bitEncode (pairEnc bitEncode bitEncode)
            (x, (𝒜              x.length true, i)))) =
          ⟨none, none, mkH3
            (delimit (bitEncode x) ++
              (delimit (bitEncode (𝒜              x.length true)) ++ bitEncode i)) [] []⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 x (bitEncode i) [] []
      simp only [𝒯              ] at h1
      have h2 := hp1 (delimit (bitEncode (𝒜              x.length true))).reverse
        (bitEncode i) (delimit (bitEncode x)).reverse
      simp only [𝓀                   , 𝒿                  ] at h2
      have h3 := hp2 (delimit (bitEncode x)).reverse
        (delimit (bitEncode (𝒜              x.length true)) ++ bitEncode i)
      simp only [𝓀                   , 𝒿                  ] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen_in : (pairEnc bitEncode bitEncode (x, i)).length =
          6 * x.length + 1 + (bitEncode i).length := by
        simp [pairEnc, length_delimit, bitEncode_listBool_length]; omega
      have hlen_dx : (delimit (bitEncode x)).length = 6 * x.length + 1 := by
        simp [length_delimit, bitEncode_listBool_length]; omega
      have hlen_d1 : (delimit (bitEncode (𝒜              x.length true))).length =
          6 * x.length + 1 := by
        simp [length_delimit, bitEncode_listBool_length]; omega
      have hbound :
          (delimit (bitEncode x)).length + 1 +
            ((delimit (bitEncode (𝒜              x.length true))).length + 1 + (x.length + 1)) ≤
          (𝒰            3 * 𝒷            + 𝒰            5).eval
            (pairEnc bitEncode bitEncode (x, i)).length := by
        rw [hlen_in, hlen_dx, hlen_d1]
        simp only [𝓃                  , 𝓇                  , 𝓈                , 𝓋                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Composing `tm2_prepSeed`, `tm2_mapSnd G`, and `V` shows `fun (x, i) => V (x, G (1^|x|, i))`
is computable in polynomial time. -/
private theorem evalSeed_isPolyTime
    (V : (List Bool × List Bool) → Bool) (G : (List Bool × ℕ) → List Bool)
    (hV : IsPolyTime V) (hG : IsPolyTime G) :
    Nonempty (TM2ComputableInPolyTime (pairEnc bitEncode bitEncode) bitEncode
      (fun p : List Bool × ℕ => V (p.1, G (𝒜              p.1.length true, p.2)))) := by
  have h1 := tm2_comp_nonempty tm2_prepSeed
    (tm2_mapSnd_nonempty (eα := bitEncode) (eβ := pairEnc bitEncode bitEncode) (eγ := bitEncode) hG)
  exact tm2_comp_nonempty h1 hV

/-- Linear-time `FinTM2` mapping `x : List Bool` to `(x, x.length)` under
`pairEnc bitEncode unaryEnc`. -/
private theorem tm2_prepCount :
    Nonempty (TM2ComputableInPolyTime bitEncode (pairEnc bitEncode unaryEnc)
      (fun x : List Bool => (x, x.length))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.pop 0 (fun _ o => o)
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun _ => true)
                      (.push 1 (fun _ => true)
                        (.push 1 (fun _ => true)
                          (.push 1 (fun v => v.getD false)
                            (.push 1 (fun _ => true)
                              (.push 1 (fun _ => false)
                                (.push 2 (fun _ => true)
                                  (.load (fun _ => none) (.goto fun _ => 0)))))))))))
                (.push 1 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (x acc : List Bool) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (bitEncode x) acc (𝒜              k true)⟩
        (some ⟨some 1, none,
          mkH3 [] ((delimit (bitEncode x)).reverse ++ acc) (𝒜              (x.length + k) true)⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro acc k
        have hstep : tm.step ⟨some 0, none, mkH3 (bitEncode ([] : List Bool)) acc (𝒜              k true)⟩ =
            some ⟨some 1, none, mkH3 [] (false :: acc) (𝒜              k true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, mkH3,
            𝒪             , 𝒬            , 𝒩                 , cond_false,
            update_mkH3_0, update_mkH3_1]
          rfl
        simp only [bitEncode_listBool_nil, delimit, 𝓍                , 𝒶               , 𝒲              , 𝒵               , 𝒸              , 𝒱                  , 𝓆           ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro acc k
        have hstep : tm.step ⟨some 0, none, mkH3 (bitEncode (b :: x)) acc (𝒜              k true)⟩ =
            some ⟨some 0, none,
              mkH3 (bitEncode x)
                (false :: true :: b :: true :: true :: true :: acc)
                (𝒜              (k + 1) true)⟩ := by
          rw [bitEncode_listBool_cons]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH3_0, update_mkH3_1, update_mkH3_2, 𝒹                  ]
          rfl
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) (k + 1)
        have hrev : (delimit (bitEncode x)).reverse ++
            (false :: true :: b :: true :: true :: true :: acc) =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]; simp
        have hadd : x.length + (k + 1) = (b :: x).length + k := by simp; omega
        rw [hrev, hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (k : ℕ) (s0 s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 s1 (𝒜              k true)⟩
        (some ⟨some 2, none, mkH3 (𝒜              k true ++ s0) s1 []⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 []⟩ =
            some ⟨some 2, none, mkH3 s0 s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH3_2]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 (true :: 𝒜              k true)⟩ =
            some ⟨some 1, none, mkH3 (true :: s0) s1 (𝒜              k true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH3_2, update_mkH3_0]
          rfl
        have hrest := ih (true :: s0) s1
        have heq : 𝒜              k true ++ true :: s0 = 𝒜              (k + 1) true ++ s0 := by
          rw [𝓯                   , 𝓑                , 𝓮                    ]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (s s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 s0 s []⟩
        (some ⟨none, none, mkH3 (s.reverse ++ s0) [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 [] []⟩ =
            some ⟨none, none, mkH3 s0 [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒪             ,
            𝒬            , 𝒩                 , cond_false, update_mkH3_1]
          rfl
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 (b :: s) []⟩ =
            some ⟨some 2, none, mkH3 (b :: s0) s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, 𝒞              ,
            𝒢             , 𝒦                 , cond_true, 𝒴               ,
            update_mkH3_1, update_mkH3_0]
          rfl
        have hrest := ih (b :: s0)
        have hrev : s.reverse ++ b :: s0 = (b :: s).reverse ++ s0 := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒰            3 * 𝒷            + 𝒰            4
    outputsFun := fun x => by
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun (bitEncode x)) =
          ⟨some 0, none, mkH3 (bitEncode x) [] []⟩ := by
        change initList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc bitEncode unaryEnc (x, x.length))) =
          ⟨none, none, mkH3 (delimit (bitEncode x) ++ 𝒜              x.length true) [] []⟩ := by
        change haltList tm (𝒳        id _) = _
        rw [𝓂          ]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 x [] 0
      simp only [𝒯              , 𝒻           , 𝒱                  ] at h1
      have h2 := hp1 x.length [] (delimit (bitEncode x)).reverse
      simp only [𝒯              ] at h2
      have h3 := hp2 (delimit (bitEncode x)).reverse (𝒜              x.length true)
      simp only [𝓀                   , 𝒿                  ] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen_in : (bitEncode x).length = 3 * x.length := bitEncode_listBool_length x
      have hlen_dx : (delimit (bitEncode x)).length = 6 * x.length + 1 := by
        simp [length_delimit, bitEncode_listBool_length]; omega
      have hbound :
          (delimit (bitEncode x)).length + 1 + (x.length + 1 + (x.length + 1)) ≤
          (𝒰            3 * 𝒷            + 𝒰            4).eval (bitEncode x).length := by
        rw [hlen_in, hlen_dx]
        simp only [𝓃                  , 𝓇                  , 𝓈                , 𝓋                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end PrepMachines

section BinaryCounterAndTally

/-- Little-endian binary increment matching `Computability.encodeNat`. -/
private def incBin : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incBin t

private lemma incBin_encodePosNum (p : PosNum) :
    incBin (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih => simp [encodePosNum, PosNum.succ, incBin, ih]

private lemma incBin_encodeNum (n : Num) :
    incBin (encodeNum n) = encodeNum n.succ := by
  cases n with
  | zero => rfl
  | pos p => exact incBin_encodePosNum p

private lemma incBin_encodeNat (n : ℕ) :
    incBin (encodeNat n) = encodeNat (n + 1) := by
  change incBin (encodeNum (n : Num)) = encodeNum ((n + 1 : ℕ) : Num)
  rw [incBin_encodeNum]
  congr 1
  rw [Nat.cast_succ, Num.add_one]

private lemma length_encodePosNum_le (p : PosNum) :
    (encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit0 p ih =>
      have hpos : (0 : ℕ) < (p : ℕ) := PosNum.cast_pos p
      simp only [encodePosNum, 𝓌               , PosNum.cast_bit0]
      omega
  | bit1 p ih =>
      simp only [encodePosNum, 𝓌               , PosNum.cast_bit1]
      omega

private lemma length_encodeNat_le (n : ℕ) :
    (encodeNat n).length ≤ n + 1 := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p =>
      have hle := length_encodePosNum_le p
      have hp : (p : ℕ) = n := by
        have h1 := congrArg (fun x : Num => (x : ℕ)) h
        simpa using h1.symm
      simp only [encodeNum]
      omega

private def countHits (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => (if P i = true then 1 else 0) + countHits P (i + 1) k

private def countMisses (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => (if P i = false then 1 else 0) + countMisses P (i + 1) k

private lemma countHits_eq_card (P : ℕ → Bool) (i k : ℕ) :
    countHits P i k = ((𝓉            k).filter fun j => P (i + j) = true).card := by
  induction k generalizing i with
  | zero => simp [countHits]
  | succ k ih =>
      rw [countHits, ih (i + 1), 𝓙                 , 𝓙                 , 𝓩                     ]
      have hcongr : (∑ x ∈ 𝓉            k, if P (i + 1 + x) = true then 1 else 0) =
          (∑ x ∈ 𝓉            k, if P (i + (x + 1)) = true then 1 else 0) := by
        refine 𝓪                rfl fun x _ => ?_
        have hadd : i + 1 + x = i + (x + 1) := by omega
        rw [hadd]
      rw [hcongr]
      simp only [𝒻           ]
      omega

private lemma countHits_add_countMisses (P : ℕ → Bool) (i k : ℕ) :
    countHits P i k + countMisses P i k = k := by
  induction k generalizing i with
  | zero => simp [countHits, countMisses]
  | succ k ih =>
      simp only [countHits, countMisses]
      have h := ih (i + 1)
      cases P i <;> simp <;> omega

end BinaryCounterAndTally

section MajorityLoop

private def mkH6 (s0 s1 s2 s3 s4 s5 : List Bool) : ∀ _ : Fin 6, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5

private lemma update_mkH6_0 (s0 s0' s1 s2 s3 s4 s5 : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 0 s0' = mkH6 s0' s1 s2 s3 s4 s5 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH6_1 (s0 s1 s1' s2 s3 s4 s5 : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 1 s1' = mkH6 s0 s1' s2 s3 s4 s5 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH6_2 (s0 s1 s2 s2' s3 s4 s5 : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 2 s2' = mkH6 s0 s1 s2' s3 s4 s5 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH6_3 (s0 s1 s2 s3 s3' s4 s5 : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 3 s3' = mkH6 s0 s1 s2 s3' s4 s5 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH6_4 (s0 s1 s2 s3 s4 s4' s5 : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 4 s4' = mkH6 s0 s1 s2 s3 s4' s5 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH6_5 (s0 s1 s2 s3 s4 s5 s5' : List Bool) :
    𝒥               (mkH6 s0 s1 s2 s3 s4 s5) 5 s5' = mkH6 s0 s1 s2 s3 s4 s5' := by
  funext k; fin_cases k <;> rfl

/-- Polynomial-time majority loop: given a polynomial-time predicate `F : (List Bool × ℕ) → Bool`,
evaluates `F(x, 0), ..., F(x, m - 1)` sequentially in polynomial time in `|x| + m` and outputs
whether strictly more than half of the seeds accept (`m < 2 * hits`). -/
private theorem tm2_majorityLoop
    (F : (List Bool × ℕ) → Bool)
    (hF : TM2ComputableInPolyTime (pairEnc bitEncode bitEncode) bitEncode F) :
    Nonempty (TM2ComputableInPolyTime (pairEnc bitEncode unaryEnc) bitEncode
      (fun p : List Bool × ℕ =>
        decide (p.2 < 2 * ((𝓉            p.2).filter fun i => F (p.1, i) = true).card))) := by
  let M := hF.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 6 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ : Fin 6 => Bool) M.Γ
      Λ := Fin 14 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 6 => Bool) (fun _ => (6 : Fin 14)) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 1) (fun _ => true)
                  (.pop (.inl 0) (fun s o => (o, s.2))
                    (.push (.inl 1) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0)))))
                (.push (.inl 1) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
        | .inl 1 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 9)))
        | .inl 2 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 3) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
        | .inl 3 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => hF.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 3) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => hF.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 1) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
                (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inr M.main)))
        | .inl 6 =>
            .pop (.inr M.k₁) (fun _ o => (o.map hF.outputAlphabet, M.initialState))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 4) (fun _ => true)
                  (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inl 7)))
                (.push (.inl 5) (fun _ => true)
                  (.load (fun _ => (none, M.initialState)) (.goto fun _ => .inl 7))))
        | .inl 7 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 3) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 7)))
                (.push (.inl 2) (fun _ => true)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 8))))
        | .inl 8 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 8)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1)))
        | .inl 9 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 9))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 10)))
        | .inl 10 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 10))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 11)))
        | .inl 11 =>
            .pop (.inl 4) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl 5) (fun s o => (o, s.2))
                  (.branch (fun s => s.1.isSome)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 11))
                    (.push (.inl 0) (fun _ => true)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 12)))))
                (.push (.inl 0) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 13))))
        | .inl 12 =>
            .pop (.inl 4) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 12))
                (.load (fun s => (none, s.2)) .halt))
        | .inl 13 =>
            .pop (.inl 5) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 13))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparse : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState),
          mkStk (mkH6 (delimit u ++ rest) acc [] [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH6 rest ((delimit u).reverse ++ acc) [] [] [] []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH6 (delimit [] ++ rest) acc [] [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH6 rest (false :: acc) [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒵               , 𝒲              , mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             ,
            show (some false == some true) = false from rfl, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_0, update_mkStk_inl, update_mkH6_1]; rfl
        simp only [delimit, 𝓍                , 𝒶               , 𝒲              , 𝒵               , 𝒸              ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH6 (delimit (b :: u) ++ rest) acc [] [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH6 (delimit u ++ rest) (b :: true :: acc) [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, 𝒵               , mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH6_0, update_mkStk_inl, update_mkH6_1]
          dsimp only [mkStk, mkH6]
          simp only [𝒞              , 𝒢             , 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_0, update_mkStk_inl, update_mkH6_1]; rfl
        have hrest := ih rest (b :: true :: acc)
        have hrev : (delimit u).reverse ++ b :: true :: acc = (delimit (b :: u)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyIdx1 : ∀ (s r dx acc y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState), mkStk (mkH6 r dx s acc y n) (fun _ => [])⟩
        (some ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH6 r dx [] (s.reverse ++ acc) y n) (fun _ => [])⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState), mkStk (mkH6 r dx [] acc y n) (fun _ => [])⟩ =
            some ⟨some (.inl 3), (none, M.initialState), mkStk (mkH6 r dx [] acc y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_2]
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState), mkStk (mkH6 r dx (b :: s) acc y n) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH6 r dx s (b :: acc) y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_2, update_mkStk_inl, update_mkH6_3]; rfl
        have hrest := ih r dx (b :: acc) y n
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyIdx2 : ∀ (s r dx acc y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH6 r dx acc s y n) (initList M (acc.map hF.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH6 r dx (s.reverse ++ acc) [] y n)
            (initList M ((s.reverse ++ acc).map hF.inputAlphabet.invFun)).stk⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH6 r dx acc [] y n) (initList M (acc.map hF.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH6 r dx acc [] y n) (initList M (acc.map hF.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3]
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH6 r dx acc (b :: s) y n) (initList M (acc.map hF.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH6 r dx (b :: acc) s y n)
                (initList M ((b :: acc).map hF.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3, update_mkStk_inl, update_mkH6_2, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih r dx (b :: acc) y n
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyDx1 : ∀ (s r idx acc mk y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH6 r s idx acc y n) (initList M (mk.map hF.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 5), (none, M.initialState),
          mkStk (mkH6 r [] idx (s.reverse ++ acc) y n)
            (initList M ((s.reverse ++ mk).map hF.inputAlphabet.invFun)).stk⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro r idx acc mk y n
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH6 r [] idx acc y n) (initList M (mk.map hF.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 5), (none, M.initialState),
              mkStk (mkH6 r [] idx acc y n) (initList M (mk.map hF.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_1]
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro r idx acc mk y n
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH6 r (b :: s) idx acc y n) (initList M (mk.map hF.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH6 r s idx (b :: acc) y n)
                (initList M ((b :: mk).map hF.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_1, update_mkStk_inl, update_mkH6_3, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih r idx (b :: acc) (b :: mk) y n
        have hrev1 : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        have hrev2 : s.reverse ++ b :: mk = (b :: s).reverse ++ mk := by simp
        rw [hrev1, hrev2] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyDx2 : ∀ (s r acc idx y n : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState), mkStk (mkH6 r acc idx s y n) S_M⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkH6 r (s.reverse ++ acc) idx [] y n) S_M⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro r acc idx y n S_M
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH6 r acc idx [] y n) S_M⟩ =
            some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkH6 r acc idx [] y n) S_M⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3]
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro r acc idx y n S_M
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH6 r acc idx (b :: s) y n) S_M⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH6 r (b :: acc) idx s y n) S_M⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3, update_mkStk_inl, update_mkH6_1]; rfl
        have hrest := ih r (b :: acc) idx y n S_M
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hafterF : ∀ (b : Bool) (r dx idx : List Bool) (y n : ℕ),
      EvalsToInTime tm.step
        ⟨some (.inl 6), (none, M.initialState),
          mkStk (mkH6 r dx idx [] (𝒜              y true) (𝒜              n true))
            (haltList M (𝒳        hF.outputAlphabet.invFun [b])).stk⟩
        (some ⟨some (.inl 7), (none, M.initialState),
          mkStk (mkH6 r dx idx []
            (𝒜              (y + if b = true then 1 else 0) true)
            (𝒜              (n + if b = false then 1 else 0) true)) (fun _ => [])⟩)
        1 := by
    intro b r dx idx y n
    have hhd : (haltList M (𝒳        hF.outputAlphabet.invFun [b])).stk M.k₁ =
        [hF.outputAlphabet.invFun b] := by
      simp [haltList]
    have hclear : 𝒥              
        (haltList M (𝒳        hF.outputAlphabet.invFun [b])).stk M.k₁ [] = fun _ => [] := by
      funext k
      by_cases hk : k = M.k₁
      · subst hk; simp
      · simp [haltList, hk]
    cases b
    · have hstep : tm.step
          ⟨some (.inl 6), (none, M.initialState),
            mkStk (mkH6 r dx idx [] (𝒜              y true) (𝒜              n true))
              (haltList M (𝒳        hF.outputAlphabet.invFun [false])).stk⟩ =
          some ⟨some (.inl 7), (none, M.initialState),
            mkStk (mkH6 r dx idx [] (𝒜              y true) (𝒜              (n + 1) true))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
        dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
        have hinv : hF.outputAlphabet (hF.outputAlphabet.invFun false) = false :=
          hF.outputAlphabet.right_inv false
        rw [hhd]
        simp only [𝒞              , 𝒢             , 𝓎              , hinv,
          show (some false == some true) = false from rfl, cond_false, 𝒹                  ]
        congr 1; congr 1
        erw [update_mkStk_inr, hclear, update_mkStk_inl, update_mkH6_5]; rfl
      simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    · have hstep : tm.step
          ⟨some (.inl 6), (none, M.initialState),
            mkStk (mkH6 r dx idx [] (𝒜              y true) (𝒜              n true))
              (haltList M (𝒳        hF.outputAlphabet.invFun [true])).stk⟩ =
          some ⟨some (.inl 7), (none, M.initialState),
            mkStk (mkH6 r dx idx [] (𝒜              (y + 1) true) (𝒜              n true))
              (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
        dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
        have hinv : hF.outputAlphabet (hF.outputAlphabet.invFun true) = true :=
          hF.outputAlphabet.right_inv true
        rw [hhd]
        simp only [𝒞              , 𝒢             , 𝓎              , hinv,
          beq_self_eq_true, cond_true, 𝒹                  ]
        congr 1; congr 1
        erw [update_mkStk_inr, hclear, update_mkStk_inl, update_mkH6_4]; rfl
      simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  have hincRestore : ∀ (s r dx acc y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 8), (none, M.initialState), mkStk (mkH6 r dx acc s y n) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH6 r dx (s.reverse ++ acc) [] y n) (fun _ => [])⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 8), (none, M.initialState), mkStk (mkH6 r dx acc [] y n) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState), mkStk (mkH6 r dx acc [] y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3]
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒯              , 𝒻           , 𝒾                 , ↓reduceIte, 𝒽                 , 𝒱                  ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 8), (none, M.initialState), mkStk (mkH6 r dx acc (b :: s) y n) (fun _ => [])⟩ =
            some ⟨some (.inl 8), (none, M.initialState),
              mkStk (mkH6 r dx (b :: acc) s y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true, 𝒴               ]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_3, update_mkStk_inl, update_mkH6_2]; rfl
        have hrest := ih r dx (b :: acc) y n
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hinc : ∀ (l r dx acc y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 7), (none, M.initialState), mkStk (mkH6 r dx l acc y n) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH6 r dx (acc.reverse ++ incBin l) [] y n) (fun _ => [])⟩)
        (2 * l.length + acc.length + 2) := by
    intro l
    induction l with
    | nil =>
        intro r dx acc y n
        have hstep : tm.step
            ⟨some (.inl 7), (none, M.initialState), mkStk (mkH6 r dx [] acc y n) (fun _ => [])⟩ =
            some ⟨some (.inl 8), (none, M.initialState),
              mkStk (mkH6 r dx [true] acc y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            ,
            show ((none : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_2, update_mkStk_inl, update_mkH6_2]; rfl
        have hchain := evalsToInTime_step hstep (hincRestore acc r dx [true] y n)
        exact evalsToInTime_mono hchain (by simp)
    | cons b l ih =>
        intro r dx acc y n
        cases b
        · have hstep : tm.step
              ⟨some (.inl 7), (none, M.initialState),
                mkStk (mkH6 r dx (false :: l) acc y n) (fun _ => [])⟩ =
              some ⟨some (.inl 8), (none, M.initialState),
                mkStk (mkH6 r dx (true :: l) acc y n) (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
            dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
            simp only [𝒞              , 𝒢             ,
              show (some false == some true) = false from rfl, cond_false]
            congr 1; congr 1
            erw [update_mkStk_inl, update_mkH6_2, update_mkStk_inl, update_mkH6_2]; rfl
          have hchain := evalsToInTime_step hstep (hincRestore acc r dx (true :: l) y n)
          exact evalsToInTime_mono hchain (by simp)
        · have hstep : tm.step
              ⟨some (.inl 7), (none, M.initialState),
                mkStk (mkH6 r dx (true :: l) acc y n) (fun _ => [])⟩ =
              some ⟨some (.inl 7), (none, M.initialState),
                mkStk (mkH6 r dx l (false :: acc) y n) (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
            dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
            simp only [𝒞              , 𝒢             , beq_self_eq_true, cond_true]
            congr 1; congr 1
            erw [update_mkStk_inl, update_mkH6_2, update_mkStk_inl, update_mkH6_3]; rfl
          have hrest := ih r dx (false :: acc) y n
          have hrev : (false :: acc).reverse ++ incBin l = acc.reverse ++ incBin (true :: l) := by
            simp [incBin]
          rw [hrev] at hrest
          have hchain := evalsToInTime_step hstep hrest
          exact evalsToInTime_mono hchain (by simp; omega)
  have hdrainDx : ∀ (dx idx y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 9), (none, M.initialState), mkStk (mkH6 [] dx idx [] y n) (fun _ => [])⟩
        (some ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] idx [] y n) (fun _ => [])⟩)
        (dx.length + 1) := by
    intro dx
    induction dx with
    | nil =>
        intro idx y n
        have hstep : tm.step
            ⟨some (.inl 9), (none, M.initialState), mkStk (mkH6 [] [] idx [] y n) (fun _ => [])⟩ =
            some ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] idx [] y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 9)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_1]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b dx ih =>
        intro idx y n
        have hstep : tm.step
            ⟨some (.inl 9), (none, M.initialState), mkStk (mkH6 [] (b :: dx) idx [] y n) (fun _ => [])⟩ =
            some ⟨some (.inl 9), (none, M.initialState), mkStk (mkH6 [] dx idx [] y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 9)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_1]
        exact evalsToInTime_step hstep (ih idx y n)
  have hdrainIdx : ∀ (idx y n : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] idx [] y n) (fun _ => [])⟩
        (some ⟨some (.inl 11), (none, M.initialState), mkStk (mkH6 [] [] [] [] y n) (fun _ => [])⟩)
        (idx.length + 1) := by
    intro idx
    induction idx with
    | nil =>
        intro y n
        have hstep : tm.step
            ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] [] [] y n) (fun _ => [])⟩ =
            some ⟨some (.inl 11), (none, M.initialState), mkStk (mkH6 [] [] [] [] y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 10)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b idx ih =>
        intro y n
        have hstep : tm.step
            ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] (b :: idx) [] y n) (fun _ => [])⟩ =
            some ⟨some (.inl 10), (none, M.initialState), mkStk (mkH6 [] [] idx [] y n) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 10)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_2]
        exact evalsToInTime_step hstep (ih y n)
  have hdrainYes : ∀ (y : ℕ) (out : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 12), (none, M.initialState),
          mkStk (mkH6 out [] [] [] (𝒜              y true) []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩)
        (y + 1) := by
    intro y
    induction y with
    | zero =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 12), (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 12)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_4]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ y ih =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH6 out [] [] [] (true :: 𝒜              y true) []) (fun _ => [])⟩ =
            some ⟨some (.inl 12), (none, M.initialState),
              mkStk (mkH6 out [] [] [] (𝒜              y true) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 12)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_4]
        exact evalsToInTime_step hstep (ih out)
  have hdrainNo : ∀ (n : ℕ) (out : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 13), (none, M.initialState),
          mkStk (mkH6 out [] [] [] [] (𝒜              n true)) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 13), (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkH6 out [] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 13)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_5]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro out
        have hstep : tm.step
            ⟨some (.inl 13), (none, M.initialState),
              mkStk (mkH6 out [] [] [] [] (true :: 𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 13), (none, M.initialState),
              mkStk (mkH6 out [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 13)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_5]
        exact evalsToInTime_step hstep (ih out)
  have hcompare : ∀ (y n : ℕ),
      EvalsToInTime tm.step
        ⟨some (.inl 11), (none, M.initialState),
          mkStk (mkH6 [] [] [] [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState),
          mkStk (mkH6 [decide (n < y)] [] [] [] [] []) (fun _ => [])⟩)
        (y + n + 2) := by
    intro y
    induction y with
    | zero =>
        intro n
        have hstep : tm.step
            ⟨some (.inl 11), (none, M.initialState),
              mkStk (mkH6 [] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 13), (none, M.initialState),
              mkStk (mkH6 [false] [] [] [] [] (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 11)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_4, update_mkStk_inl, update_mkH6_0]; rfl
        have hchain := evalsToInTime_step hstep (hdrainNo n [false])
        simp only [𝓥              , decide_false, 𝓣               , decide_true]; exact evalsToInTime_mono hchain (by omega)
    | succ y ih =>
        intro n
        cases n with
        | zero =>
            have hstep : tm.step
                ⟨some (.inl 11), (none, M.initialState),
                  mkStk (mkH6 [] [] [] [] (true :: 𝒜              y true) []) (fun _ => [])⟩ =
                some ⟨some (.inl 12), (none, M.initialState),
                  mkStk (mkH6 [true] [] [] [] (𝒜              y true) []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 11)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
              simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
              erw [update_mkStk_inl, update_mkH6_4]
              dsimp only [mkStk, mkH6]
              simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
              congr 1; congr 1
              erw [update_mkStk_inl, update_mkH6_5, update_mkStk_inl, update_mkH6_0]; rfl
            have hchain := evalsToInTime_step hstep (hdrainYes y [true])
            simp only [𝓥              , decide_false, 𝓣               , decide_true]; exact evalsToInTime_mono hchain (by omega)
        | succ n =>
            have hstep : tm.step
                ⟨some (.inl 11), (none, M.initialState),
                  mkStk (mkH6 [] [] [] [] (true :: 𝒜              y true)
                    (true :: 𝒜              n true)) (fun _ => [])⟩ =
                some ⟨some (.inl 11), (none, M.initialState),
                  mkStk (mkH6 [] [] [] [] (𝒜              y true) (𝒜              n true))
                    (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (.inl 11)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
              simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
              erw [update_mkStk_inl, update_mkH6_4]
              dsimp only [mkStk, mkH6]
              simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
              congr 1; congr 1
              erw [update_mkStk_inl, update_mkH6_5]
            have hchain := evalsToInTime_step hstep (ih n)
            have hdec : decide (n < y) = decide (n + 1 < y + 1) := by simp
            rw [hdec] at hchain
            exact evalsToInTime_mono hchain (by omega)
  have hloop : ∀ (x : List Bool) (m : ℕ),
      let L := (delimit (bitEncode x)).length + m
      ∀ (k i y n : ℕ), i + k = m →
        EvalsToInTime tm.step
          ⟨some (.inl 1), (none, M.initialState),
            mkStk (mkH6 (𝒜              k true) (delimit (bitEncode x)).reverse
              (encodeNat i) [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩
          (some ⟨some (.inl 9), (none, M.initialState),
            mkStk (mkH6 [] (delimit (bitEncode x)).reverse
              (encodeNat m) []
              (𝒜              (y + countHits (fun j => F (x, j)) i k) true)
              (𝒜              (n + countMisses (fun j => F (x, j)) i k) true)) (fun _ => [])⟩)
          (k * (hF.time.eval L + 4 * L + 8) + 1) := by
    intro x m L k
    induction k with
    | zero =>
        intro i y n hik
        have him : i = m := by omega
        subst him
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH6 [] (delimit (bitEncode x)).reverse
                (encodeNat i) [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 9), (none, M.initialState),
              mkStk (mkH6 [] (delimit (bitEncode x)).reverse
                (encodeNat i) [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒪             , 𝒬            , 𝒩                 , cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_0]
        simp only [countHits, countMisses, 𝒻           , 𝓦           ]; exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro i y n hik
        let dx := delimit (bitEncode x)
        let idx := encodeNat i
        have hi_lt : i < m := by omega
        have hidx_len : idx.length ≤ m := by
          dsimp only [idx]
          have := length_encodeNat_le i
          omega
        have hstep1 : tm.step
            ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH6 (true :: 𝒜              k true) dx.reverse
                idx [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH6 (𝒜              k true) dx.reverse
                idx [] (𝒜              y true) (𝒜              n true)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH6, Sum.elim]
          simp only [𝒞              , 𝒢             , 𝒦                 , cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH6_0]
        have hinit_nil : (initList M ([].map hF.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hc1 := hcopyIdx1 idx (𝒜              k true) dx.reverse []
          (𝒜              y true) (𝒜              n true)
        simp only [𝒯              ] at hc1
        have hc2 := hcopyIdx2 idx.reverse (𝒜              k true) dx.reverse []
          (𝒜              y true) (𝒜              n true)
        rw [hinit_nil, 𝓀                   , 𝒯              , 𝒿                  ] at hc2
        have hc3 := hcopyDx1 dx.reverse (𝒜              k true) idx [] idx
          (𝒜              y true) (𝒜              n true)
        simp only [𝓀                   , 𝒯              , 𝒿                  ] at hc3
        have hc4 := hcopyDx2 dx (𝒜              k true) [] idx
          (𝒜              y true) (𝒜              n true)
          (initList M ((dx ++ idx).map hF.inputAlphabet.invFun)).stk
        simp only [𝒯              ] at hc4
        have hF_raw := hF.outputsFun (x, i)
        have hpair_eq : pairEnc bitEncode bitEncode (x, i) = dx ++ idx := rfl
        have hF_run : EvalsToInTime tm.step
            ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH6 (𝒜              k true) dx.reverse idx []
                (𝒜              y true) (𝒜              n true))
                (initList M ((dx ++ idx).map hF.inputAlphabet.invFun)).stk⟩
            (some ⟨some (.inl 6), (none, M.initialState),
              mkStk (mkH6 (𝒜              k true) dx.reverse idx []
                (𝒜              y true) (𝒜              n true))
                (haltList M (𝒳        hF.outputAlphabet.invFun [F (x, i)])).stk⟩)
            (hF.time.eval (dx ++ idx).length) := by
          have hraw' := hF_raw
          rw [hpair_eq] at hraw'
          exact ⟨⟨hraw'.steps,
            iterate_step_embed (Γ_H := fun _ : Fin 6 => Bool) (fun _ => (6 : Fin 14))
              tm.m (fun _ => rfl) (none : Option Bool)
              (mkH6 (𝒜              k true) dx.reverse idx []
                (𝒜              y true) (𝒜              n true))
              hraw'.steps M.main M.initialState M.initialState _ _ hraw'.evals_in_steps⟩,
            hraw'.steps_le_m⟩
        have hF_time_le : hF.time.eval (dx ++ idx).length ≤ hF.time.eval L := by
          apply poly_eval_mono
          simp only [𝓛                 , L, dx]
          omega
        have hF_run' := evalsToInTime_mono hF_run hF_time_le
        have h6 := hafterF (F (x, i)) (𝒜              k true) dx.reverse idx y n
        have h7 := hinc idx (𝒜              k true) dx.reverse []
          (𝒜              (y + if F (x, i) = true then 1 else 0) true)
          (𝒜              (n + if F (x, i) = false then 1 else 0) true)
        simp only [𝒶               , 𝒲              , 𝒸              , 𝒻           ] at h7
        have hinc_eq : incBin idx = encodeNat (i + 1) := incBin_encodeNat i
        rw [hinc_eq] at h7
        have hrest := ih (i + 1)
          (y + if F (x, i) = true then 1 else 0)
          (n + if F (x, i) = false then 1 else 0)
          (by omega)
        have hy_eq : (y + if F (x, i) = true then 1 else 0) +
            countHits (fun j => F (x, j)) (i + 1) k =
            y + countHits (fun j => F (x, j)) i (k + 1) := by
          simp only [countHits]; omega
        have hn_eq : (n + if F (x, i) = false then 1 else 0) +
            countMisses (fun j => F (x, j)) (i + 1) k =
            n + countMisses (fun j => F (x, j)) i (k + 1) := by
          simp only [countMisses]; omega
        rw [hy_eq, hn_eq] at hrest
        have hchain := evalsToInTime_step hstep1
          (((((((hc1.trans _ _ _ _ _ _ hc2).trans _ _ _ _ _ _ hc3).trans _ _ _ _ _ _ hc4).trans
            _ _ _ _ _ _ hF_run').trans _ _ _ _ _ _ h6).trans _ _ _ _ _ _ h7).trans
            _ _ _ _ _ _ hrest)
        have hstep_bound :
            k * (hF.time.eval L + 4 * L + 8) + 1 +
              (2 * idx.length + 2 +
                (1 + (hF.time.eval L +
                  (dx.length + 1 + (dx.length + 1 + (idx.length + 1 + (idx.length + 1))))))) + 1 ≤
            (k + 1) * (hF.time.eval L + 4 * L + 8) + 1 := by
          have hLdef : L = dx.length + m := rfl
          have hmul : (k + 1) * (hF.time.eval L + 4 * L + 8) =
              k * (hF.time.eval L + 4 * L + 8) + (hF.time.eval L + 4 * L + 8) := by ring
          omega
        exact evalsToInTime_mono hchain hstep_bound
  let T : Polynomial ℕ :=
    𝒷            * (hF.time + 𝒰            4 * 𝒷            + 𝒰            8) +
      𝒰            4 * 𝒷            + 𝒰            9
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨x, m⟩
      let dx := delimit (bitEncode x)
      let L := (pairEnc bitEncode unaryEnc (x, m)).length
      have hL : L = dx.length + m := by simp [L, pairEnc, unaryEnc, dx]
      have hinit : initList tm (𝒳        (Equiv.refl Bool).invFun
          (pairEnc bitEncode unaryEnc (x, m))) =
          ⟨some (.inl 0), (none, M.initialState),
            mkStk (mkH6 (dx ++ 𝒜              m true) [] [] [] [] []) (fun _ => [])⟩ := by
        change initList tm (𝒳        id _) = _
        erw [𝓂          ]; unfold initList; congr 1; funext k
        rcases k with k | k
        · fin_cases k <;> rfl
        · rfl
      let hits := countHits (fun j => F (x, j)) 0 m
      let misses := countMisses (fun j => F (x, j)) 0 m
      have hhm : hits + misses = m := countHits_add_countMisses (fun j => F (x, j)) 0 m
      have hhits_card : hits = ((𝓉            m).filter fun j => F (x, j) = true).card := by
        simpa [hits] using countHits_eq_card (fun j => F (x, j)) 0 m
      have hdec_eq : decide (misses < hits) =
          decide (m < 2 * ((𝓉            m).filter fun j => F (x, j) = true).card) := by
        rw [← hhits_card]
        have hiff : misses < hits ↔ m < 2 * hits := by omega
        exact decide_eq_decide.mpr hiff
      have hhalt : haltList tm (𝒳        (Equiv.refl Bool).invFun
          (bitEncode (decide (m < 2 * ((𝓉            m).filter fun j => F (x, j) = true).card)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkH6 [decide (misses < hits)] [] [] [] [] []) (fun _ => [])⟩ := by
        rw [← hdec_eq]
        change haltList tm (𝒳        id _) = _
        erw [𝓂          ]; unfold haltList; congr 1; funext k
        rcases k with k | k
        · fin_cases k <;> rfl
        · rfl
      have h1 := hparse (bitEncode x) (𝒜              m true) []
      simp only [𝒯              ] at h1
      have h2 := hloop x m m 0 0 0 (by omega)
      simp only [𝓆           , 𝒱                  ] at h2
      have h3 := hdrainDx dx.reverse (encodeNat m)
        (𝒜              hits true) (𝒜              misses true)
      have h4 := hdrainIdx (encodeNat m)
        (𝒜              hits true) (𝒜              misses true)
      have h5 := hcompare hits misses
      have hchain := (((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans
        _ _ _ _ _ _ h4).trans _ _ _ _ _ _ h5
      rw [← hinit, ← hhalt] at hchain
      have hbx_le : (bitEncode x).length ≤ dx.length := by
        simp [dx, length_delimit]; omega
      have hidxm_le : (encodeNat m).length ≤ m + 1 := length_encodeNat_le m
      have hm_le_L : m ≤ L := by omega
      have hmul_le : m * (hF.time.eval (dx.length + m) + 4 * (dx.length + m) + 8) ≤
          L * (hF.time.eval L + 4 * L + 8) := by
        rw [← hL]
        exact 𝓚                    _ hm_le_L
      have hbound :
          hits + misses + 2 +
            ((encodeNat m).length + 1 +
              (dx.reverse.length + 1 +
                (m * (hF.time.eval (dx.length + m) + 4 * (dx.length + m) + 8) + 1 +
                  ((bitEncode x).length + 1)))) ≤ T.eval L := by
        simp only [𝒿                  , T, 𝓃                  , 𝓇                  ,
          𝓈                , 𝓋                ]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Combining `tm2_prepCount`, `unary_eval_poly q`, `evalSeed_isPolyTime V G`, and
`tm2_majorityLoop` yields a polynomial-time deterministic decider for the PRG majority vote. -/
private theorem majority_isPolyTime
    (q : Polynomial ℕ) (V : (List Bool × List Bool) → Bool) (G : (List Bool × ℕ) → List Bool)
    (hV : IsPolyTime V) (hG : IsPolyTime G) :
    IsPolyTime (fun x : List Bool =>
      decide (q.eval x.length <
        2 * ((𝓉            (q.eval x.length)).filter
          fun i => V (x, G (𝒜              x.length true, i)) = true).card)) := by
  obtain ⟨hF⟩ := evalSeed_isPolyTime V G hV hG
  have h1 := tm2_comp_nonempty tm2_prepCount
    (tm2_mapSnd_nonempty (eα := bitEncode) (unary_eval_poly q))
  have h2 := tm2_comp_nonempty h1 (tm2_majorityLoop _ hF)
  exact h2

end MajorityLoop

section Derandomization

/-- Exact integer majority arithmetic + explicit `FinTM2` majority evaluator:
the `< 1/6`-fooling PRG hypothesis implies `BPP ⊆ P`, hence `P = BPP`. -/
private theorem main_proof : OMA.R_ComplexityTheory_P_eq_BPP_R3.H1 := by
  intro hPRG
  refine Set.Subset.antisymm p_subset_bpp ?_
  intro L hL
  obtain ⟨p, V, hV, hacc⟩ := hL
  obtain ⟨q, G, hG, hfool⟩ := hPRG p V hV
  let L' : DecisionProblem := fun x : List Bool =>
    decide (q.eval x.length <
      2 * ((𝓉            (q.eval x.length)).filter
        fun i => V (x, G (𝒜              x.length true, i)) = true).card)
  have hL' : L' ∈ ComplexityTheory.P := majority_isPolyTime q V G hV hG
  have hEq : L = L' := by
    funext x
    obtain ⟨hm, _, hf⟩ := hfool x
    set m : ℕ := q.eval x.length
    set N : ℕ := 2 ^ p.eval x.length
    set c : ℕ := ((𝓉            m).filter
      fun i => V (x, G (𝒜              x.length true, i)) = true).card
    set t : ℕ := (𝓏.filter          
      fun r : Fin (p.eval x.length) → Bool => V (x, 𝓒         r) = true).card
    have hN_pos : (0 : ℕ) < N := by dsimp [N]; positivity
    have hN_pos_q : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
    have hN_pos_z : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
    have hm_pos_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hN_cast_z : (N : ℤ) = (2 ^ p.eval x.length : ℤ) := by simp [N]
    have hN_cast_q : (N : ℚ) = (2 ^ p.eval x.length : ℚ) := by simp [N]
    rw [← hN_cast_z] at hf
    cases hx : L x
    · have hfx := hacc x
      rw [hx, ← hN_cast_q] at hfx
      set f : ℕ := (𝓏.filter          
        fun r : Fin (p.eval x.length) → Bool => V (x, 𝓒         r) = false).card
      have htf : t + f = N := by
        have hpred : (𝓏.filter          
            fun r : Fin (p.eval x.length) → Bool => V (x, 𝓒         r) = false) =
            𝓏.filter           (fun r : Fin (p.eval x.length) → Bool =>
              ¬ (V (x, 𝓒         r) = true)) := by
          ext r; cases V (x, 𝓒         r) <;> simp
        dsimp only [t, f]
        rw [hpred, 𝓭                                     ]
        simp [N]
      have h2N_le_3f_q : (2 : ℚ) * (N : ℚ) ≤ 3 * (f : ℚ) := by
        have h1 := (le_div_iff₀ hN_pos_q).mp hfx
        linarith
      have h2N_le_3f : 2 * N ≤ 3 * f := by exact_mod_cast h2N_le_3f_q
      have h3t_le_N : 3 * (t : ℤ) ≤ (N : ℤ) := by omega
      have hupper : 6 * ((N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ)) < (m : ℤ) * (N : ℤ) := by
        have habs_le : (N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ) ≤
            |(N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ)| := le_abs_self _
        linarith
      have h6Nc : 6 * ((N : ℤ) * (c : ℤ)) < 3 * ((m : ℤ) * (N : ℤ)) := by
        have hmt : 2 * (m : ℤ) * (3 * (t : ℤ)) ≤ 2 * (m : ℤ) * (N : ℤ) :=
          mul_le_mul_of_nonneg_left h3t_le_N (by omega)
        linarith
      have h2c_lt_m_z : 2 * (c : ℤ) < (m : ℤ) := by nlinarith
      have hnot : ¬ (m < 2 * c) := by omega
      simp [L', m, c, hnot]
    · have htx := hacc x
      rw [hx, ← hN_cast_q] at htx
      change (2 : ℚ) / 3 ≤ (t : ℚ) / (N : ℚ) at htx
      have h2N_le_3t_q : (2 : ℚ) * (N : ℚ) ≤ 3 * (t : ℚ) := by
        have h1 := (le_div_iff₀ hN_pos_q).mp htx
        linarith
      have h2N_le_3t : 2 * (N : ℤ) ≤ 3 * (t : ℤ) := by
        have : 2 * N ≤ 3 * t := by exact_mod_cast h2N_le_3t_q
        omega
      have hlower : -((m : ℤ) * (N : ℤ)) < 6 * ((N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ)) := by
        have habs_le : -((N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ)) ≤
            |(N : ℤ) * (c : ℤ) - (m : ℤ) * (t : ℤ)| := neg_le_abs _
        linarith
      have h6Nc : 3 * ((m : ℤ) * (N : ℤ)) < 6 * ((N : ℤ) * (c : ℤ)) := by
        have hmt : 2 * (m : ℤ) * (2 * (N : ℤ)) ≤ 2 * (m : ℤ) * (3 * (t : ℤ)) :=
          mul_le_mul_of_nonneg_left h2N_le_3t (by omega)
        linarith
      have hm_lt_2c_z : (m : ℤ) < 2 * (c : ℤ) := by nlinarith
      have hm_lt_2c : m < 2 * c := by omega
      simp [L', m, c, hm_lt_2c]
  rw [hEq]
  exact hL'

end Derandomization

end OMA.PEqBPPR3H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3.H1 :=
  OMA.PEqBPPR3H1.main_proof
