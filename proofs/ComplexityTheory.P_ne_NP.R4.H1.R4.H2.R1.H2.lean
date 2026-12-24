import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
import Mathlib

-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H1.lean (via Left to Solve, Apache-2.0, @Zauberio)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (via Left to Solve, Apache-2.0, @NotoriousPyro)

/-!
# Modular Collision and Noisy Scalar-Product Test Compiler (`ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H2`)
-/

open Bool renaming false_eq_true → 𝒯,cond_true → 𝓮,true_or → 𝓱,or_self → 𝓲
open Finset renaming mem_univ → 𝓪,le_sup → 𝓭,univ → 𝓰
open Function renaming update → 𝒜,iterate_succ_apply → 𝒝,update_of_ne → 𝒞,update_idem → 𝒧,iterate_zero_apply → 𝒩,update_self → 𝒪,update_eq_self → 𝒶,iterate_add_apply → 𝓃,update_apply → 𝓡,Semiconj → 𝓦,iterate_zero → 𝓼,iterate_succ_apply' → 𝓽
open Int renaming natCast_emod → 𝓚,emod_eq_of_lt → 𝓫,sub_emod → 𝓸
open List renaming map → 𝒡,length_cons → 𝒢,reverse_cons → 𝒣,append_assoc → 𝒤,length_reverse → 𝒥,head?_cons → 𝒭,tail_cons → 𝒱,eq_nil_of_length_eq_zero → 𝒲,reverse_reverse → 𝒳,append_nil → 𝒷,head?_nil → 𝒺,tail_nil → 𝒻,map_id → 𝒼,reverse_nil → 𝓀,length_append → 𝓂,map_reverse → 𝓄,length_nil → 𝓇,nil_append → 𝓌,length_map → 𝓑,map_nil → 𝓔,map_map → 𝓖,drop_eq_nil_of_le → 𝓢,singleton_append → 𝓣,length_singleton → 𝓥,reverse_append → 𝓨,foldr → 𝓺
open Nat renaming add_comm → 𝒹,pow_le_pow_right → 𝒾,mul_le_mul_left → 𝓅,mod_lt → 𝓈,mul_mod → 𝓉,xgcdAux → 𝓏,add_le_add_left → 𝓓,gcdA → 𝓗,pow_mod → 𝓛,mod_mod → 𝓜,mul_le_mul_right → 𝓧,pow_le_pow_left → 𝓩,mod_eq_of_lt → 𝓬,add_le_add → 𝓯,zero_mul → 𝓳,zero_add → 𝓴,succ_mul → 𝓵,mul_succ → 𝓶,cast_sub → 𝓷,zero_le → 𝓹
open Option renaming isSome_some → 𝒴,isSome_none → 𝒸,getD_some → 𝒿,map_some → 𝓁,map_none → 𝓐,map → 𝓒,isSome → 𝓠
open Option.some renaming injEq → 𝓍,inj → 𝓎
open Polynomial renaming X → 𝒠,eval_X → 𝒦,eval_add → 𝒨,eval_mul → 𝒬,C → 𝒰,eval_ofNat → 𝒵,eval_C → 𝒽,eval_comp → 𝓊,eval_one → 𝓋,induction_on' → 𝓘,eval_monomial → 𝓙


-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (via Left to Solve, Apache-2.0, @NotoriousPyro)

/-
# Polynomial-Time RSA Trapdoor Decryption (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H1`)

We prove `Nonempty (TM2ComputableInPolyTime encDec id rsaDec)` by:
1. Reusing the Apache-2.0 `FinTM2` polynomial-time combinator library (`comp`, `pair`, `ite`,
   `iterate`, `iterate_bounded`, `not`, `append`, `cons`, `reverse`, `tail`) from merged
   `proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean` (credit: `@NotoriousPyro`).
2. Building canonical LSB-first binary arithmetic (`trim`, `leBits`, `addBits`, `subBits`,
   `mulBits`, `divModBits`, modular extended Euclidean algorithm `modGcdA` matching
   `(Nat.gcdA pub φ % φ).toNat`, and repeated-squaring modular exponentiation `modPowBits`)
   purely via `IsPolyTime` combinators and `isPolyTime_iterate_bounded`.
3. Composing `IsPolyTime rsaDec` with linear-time `FinTM2` input/output encoding adapters
   (`encDec → bitEncode` and `bitEncode → id`).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1
open ComplexityTheory BitstringEncoding Turing Computability StateTransition

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [𝓃, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using 𝓘 with
  | add p q hp hq => simp only [𝒨]; exact 𝓯 hp hq
  | monomial n c =>
    simp only [𝓙]
    exact 𝓅 _ (𝓩 h _)

/-- If `f` is computable in polynomial time, then so is `fun p => f p.1`. -/
lemma comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  let tm := M.tm
  let e : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let G : Bool ⊕ tm.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) tm.Γ
  let liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    @TM2.Stmt.rec tm.K tm.Γ tm.Λ tm.σ
      (fun _ => TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool))
      (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.1) ih)
      (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (a v.1, v.2)) ih)
      (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.1) ih₁ ih₂)
      (fun f => TM2.Stmt.goto (fun v => Sum.inl (f v.1)))
      TM2.Stmt.halt
  let prog : tm.Λ ⊕ Fin 3 → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    fun q => match q with
    | Sum.inl l => liftStmt (tm.m l)
    | Sum.inr p =>
      if p = 0 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2 == some true)
            (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
              .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
            (.goto fun _ => Sum.inr 1)
      else if p = 1 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr 1)
            (.goto fun _ => Sum.inr 2)
      else
        .pop (Sum.inl true) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome)
            (.push (Sum.inr tm.k₀) (fun v => e.symm (v.2.getD false)) <|
              .goto fun _ => Sum.inr 2)
            (.goto fun _ => Sum.inl tm.main)
  let N : FinTM2 :=
    letI := tm.kFin
    letI := tm.ΛFin
    letI := tm.σFin
    { K := Bool ⊕ tm.K
      k₀ := Sum.inl false
      k₁ := Sum.inr tm.k₁
      Γ := G
      Λ := tm.Λ ⊕ Fin 3
      main := Sum.inr 0
      σ := tm.σ × Option Bool
      initialState := (tm.initialState, none)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let mk (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : ∀ k : Bool ⊕ tm.K, List (G k) :=
    fun k => match k with
    | Sum.inl false => i
    | Sum.inl true => a
    | Sum.inr k => S k
  have upd_inp (i a : List Bool) (i' : List (G (Sum.inl false))) (S : ∀ k, List (tm.Γ k)) :
      𝒜 (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [𝒜, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      𝒜 (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [𝒜, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      𝒜 (mk i a S) (Sum.inr k) v = mk i a (𝒜 S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [𝒜, mk]
    · simp [𝒜, mk]
    · by_cases h : k' = k
      · subst h
        simp [𝒜, mk]
      · simp [𝒜, mk, h]
  let liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : N.Cfg :=
    ⟨c.l.map Sum.inl, (c.var, none), mk [] [] c.stk⟩
  let cfg (l : Fin 3) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : N.Cfg :=
    ⟨some (Sum.inr l), (tm.initialState, o), mk i a S⟩
  have stepAux_lift (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
      TM2.stepAux (liftStmt q) (v, none) (mk [] [] S) = liftCfg (TM2.stepAux q v S) := by
    induction q generalizing v S with
    | push k f q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inr k) (fun v => f v.1) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | peek k f q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k f q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | load a q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (a v.1, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch f q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases f v <;> rfl
    | goto f => rfl
    | halt => rfl
  have step_lift (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
      N.step (liftCfg c) = (tm.step c).map liftCfg := by
    rcases c with ⟨_ | l, v, S⟩
    · rfl
    · show some (TM2.stepAux (liftStmt (tm.m l)) (v, none) (mk [] [] S)) = _
      rw [stepAux_lift]
      rfl
  have iterate_lift (n : ℕ) (o : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
      (flip bind N.step)^[n] (o.map liftCfg) = ((flip bind tm.step)^[n] o).map liftCfg := by
    have hs : 𝓦 (𝓒 liftCfg) (flip bind tm.step) (flip bind N.step) := by
      intro o
      rcases o with _ | c
      · rfl
      · show (tm.step c).map liftCfg = N.step (liftCfg c)
        rw [step_lift]
    exact ((hs.iterate_right n) o).symm
  have step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (false :: rest) a S) = some (cfg 1 (some false) rest a S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (false :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
      (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (true :: c :: rest) a S) =
        some (cfg 0 (some c) rest (c :: a) S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (true :: c :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o (b :: t) a S) = some (cfg 1 (some b) t a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o)
      (mk (b :: t) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, cfg]
    rfl
  have step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o [] a S) = some (cfg 2 none [] a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o) (mk [] a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg]
    rfl
  have step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] (c :: a) S) =
        some (cfg 2 (some c) [] a
          (𝒜 S tm.k₀ (e.symm c :: S tm.k₀))) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] (c :: a) S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_aux, upd_inr, cfg]
    rfl
  have step_move_nil (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] [] S) = some (liftCfg ⟨some tm.main, tm.initialState, S⟩) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] [] S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk]
    rfl
  have parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
      (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg 0 o (BitstringEncoding.delimit s ++ rest) a S)) =
        some (cfg 1 (some false) rest (s.reverse ++ a) S) := by
    induction s generalizing a o with
    | nil => exact rIn_single (step_parse_false o rest a S)
    | cons c s ih =>
      have h1 := rIn_single (step_parse_true o c (BitstringEncoding.delimit s ++ rest) a S)
      have h2 := ih (c :: a) (some c)
      have := rIn_trans h1 h2
      simpa [BitstringEncoding.delimit, 𝒣, 𝒤, 𝒹] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [𝒹] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState, 𝒜 S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [𝓔, 𝓀, 𝓌, 𝒶]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [𝒪, 𝒧] at this
      simpa [𝒣, 𝒤, 𝒹] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, 𝒜 (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [𝒞 h, dif_neg h]
  have haltList_lift (s : List (tm.Γ tm.k₁)) : liftCfg (haltList tm s) = haltList N s := by
    simp only [liftCfg, haltList, N]
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · by_cases h : k = tm.k₁
      · subst h
        simp only [mk]
      · simp only [mk, dif_neg h]
        split
        · rename_i heq
          exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ tm.K) = Sum.inr tm.k₁)) h
        · rfl
  have run_M {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
      (h : TM2OutputsInTime tm s (some out) T) :
      ∃ n ≤ T, (flip bind N.step)^[n] (some (liftCfg (initList tm s))) =
        some (haltList N out) := by
    obtain ⟨⟨n, hn⟩, hle⟩ := h
    refine ⟨n, hle, ?_⟩
    have := iterate_lift n (some (initList tm s))
    change (flip bind N.step)^[n] (𝓒 liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (𝓒 liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := 𝒠 + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact 𝒼 _
  have hrun : ∃ n ≤ (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length,
      (flip bind N.step)^[n] (some (initList N (BitstringEncoding.delimit s ++ t))) =
        some (haltList N (𝒡 M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))) := by
    rw [initList_N]
    have h1 := parse_run s t [] none (fun _ => [])
    have h2 := erase_run t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M (M.outputsFun p.1)
    have hcfg : (𝒡 e.symm (s.reverse ++ [])).reverse ++ [] = 𝒡 e.invFun s := by
      simp [𝓄, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (𝒠 + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [𝒨, 𝒦, 𝒵]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (𝒡 M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((𝒠 + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end OMA.R_ComplexityTheory_P_eq_BPP_R1


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [𝒞 h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [𝒞 h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  𝓰.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases 𝓎 h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm := 𝓭 (f := fun l => stmtPushes (tm.m l)) (𝓪 l)
    exact 𝓓 this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [𝒝]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [𝓼, id, 𝓍] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [𝒝] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [𝓶]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- The output of a run is at most the input plus `maxPushes` per step. -/
lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := 𝓅 _ hle
  omega


/- ### The composed machine -/

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one Bool buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered bit. -/
abbrev compσ := M1.σ × M2.σ × Option Bool

/-- `M1`'s statements, with `halt` replaced by a jump to the copy phase. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- `M2`'s statements. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

/-- The composed machine. -/
def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

/-- Stacks of the composed machine from stacks of the parts and the buffer. -/
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (v : List (M1.Γ k)) :
    𝒜 (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (𝒜 S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒞 (by simpa using h)]
      simp [mkStk, 𝒞 h]
  · rw [𝒞 (by simp)]; rfl
  · rw [𝒞 (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    𝒜 (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (𝒜 S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒞 (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒞 (by simpa using h)]
      simp [mkStk, 𝒞 h]
  · rw [𝒞 (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    𝒜 (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒞 (by simp)]; rfl
  · rw [𝒞 (by simp)]; rfl
  · cases u; simp [mkStk]

/-- Configurations of `M1` inside the composed machine; a halted `M1` sits at the copy phase. -/
def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

/-- Configurations of `M2` inside the composed machine. -/
def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M1.initialState, c.var, none),
    mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S)) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
    (mkStk M1 M2 S (fun _ => []) [])) = _
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) = (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
      (mkStk M1 M2 (fun _ => []) S [])) = _
    rw [stepAux_lift2]
    rfl

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases 𝓎 h
    rfl
  | succ n ih =>
    intro c d h
    rw [𝒝] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : 𝓦 (𝓒 (liftCfg2 M1 M2)) (flip bind M2.step)
      (flip bind (compTM M1 M2 e1 e2).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M2.step c).map (liftCfg2 M1 M2) = (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)
      rw [step_lift2]
  exact ((hs.iterate_right n) o).symm

end CompLemmas


section CompCopy

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (𝒜 S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [𝒭, 𝒱, 𝓁, 𝒴, cond_true, 𝒿]
  rw [show mkStk M1 M2 (𝒜 S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
    mkStk_update_buf]
  rfl

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [𝒺, 𝒻, 𝓐, 𝒸, cond_false]
  rw [← h, 𝒶]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (𝒜 S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [𝒭, 𝒱, 𝒴, cond_true, 𝒿]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool), S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 false o S1 S2 a)) =
        some (copyCfg M1 M2 true none (𝒜 S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : 𝒜 S1 M1.k₁ [] = S1 := by rw [← h, 𝒶]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (𝒜 S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 2
    · exact 𝒧 _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, 𝒜 S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [𝓔, 𝓀, 𝓌, 𝒶]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (𝒜 S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒧, 𝒪]
    simp

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M1.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

lemma initList_eq_update (s : List (M2.Γ M2.k₀)) :
    (⟨some M2.main, M2.initialState, 𝒜 (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [𝒞 h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    𝒜 (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [𝒞 h]; simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M2.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

end CompCopy


/-- Composition of polynomial-time machines whose intermediate alphabet is `Bool`. -/
theorem tm2_comp {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Bool := h1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := h2.inputAlphabet.symm
  let c := maxPushes M1
  let N := compTM M1 M2 e1 e2
  let P : Polynomial ℕ := 𝒠 + 𝒰 c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := 𝒡 h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := 𝒡 h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := 𝒡 h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := 𝒡 h2.outputAlphabet.invFun (ec (g (f a))) with hout2
  have hr1 : TM2OutputsInTime M1 s1 (some out) (h1.time.eval L) := h1.outputsFun a
  have hlen := output_length_le M1 hr1
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := hr1
  have hr2 : TM2OutputsInTime M2 s2 (some out2) (h2.time.eval (eb (f a)).length) :=
    h2.outputsFun (f a)
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := hr2
  have A : ∃ n ≤ n1, (flip bind N.step)^[n] (some (initList N s1)) =
      some (copyCfg M1 M2 false none (haltList M1 out).stk (fun _ => []) []) := by
    refine ⟨n1, le_rfl, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [𝒷, 𝓄, 𝒳, 𝓖, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (𝓒 (liftCfg2 M1 M2)) hn2).trans
      (congrArg some (haltList_comp M1 M2 e1 e2 out2)))
  have hall := rIn_trans (rIn_trans (rIn_trans A B) C) D
  have hs1L : s1.length = L := by simp [hs1, hL]
  have houtL : out.length = (eb (f a)).length := by simp [hout]
  have hlen' : out.length ≤ L + c * h1.time.eval L := by
    have := hlen; rw [hs1L] at this; exact this
  have hPL : P.eval L = L + c * h1.time.eval L := by
    simp [P]
  have h2b : h2.time.eval (eb (f a)).length ≤ h2.time.eval (L + c * h1.time.eval L) := by
    apply eval_mono; rw [← houtL]; exact hlen'
  have hTL : T.eval L = h1.time.eval L + 2 * (L + c * h1.time.eval L) + 3 +
      h2.time.eval (L + c * h1.time.eval L) := by
    simp only [T, 𝒨, 𝒬, 𝒵, 𝓊, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [𝓂, 𝒥, 𝓑, 𝓇,
      Nat.add_zero]
    have hle1' : n1 ≤ h1.time.eval L := hle1
    have hle2' : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M1⟩ := hf
  obtain ⟨M2⟩ := hg
  exact tm2_comp M1 M2


/- ### Running a machine on the second component -/

section PMR

variable (M : FinTM2)

/-- Stacks: input, stash, buffer (all Bool), then `M`'s. -/
abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type := Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

/-- `M`'s statements, with `halt` replaced by a jump to phase 3. -/
def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

/-- Phases: 0 parse the first block into the stash, 1 move the rest to the buffer, 2 buffer to
`M`'s input, 3 push the block terminator, 4 stash onto the output. -/
def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl j => if j = 0 then i else if j = 1 then st else b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    𝒜 (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (𝒜 S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [𝒞 (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [𝒞 (by simpa using h)]
      simp [pmrStk, 𝒞 h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒜 (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒜]
  · rw [𝒞 (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒜 (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒜]
  · rw [𝒞 (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒜 (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒜]
  · rw [𝒞 (by simp)]; rfl

end PMR


section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) = liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      some (liftCfgP M st (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) = _
  rw [stepAux_liftP]


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases 𝓎 h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒝] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      exact ih _ _ h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (𝒜 S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (𝒜 S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (𝒜 S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒧]
  rfl

end PMRLemmas


section PMRRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
        some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil => intro st o; exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (step0_true M ei eo o x (delimit A ++ rest) st b S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    simp

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 1 o B st b S)) = some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil => intro b o; exact rIn_single (step1_nil M ei eo o st b S)
  | cons x B ih =>
    intro b o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step1_cons M ei eo o x B st b S)) (ih (x :: b) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState, 𝒜 S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [𝓔, 𝓀, 𝓌, 𝒶]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (𝒜 S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒧, 𝒪]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒜 S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [𝓀, List.flatMap_nil, 𝓌, 𝒶]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (𝒜 S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒧, 𝒪]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒜 S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM]
  · by_cases h : k = M.k₁
    · subst h; simp [pmrStk, pmrTM]; rfl
    · simp [pmrStk, pmrTM, h, hS k h]

end PMRRuns

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [delimit, ih]

theorem isPolyTime_prodMap_right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  classical
  obtain ⟨H⟩ := hg
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let T : Polynomial ℕ := 3 * 𝒠 + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact 𝒼 _
  set sB : List (M.Γ M.k₀) := 𝒡 H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) := 𝒡 H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : 𝒜 (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒜 (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, 𝓄]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (𝒜 (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (𝒜 (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [𝒧, 𝒪] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) = 𝒡 H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = 𝒡 H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, List.map_flatMap]
    rfl
  rw [hout] at hall
  have hn : ((BitstringEncoding.toEncoding (α := α × β)).encode p).length =
      2 * A.length + 1 + B.length := by
    rw [henc]; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + ((B.reverse ++ []).length + 1) +
      H.time.eval B.length + 1 + ((A.reverse ++ []).length + 1) ≤
      T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length := by
    rw [hn]
    have hTm := eval_mono H.time (show B.length ≤ 2 * A.length + 1 + B.length by omega)
    simp only [T, 𝒨, 𝒬, 𝒦, 𝒵, 𝓂, 𝒥, 𝓇]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (𝒡 H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2))))
        (T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


/- ### Counted iteration -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

/-- 0: parse the value into the stash (reversed). -/
def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

/-- 1: consume one unary tick (three bits), or finish. -/
def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <| .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

/-- 2: load the stash into `M`'s input, then run `M`. -/
def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

/-- 3: unload `M`'s output into the stash (reversed), then the next tick. -/
def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

/-- 4: move the stash to the output stack. -/
def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) = liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      some (liftCfgI M i (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) = _
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases 𝓎 h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒝] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      exact ih _ _ h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (true :: b :: false :: rest) st [] S) =
      some (cfgI M 2 (some false) rest st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) = some (cfgI M 4 none [] st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (𝒜 S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (t : List (M.Γ M.k₁)) (h : S M.k₁ = x :: t) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (𝒜 S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [𝒺, 𝒻, 𝓐, 𝒸, cond_false]
  rw [← h, 𝒶]
  rfl

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1]
  rfl

end IT


section ITRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
        some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil => intro st o; exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (it0_true M ei eo o x (delimit A ++ rest) st [] S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState, 𝒜 S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [𝓔, 𝓀, 𝓌, 𝒶]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (𝒜 S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒧, 𝒪]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (𝒜 S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : 𝒜 S M.k₁ [] = S := by rw [← h, 𝒶]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (𝒜 S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact 𝒧 _ _ _

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 4 o [] st out S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil => intro o out; exact rIn_single (it4_nil M ei eo o out S)
  | cons x st ih =>
    intro o out
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it4_cons M ei eo o x st out S))
      (ih (some x) (x :: out))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

end ITRuns

/-- The encoding of a unary counter. -/
lemma bitEncode_list_bool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

theorem isPolyTime_iterate {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (𝒡 H.inputAlphabet.invFun (bitEncode a))
      (some (𝒡 H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (bitEncode a).length + c * u.length ≤ Lb →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [𝓇, Nat.mul_zero, 𝓳, 𝓴, 𝒥] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [𝓶]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : 𝒜 (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒜 (fun _ => []) M.k₀ (𝒡 H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, 𝓄]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (𝒡 H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (𝒡 H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (𝒡 H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((𝒡 H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, 𝓖]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← 𝒝] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := 𝒥
      have e2 : (𝒡 H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := 𝓑 _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := 𝓵 _ _
      rw [𝒢, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact 𝒠 + 1 + 𝒠 * (2 * (𝒰 (1 + c) * 𝒠) + 3 +
      H.time.comp (𝒰 (1 + c) * 𝒠)) + 𝒰 (1 + c) * 𝒠 + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact 𝒼 _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [𝒢]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := 𝓅 _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [𝒷] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (𝒠 + 1 + 𝒠 * (2 * (𝒰 (1 + c) * 𝒠) + 3 +
          H.time.comp (𝒰 (1 + c) * 𝒠)) + 𝒰 (1 + c) * 𝒠 + 2).eval n := by
      simp only [𝒨, 𝒬, 𝒦, 𝒽, 𝒵, 𝓋, 𝓊]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) := 𝓧 _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (𝒡 (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((𝒠 + 1 + 𝒠 * (2 * (𝒰 (1 + c) * 𝒠) + 3 +
            H.time.comp (𝒰 (1 + c) * 𝒠)) + 𝒰 (1 + c) * 𝒠 + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [𝓁]
        congr 2
        exact (𝒼 _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_const (b : β) : IsPolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := bitEncode b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : 𝒜 (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [𝒣, 𝒤]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝒭, 𝒱, 𝒴, 𝓮]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝒺, 𝒻, 𝒸, Bool.cond_false]
    have hupd : 𝒜 (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, 𝒳, 𝒷, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [𝒹] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒠 + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change 𝒡 id s = s; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change 𝒡 id target = target; simp
  have hb : s.length + 1 ≤
      (𝒠 + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (𝒠 + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_snd : IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝒭, 𝒱, 𝓡, beq_self_eq_true, 𝓮]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝒭, 𝒱, 𝓡]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, 𝒹] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒠
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change 𝒡 id (delimit s ++ t) = _
    simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change 𝒡 id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (𝒠 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, 𝒦]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_dup : IsPolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      𝒜 (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒜 (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒜 (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (c :: rest) s1 s2) =
        some (cfg (some 0) rest (c :: s1) (c :: s2)) := by
    show some (TM2.stepAux (prog 0) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, upd2, cfg]; rfl
  have step0_nil (s1 s2 : List Bool) :
      N.step (cfg (some 0) [] s1 s2) = some (cfg (some 1) [] s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 2) s0 s1 (c :: s2)) =
        some (cfg (some 2) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step2_nil (s0 s1 : List Bool) :
      N.step (cfg (some 2) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    induction a generalizing s1 s2 with
    | nil => exact rIn_single (step0_nil s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_cons c a s1 s2)) (ih (c :: s1) (c :: s2))
      simpa [𝒣, 𝒤, 𝒹] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒣, 𝒤, 𝒹] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, 𝒣, 𝒤, 𝒹] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * 𝒠 + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change 𝒡 id a = a; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change 𝒡 id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [𝒷, 𝒳, 𝒥] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * 𝒠 + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * 𝒠 + 3 : Polynomial ℕ).eval a.length
    simp only [𝒨, 𝒬, 𝒵, 𝒦]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_swap` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_swap : IsPolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      𝒜 (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒜 (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒜 (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1 s2) = some (cfg (some 1) rest s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 : List Bool) :
      N.step (cfg (some 1) [] s1 s2) = some (cfg (some 2) [] s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2) = some (cfg (some 2) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 s2 : List Bool) :
      N.step (cfg (some 2) s0 [] s2) = some (cfg (some 3) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2)) =
        some (cfg (some 3) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step3_nil (s0 s1 : List Bool) :
      N.step (cfg (some 3) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, 𝒣, 𝒤, 𝒹] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [𝒣, 𝒤, 𝒹] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒣, 𝒤, 𝒹] using h
  have run3 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step3_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h1 := rIn_single (step3_cons (delimit u ++ a) [] c r)
      have h2 := ih (c :: u)
      have h := rIn_trans h1 h2
      simpa [delimit, 𝒣, 𝒤, 𝒹] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒠 + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change 𝒡 id (delimit a ++ b) = _; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change 𝒡 id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [𝒷, 𝒳, 𝒥] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * 𝒠 + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [𝒨, 𝒬, 𝒵, 𝒦]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_select` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_select :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 5) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ _ => none) <|
        .pop 0 (fun _ o => o) <|
        .pop 0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    else if q = 3 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    else
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      𝒜 (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒜 (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest : List Bool) :
      N.step (cfg (some 0) (true :: true :: false :: rest) []) =
        some (cfg (some 1) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: true :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_false (rest : List Bool) :
      N.step (cfg (some 0) (true :: false :: false :: rest) []) =
        some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: false :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_true (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (true :: c :: rest) s1) = some (cfg (some 1) rest (c :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (true :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_false (rest s1 : List Bool) :
      N.step (cfg (some 1) (false :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 1) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 2) (c :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 2) none (mk (c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_nil (s1 : List Bool) :
      N.step (cfg (some 2) [] s1) = some (cfg (some 3) [] s1) := by
    show some (TM2.stepAux (prog 2) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step3_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 3) s0 (c :: s1)) = some (cfg (some 3) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 3) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_nil (s0 : List Bool) :
      N.step (cfg (some 3) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some 4) (true :: c :: rest) []) = some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (true :: c :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step4_false (rest : List Bool) :
      N.step (cfg (some 4) (false :: rest) []) = some (cfg none rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have run1 (s rest s1 : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (delimit s ++ rest) s1)) =
        some (cfg (some 2) rest (s.reverse ++ s1)) := by
    induction s generalizing s1 with
    | nil => exact rIn_single (step1_false rest s1)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step1_true c (delimit s ++ rest) s1)) (ih (c :: s1))
      simpa [delimit, 𝒣, 𝒤, 𝒹] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [𝒹] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [𝒣, 𝒤, 𝒹] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, 𝒹] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒠
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change 𝒡 id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : 𝒡 (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change 𝒡 id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [𝒷, 𝒳, 𝒥] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (𝒠 : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, 𝒦]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : 𝒡 (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change 𝒡 id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (𝒠 : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, 𝒦]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) :=
  OMA.R_ComplexityTheory_P_eq_BPP_R1.comp_fst (γ := β) id isPolyTime_id

theorem isPolyTime_comp' {f : α → β} {g : β → γ} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp hf hg

theorem isPolyTime_prodMap_left {f : α → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (f p.1, p.2)) := by
  have h := isPolyTime_comp' (isPolyTime_swap (α := β) (β := γ))
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := β) hf) (isPolyTime_swap (α := α) (β := β)))
  exact h

theorem isPolyTime_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  have h := isPolyTime_comp' (isPolyTime_prodMap_left (β := γ) hf)
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := α) hg) (isPolyTime_dup (α := α)))
  exact h

theorem isPolyTime_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp' (isPolyTime_select (β := β)) (isPolyTime_pair hc (isPolyTime_pair hf hg))


end OMA.PolyTimeLib

namespace BoundedWitness
open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime Bool.not := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]


end BoundedWitness

namespace PnpBitLists

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

private abbrev Stacks := Fin 2
private abbrev Label := Fin 3
private abbrev Register := Option Bool
private abbrev Statement := TM2.Stmt (fun _ : Stacks => Bool) Label Register

private def program (label : Label) : Statement :=
  if label = 0 then
    -- A first-component bit has the form true,true,true,b,true,false.
    .pop 0 (fun _ bit => bit) <|
      .branch (· == some true)
        (.pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
        (.load (fun _ => none) <| .goto (fun _ => 1))
  else if label = 1 then
    -- A second-component bit has the form true,b,false.
    .pop 0 (fun _ bit => bit) <|
      .branch 𝓠
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch 𝓠
        (.push 0 (fun _ => false) <| .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 2))
        (.load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Stacks
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Label
  main := 0
  σ := Register
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Stacks → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_input (input buffer next : List Bool) :
    𝒜 (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    𝒜 (stackLists input buffer) 1 next = stackLists input next := by
  funext k
  fin_cases k <;> rfl

private def config (label : Option Label) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩

private theorem step_first (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 0) (true :: true :: true :: b :: true :: false :: rest) buffer) =
      some (config (some 0) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none
    (stackLists (true :: true :: true :: b :: true :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_separator (rest buffer : List Bool) :
    machine.step (config (some 0) (false :: rest) buffer) = some (config (some 1) rest buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (false :: rest) buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_second (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 1) (true :: b :: false :: rest) buffer) =
      some (config (some 1) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 1) none (stackLists (true :: b :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_second_done (buffer : List Bool) :
    machine.step (config (some 1) [] buffer) = some (config (some 2) [] buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists [] buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_return (b : Bool) (output buffer : List Bool) :
    machine.step (config (some 2) output (b :: buffer)) =
      some (config (some 2) (true :: b :: false :: output) buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists output (b :: buffer))) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_halt (output : List Bool) :
    machine.step (config (some 2) output []) = some (config none output []) := by
  change some (TM2.stepAux (program 2) none (stackLists output [])) = _
  simp [program, TM2.stepAux, stackLists, update_buffer, config]; rfl

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

private theorem encode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]

private theorem encode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]; omega

private theorem run_first (xs rest buffer : List Bool) :
    ∃ n ≤ xs.length + 1, (flip bind machine.step)^[n]
      (some (config (some 0) (delimit (bitEncode xs) ++ rest) buffer)) =
        some (config (some 1) rest (xs.reverse ++ buffer)) := by
  induction xs generalizing buffer with
  | nil => exact rIn_single (step_separator rest buffer)
  | cons b xs ih =>
    have next := step_first b (delimit (bitEncode xs) ++ rest) buffer
    have run := rIn_trans (rIn_single next) (ih (b :: buffer))
    simp only [𝒣, 𝒤, 𝓣]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [𝒣, 𝒤, 𝓣]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [𝒣, encode_append, encode_cons, 𝒤]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒠 + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [𝒷] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (𝒡 id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (𝒡 id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [𝒼, 𝒼, init_eq, halt_eq]
    dsimp only [n]
    simpa only [𝓨, 𝒳, 𝒷] using path
  · change n ≤ (𝒠 + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [𝓂, 𝒥] at hn
    simp [encode_length]
    omega


end PnpBitLists


namespace WitnessMachinePrimitives

open ComplexityTheory BitstringEncoding Turing StateTransition Function

/-- A Boolean followed by a bit list has the same encoding as their cons. -/
theorem isPolyTime_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let machine := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := machine.outputsFun }⟩

private def block (expand : Bool) (bit : Bool) : List Bool :=
  if expand then [false, bit, true] else [bit]

private def pushEncoded (read : Option Bool → Bool)
    (next : TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)) :
    TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .push true (fun _ => false) (.push true read (.push true (fun _ => true) next))

private abbrev blockMachine (expand : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch 𝓠
        (.pop false (fun _ bit => bit) <|
          .pop false (fun old _ => old) <|
            if expand then
              pushEncoded (fun _ => true) <|
                pushEncoded (fun bit => bit.getD false) <|
                  pushEncoded (fun _ => false) (.goto fun _ => ())
            else
              pushEncoded (fun bit => bit.getD false) (.goto fun _ => ()))
        .halt

private def blockCfg (expand : Bool) (label : Option Unit) (bit : Option Bool)
    (input output : List Bool) : (blockMachine expand).Cfg :=
  ⟨label, bit, fun stack => if stack then output else input⟩

private theorem blockCfg_ext (expand : Bool) {left right : (blockMachine expand).Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem blockStep (expand bit : Bool) (rest output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output) =
      some (blockCfg expand (some ()) (some bit) (bitEncode rest)
        (bitEncode (block expand bit) ++ output)) := by
  cases expand <;> apply congrArg some <;> apply blockCfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem blockStop (expand : Bool) (output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state [] output) =
      some (blockCfg expand none none [] output) := by
  apply congrArg some
  apply blockCfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem bitEncode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ ys) =
      (true :: x :: false :: bitEncode tail) ++ bitEncode ys
    rw [ih]
    rfl

private theorem blockRun (expand : Bool) (input output : List Bool) (state : Option Bool) :
    (flip bind (blockMachine expand).step)^[input.length + 1]
        (some (blockCfg expand (some ()) state (bitEncode input) output)) =
      some (blockCfg expand none none [] (bitEncode (input.reverse.flatMap (block expand)) ++ output)) := by
  induction input generalizing output state with
  | nil => exact blockStop expand output state
  | cons bit rest ih =>
    rw [𝒢, iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, 𝒣, List.flatMap_append, List.flatMap_singleton,
      bitEncode_append, 𝒤]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒠 + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (𝒡 id (bitEncode input))
    (some (𝒡 id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [𝒼]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList (blockMachine expand) (bitEncode input) =
        blockCfg expand (some ()) none (bitEncode input) [] := by
      unfold initList blockCfg
      congr 1
      funext stack
      cases stack <;> rfl
    have hHalt (output : List Bool) : haltList (blockMachine expand) output =
        blockCfg expand none none [] output := rfl
    change (flip bind (blockMachine expand).step)^[input.length + 1]
      (some (initList (blockMachine expand) (bitEncode input))) =
      some (haltList (blockMachine expand) (bitEncode (input.reverse.flatMap (block expand))))
    rw [hInit, hHalt]
    simpa only [𝒷] using blockRun expand input [] none
  · change input.length + 1 ≤ (𝒠 + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [𝒨, 𝒦, 𝓋]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [𝒢, ih]
        omega
    rw [hSize]
    omega

/-- Reversing an ordinary bit list is polynomial-time under the canonical encoding. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have h (xs : List Bool) : xs.flatMap (block false) = xs := by
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [block, ih]
  simpa only [h] using isPolyTime_block false


end WitnessMachinePrimitives

namespace CounterMachine
open ComplexityTheory BitstringEncoding Turing StateTransition

private abbrev tailMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt))

private theorem tail_step (input : List Bool) :
    tailMachine.step (initList tailMachine (bitEncode input)) =
      some (haltList tailMachine (bitEncode input.tail)) := by
  cases input with
  | nil => rfl
  | cons b rest => rfl

/-- Drop a tagged bit from a canonically encoded list in one transition. -/
theorem isPolyTime_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (𝒡 id (bitEncode input))
    (some (𝒡 id (bitEncode input.tail))) _
  simp only [𝒼, 𝓋]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩


end CounterMachine


namespace OMA.R1BoundedIteration

open ComplexityTheory BitstringEncoding Turing Function
open OMA.PolyTimeLib
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

theorem isPolyTime_iterate_bounded {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (bound : Polynomial ℕ) (sizes : ∀ p : α × List Bool, ∀ i ≤ p.2.length,
      (bitEncode (s^[i] p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (𝒡 H.inputAlphabet.invFun (bitEncode a))
      (some (𝒡 H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (∀ i ≤ u.length, (bitEncode (s^[i] a)).length ≤ Lb) →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have size := hL 0 (by simp)
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [𝓇, 𝓳, 𝓴, 𝒥, 𝒩] at hn size ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hsa : ∀ i ≤ u.length, (bitEncode (s^[i] (s a))).length ≤ Lb := by
        intro i hi
        simpa only [𝒝] using hL (i+1) (by simpa using hi)
      have ha' : (bitEncode a).length ≤ Lb := by
        simpa only [𝒩] using hL 0 (𝓹 _)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by
        simpa only [𝒩] using hsa 0 (𝓹 _)
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : 𝒜 (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒜 (fun _ => []) M.k₀ (𝒡 H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, 𝓄]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (𝒡 H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (𝒡 H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (𝒡 H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((𝒡 H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, 𝓖]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← 𝒝] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := 𝒥
      have e2 : (𝒡 H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := 𝓑 _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := 𝓵 _ _
      rw [𝒢, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact 𝒠 + 1 + 𝒠 * (2 * bound + 3 +
      H.time.comp bound) +
      bound + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact 𝒼 _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [𝒢]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := bound.eval n with hLb
    have hL : ∀ i ≤ p.2.length, (bitEncode (s^[i] p.1)).length ≤ Lb := sizes p
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [𝒷] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (𝒠 + 1 + 𝒠 * (2 * bound + 3 +
          H.time.comp bound) +
          bound + 2).eval n := by
      simp only [𝒨, 𝒬, 𝒦, 𝒵, 𝓋, 𝓊]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) := 𝓧 _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (𝒡 (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((𝒠 + 1 + 𝒠 * (2 * bound + 3 +
            H.time.comp bound) +
            bound + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [𝓁]
        congr 2
        exact (𝒼 _).symm)
    exact key _ hin

end OMA.R1BoundedIteration



namespace RSADecComp
open Turing Turing.TM2.Stmt Computability StateTransition

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using 𝓘 with
  | add p q ihp ihq =>
    simp only [𝒨]
    exact 𝓯 ihp ihq
  | monomial n c =>
    simp only [𝓙]
    exact 𝓅 c (𝓩 h n)

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [𝒝]; exact ih

private lemma evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : Nonempty (EvalsToInTime f a b m)) (hle : m ≤ m') :
    Nonempty (EvalsToInTime f a b m') :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hle⟩

private lemma evals_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) :=
  hrest.map fun e =>
    ⟨⟨e.steps + 1, by
      rw [𝒝, show flip bind f (some a) = some b from hstep]
      exact e.evals_in_steps⟩, Nat.add_le_add_right e.steps_le_m 1⟩

private lemma evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

private lemma evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : Nonempty (EvalsToInTime f a (some b) m₁)) (h₂ : Nonempty (EvalsToInTime f b c m₂)) :
    Nonempty (EvalsToInTime f a c (m₁ + m₂)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact evals_mono ⟨EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂⟩ (by omega)

lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hg.tm.K := hg.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hg.tm.Λ := hg.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  letI : Fintype hg.tm.σ := hg.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (𝒜 S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [𝒪, 𝒢] at h; omega
      · simp only [𝒞 hk] at h; omega
    | peek k' fn q ih =>
      intro v S k
      exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (𝒜 S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [𝒪, List.length_tail] at h; omega
      · simp only [𝒞 hk] at h; exact h
    | load fn q ih =>
      intro v S k
      exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (𝓓 (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (𝓓 (le_max_left _ _) _)
    | goto fn =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := 𝓰.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [𝒩, 𝓍] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [𝒝] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP := 𝓭 (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (𝓪 l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := 𝒠 + 𝒰 maxP * hf.time
  have hout_len : ∀ a : α, (eb (f a)).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (𝒡 hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (𝒡 hf.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length := 𝓅 _ h.steps_le_m
    simp only [outPoly, 𝒨, 𝒦, 𝒬, 𝒽]
    omega
  let comb : (Unit → List βΓ) → (∀ k, List (hg.tm.Γ k)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K,
        List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun Su S₂ S₁ k => match k with
      | Sum.inl (Sum.inl u) => Su u
      | Sum.inl (Sum.inr k₂) => S₂ k₂
      | Sum.inr k₁ => S₁ k₁
  have hcomb_u : ∀ Su S₂ S₁, comb Su S₂ S₁ (Sum.inl (Sum.inl ())) = Su () := fun _ _ _ => rfl
  have hcomb_1 : ∀ Su S₂ S₁ (k₁ : hf.tm.K), comb Su S₂ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ _ => rfl
  have hupd_u : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (v : List βΓ),
      @𝒜 ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inl ())) v =
        comb (fun _ => v) S₂ S₁ := by
    intro d Su S₂ S₁ v; funext k
    rcases k with (u | k₂) | k₁
    · cases u; rw [@𝒪 _ _ d]
    · rw [@𝒞 _ _ d _ _ (by simp)]
    · rw [@𝒞 _ _ d _ _ (by simp)]
  have hupd_2 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₂ : hg.tm.K) (v : List (hg.tm.Γ k₂)),
      @𝒜 ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v =
        comb Su (𝒜 S₂ k₂ v) S₁ := by
    intro d Su S₂ S₁ k₂ v; funext k
    rcases k with (u | k₂') | k₁
    · cases u; rw [@𝒞 _ _ d _ _ (by simp)]
    · by_cases h : k₂' = k₂
      · subst h
        have hl : @𝒜 _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂')) v (Sum.inl (Sum.inr k₂')) = v :=
          @𝒪 _ _ d (Sum.inl (Sum.inr k₂')) v (comb Su S₂ S₁)
        rw [hl]; exact (𝒪 k₂' v S₂).symm
      · have hl : @𝒜 _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v (Sum.inl (Sum.inr k₂')) =
            comb Su S₂ S₁ (Sum.inl (Sum.inr k₂')) :=
          @𝒞 _ _ d (Sum.inl (Sum.inr k₂')) (Sum.inl (Sum.inr k₂)) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (𝒞 h v S₂).symm
    · rw [@𝒞 _ _ d _ _ (by simp)]
  have hupd_1 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @𝒜 ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inr k₁) v =
        comb Su S₂ (𝒜 S₁ k₁ v) := by
    intro d Su S₂ S₁ k₁ v; funext k
    rcases k with (u | k₂) | k₁'
    · cases u; rw [@𝒞 _ _ d _ _ (by simp)]
    · rw [@𝒞 _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @𝒜 _ _ d (comb Su S₂ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @𝒪 _ _ d (Sum.inr k₁') v (comb Su S₂ S₁)
        rw [hl]; exact (𝒪 k₁' v S₁).symm
      · have hl : @𝒜 _ _ d (comb Su S₂ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb Su S₂ S₁ (Sum.inr k₁') :=
          @𝒞 _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (𝒞 h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inl (fn s.2)))
      (goto (fun _ => Sum.inr (Sum.inl false)))
  let lift2 : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inl (Sum.inr k)) (fun s => fn s.1.2) r)
      (fun k fn _ r => peek (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun k fn _ r => pop (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun fn _ r => load (fun s => ((s.1.1, fn s.1.2), s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.1.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (Sum.inr (fn s.1.2))))
      (load (fun s => ((none, s.1.2), s.2)) halt)
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option βΓ × hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift1 q) (vc, v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inl).getD (Sum.inr (Sum.inl false))), (vc, res.var), comb Su S₂ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]; exact ih vc v₁ Su S₂ _
    | peek k fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁ (S₁ k).head?) Su S₂ S₁
    | pop k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]
      exact ih vc (fn v₁ (S₁ k).head?) Su S₂ _
    | load fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁) Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ vc v₁ Su S₂ S₁
      · exact ih₁ vc v₁ Su S₂ S₁
    | goto fn => intro vc v₁ Su S₂ S₁; rfl
    | halt => intro vc v₁ Su S₂ S₁; rfl
  have hstep2 : ∀ (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift2 q) ((b, v₂), v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₂ S₂
        ⟨res.l.map (fun l => Sum.inr (Sum.inr l)),
         ((if res.l.isSome then b else none, res.var), v₁),
         comb Su res.stk S₁⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]; exact ih b v₂ v₁ Su _ S₁
    | peek k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂ (S₂ k).head?) v₁ Su S₂ S₁
    | pop k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]
      exact ih b (fn v₂ (S₂ k).head?) v₁ Su _ S₁
    | load fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂) v₁ Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]
      cases fn v₂
      · exact ih₂ b v₂ v₁ Su S₂ S₁
      · exact ih₁ b v₂ v₁ Su S₂ S₁
    | goto fn => intro b v₂ v₁ Su S₂ S₁; rfl
    | halt => intro b v₂ v₁ Su S₂ S₁; rfl
  let prog : (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ)
    | Sum.inl l₁ => lift1 (hf.tm.m l₁)
    | Sum.inr (Sum.inl false) =>
      pop (Sum.inr hf.tm.k₁) (fun s o => ((o.map hf.outputAlphabet, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inl ())) (fun s => s.1.1.getD default) <| goto (fun _ => Sum.inr (Sum.inl false)))
          (goto (fun _ => Sum.inr (Sum.inl true)))
    | Sum.inr (Sum.inl true) =>
      pop (Sum.inl (Sum.inl ())) (fun s o => ((o, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inr hg.tm.k₀)) (fun s => hg.inputAlphabet.invFun (s.1.1.getD default)) <|
            goto (fun _ => Sum.inr (Sum.inl true)))
          (goto (fun _ => Sum.inr (Sum.inr hg.tm.main)))
    | Sum.inr (Sum.inr l₂) => lift2 (hg.tm.m l₂)
  have hrun1 : ∀ (steps : ℕ) (vc : Option βΓ × hg.tm.σ) Su S₂ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (vc, v_end), comb Su S₂ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc Su S₂ l v v_end S S_end heq; simp only [𝒩] at heq; cases heq
    | succ k ih =>
      intro vc Su S₂ l v v_end S S_end heq
      rw [𝒝] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (vc, v) (comb Su S₂ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [𝒩, 𝓍] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (𝒝 (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [𝓁, 𝒿]
          exact ih vc Su S₂ l1 v' v_end S' S_end heq
  have hrun2 : ∀ (steps : ℕ) (b : Option βΓ) (v₁ : hf.tm.σ) Su S₁ (l : hg.tm.Λ) (v v_end : hg.tm.σ)
      (S S_end : ∀ k, List (hg.tm.Γ k)),
      (flip bind hg.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
        some ⟨none, ((none, v_end), v₁), comb Su S_end S₁⟩ := by
    intro steps
    induction steps with
    | zero => intro b v₁ Su S₁ l v v_end S S_end heq; simp only [𝒩] at heq; cases heq
    | succ k ih =>
      intro b v₁ Su S₁ l v v_end S S_end heq
      rw [𝒝] at heq ⊢
      have hsub : flip bind hg.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hg.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
          some (TM2.stepAux (lift2 (hg.tm.m l)) ((b, v), v₁) (comb Su S S₁)) := rfl
      rw [hhost, hstep2]
      cases hres : TM2.stepAux (hg.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [𝒩, 𝓍] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (𝒝 (flip bind hg.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hg.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l2 =>
          simp only [𝓁, 𝒴, ↓reduceIte]
          exact ih b v₁ Su S₁ l2 v' v_end S' S_end heq
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  let s2 : ∀ (l : List (hg.tm.Γ hg.tm.k₀)) (k : hg.tm.K), List (hg.tm.Γ k) :=
    fun l k => if h : k = hg.tm.k₀ then h ▸ l else []
  have hrev : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (acc : List βΓ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁), comb (fun _ => acc) (fun _ => []) (s1 xs)⟩
        (some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
          comb (fun _ => (xs.map hf.outputAlphabet).reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
            comb (fun _ => acc) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [𝒺, 𝒻, 𝓐, 𝒸, cond_false]
        rw [hupd_1 _]
        have hs1_eq : 𝒜 (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [𝒜]
          · rw [𝒞 hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inr (Sum.inl false)), ((some (hf.outputAlphabet x), v₂), v₁),
            comb (fun _ => hf.outputAlphabet x :: acc) (fun _ => []) (s1 xs)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [𝒭, 𝒱, 𝓁, 𝒴, cond_true, 𝒿]
        rw [hupd_1 _, hupd_u _]
        have hs1_eq : 𝒜 (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [𝒜, s1]
          · rw [𝒞 hk]; simp [s1, hk]
        rw [hs1_eq]
      have hrest := ih (hf.outputAlphabet x :: acc) (some (hf.outputAlphabet x)) v₂ v₁
      have hcat : (xs.map hf.outputAlphabet).reverse ++ hf.outputAlphabet x :: acc =
          ((x :: xs).map hf.outputAlphabet).reverse ++ acc := by
        simp [𝒣, 𝒤]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (ys : List βΓ) (acc : List (hg.tm.Γ hg.tm.k₀)) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁), comb (fun _ => ys) (s2 acc) (fun _ => [])⟩
        (some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
          comb (fun _ => []) (s2 ((ys.map hg.inputAlphabet.invFun).reverse ++ acc)) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => []) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
            comb (fun _ => []) (s2 acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, 𝒺, 𝒻, 𝒸, cond_false]
        rw [hupd_u _]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => y :: ys) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((some y, v₂), v₁),
            comb (fun _ => ys) (s2 (hg.inputAlphabet.invFun y :: acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, 𝒭, 𝒱, 𝒴, cond_true, 𝒿]
        rw [hupd_u _, hupd_2 _]
        have hs2a : s2 acc hg.tm.k₀ = acc := by simp [s2]
        have hs2_eq : 𝒜 (s2 acc) hg.tm.k₀ (hg.inputAlphabet.invFun y :: s2 acc hg.tm.k₀) =
            s2 (hg.inputAlphabet.invFun y :: acc) := by
          rw [hs2a]
          funext k
          by_cases hk : k = hg.tm.k₀
          · subst hk; simp [𝒜, s2]
          · rw [𝒞 hk]; simp [s2, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inr (Sum.inl true))) ((some y, v₂), v₁)
          (comb (fun _ => ys) S (fun _ => [])))) hs2_eq
      have hrest := ih (hg.inputAlphabet.invFun y :: acc) (some y) v₂ v₁
      have hcat : (ys.map hg.inputAlphabet.invFun).reverse ++ hg.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hg.inputAlphabet.invFun).reverse ++ acc := by
        simp [𝒣, 𝒤]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    hf.time + 𝒰 2 * outPoly + 𝒰 2 + hg.time.comp outPoly
  let tmC : FinTM2 := {
    K := (Unit ⊕ hg.tm.K) ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr hf.tm.k₀
    k₁ := Sum.inl (Sum.inr hg.tm.k₁)
    Γ := fun k => match k with
      | Sum.inl (Sum.inl _) => βΓ
      | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ
    main := Sum.inl hf.tm.main
    ΛFin := inferInstance
    σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
    initialState := ((none, hg.tm.initialState), hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := hf.tm.Γk₀Fin
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := Tpoly
    outputsFun := fun a => Classical.choice (by
      have h1 := hf.outputsFun a
      have h2 := hg.outputsFun (f a)
      have hev1 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (𝒡 hf.inputAlphabet.invFun (ea a))).stk⟩
          (some ⟨some (Sum.inr (Sum.inl false)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (haltList hf.tm (𝒡 hf.outputAlphabet.invFun (eb (f a)))).stk⟩)
          (hf.time.eval (ea a).length)) :=
        ⟨⟨⟨h1.steps, hrun1 h1.steps (none, hg.tm.initialState) (fun _ => []) (fun _ => [])
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩⟩
      have hstk_halt1 : (haltList hf.tm (𝒡 hf.outputAlphabet.invFun (eb (f a)))).stk =
          s1 (𝒡 hf.outputAlphabet.invFun (eb (f a))) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt1] at hev1
      have hrev1 := hrev (𝒡 hf.outputAlphabet.invFun (eb (f a))) [] none hg.tm.initialState hf.tm.initialState
      have hmap1 : (𝒡 hf.outputAlphabet.invFun (eb (f a))).map hf.outputAlphabet = eb (f a) := by
        simp [𝓖]
      rw [hmap1, 𝒷, 𝓑] at hrev1
      have hcopy1 := hcopy (eb (f a)).reverse [] none hg.tm.initialState hf.tm.initialState
      have hmap2 : ((eb (f a)).reverse.map hg.inputAlphabet.invFun).reverse = 𝒡 hg.inputAlphabet.invFun (eb (f a)) := by
        rw [← 𝓄, 𝒳]
      rw [hmap2, 𝒷, 𝒥] at hcopy1
      have hs2_nil : s2 [] = fun _ => [] := by
        funext k; simp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs2_nil] at hcopy1
      have hstk_init2 : s2 (𝒡 hg.inputAlphabet.invFun (eb (f a))) =
          (initList hg.tm (𝒡 hg.inputAlphabet.invFun (eb (f a)))).stk := by
        funext k; unfold initList; dsimp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init2] at hcopy1
      have hev2 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (initList hg.tm (𝒡 hg.inputAlphabet.invFun (eb (f a)))).stk (fun _ => [])⟩
          (some ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (haltList hg.tm (𝒡 hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩)
          (hg.time.eval (eb (f a)).length)) :=
        ⟨⟨⟨h2.steps, hrun2 h2.steps none hf.tm.initialState (fun _ => []) (fun _ => [])
          hg.tm.main hg.tm.initialState hg.tm.initialState _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩⟩
      have hcomb_init :
          initList tmC (𝒡 hf.inputAlphabet.invFun (ea a)) =
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (𝒡 hf.inputAlphabet.invFun (ea a))).stk⟩ := by
        unfold initList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₁ = hf.tm.k₀
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inr.injEq, ↓reduceDIte]
      have hcomb_halt :
          haltList tmC (𝒡 hg.outputAlphabet.invFun (ec (g (f a)))) =
          ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => [])
              (haltList hg.tm (𝒡 hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₂ = hg.tm.k₁
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inl.injEq, Sum.inr.injEq, ↓reduceDIte]
        · rfl
      have hchain := evals_trans (evals_trans (evals_trans hev1 hrev1) hcopy1) hev2
      have hlen_le := hout_len a
      have hg_le : hg.time.eval (eb (f a)).length ≤ (hg.time.comp outPoly).eval (ea a).length := by
        rw [𝓊]
        exact poly_eval_mono hg.time hlen_le
      have htime : hf.time.eval (ea a).length + ((eb (f a)).length + 1) + ((eb (f a)).length + 1) +
          hg.time.eval (eb (f a)).length ≤ Tpoly.eval (ea a).length := by
        simp only [Tpoly, 𝒨, 𝒬, 𝒽]
        omega
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (𝒡 hf.inputAlphabet.invFun (ea a)))
        (some (haltList tmC (𝒡 hg.outputAlphabet.invFun (ec (g (f a))))))
        (Tpoly.eval (ea a).length))
      rw [hcomb_init, hcomb_halt]
      exact hres)
  }

end RSADecComp


namespace RSADecAdapters

open ComplexityTheory BitstringEncoding Turing StateTransition

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [𝓃, e₁, e₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private def stk2 (s0 s1 : List Bool) : Fin 2 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1

private lemma stk2_upd0 (s0 s1 s0' : List Bool) :
    𝒜 (stk2 s0 s1) 0 s0' = stk2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma stk2_upd1 (s0 s1 s1' : List Bool) :
    𝒜 (stk2 s0 s1) 1 s1' = stk2 s0 s1' := by
  funext k; fin_cases k <;> rfl

/- ### 1. `isPolyTime_isEmpty` -/

private abbrev isEmptyTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 1 (fun _ => false) (.goto fun _ => 1))
          (.push 1 (fun _ => true) (.load (fun _ => none) .halt)))
    | ⟨1, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.goto fun _ => 1)
          (.load (fun _ => none) .halt))

private lemma isEmpty_drain (xs out : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind isEmptyTM.step)^[n] (some ⟨some 1, v, stk2 xs out⟩) =
        some (haltList isEmptyTM out) := by
  induction xs generalizing v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change isEmptyTM.step ⟨some 1, v, stk2 [] out⟩ = some (haltList isEmptyTM out)
    simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, 𝒺, 𝒻, 𝒸, cond_false, stk2_upd0]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons x rest ih =>
    have h1 : isEmptyTM.step ⟨some 1, v, stk2 (x :: rest) out⟩ =
        some ⟨some 1, some x, stk2 rest out⟩ := by
      simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, 𝒭, 𝒱, 𝒴, cond_true, stk2_upd0]; rfl
    have h2 := ih (some x)
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem isPolyTime_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  refine ⟨{
    tm := isEmptyTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒠 + 2
    outputsFun := fun l => Classical.choice (by
      change Nonempty (EvalsToInTime isEmptyTM.step
        (initList isEmptyTM (𝒡 id (bitEncode l)))
        (some (haltList isEmptyTM (𝒡 id (bitEncode l.isEmpty))))
        ((𝒠 + 2).eval (bitEncode l).length))
      simp only [𝒼, 𝒨, 𝒦, 𝒵]
      have hinit : initList isEmptyTM (bitEncode l) = ⟨some 0, none, stk2 (bitEncode l) []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      cases l with
      | nil =>
        have hstep : isEmptyTM.step ⟨some 0, none, stk2 [] []⟩ =
            some (haltList isEmptyTM [true]) := by
          simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, 𝒺, 𝒻, 𝒸, cond_false, stk2_upd0, stk2_upd1]
          congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        exact ⟨⟨⟨1, hstep⟩, by simp⟩⟩
      | cons b rest =>
        have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
        rw [hbit]
        have h1 : isEmptyTM.step ⟨some 0, none, stk2 (true :: b :: false :: bitEncode rest) []⟩ =
            some ⟨some 1, some true, stk2 (b :: false :: bitEncode rest) [false]⟩ := by
          simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, 𝒭, 𝒱, 𝒴, cond_true, stk2_upd0, stk2_upd1]; rfl
        have h2 := isEmpty_drain (b :: false :: bitEncode rest) [false] (some true)
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (true :: b :: false :: bitEncode rest).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp; omega)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 2. `isPolyTime_headD` -/

private abbrev headDTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.push 1 (fun o => o.getD false) (.goto fun _ => 1)))
    | ⟨1, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.goto fun _ => 1)
          (.load (fun _ => none) .halt))

private lemma headD_drain (xs out : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind headDTM.step)^[n] (some ⟨some 1, v, stk2 xs out⟩) =
        some (haltList headDTM out) := by
  induction xs generalizing v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change headDTM.step ⟨some 1, v, stk2 [] out⟩ = some (haltList headDTM out)
    simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, 𝒺, 𝒻, 𝒸, cond_false, stk2_upd0]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons x rest ih =>
    have h1 : headDTM.step ⟨some 1, v, stk2 (x :: rest) out⟩ =
        some ⟨some 1, some x, stk2 rest out⟩ := by
      simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, 𝒭, 𝒱, 𝒴, cond_true, stk2_upd0]; rfl
    have h2 := ih (some x)
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem isPolyTime_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  refine ⟨{
    tm := headDTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒠 + 2
    outputsFun := fun l => Classical.choice (by
      change Nonempty (EvalsToInTime headDTM.step
        (initList headDTM (𝒡 id (bitEncode l)))
        (some (haltList headDTM (𝒡 id (bitEncode (l.headD false)))))
        ((𝒠 + 2).eval (bitEncode l).length))
      simp only [𝒼, 𝒨, 𝒦, 𝒵]
      have hinit : initList headDTM (bitEncode l) = ⟨some 0, none, stk2 (bitEncode l) []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      cases l with
      | nil =>
        have h1 : headDTM.step ⟨some 0, none, stk2 [] []⟩ =
            some ⟨some 1, none, stk2 [] [false]⟩ := by
          simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, 𝒺, 𝒻, Option.getD_none, stk2_upd0, stk2_upd1]; rfl
        have h2 := headD_drain [] [false] none
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (bitEncode ([] : List Bool)).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩
      | cons b rest =>
        have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
        rw [hbit]
        have h1 : headDTM.step ⟨some 0, none, stk2 (true :: b :: false :: bitEncode rest) []⟩ =
            some ⟨some 1, some b, stk2 (false :: bitEncode rest) [b]⟩ := by
          simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, 𝒭, 𝒱, 𝒿, stk2_upd0, stk2_upd1]; rfl
        have h2 := headD_drain (false :: bitEncode rest) [b] (some b)
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (true :: b :: false :: bitEncode rest).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp; omega)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 3. `bitEncodeToId : TM2ComputableInPolyTime bitEncode id id` -/

private def stk3b (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private lemma stk3b_upd0 (s0 s1 s2 s0' : List Bool) :
    𝒜 (stk3b s0 s1 s2) 0 s0' = stk3b s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma stk3b_upd1 (s0 s1 s2 s1' : List Bool) :
    𝒜 (stk3b s0 s1 s2) 1 s1' = stk3b s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma stk3b_upd2 (s0 s1 s2 s2' : List Bool) :
    𝒜 (stk3b s0 s1 s2) 2 s2' = stk3b s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private abbrev decodeIdTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.pop 0 (fun _ o => o)
            (.pop 0 (fun o _ => o)
              (.push 1 (fun o => o.getD false) (.goto fun _ => 0))))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | ⟨1, _⟩ =>
      .pop 1 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 2 (fun o => o.getD false) (.goto fun _ => 1))
          (.load (fun _ => none) .halt))

private lemma decodeId_phase0 (xs acc : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind decodeIdTM.step)^[n] (some ⟨some 0, v, stk3b (bitEncode xs) acc []⟩) =
        some ⟨some 1, none, stk3b [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change decodeIdTM.step ⟨some 0, v, stk3b [] acc []⟩ = some ⟨some 1, none, stk3b [] acc []⟩
    simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, 𝒺, 𝒻, 𝒸, cond_false, stk3b_upd0]; rfl
  | cons b rest ih =>
    have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
    rw [hbit]
    have h1 : decodeIdTM.step ⟨some 0, v, stk3b (true :: b :: false :: bitEncode rest) acc []⟩ =
        some ⟨some 0, some b, stk3b (bitEncode rest) (b :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, 𝒭, 𝒱, 𝒴, cond_true, 𝒿, stk3b_upd0, stk3b_upd1]; rfl
    have h2 := ih (b :: acc) (some b)
    rw [show rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma decodeId_phase1 (xs acc : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind decodeIdTM.step)^[n] (some ⟨some 1, v, stk3b [] xs acc⟩) =
        some (haltList decodeIdTM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change decodeIdTM.step ⟨some 1, v, stk3b [] [] acc⟩ = some (haltList decodeIdTM acc)
    simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, 𝒺, 𝒻, 𝒸, cond_false, stk3b_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons b rest ih =>
    have h1 : decodeIdTM.step ⟨some 1, v, stk3b [] (b :: rest) acc⟩ =
        some ⟨some 1, some b, stk3b [] rest (b :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, 𝒭, 𝒱, 𝒴, cond_true, 𝒿, stk3b_upd1, stk3b_upd2]; rfl
    have h2 := ih (b :: acc) (some b)
    rw [show rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma bitEncode_list_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [𝒢, ih]; omega

theorem bitEncodeToId_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) id id) := by
  refine ⟨{
    tm := decodeIdTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒠 + 2
    outputsFun := fun xs => Classical.choice (by
      change Nonempty (EvalsToInTime decodeIdTM.step
        (initList decodeIdTM (𝒡 id (bitEncode xs)))
        (some (haltList decodeIdTM (𝒡 id xs)))
        ((𝒠 + 2).eval (bitEncode xs).length))
      simp only [𝒼, 𝒨, 𝒦, 𝒵]
      have hinit : initList decodeIdTM (bitEncode xs) = ⟨some 0, none, stk3b (bitEncode xs) [] []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := decodeId_phase0 xs [] none
      have h1 := decodeId_phase1 xs.reverse [] none
      simp only [𝒷, 𝒳, 𝒥] at h0 h1
      have hle : (xs.length + 1) + (xs.length + 1) ≤ (bitEncode xs).length + 2 := by
        rw [bitEncode_list_len xs]; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := (bitEncode xs).length + 2)
        (rIn_trans h0 h1) hle
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 4. `encDecToBitEncode : TM2ComputableInPolyTime encDec bitEncode id` -/

private def encDec (q : List Bool × List Bool × List Bool × List Bool) : List (Option Bool) :=
  q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++
    q.2.2.1.map some ++ [none] ++ q.2.2.2.map some

private abbrev encGamma : Fin 3 → Type
  | ⟨0, _⟩ => Option Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool

private def stkEnc (s0 : List (Option Bool)) (s1 s2 : List Bool) : (k : Fin 3) → List (encGamma k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private lemma stkEnc_upd0 (s0 s0' : List (Option Bool)) (s1 s2 : List Bool) :
    𝒜 (stkEnc s0 s1 s2) 0 s0' = stkEnc s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma stkEnc_upd1 (s0 : List (Option Bool)) (s1 s1' s2 : List Bool) :
    𝒜 (stkEnc s0 s1 s2) 1 s1' = stkEnc s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma stkEnc_upd2 (s0 : List (Option Bool)) (s1 s2 s2' : List Bool) :
    𝒜 (stkEnc s0 s1 s2) 2 s2' = stkEnc s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private def readFieldStmt (cur next : Fin 5) :
    TM2.Stmt encGamma (Fin 5) (Option (Option Bool)) :=
  .pop 0 (fun _ o => o)
    (.branch (fun v => match v with | some (some _) => true | _ => false)
      (.push 1 (fun _ => true)
        (.push 1 (fun _ => true)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (some b) => b | _ => false)
              (.push 1 (fun _ => true)
                (.push 1 (fun _ => false) (.goto fun _ => cur)))))))
      (.push 1 (fun _ => false) (.goto fun _ => next)))

private abbrev encDecTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := encGamma
  Λ := Fin 5
  main := 0
  σ := Option (Option Bool)
  initialState := none
  m
    | ⟨0, _⟩ => readFieldStmt 0 1
    | ⟨1, _⟩ => readFieldStmt 1 2
    | ⟨2, _⟩ => readFieldStmt 2 3
    | ⟨3, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => match v with | some (some _) => true | _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (some b) => b | _ => false)
              (.push 1 (fun _ => false) (.goto fun _ => 3))))
          (.load (fun _ => none) (.goto fun _ => 4)))
    | ⟨4, _⟩ =>
      .pop 1 (fun _ o => o.map some)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => match v with | some (some b) => b | _ => false) (.goto fun _ => 4))
          (.load (fun _ => none) .halt))

private lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma encDec_readField (cur next : Fin 5) (hcur : encDecTM.m cur = readFieldStmt cur next)
    (xs : List Bool) (rest : List (Option Bool)) (acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n]
        (some ⟨some cur, v, stkEnc (xs.map some ++ [none] ++ rest) acc []⟩) =
        some ⟨some next, some none, stkEnc rest ((delimit (bitEncode xs)).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some cur, v, stkEnc (none :: rest) acc []⟩ =
      some ⟨some next, some none, stkEnc rest (false :: acc) []⟩
    change some (TM2.stepAux (encDecTM.m cur) v (stkEnc (none :: rest) acc [])) = _
    rw [hcur]
    simp only [readFieldStmt, TM2.stepAux, stkEnc, 𝒭, 𝒱, cond_false, stkEnc_upd0, stkEnc_upd1]; rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some cur, v, stkEnc (some b :: (t.map some ++ [none] ++ rest)) acc []⟩ =
        some ⟨some cur, some (some b),
          stkEnc (t.map some ++ [none] ++ rest) (false :: true :: b :: true :: true :: true :: acc) []⟩ := by
      change some (TM2.stepAux (encDecTM.m cur) v (stkEnc (some b :: (t.map some ++ [none] ++ rest)) acc [])) = _
      rw [hcur]
      simp only [readFieldStmt, TM2.stepAux, stkEnc, 𝒭, 𝒱, cond_true, stkEnc_upd0, stkEnc_upd1]; rfl
    have h2 := ih (false :: true :: b :: true :: true :: true :: acc) (some (some b))
    have hcat : (delimit (bitEncode t)).reverse ++ false :: true :: b :: true :: true :: true :: acc =
        (delimit (bitEncode (b :: t))).reverse ++ acc := by
      rw [delimit_bitEncode_cons]
      simp [𝒣, 𝒤]
    rw [hcat] at h2
    have hres := rIn_mono (m' := (b :: t).length + 1) (rIn_trans (rIn_single h1) h2) (by simp; omega)
    exact hres

private lemma encDec_readLast (xs : List Bool) (acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n] (some ⟨some 3, v, stkEnc (xs.map some) acc []⟩) =
        some ⟨some 4, none, stkEnc [] ((bitEncode xs).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some 3, v, stkEnc [] acc []⟩ = some ⟨some 4, none, stkEnc [] acc []⟩
    simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, 𝒺, 𝒻, cond_false, stkEnc_upd0]; rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some 3, v, stkEnc (some b :: t.map some) acc []⟩ =
        some ⟨some 3, some (some b), stkEnc (t.map some) (false :: b :: true :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, 𝒭, 𝒱, cond_true, stkEnc_upd0, stkEnc_upd1]; rfl
    have h2 := ih (false :: b :: true :: acc) (some (some b))
    have hcat : (bitEncode t).reverse ++ false :: b :: true :: acc =
        (bitEncode (b :: t)).reverse ++ acc := by
      change (bitEncode t).reverse ++ false :: b :: true :: acc =
        (true :: b :: false :: bitEncode t).reverse ++ acc
      simp [𝒣, 𝒤]
    rw [hcat] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma encDec_revOut (xs acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n] (some ⟨some 4, v, stkEnc [] xs acc⟩) =
        some (haltList encDecTM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some 4, v, stkEnc [] [] acc⟩ = some (haltList encDecTM acc)
    simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, 𝒺, 𝒻, 𝓐, 𝒸, cond_false, stkEnc_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some 4, v, stkEnc [] (b :: t) acc⟩ =
        some ⟨some 4, some (some b), stkEnc [] t (b :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, 𝒭, 𝒱, 𝓁, 𝒴, cond_true, stkEnc_upd1, stkEnc_upd2]; rfl
    have h2 := ih (b :: acc) (some (some b))
    rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem encDecToBitEncode_poly :
    Nonempty (TM2ComputableInPolyTime encDec
      (bitEncode : List Bool × List Bool × List Bool × List Bool → List Bool) id) := by
  refine ⟨{
    tm := encDecTM
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := 𝒰 7 * 𝒠 + 𝒰 8
    outputsFun := fun q => Classical.choice (by
      rcases q with ⟨q1, q2, q3, q4⟩
      change Nonempty (EvalsToInTime encDecTM.step
        (initList encDecTM (𝒡 id (encDec (q1, q2, q3, q4))))
        (some (haltList encDecTM (𝒡 id (bitEncode (q1, q2, q3, q4)))))
        ((𝒰 7 * 𝒠 + 𝒰 8).eval (encDec (q1, q2, q3, q4)).length))
      simp only [𝒼, 𝒨, 𝒬, 𝒽, 𝒦]
      have hAssoc : encDec (q1, q2, q3, q4) =
          q1.map some ++ [none] ++ (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) := by
        simp [encDec, 𝒤]
      have hinit : initList encDecTM (encDec (q1, q2, q3, q4)) =
          ⟨some 0, none, stkEnc (q1.map some ++ [none] ++ (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some))) [] []⟩ := by
        rw [← hAssoc]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := encDec_readField 0 1 rfl q1 (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) [] none
      have h1 := encDec_readField 1 2 rfl q2 (q3.map some ++ [none] ++ q4.map some)
        ((delimit (bitEncode q1)).reverse ++ []) (some none)
      have h2 := encDec_readField 2 3 rfl q3 (q4.map some)
        ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])) (some none)
      have h3 := encDec_readLast q4
        ((delimit (bitEncode q3)).reverse ++ ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])))
        (some none)
      have hBe : bitEncode (q1, q2, q3, q4) =
          delimit (bitEncode q1) ++ delimit (bitEncode q2) ++ delimit (bitEncode q3) ++ bitEncode q4 := by
        change delimit (bitEncode q1) ++ (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode q4)) = _
        simp [𝒤]
      have hRevEq : (bitEncode q4).reverse ++
          ((delimit (bitEncode q3)).reverse ++ ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ []))) =
          (bitEncode (q1, q2, q3, q4)).reverse := by
        rw [hBe]
        simp [𝓨, 𝒤]
      rw [hRevEq] at h3
      have h4 := encDec_revOut (bitEncode (q1, q2, q3, q4)).reverse [] none
      simp only [𝒳, 𝒷, 𝒥] at h4
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4
      have hblen : ∀ xs : List Bool, (bitEncode xs).length = 3 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons b t ih =>
          change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
          simp only [𝒢, ih]; omega
      have hBeLen : (bitEncode (q1, q2, q3, q4)).length =
          6 * q1.length + 1 + (6 * q2.length + 1) + (6 * q3.length + 1) + 3 * q4.length := by
        rw [hBe]
        simp only [𝓂, length_delimit, hblen]; omega
      have hEncLen : (encDec (q1, q2, q3, q4)).length =
          q1.length + q2.length + q3.length + q4.length + 3 := by
        simp [encDec]; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := 7 * (encDec (q1, q2, q3, q4)).length + 8)
        hchain (by rw [hBeLen, hEncLen]; omega)
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

end RSADecAdapters


namespace RSADecArith

open Computability

/- ## Pure LSB-first binary arithmetic on `List Bool` -/

def val : List Bool → ℕ := 𝓺 (fun b acc => 2 * acc + cond b 1 0) 0

@[simp] lemma val_nil : val [] = 0 := rfl
@[simp] lemma val_cons (b : Bool) (l : List Bool) :
    val (b :: l) = 2 * val l + cond b 1 0 := rfl

lemma val_append (l₁ l₂ : List Bool) :
    val (l₁ ++ l₂) = val l₁ + 2 ^ l₁.length * val l₂ := by
  induction l₁ with
  | nil => simp
  | cons b t ih =>
    simp only [List.cons_append, val_cons, ih, 𝒢, pow_succ]
    ring

lemma val_lt_two_pow (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp only [val_cons, cond_false, cond_true, 𝒢, pow_succ] <;> omega

lemma val_encodePosNum (n : PosNum) : val (encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change 2 * val (encodePosNum n) + 0 = _
    rw [ih, PosNum.cast_bit0]; omega
  | bit1 n ih =>
    change 2 * val (encodePosNum n) + 1 = _
    rw [ih, PosNum.cast_bit1]; omega

lemma val_encodeNat (n : ℕ) : val (encodeNat n) = n := by
  unfold encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have h0 : n = 0 := by simpa using hcast.symm
    subst h0; rfl
  | pos p =>
    simp only [encodeNum]
    rw [val_encodePosNum]
    rw [hn] at hcast
    simpa using hcast

/-- Canonical LSB-first representation: either empty or ends with `true`. -/
def Canonical (l : List Bool) : Prop :=
  l = [] ∨ l.getLastD false = true

private lemma getLastD_cons_ne {a : Bool} {l : List Bool} (h : l ≠ []) :
    (a :: l).getLastD false = l.getLastD false := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

lemma canonical_encodePosNum (p : PosNum) : (encodePosNum p).getLastD false = true := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    change (false :: encodePosNum p).getLastD false = true
    have hne : encodePosNum p ≠ [] := by
      cases p <;> simp [encodePosNum]
    rw [getLastD_cons_ne hne]
    exact ih
  | bit1 p ih =>
    change (true :: encodePosNum p).getLastD false = true
    have hne : encodePosNum p ≠ [] := by
      cases p <;> simp [encodePosNum]
    rw [getLastD_cons_ne hne]
    exact ih

lemma canonical_encodeNat (n : ℕ) : Canonical (encodeNat n) := by
  unfold encodeNat
  cases (n : Num) with
  | zero => left; rfl
  | pos p => right; exact canonical_encodePosNum p

lemma canonical_cons_inv {b : Bool} {l : List Bool} (h : Canonical (b :: l)) : Canonical l := by
  rcases h with h | h
  · cases h
  · cases l with
    | nil => left; rfl
    | cons c t =>
      right
      simpa using h

lemma canonical_nil_of_val_zero {l : List Bool} (hc : Canonical l) (hz : val l = 0) : l = [] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true => simp [val_cons] at hz
    | false =>
      simp only [val_cons, cond_false, add_zero] at hz
      have ht0 : val t = 0 := by omega
      have ht : t = [] := ih (canonical_cons_inv hc) ht0
      subst ht
      rcases hc with h | h <;> simp at h

lemma canonical_unique {l₁ l₂ : List Bool} (h₁ : Canonical l₁) (h₂ : Canonical l₂)
    (hv : val l₁ = val l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact (canonical_nil_of_val_zero h₂ hv.symm).symm
  | cons b₁ t₁ ih =>
    cases l₂ with
    | nil =>
      exact canonical_nil_of_val_zero h₁ hv
    | cons b₂ t₂ =>
      simp only [val_cons] at hv
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
      subst hb
      have ht : val t₁ = val t₂ := by
        cases b₁ <;> simp at hv <;> omega
      rw [ih (canonical_cons_inv h₁) (canonical_cons_inv h₂) ht]

lemma eq_encodeNat_of_canonical {l : List Bool} (hc : Canonical l) : l = encodeNat (val l) :=
  canonical_unique hc (canonical_encodeNat _) (val_encodeNat _).symm

lemma two_pow_pred_le_val_of_canonical {l : List Bool} (hc : Canonical l) (hne : l ≠ []) :
    2 ^ (l.length - 1) ≤ val l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b t ih =>
    cases t with
    | nil =>
      rcases hc with h | h
      · cases h
      · simp at h; subst h; simp
    | cons c r =>
      have htne : c :: r ≠ [] := List.cons_ne_nil _ _
      have ht := ih (canonical_cons_inv hc) htne
      simp only [val_cons, 𝒢, Nat.add_sub_cancel, pow_succ'] at ht ⊢
      cases b <;> simp <;> omega

lemma encodeNat_length_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  by_cases hne : encodeNat n = []
  · simp [hne]
  · have hge := two_pow_pred_le_val_of_canonical (canonical_encodeNat n) hne
    rw [val_encodeNat] at hge
    have hlt : 2 ^ ((encodeNat n).length - 1) < 2 ^ k := lt_of_le_of_lt hge h
    have hexp : (encodeNat n).length - 1 < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hpos : 0 < (encodeNat n).length := List.length_pos_of_ne_nil hne
    omega

lemma encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h; have := val_encodeNat n; rw [h] at this; exact this.symm
  · rintro rfl; rfl

/- ### 1. `trim` -/

def dropFalseStep (l : List Bool) : List Bool :=
  if l.isEmpty then [] else if l.headD false then l else l.tail

def trim (l : List Bool) : List Bool :=
  (dropFalseStep^[l.length] l.reverse).reverse

lemma dropFalseStep_len_le (l : List Bool) : (dropFalseStep l).length ≤ l.length := by
  cases l with
  | nil => simp [dropFalseStep]
  | cons b t => cases b <;> simp [dropFalseStep]

lemma dropFalseStep_iter_len_le (k : ℕ) (l : List Bool) :
    (dropFalseStep^[k] l).length ≤ l.length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [𝒝]
    exact (ih _).trans (dropFalseStep_len_le l)

lemma trim_length_le (l : List Bool) : (trim l).length ≤ l.length := by
  unfold trim
  rw [𝒥]
  exact (dropFalseStep_iter_len_le _ _).trans (by simp)

lemma dropFalseStep_val_rev (l : List Bool) : val (dropFalseStep l).reverse = val l.reverse := by
  cases l with
  | nil => simp [dropFalseStep]
  | cons b t =>
    cases b with
    | true => simp [dropFalseStep]
    | false =>
      simp [dropFalseStep, 𝒣, val_append]

lemma dropFalseStep_iter_val_rev (k : ℕ) (l : List Bool) :
    val (dropFalseStep^[k] l).reverse = val l.reverse := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [𝒝, ih, dropFalseStep_val_rev]

lemma dropFalseStep_iter_head (k : ℕ) (l : List Bool) (hk : l.length ≤ k) :
    dropFalseStep^[k] l = [] ∨ (dropFalseStep^[k] l).headD false = true := by
  induction k generalizing l with
  | zero =>
    have : l = [] := 𝒲 (by omega)
    subst this; left; rfl
  | succ k ih =>
    cases l with
    | nil =>
      rw [𝒝]
      have : dropFalseStep [] = [] := rfl
      rw [this]
      exact ih [] (by simp)
    | cons b t =>
      cases b with
      | true =>
        have hfix : ∀ m, dropFalseStep^[m] (true :: t) = true :: t := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [𝒝]
            change dropFalseStep^[m] (true :: t) = _
            exact ihm
        right; rw [hfix]; rfl
      | false =>
        rw [𝒝]
        change dropFalseStep^[k] t = [] ∨ _
        exact ih t (by simp at hk; omega)

lemma canonical_trim (l : List Bool) : Canonical (trim l) := by
  unfold trim
  have h := dropFalseStep_iter_head l.length l.reverse (by simp)
  rcases h with h | h
  · left; simp [h]
  · right
    cases hEq : dropFalseStep^[l.length] l.reverse with
    | nil => rw [hEq] at h; simp at h
    | cons b t =>
      rw [hEq] at h
      simp only [List.headD_cons] at h
      subst h
      simp [𝒣]

lemma val_trim (l : List Bool) : val (trim l) = val l := by
  unfold trim
  rw [dropFalseStep_iter_val_rev, 𝒳]

lemma trim_eq_encodeNat (l : List Bool) : trim l = encodeNat (val l) := by
  rw [← val_trim l]
  exact eq_encodeNat_of_canonical (canonical_trim l)

/- ### 2. `leBits`, `ltBits`, `eqBits` -/

def leStep (s : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  (s.1.tail, s.2.1.tail,
    if s.1.headD false == s.2.1.headD false then s.2.2 else s.2.1.headD false)

def leBits (p : List Bool × List Bool) : Bool :=
  (leStep^[(p.1 ++ p.2).length] (p.1, p.2, true)).2.2

def ltBits (p : List Bool × List Bool) : Bool := !leBits (p.2, p.1)
def eqBits (p : List Bool × List Bool) : Bool := leBits p && leBits (p.2, p.1)

lemma leStep_iter_spec (k : ℕ) (a b : List Bool) (res : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (leStep^[k] (a, b, res)).2.2 = if val a = val b then res else decide (val a ≤ val b) := by
  induction k generalizing a b res with
  | zero =>
    have ha0 : a = [] := 𝒲 (by omega)
    have hb0 : b = [] := 𝒲 (by omega)
    subst ha0; subst hb0; simp
  | succ k ih =>
    rw [𝒝]
    dsimp only [leStep]
    have ha' : a.tail.length ≤ k := by cases a <;> simp at ha ⊢ <;> omega
    have hb' : b.tail.length ≤ k := by cases b <;> simp at hb ⊢ <;> omega
    rw [ih a.tail b.tail _ ha' hb']
    have hvalA : val a = 2 * val a.tail + cond (a.headD false) 1 0 := by
      cases a <;> simp
    have hvalB : val b = 2 * val b.tail + cond (b.headD false) 1 0 := by
      cases b <;> simp
    rw [hvalA, hvalB]
    cases a.headD false <;> cases b.headD false <;> by_cases h : val a.tail = val b.tail
    · simp [h]
    · simp only [cond_false, add_zero, beq_self_eq_true, ↓reduceIte, h]
      have hne : 2 * val a.tail ≠ 2 * val b.tail := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_false, cond_true, add_zero, beq_iff_eq, 𝒯, ↓reduceIte, h]
      have hne : 2 * val a.tail ≠ 2 * val b.tail + 1 := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_true, cond_false, add_zero, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, h]
      have hne : 2 * val a.tail + 1 ≠ 2 * val b.tail := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_true, beq_self_eq_true, ↓reduceIte, h]
      have hne : 2 * val a.tail + 1 ≠ 2 * val b.tail + 1 := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega

lemma leBits_eq (a b : List Bool) : leBits (a, b) = decide (val a ≤ val b) := by
  unfold leBits
  rw [leStep_iter_spec _ a b true (by simp) (by simp)]
  by_cases h : val a = val b <;> simp [h]

lemma ltBits_eq (a b : List Bool) : ltBits (a, b) = decide (val a < val b) := by
  unfold ltBits
  rw [leBits_eq]
  cases h : decide (val b ≤ val a) with
  | true =>
    have hle : val b ≤ val a := of_decide_eq_true h
    simp [show ¬(val a < val b) by omega]
  | false =>
    have hlt : ¬(val b ≤ val a) := of_decide_eq_false h
    simp [show val a < val b by omega]

lemma eqBits_eq (a b : List Bool) : eqBits (a, b) = decide (val a = val b) := by
  unfold eqBits
  rw [leBits_eq, leBits_eq]
  by_cases h : val a = val b
  · simp [h]
  · by_cases h1 : val a ≤ val b
    · have h2 : ¬(val b ≤ val a) := by omega
      simp [h, h1, h2]
    · simp [h, h1]

/- ### 3. `addBits` -/

def addStep (s : List Bool × List Bool × Bool × List Bool) :
    List Bool × List Bool × Bool × List Bool :=
  let ha := s.1.headD false
  let hb := s.2.1.headD false
  let c := s.2.2.1
  let sumBit := xor (xor ha hb) c
  let c' := (ha && hb) || (c && xor ha hb)
  (s.1.tail, s.2.1.tail, c', sumBit :: s.2.2.2)

def addBits (p : List Bool × List Bool) : List Bool :=
  trim (addStep^[(p.1 ++ p.2 ++ [true]).length] (p.1, p.2, false, [])).2.2.2.reverse

lemma fullAdder_eq (ha hb c : Bool) :
    cond ha 1 0 + cond hb 1 0 + cond c 1 0 =
      cond (xor (xor ha hb) c) 1 0 + 2 * cond ((ha && hb) || (c && xor ha hb)) 1 0 := by
  cases ha <;> cases hb <;> cases c <;> decide

lemma addStep_iter_spec (k : ℕ) (a b revAcc : List Bool) (c : Bool) :
    let fin := addStep^[k] (a, b, c, revAcc)
    fin.2.2.2.length = revAcc.length + k ∧
    fin.1 = a.drop k ∧
    fin.2.1 = b.drop k ∧
    (a.length < k ∧ b.length < k → fin.2.2.1 = false) ∧
    val fin.2.2.2.reverse + 2 ^ (revAcc.length + k) * (val fin.1 + val fin.2.1 + cond fin.2.2.1 1 0) =
      val revAcc.reverse + 2 ^ revAcc.length * (val a + val b + cond c 1 0) := by
  induction k generalizing a b revAcc c with
  | zero =>
    simp
  | succ k ih =>
    simp only [𝒝]
    dsimp only [addStep]
    set ha := a.headD false
    set hb := b.headD false
    set sb := xor (xor ha hb) c
    set c' := (ha && hb) || (c && xor ha hb)
    have hrec := ih a.tail b.tail (sb :: revAcc) c'
    dsimp only at hrec
    rcases hrec with ⟨hlen, hdropA, hdropB, hcFalse, hval⟩
    refine ⟨by simp [hlen]; omega, ?_, ?_, ?_, ?_⟩
    · rw [hdropA]; cases a <;> simp
    · rw [hdropB]; cases b <;> simp
    · intro ⟨hA, hB⟩
      by_cases hk0 : k = 0
      · subst hk0
        have ha0 : a = [] := 𝒲 (by omega)
        have hb0 : b = [] := 𝒲 (by omega)
        subst ha0; subst hb0
        simp [ha, hb, c']
      · apply hcFalse
        constructor <;> (cases a <;> cases b <;> simp at hA hB ⊢ <;> omega)
    · have hvalA : val a = 2 * val a.tail + cond ha 1 0 := by cases a <;> simp [ha]
      have hvalB : val b = 2 * val b.tail + cond hb 1 0 := by cases b <;> simp [hb]
      have hfa := fullAdder_eq ha hb c
      have hrev : val (sb :: revAcc).reverse = val revAcc.reverse + 2 ^ revAcc.length * cond sb 1 0 := by
        rw [𝒣, val_append, 𝒥]
        simp [val_cons, mul_comm]
      have hexp : revAcc.length + (k + 1) = (sb :: revAcc).length + k := by simp; omega
      rw [hexp, hval, hrev, hvalA, hvalB]
      simp only [𝒢, pow_succ]
      have hfa2 : 2 ^ revAcc.length * (cond ha 1 0 + cond hb 1 0 + cond c 1 0) =
          2 ^ revAcc.length * (cond sb 1 0 + 2 * cond c' 1 0) := congrArg (2 ^ revAcc.length * ·) hfa
      linarith

lemma addBits_eq (a b : List Bool) : addBits (a, b) = encodeNat (val a + val b) := by
  unfold addBits
  rw [trim_eq_encodeNat]
  congr 1
  have hspec := addStep_iter_spec (a ++ b ++ [true]).length a b [] false
  dsimp only at hspec
  rcases hspec with ⟨_, hdropA, hdropB, hcFalse, hval⟩
  have hlenA : a.length < (a ++ b ++ [true]).length := by
    simp only [𝓂, 𝓥]; omega
  have hlenB : b.length < (a ++ b ++ [true]).length := by
    simp only [𝓂, 𝓥]; omega
  have hA0 : a.drop (a ++ b ++ [true]).length = [] := 𝓢 (by omega)
  have hB0 : b.drop (a ++ b ++ [true]).length = [] := 𝓢 (by omega)
  have hC0 := hcFalse ⟨hlenA, hlenB⟩
  rw [hdropA, hA0, hdropB, hB0, hC0] at hval
  simpa using hval

/- ### 4. `subBits` -/

def subStep (s : List Bool × List Bool × Bool × List Bool) :
    List Bool × List Bool × Bool × List Bool :=
  let ha := s.1.headD false
  let hb := s.2.1.headD false
  let bw := s.2.2.1
  let d := xor (xor ha hb) bw
  let bw' := (!ha && (hb || bw)) || (hb && bw)
  (s.1.tail, s.2.1.tail, bw', d :: s.2.2.2)

def subBits (p : List Bool × List Bool) : List Bool :=
  if leBits p then []
  else trim (subStep^[p.1.length] (p.1, p.2, false, [])).2.2.2.reverse

lemma fullSub_eq (ha hb bw : Bool) :
    cond ha 1 0 + 2 * cond ((!ha && (hb || bw)) || (hb && bw)) 1 0 =
      cond (xor (xor ha hb) bw) 1 0 + cond hb 1 0 + cond bw 1 0 := by
  cases ha <;> cases hb <;> cases bw <;> decide

lemma subStep_iter_spec (k : ℕ) (a b revAcc : List Bool) (bw : Bool) :
    let fin := subStep^[k] (a, b, bw, revAcc)
    fin.2.2.2.length = revAcc.length + k ∧
    fin.1 = a.drop k ∧
    val revAcc.reverse + 2 ^ revAcc.length * val a +
        2 ^ (revAcc.length + k) * (val fin.2.1 + cond fin.2.2.1 1 0) =
      val fin.2.2.2.reverse + 2 ^ (revAcc.length + k) * val fin.1 +
        2 ^ revAcc.length * (val b + cond bw 1 0) := by
  induction k generalizing a b revAcc bw with
  | zero =>
    simp
  | succ k ih =>
    simp only [𝒝]
    dsimp only [subStep]
    set ha := a.headD false
    set hb := b.headD false
    set d := xor (xor ha hb) bw
    set bw' := (!ha && (hb || bw)) || (hb && bw)
    have hrec := ih a.tail b.tail (d :: revAcc) bw'
    dsimp only at hrec
    rcases hrec with ⟨hlen, hdropA, hval⟩
    refine ⟨by simp [hlen]; omega, ?_, ?_⟩
    · rw [hdropA]; cases a <;> simp
    · have hvalA : val a = 2 * val a.tail + cond ha 1 0 := by cases a <;> simp [ha]
      have hvalB : val b = 2 * val b.tail + cond hb 1 0 := by cases b <;> simp [hb]
      have hfs := fullSub_eq ha hb bw
      have hrev : val (d :: revAcc).reverse = val revAcc.reverse + 2 ^ revAcc.length * cond d 1 0 := by
        rw [𝒣, val_append, 𝒥]
        simp [val_cons, mul_comm]
      have hexp : revAcc.length + (k + 1) = (d :: revAcc).length + k := by simp; omega
      rw [hexp]
      rw [hrev] at hval
      simp only [𝒢, pow_succ] at hval ⊢
      rw [hvalA, hvalB]
      have hfs2 : 2 ^ revAcc.length * (cond ha 1 0 + 2 * cond bw' 1 0) =
          2 ^ revAcc.length * (cond d 1 0 + cond hb 1 0 + cond bw 1 0) :=
        congrArg (2 ^ revAcc.length * ·) hfs
      linarith

lemma subBits_eq (a b : List Bool) : subBits (a, b) = encodeNat (val a - val b) := by
  unfold subBits
  rw [leBits_eq]
  by_cases hle : val a ≤ val b
  · simp only [hle, decide_true, ↓reduceIte, Nat.sub_eq_zero_of_le hle]; rfl
  · simp only [hle, decide_false, 𝒯, ↓reduceIte]
    rw [trim_eq_encodeNat]
    congr 1
    have hspec := subStep_iter_spec a.length a b [] false
    dsimp only at hspec
    rcases hspec with ⟨hlen, hdropA, hval⟩
    rw [hdropA, List.drop_length] at hval
    simp only [𝓇, zero_add, val_nil, 𝓀, pow_zero, one_mul,
      cond_false, add_zero, mul_zero] at hval hlen
    have hlt := val_lt_two_pow (subStep^[a.length] (a, b, false, [])).2.2.2.reverse
    rw [𝒥, hlen] at hlt
    have hrem0 : val (subStep^[a.length] (a, b, false, [])).2.1 +
        cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0 = 0 := by
      by_contra hne
      have hge1 : 1 ≤ val (subStep^[a.length] (a, b, false, [])).2.1 +
          cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0 := by omega
      have hmul : 2 ^ a.length ≤ 2 ^ a.length * (val (subStep^[a.length] (a, b, false, [])).2.1 +
          cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hrem0, mul_zero, add_zero] at hval
    omega

/- ### 5. `mulBits` -/

def mulStep (s : List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool :=
  if s.1.isEmpty then s
  else
    let acc' := if s.1.headD false then addBits (s.2.2, s.2.1) else s.2.2
    (s.1.tail, false :: s.2.1, acc')

def mulBits (p : List Bool × List Bool) : List Bool :=
  trim (mulStep^[p.1.length] (p.1, p.2, [])).2.2

lemma mulStep_nil (b acc : List Bool) : mulStep ([], b, acc) = ([], b, acc) := rfl

lemma mulStep_cons (bit : Bool) (t b acc : List Bool) :
    mulStep (bit :: t, b, acc) = (t, false :: b, if bit then addBits (acc, b) else acc) := rfl

lemma mulStep_iter_spec (k : ℕ) (a b acc : List Bool) :
    let fin := mulStep^[k] (a, b, acc)
    (a.length ≤ k → fin.1 = []) ∧
    val fin.2.2 + val fin.1 * val fin.2.1 = val acc + val a * val b := by
  induction k generalizing a b acc with
  | zero =>
    refine ⟨fun h => 𝒲 (by simpa using h), by simp⟩
  | succ k ih =>
    simp only [𝒝]
    cases a with
    | nil =>
      rw [mulStep_nil]
      have hrec := ih [] b acc
      exact ⟨fun _ => hrec.1 (by simp), hrec.2⟩
    | cons bit t =>
      rw [mulStep_cons]
      have hrec := ih t (false :: b) (if bit then addBits (acc, b) else acc)
      refine ⟨fun h => hrec.1 (by simp at h; omega), ?_⟩
      rw [hrec.2]
      cases bit with
      | false =>
        simp only [𝒯, ↓reduceIte, val_cons, cond_false, add_zero]
        ring
      | true =>
        simp only [↓reduceIte, addBits_eq, val_encodeNat, val_cons, cond_true, cond_false, add_zero]
        ring

lemma mulBits_eq (a b : List Bool) : mulBits (a, b) = encodeNat (val a * val b) := by
  unfold mulBits
  rw [trim_eq_encodeNat]
  congr 1
  have hspec := mulStep_iter_spec a.length a b []
  dsimp only at hspec
  rw [hspec.1 le_rfl] at hspec
  simpa using hspec.2

lemma mulStep_lengths (k : ℕ) (a b acc : List Bool) :
    let fin := mulStep^[k] (a, b, acc)
    fin.1.length ≤ a.length ∧
    fin.2.1.length ≤ b.length + k ∧
    fin.2.2.length ≤ max acc.length (b.length + k) + k := by
  induction k generalizing a b acc with
  | zero => simp
  | succ k ih =>
    simp only [𝒝]
    cases a with
    | nil =>
      rw [mulStep_nil]
      have h := ih [] b acc
      exact ⟨h.1, by omega, by omega⟩
    | cons bit t =>
      rw [mulStep_cons]
      have h := ih t (false :: b) (if bit then addBits (acc, b) else acc)
      have haccLen : (if bit then addBits (acc, b) else acc).length ≤ max acc.length b.length + 1 := by
        cases bit with
        | false => simp; omega
        | true =>
          simp only [↓reduceIte, addBits_eq]
          have hlt : val acc + val b < 2 ^ (max acc.length b.length + 1) := by
            have h1 := val_lt_two_pow acc
            have h2 := val_lt_two_pow b
            have h1' : val acc < 2 ^ max acc.length b.length :=
              lt_of_lt_of_le h1 (𝒾 (by omega) (le_max_left _ _))
            have h2' : val b < 2 ^ max acc.length b.length :=
              lt_of_lt_of_le h2 (𝒾 (by omega) (le_max_right _ _))
            rw [pow_succ]; omega
          exact encodeNat_length_le hlt
      simp only [𝒢] at h ⊢
      exact ⟨by omega, by omega, by omega⟩

/- ### 6. `divModBits` -/

def divStep (s : List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool :=
  if s.1.isEmpty then s
  else
    let r1 := trim (s.1.headD false :: s.2.2.2)
    if leBits (s.2.1, r1) then (s.1.tail, s.2.1, true :: s.2.2.1, subBits (r1, s.2.1))
    else (s.1.tail, s.2.1, false :: s.2.2.1, r1)

def divModBits (p : List Bool × List Bool) : List Bool × List Bool :=
  let b' := trim p.2
  if b'.isEmpty then ([], trim p.1)
  else
    let fin := divStep^[p.1.length] (p.1.reverse, b', [], [])
    (trim fin.2.2.1, trim fin.2.2.2)

lemma divStep_nil (b q r : List Bool) : divStep ([], b, q, r) = ([], b, q, r) := rfl

lemma divStep_cons (bit : Bool) (t b q r : List Bool) :
    divStep (bit :: t, b, q, r) =
      let r1 := trim (bit :: r)
      if leBits (b, r1) then (t, b, true :: q, subBits (r1, b))
      else (t, b, false :: q, r1) := rfl

lemma divStep_iter_spec (k : ℕ) (aRev b q r : List Bool) (hb : 0 < val b) (hr : val r < val b) :
    let fin := divStep^[k] (aRev, b, q, r)
    (aRev.length ≤ k → fin.1 = []) ∧
    fin.2.1 = b ∧
    val fin.2.2.2 < val b ∧
    (val fin.2.2.1 * val b + val fin.2.2.2) * 2 ^ fin.1.length + val fin.1.reverse =
      (val q * val b + val r) * 2 ^ aRev.length + val aRev.reverse := by
  induction k generalizing aRev q r with
  | zero =>
    refine ⟨fun h => 𝒲 (by simpa using h), by simp, by simpa using hr, by simp⟩
  | succ k ih =>
    simp only [𝒝]
    cases aRev with
    | nil =>
      rw [divStep_nil]
      have hrec := ih [] q r hr
      exact ⟨fun _ => hrec.1 (by simp), hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    | cons bit t =>
      rw [divStep_cons]
      dsimp only
      have hrevCons : val (bit :: t).reverse = val t.reverse + 2 ^ t.length * cond bit 1 0 := by
        rw [𝒣, val_append, 𝒥]
        simp [val_cons, mul_comm]
      rw [leBits_eq, trim_eq_encodeNat, val_encodeNat]
      by_cases hge : val b ≤ val (bit :: r)
      · simp only [hge, decide_true, ↓reduceIte]
        have hr' : val (subBits (encodeNat (val (bit :: r)), b)) < val b := by
          rw [subBits_eq, val_encodeNat, val_encodeNat]
          simp only [val_cons] at hge ⊢
          cases bit <;> simp <;> omega
        have hrec := ih t (true :: q) (subBits (encodeNat (val (bit :: r)), b)) hr'
        refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2, subBits_eq, val_encodeNat, val_encodeNat, hrevCons]
        simp only [val_cons, cond_true, 𝒢, pow_succ] at hge ⊢
        have hsub : val b + (2 * val r + cond bit 1 0 - val b) = 2 * val r + cond bit 1 0 :=
          Nat.add_sub_of_le (by omega)
        have hstep : (2 * val q + 1) * val b + (2 * val r + cond bit 1 0 - val b) =
            2 * (val q * val b + val r) + cond bit 1 0 := by linarith
        rw [hstep]; ring
      · simp only [hge, decide_false, 𝒯, ↓reduceIte]
        have hr' : val (encodeNat (val (bit :: r))) < val b := by
          rw [val_encodeNat]; omega
        have hrec := ih t (false :: q) (encodeNat (val (bit :: r))) hr'
        refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2, val_encodeNat, hrevCons]
        simp only [val_cons, cond_false, add_zero, 𝒢, pow_succ]
        nlinarith

lemma divModBits_eq (a b : List Bool) :
    divModBits (a, b) = (encodeNat (val a / val b), encodeNat (val a % val b)) := by
  unfold divModBits
  rw [trim_eq_encodeNat]
  by_cases hb0 : val b = 0
  · simp only [hb0, Nat.div_zero, Nat.mod_zero, trim_eq_encodeNat]
    rfl
  · have hne : encodeNat (val b) ≠ [] := by rw [ne_eq, encodeNat_eq_nil_iff]; exact hb0
    have hemp : (encodeNat (val b)).isEmpty = false := by cases h : encodeNat (val b) with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [hemp, 𝒯, ↓reduceIte]
    have hbpos : 0 < val (encodeNat (val b)) := by rw [val_encodeNat]; omega
    have hspec := divStep_iter_spec a.length a.reverse (encodeNat (val b)) [] [] hbpos (by simpa using hbpos)
    dsimp only at hspec
    rw [hspec.1 (by simp), val_encodeNat] at hspec
    rcases hspec with ⟨_, _, hrLt, heq⟩
    simp only [𝓇, pow_zero, mul_one, 𝓀, val_nil, add_zero, zero_mul, 𝒳, zero_add] at heq
    have hq : val (divStep^[a.length] (a.reverse, encodeNat (val b), [], [])).2.2.1 = val a / val b := by
      rw [← heq, mul_comm, Nat.mul_add_div (by omega : 0 < val b), Nat.div_eq_of_lt hrLt, add_zero]
    have hr : val (divStep^[a.length] (a.reverse, encodeNat (val b), [], [])).2.2.2 = val a % val b := by
      rw [← heq, mul_comm, Nat.mul_add_mod, 𝓬 hrLt]
    rw [trim_eq_encodeNat, trim_eq_encodeNat, hq, hr]

lemma divStep_lengths (k : ℕ) (aRev b q r : List Bool) :
    let fin := divStep^[k] (aRev, b, q, r)
    fin.1.length ≤ aRev.length ∧
    fin.2.1.length = b.length ∧
    fin.2.2.1.length ≤ q.length + k ∧
    fin.2.2.2.length ≤ r.length + k := by
  induction k generalizing aRev q r with
  | zero => simp
  | succ k ih =>
    simp only [𝒝]
    cases aRev with
    | nil =>
      rw [divStep_nil]
      have h := ih [] q r
      exact ⟨h.1, h.2.1, by omega, by omega⟩
    | cons bit t =>
      rw [divStep_cons]
      dsimp only
      have hr1 : (trim (bit :: r)).length ≤ r.length + 1 :=
        (trim_length_le _).trans (by simp)
      by_cases hc : leBits (b, trim (bit :: r)) = true
      · simp only [hc, ↓reduceIte]
        have hsub : (subBits (trim (bit :: r), b)).length ≤ r.length + 1 := by
          rw [subBits_eq]
          have hlt : val (trim (bit :: r)) - val b < 2 ^ (r.length + 1) := by
            have := val_lt_two_pow (trim (bit :: r))
            have hpow : 2 ^ (trim (bit :: r)).length ≤ 2 ^ (r.length + 1) := 𝒾 (by omega) hr1
            omega
          exact encodeNat_length_le hlt
        have h := ih t (true :: q) (subBits (trim (bit :: r), b))
        simp only [𝒢] at h ⊢
        exact ⟨by omega, h.2.1, by omega, by omega⟩
      · simp only [hc, 𝒯, ↓reduceIte]
        have h := ih t (false :: q) (trim (bit :: r))
        simp only [𝒢] at h ⊢
        exact ⟨by omega, h.2.1, by omega, by omega⟩

/- ### 7. `modGcdA` (modular extended Euclidean algorithm matching `Nat.gcdA pub φ % φ`) -/

def xgcdStep (st : List Bool × List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool × List Bool :=
  let r := st.1
  let r' := st.2.1
  let s := st.2.2.1
  let s' := st.2.2.2.1
  let phi := st.2.2.2.2
  if (trim r).isEmpty || (trim phi).isEmpty then st
  else
    let dm := divModBits (r', r)
    let qMod := (divModBits (dm.1, phi)).2
    let qs := (divModBits (mulBits (qMod, s), phi)).2
    let sNew := if leBits (qs, s') then subBits (s', qs)
                else subBits (addBits (s', phi), qs)
    (dm.2, r, sNew, s, phi)

def modGcdA (p : List Bool × List Bool) : List Bool :=
  let pub := trim p.1
  let phi := trim p.2
  let init := (pub, phi, (divModBits ([true], phi)).2, [], phi)
  let fuel := p.1 ++ p.1 ++ p.2 ++ p.2 ++ [true, true, true, true]
  trim (xgcdStep^[fuel.length] init).2.2.2.1

lemma xgcdStep_lengths (k : ℕ) (r r' s s' phi : List Bool) :
    let fin := xgcdStep^[k] (r, r', s, s', phi)
    let M := max (max r.length r'.length) (max (max s.length s'.length) phi.length)
    fin.1.length ≤ M ∧ fin.2.1.length ≤ M ∧
    fin.2.2.1.length ≤ M ∧ fin.2.2.2.1.length ≤ M ∧ fin.2.2.2.2.length = phi.length := by
  induction k generalizing r r' s s' with
  | zero => simp
  | succ k ih =>
    simp only [𝒝]
    dsimp only [xgcdStep]
    by_cases hstop : ((trim r).isEmpty || (trim phi).isEmpty) = true
    · simp only [hstop, ↓reduceIte]
      exact ih r r' s s'
    · simp only [hstop, 𝒯, ↓reduceIte]
      have hneR : val r ≠ 0 := by
        intro hz
        have : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hneP : val phi ≠ 0 := by
        intro hz
        have : (trim phi).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hdm : divModBits (r', r) = (encodeNat (val r' / val r), encodeNat (val r' % val r)) :=
        divModBits_eq r' r
      have hremLen : (divModBits (r', r)).2.length ≤ r.length := by
        rw [hdm]
        exact encodeNat_length_le ((𝓈 _ (by omega)).trans (val_lt_two_pow r))
      set qs := (divModBits (mulBits ((divModBits ((divModBits (r', r)).1, phi)).2, s), phi)).2
      have hqsLt : val qs < val phi := by
        simp only [qs, divModBits_eq, val_encodeNat]
        exact 𝓈 _ (by omega)
      have hsNewLen : (if leBits (qs, s') then subBits (s', qs)
          else subBits (addBits (s', phi), qs)).length ≤ max s'.length phi.length := by
        rw [leBits_eq]
        by_cases hle : val qs ≤ val s'
        · simp only [hle, decide_true, ↓reduceIte, subBits_eq]
          have hlt : val s' - val qs < 2 ^ max s'.length phi.length :=
            lt_of_le_of_lt (Nat.sub_le _ _)
              (lt_of_lt_of_le (val_lt_two_pow s') (𝒾 (by omega) (le_max_left _ _)))
          exact encodeNat_length_le hlt
        · simp only [hle, decide_false, 𝒯, ↓reduceIte, subBits_eq, addBits_eq,
            val_encodeNat]
          have hlt : val s' + val phi - val qs < 2 ^ max s'.length phi.length := by
            have h1 : val s' + val phi - val qs < val phi := by omega
            exact lt_of_lt_of_le (h1.trans (val_lt_two_pow phi))
              (𝒾 (by omega) (le_max_right _ _))
          exact encodeNat_length_le hlt
      have hrec := ih (divModBits (r', r)).2 r
        (if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)) s
      dsimp only at hrec
      have hM : max (max (divModBits (r', r)).2.length r.length)
          (max (max (if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)).length s.length) phi.length) ≤
          max (max r.length r'.length) (max (max s.length s'.length) phi.length) := by
        omega
      exact ⟨hrec.1.trans hM, hrec.2.1.trans hM, hrec.2.2.1.trans hM, hrec.2.2.2.1.trans hM, hrec.2.2.2.2⟩

/-- Pure natural-number Euclidean step for termination counting. -/
def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

lemma euclidStep_two_halves {a b : ℕ} (hle : a ≤ b) (h0 : a ≠ 0) (h1 : b % a ≠ 0) :
    2 * (euclidStep^[2] (a, b)).2 < b := by
  simp only [𝒝, 𝒩, euclidStep, h0, h1, ↓reduceIte]
  have hq : 1 ≤ b / a := Nat.div_pos hle (by omega)
  have hdiv := Nat.div_add_mod b a
  have hrem := 𝓈 b (by omega : 0 < a)
  nlinarith

lemma euclidStep_le_after_one (a b : ℕ) :
    (euclidStep (a, b)).1 ≤ (euclidStep (a, b)).2 := by
  unfold euclidStep
  split_ifs with h
  · omega
  · exact le_of_lt (𝓈 b (by omega))

lemma euclidStep_term_of_le : ∀ (m : ℕ) (a b : ℕ), a ≤ b → b < 2 ^ m →
    (euclidStep^[2 * m] (a, b)).1 = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b hle hlt
    have hb0 : b = 0 := by simp at hlt; omega
    have ha0 : a = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ m ih =>
    intro a b hle hlt
    by_cases ha0 : a = 0
    · subst ha0
      have hfix : ∀ k, euclidStep^[k] (0, b) = (0, b) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [𝒝]; exact ihk
      rw [hfix]
    · by_cases hrem0 : b % a = 0
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, 𝒝]
        simp only [euclidStep, ha0, ↓reduceIte, hrem0]
        have hfix : ∀ k, euclidStep^[k] (0, a) = (0, a) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [𝒝]; exact ihk
        rw [hfix]
      · rw [show 2 * (m + 1) = 2 * m + 2 by omega, 𝓃]
        have hhalf := euclidStep_two_halves hle ha0 hrem0
        have hle2 : (euclidStep^[2] (a, b)).1 ≤ (euclidStep^[2] (a, b)).2 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, 𝓽]
          exact euclidStep_le_after_one _ _
        have hlt2 : (euclidStep^[2] (a, b)).2 < 2 ^ m := by
          rw [pow_succ'] at hlt; omega
        exact ih _ _ hle2 hlt2

lemma euclidStep_term (a b m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (euclidStep^[2 * m + 1] (a, b)).1 = 0 := by
  rw [𝒝]
  have hle := euclidStep_le_after_one a b
  have hlt : (euclidStep (a, b)).2 < 2 ^ m := by
    unfold euclidStep; split_ifs <;> assumption
  exact euclidStep_term_of_le m _ _ hle hlt

lemma euclidStep_zero_stay (k b : ℕ) : (euclidStep^[k] (0, b)).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [𝒝]; exact ih

lemma xgcdStep_pair_eq (k : ℕ) (r r' s s' phi : List Bool) (hphi : 0 < val phi) :
    let fin := xgcdStep^[k] (r, r', s, s', phi)
    (val fin.1, val fin.2.1) = euclidStep^[k] (val r, val r') := by
  induction k generalizing r r' s s' with
  | zero => rfl
  | succ k ih =>
    simp only [𝒝]
    dsimp only [xgcdStep, euclidStep]
    have hphiNe : (trim phi).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val phi) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    by_cases hr0 : val r = 0
    · have hrE : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hr0]; rfl
      simp only [hrE, 𝓱, ↓reduceIte, hr0]
      rw [ih r r' s s', hr0]
    · have hrE : (trim r).isEmpty = false := by
        rw [trim_eq_encodeNat]
        cases h : encodeNat (val r) with
        | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) hr0
        | cons _ _ => rfl
      simp only [hrE, hphiNe, 𝓲, 𝒯, ↓reduceIte, hr0]
      rw [ih, divModBits_eq, val_encodeNat]

lemma xgcdStep_mod_spec (k : ℕ) (r r' s s' phi : List Bool) (si ti si' ti' : ℤ)
    (hphi : 0 < val phi)
    (hs : (val s : ℤ) = si % (val phi : ℤ))
    (hs' : (val s' : ℤ) = si' % (val phi : ℤ))
    (hterm : val (xgcdStep^[k] (r, r', s, s', phi)).1 = 0) :
    (val (xgcdStep^[k] (r, r', s, s', phi)).2.2.2.1 : ℤ) =
      (𝓏 (val r) si ti (val r') si' ti').2.1 % (val phi : ℤ) := by
  induction k generalizing r r' s s' si ti si' ti' with
  | zero =>
    simp only [𝒩] at hterm ⊢
    rw [hterm]
    have h0 : 𝓏 0 si ti (val r') si' ti' = (val r', si', ti') := by
      unfold 𝓏
      rw [Nat.strongRec]
    rw [h0]
    exact hs'
  | succ k ih =>
    simp only [𝒝] at hterm ⊢
    dsimp only [xgcdStep] at hterm ⊢
    have hphiNe : (trim phi).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val phi) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    by_cases hr0 : val r = 0
    · have hrE : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hr0]; rfl
      simp only [hrE, 𝓱, ↓reduceIte] at hterm ⊢
      exact ih r r' s s' si ti si' ti' hs hs' hterm
    · have hrE : (trim r).isEmpty = false := by
        rw [trim_eq_encodeNat]
        cases h : encodeNat (val r) with
        | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) hr0
        | cons _ _ => rfl
      simp only [hrE, hphiNe, 𝓲, 𝒯, ↓reduceIte] at hterm ⊢
      have hstep : 𝓏 (val r) si ti (val r') si' ti' = 𝓏 (val r' % val r) (si' - (val r' / val r : ℕ) * si)
            (ti' - (val r' / val r : ℕ) * ti) (val r) si ti := by
        rw [Nat.xgcdAux_rec (by omega : 0 < val r), Int.natCast_ediv]
      rw [hstep]
      set dm := divModBits (r', r)
      set qMod := (divModBits (dm.1, phi)).2
      set qs := (divModBits (mulBits (qMod, s), phi)).2
      set sNew := if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)
      have hdm_eq : dm = (encodeNat (val r' / val r), encodeNat (val r' % val r)) :=
        divModBits_eq r' r
      have hrem_val : val dm.2 = val r' % val r := by rw [hdm_eq, val_encodeNat]
      have hqs_val : (val qs : ℤ) = ((val r' / val r : ℕ) * si) % (val phi : ℤ) := by
        simp only [qs, qMod, hdm_eq, divModBits_eq, mulBits_eq, val_encodeNat]
        rw [𝓚, Nat.cast_mul, 𝓚, hs, ← Int.mul_emod]
      have hsNew_val : (val sNew : ℤ) = (si' - (val r' / val r : ℕ) * si) % (val phi : ℤ) := by
        have hphi_pos_z : (0 : ℤ) < (val phi : ℤ) := by omega
        have hqs_lt : val qs < val phi := by
          simp only [qs, divModBits_eq, val_encodeNat]; exact 𝓈 _ hphi
        have hs'_lt : val s' < val phi := by
          have : (val s' : ℤ) < (val phi : ℤ) := by
            rw [hs']; exact Int.emod_lt_of_pos _ hphi_pos_z
          omega
        dsimp only [sNew]
        rw [leBits_eq]
        have hmod_sub : (si' - (val r' / val r : ℕ) * si) % (val phi : ℤ) =
            ((val s' : ℤ) - (val qs : ℤ)) % (val phi : ℤ) := by
          rw [𝓸, hs', hqs_val, ← 𝓸]
        rw [hmod_sub]
        by_cases hle : val qs ≤ val s'
        · simp only [hle, decide_true, ↓reduceIte, subBits_eq, val_encodeNat]
          rw [𝓷 hle]
          exact (𝓫 (by omega) (by omega)).symm
        · simp only [hle, decide_false, 𝒯, ↓reduceIte, subBits_eq, addBits_eq,
            val_encodeNat]
          have hle2 : val qs ≤ val s' + val phi := by omega
          rw [𝓷 hle2, Nat.cast_add]
          have hadd : ((val s' : ℤ) + (val phi : ℤ) - (val qs : ℤ)) =
              ((val s' : ℤ) - (val qs : ℤ)) + (val phi : ℤ) := by ring
          rw [hadd, ← Int.add_emod_right]
          exact (𝓫 (by omega) (by omega)).symm
      rw [← hrem_val]
      exact ih dm.2 r sNew s (si' - (val r' / val r : ℕ) * si) (ti' - (val r' / val r : ℕ) * ti)
        si ti hsNew_val hs hterm

lemma modGcdA_eq (pub phi : List Bool) (hphi : 0 < val phi) :
    modGcdA (pub, phi) = encodeNat ((𝓗 (val pub) (val phi) % (val phi : ℤ)).toNat) := by
  unfold modGcdA
  rw [trim_eq_encodeNat]
  congr 1
  set init := (trim pub, trim phi, (divModBits ([true], trim phi)).2, [], trim phi)
  set fuel := pub ++ pub ++ phi ++ phi ++ [true, true, true, true]
  have hphi' : 0 < val (trim phi) := by rw [val_trim]; exact hphi
  have hterm : val (xgcdStep^[fuel.length] init).1 = 0 := by
    have hpair := xgcdStep_pair_eq fuel.length (trim pub) (trim phi)
      (divModBits ([true], trim phi)).2 [] (trim phi) hphi'
    have hfst : val (xgcdStep^[fuel.length] init).1 =
        (euclidStep^[fuel.length] (val pub, val phi)).1 := by
      have := congrArg Prod.fst hpair
      simpa [init, val_trim] using this
    rw [hfst]
    set m := pub.length + phi.length
    have ha : val pub < 2 ^ m :=
      lt_of_lt_of_le (val_lt_two_pow pub) (𝒾 (by omega) (by omega))
    have hb : val phi < 2 ^ m :=
      lt_of_lt_of_le (val_lt_two_pow phi) (𝒾 (by omega) (by omega))
    have hflen : fuel.length = (2 * m + 1) + 3 := by simp [fuel, m]; omega
    rw [hflen, add_comm, 𝓃]
    have h0 := euclidStep_term (val pub) (val phi) m ha hb
    cases hEq : euclidStep^[2 * m + 1] (val pub, val phi) with
    | mk u v =>
      rw [hEq] at h0; dsimp at h0; subst h0
      exact euclidStep_zero_stay 3 v
  have hs0 : (val (divModBits ([true], trim phi)).2 : ℤ) = (1 : ℤ) % (val (trim phi) : ℤ) := by
    rw [divModBits_eq, val_encodeNat, val_trim]
    have : val [true] = 1 := rfl
    rw [this]
    exact 𝓚 1 (val phi)
  have hs'0 : (val ([] : List Bool) : ℤ) = (0 : ℤ) % (val (trim phi) : ℤ) := by simp
  have hspec := xgcdStep_mod_spec fuel.length (trim pub) (trim phi)
    (divModBits ([true], trim phi)).2 [] (trim phi) 1 0 0 1 hphi' hs0 hs'0 hterm
  rw [val_trim, val_trim] at hspec
  have hnn : 0 ≤ 𝓗 (val pub) (val phi) % (val phi : ℤ) :=
    Int.emod_nonneg _ (by omega)
  have hgcd : 𝓗 (val pub) (val phi) = (𝓏 (val pub) 1 0 (val phi) 0 1).2.1 := rfl
  rw [← hgcd] at hspec
  exact Int.ofNat.inj (by
    change (val (xgcdStep^[fuel.length] init).2.2.2.1 : ℤ) =
      (((𝓗 (val pub) (val phi) % (val phi : ℤ)).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hnn]
    exact hspec)

/- ### 8. `modPowBits` -/

def modPowStep (st : List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool :=
  let eRem := st.1
  let base := st.2.1
  let acc := st.2.2.1
  let modN := st.2.2.2
  if eRem.isEmpty || (trim modN).isEmpty then st
  else
    let acc' := if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc
    let base' := (divModBits (mulBits (base, base), modN)).2
    (eRem.tail, base', acc', modN)

def modPowBits (p : List Bool × List Bool × List Bool) : List Bool :=
  let y := p.1
  let priv := trim p.2.1
  let modN := trim p.2.2
  let init := (priv, (divModBits (y, modN)).2, (divModBits ([true], modN)).2, modN)
  trim (modPowStep^[priv.length] init).2.2.1

lemma modPowStep_nil (base acc modN : List Bool) :
    modPowStep ([], base, acc, modN) = ([], base, acc, modN) := rfl

lemma modPowStep_cons_ne (bit : Bool) (t base acc modN : List Bool)
    (hN : (trim modN).isEmpty = false) :
    modPowStep (bit :: t, base, acc, modN) =
      (t, (divModBits (mulBits (base, base), modN)).2,
       if bit then (divModBits (mulBits (acc, base), modN)).2 else acc, modN) := by
  cases bit <;> simp [modPowStep, hN]

lemma modPowStep_lengths (k : ℕ) (eRem base acc modN : List Bool) :
    let fin := modPowStep^[k] (eRem, base, acc, modN)
    let M := max (max eRem.length base.length) (max acc.length modN.length)
    fin.1.length ≤ M ∧ fin.2.1.length ≤ M ∧ fin.2.2.1.length ≤ M ∧ fin.2.2.2.length = modN.length := by
  induction k generalizing eRem base acc with
  | zero => simp
  | succ k ih =>
    simp only [𝒝]
    dsimp only [modPowStep]
    by_cases hstop : (eRem.isEmpty || (trim modN).isEmpty) = true
    · simp only [hstop, ↓reduceIte]
      exact ih eRem base acc
    · simp only [hstop, 𝒯, ↓reduceIte]
      have hneN : val modN ≠ 0 := by
        intro hz
        have : (trim modN).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hbase' : (divModBits (mulBits (base, base), modN)).2.length ≤ modN.length := by
        rw [divModBits_eq]
        exact encodeNat_length_le ((𝓈 _ (by omega)).trans (val_lt_two_pow modN))
      have hacc' : (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc).length ≤
          max acc.length modN.length := by
        cases eRem.headD false with
        | false => simp
        | true =>
          simp only [↓reduceIte, divModBits_eq]
          exact (encodeNat_length_le ((𝓈 _ (by omega)).trans (val_lt_two_pow modN))).trans
            (le_max_right _ _)
      have htail : eRem.tail.length ≤ eRem.length := by cases eRem <;> simp
      have hrec := ih eRem.tail (divModBits (mulBits (base, base), modN)).2
        (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc)
      dsimp only at hrec
      have hM : max (max eRem.tail.length (divModBits (mulBits (base, base), modN)).2.length)
          (max (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc).length modN.length) ≤
          max (max eRem.length base.length) (max acc.length modN.length) := by
        omega
      exact ⟨hrec.1.trans hM, hrec.2.1.trans hM, hrec.2.2.1.trans hM, hrec.2.2.2⟩

lemma modPowStep_iter_spec (k : ℕ) (eRem base acc modN : List Bool)
    (hN : 0 < val modN) (haccLt : val acc < val modN) :
    let fin := modPowStep^[k] (eRem, base, acc, modN)
    (eRem.length ≤ k → fin.1 = []) ∧
    val fin.2.2.1 < val modN ∧
    (val fin.2.2.1 * val fin.2.1 ^ val fin.1) % val modN =
      (val acc * val base ^ val eRem) % val modN := by
  induction k generalizing eRem base acc with
  | zero =>
    refine ⟨fun h => 𝒲 (by simpa using h), by simpa using haccLt, by simp⟩
  | succ k ih =>
    simp only [𝒝]
    have hNne : (trim modN).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val modN) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    cases eRem with
    | nil =>
      rw [modPowStep_nil]
      have hrec := ih [] base acc haccLt
      exact ⟨fun _ => hrec.1 (by simp), hrec.2.1, hrec.2.2⟩
    | cons bit t =>
      rw [modPowStep_cons_ne bit t base acc modN hNne]
      set acc' := if bit then (divModBits (mulBits (acc, base), modN)).2 else acc
      set base' := (divModBits (mulBits (base, base), modN)).2
      have hacc'Lt : val acc' < val modN := by
        cases bit with
        | false => exact haccLt
        | true =>
          simp only [acc', ↓reduceIte, divModBits_eq, val_encodeNat]
          exact 𝓈 _ hN
      have hrec := ih t base' acc' hacc'Lt
      refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, ?_⟩
      rw [hrec.2.2]
      have hbase'_val : val base' = (val base * val base) % val modN := by
        simp only [base', divModBits_eq, mulBits_eq, val_encodeNat]
      have hpow : (val base' ^ val t) % val modN = (val base ^ (2 * val t)) % val modN := by
        rw [hbase'_val, 𝓛, 𝓜, ← 𝓛, ← sq, ← pow_mul]
      cases bit with
      | false =>
        simp only [acc', 𝒯, ↓reduceIte, val_cons, cond_false, add_zero]
        rw [𝓉, hpow, ← 𝓉]
      | true =>
        have hacc'_val : val acc' = (val acc * val base) % val modN := by
          simp only [acc', ↓reduceIte, divModBits_eq, mulBits_eq, val_encodeNat]
        simp only [val_cons, cond_true]
        rw [𝓉, hacc'_val, hpow, ← 𝓉]
        rw [𝓉 (val acc * val base % val modN), 𝓜, ← 𝓉]
        rw [mul_assoc, ← pow_succ']

lemma modPowBits_eq (y priv N : List Bool) (hN : 0 < val N) :
    modPowBits (y, priv, N) = encodeNat (val y ^ val priv % val N) := by
  unfold modPowBits
  rw [trim_eq_encodeNat]
  congr 1
  have hN' : 0 < val (trim N) := by rw [val_trim]; exact hN
  have hacc0 : val (divModBits ([true], trim N)).2 < val (trim N) := by
    rw [divModBits_eq, val_encodeNat]; exact 𝓈 _ hN'
  have hspec := modPowStep_iter_spec (trim priv).length (trim priv)
    (divModBits (y, trim N)).2 (divModBits ([true], trim N)).2 (trim N) hN' hacc0
  dsimp only at hspec
  rcases hspec with ⟨hempty, hlt, hmod⟩
  rw [hempty le_rfl] at hmod
  simp only [val_nil, pow_zero, mul_one, val_trim] at hlt hmod
  rw [𝓬 hlt] at hmod
  rw [hmod, divModBits_eq, divModBits_eq, val_encodeNat, val_encodeNat, val_trim]
  have h1 : val [true] = 1 := rfl
  rw [h1, 𝓉, 𝓜, 𝓛, 𝓜, ← 𝓛, ← 𝓉, one_mul]

end RSADecArith

/- ## Polynomial-time combinator proofs for binary arithmetic and `rsaDec` -/

namespace RSADecPoly

open ComplexityTheory BitstringEncoding Turing StateTransition Computability
open OMA.PolyTimeLib OMA.R1BoundedIteration BoundedWitness PnpBitLists WitnessMachinePrimitives CounterMachine
open RSADecArith RSADecAdapters

private lemma bitEncode_list_bool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [𝒢, ih]; omega

private lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := by
  cases b <;> rfl

private lemma bitEncode_prod_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [length_delimit]

/- ### Boolean combinators -/

lemma isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert h using 1; funext ⟨a, b⟩; cases a <;> rfl

lemma isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    (isPolyTime_const true) isPolyTime_snd
  convert h using 1; funext ⟨a, b⟩; cases a <;> rfl

lemma isPolyTime_xor : IsPolyTime (fun p : Bool × Bool => xor p.1 p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    (isPolyTime_comp' isPolyTime_not isPolyTime_snd) isPolyTime_snd
  convert h using 1; funext ⟨a, b⟩; cases a <;> cases b <;> rfl

lemma isPolyTime_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' isPolyTime_not isPolyTime_snd)
  convert h using 1; funext ⟨a, b⟩; cases a <;> cases b <;> rfl

/- ### 1. `trim` -/

lemma isPolyTime_dropFalseStep : IsPolyTime dropFalseStep := by
  unfold dropFalseStep
  exact isPolyTime_ite isPolyTime_isEmpty (isPolyTime_const [])
    (isPolyTime_ite isPolyTime_headD isPolyTime_id isPolyTime_tail)

lemma isPolyTime_trim : IsPolyTime trim := by
  have hiter := isPolyTime_iterate dropFalseStep isPolyTime_dropFalseStep 0 (fun l => by
    rw [bitEncode_list_bool_len, bitEncode_list_bool_len]
    have := dropFalseStep_len_le l; omega)
  have h := isPolyTime_comp' isPolyTime_reverse
    (isPolyTime_comp' hiter (isPolyTime_pair isPolyTime_reverse isPolyTime_id))
  exact h

/- ### 2. `leBits`, `ltBits`, `eqBits` -/

lemma isPolyTime_leStep : IsPolyTime leStep := by
  have h1 : IsPolyTime (fun s : List Bool × List Bool × Bool => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have ha : IsPolyTime (fun s : List Bool × List Bool × Bool => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hres : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have h3 := isPolyTime_ite (isPolyTime_comp' isPolyTime_bool_eq (isPolyTime_pair ha hb)) hres hb
  exact isPolyTime_pair h1 (isPolyTime_pair h2 h3)

lemma isPolyTime_leBits : IsPolyTime leBits := by
  have hiter := isPolyTime_iterate leStep isPolyTime_leStep 0 (fun ⟨a, b, r⟩ => by
    dsimp only [leStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, true)) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const true))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_append)
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd isPolyTime_snd) hrun
  exact h

lemma isPolyTime_ltBits : IsPolyTime ltBits := by
  have h := isPolyTime_comp' isPolyTime_not (isPolyTime_comp' isPolyTime_leBits isPolyTime_swap)
  exact h

lemma isPolyTime_eqBits : IsPolyTime eqBits := by
  have h := isPolyTime_comp' isPolyTime_and
    (isPolyTime_pair isPolyTime_leBits (isPolyTime_comp' isPolyTime_leBits isPolyTime_swap))
  exact h

/- ### 3. `addBits` -/

lemma isPolyTime_addStep : IsPolyTime addStep := by
  let S := List Bool × List Bool × Bool × List Bool
  have ha : IsPolyTime (fun s : S => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hc : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hacc : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hxab := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair ha hb)
  have hsum := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair hxab hc)
  have hc' := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_and (isPolyTime_pair ha hb))
      (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hc hxab)))
  have h1 : IsPolyTime (fun s : S => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have h4 := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair hsum hacc)
  exact isPolyTime_pair h1 (isPolyTime_pair h2 (isPolyTime_pair hc' h4))

lemma isPolyTime_addBits : IsPolyTime addBits := by
  have hiter := isPolyTime_iterate addStep isPolyTime_addStep 3 (fun ⟨a, b, c, acc⟩ => by
    dsimp only [addStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len, 𝒢]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, false, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_pair isPolyTime_snd (isPolyTime_pair (isPolyTime_const false) (isPolyTime_const [])))
  have hfuel : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2 ++ [true]) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair isPolyTime_append (isPolyTime_const [true]))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit hfuel)
  have hrev := isPolyTime_comp' isPolyTime_reverse
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hrun)
  have h := isPolyTime_comp' isPolyTime_trim hrev
  exact h

/- ### 4. `subBits` -/

lemma isPolyTime_subStep : IsPolyTime subStep := by
  let S := List Bool × List Bool × Bool × List Bool
  have ha : IsPolyTime (fun s : S => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hbw : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hacc : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hxab := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair ha hb)
  have hd := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair hxab hbw)
  have hbw' := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_and
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_not ha)
          (isPolyTime_comp' isPolyTime_or (isPolyTime_pair hb hbw))))
      (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hb hbw)))
  have h1 : IsPolyTime (fun s : S => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have h4 := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair hd hacc)
  exact isPolyTime_pair h1 (isPolyTime_pair h2 (isPolyTime_pair hbw' h4))

lemma isPolyTime_subBits : IsPolyTime subBits := by
  have hiter := isPolyTime_iterate subStep isPolyTime_subStep 3 (fun ⟨a, b, bw, acc⟩ => by
    dsimp only [subStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len, 𝒢]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, false, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_pair isPolyTime_snd (isPolyTime_pair (isPolyTime_const false) (isPolyTime_const [])))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have hres := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' isPolyTime_reverse
      (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hrun))
  exact isPolyTime_ite isPolyTime_leBits (isPolyTime_const []) hres

/- ### 5. `mulBits` -/

lemma isPolyTime_mulStep : IsPolyTime mulStep := by
  let S := List Bool × List Bool × List Bool
  have h1 : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have h3 : IsPolyTime (fun s : S => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hacc' := isPolyTime_ite (isPolyTime_comp' isPolyTime_headD h1)
    (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair h3 h2)) h3
  have hb' := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) h2)
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1) (isPolyTime_pair hb' hacc')
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty h1) isPolyTime_id hbody

lemma isPolyTime_mulBits : IsPolyTime mulBits := by
  have hiter := isPolyTime_iterate_bounded mulStep isPolyTime_mulStep
    (𝒰 4 * 𝒠) (fun ⟨⟨a, b, acc⟩, fuel⟩ i hi => by
      have hlen := mulStep_lengths i a b acc
      dsimp only at hlen hi
      rcases hEq : mulStep^[i] (a, b, acc) with ⟨a', b', c'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, 𝒬, 𝒽, 𝒦]
      omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have h := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd isPolyTime_snd) hrun)
  exact h

/- ### 6. `divModBits` -/

lemma isPolyTime_divStep : IsPolyTime divStep := by
  let S := List Bool × List Bool × List Bool × List Bool
  have h1 : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have h3 : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have h4 : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hr1 : IsPolyTime (fun s : S => trim (s.1.headD false :: s.2.2.2)) :=
    isPolyTime_comp' isPolyTime_trim
      (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_comp' isPolyTime_headD h1) h4))
  have hcond := isPolyTime_comp' isPolyTime_leBits (isPolyTime_pair h2 hr1)
  have hthen := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1)
    (isPolyTime_pair h2
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const true) h3))
        (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hr1 h2))))
  have helse := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1)
    (isPolyTime_pair h2
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) h3)) hr1))
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty h1) isPolyTime_id
    (isPolyTime_ite hcond hthen helse)

lemma isPolyTime_divModBits : IsPolyTime divModBits := by
  have hiter := isPolyTime_iterate_bounded divStep isPolyTime_divStep
    (𝒰 3 * 𝒠) (fun ⟨⟨aRev, b, q, r⟩, fuel⟩ i hi => by
      have hlen := divStep_lengths i aRev b q r
      dsimp only at hlen hi
      rcases hEq : divStep^[i] (aRev, b, q, r) with ⟨a', b', q', r'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, 𝒬, 𝒽, 𝒦]
      omega)
  have hb' : IsPolyTime (fun p : List Bool × List Bool => trim p.2) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_snd
  have hinit : IsPolyTime (fun p : List Bool × List Bool =>
      (p.1.reverse, trim p.2, ([] : List Bool), ([] : List Bool))) :=
    isPolyTime_pair (isPolyTime_comp' isPolyTime_reverse isPolyTime_fst)
      (isPolyTime_pair hb' (isPolyTime_pair (isPolyTime_const []) (isPolyTime_const [])))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have hq := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin)
  have hr := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin)
  have hzero : IsPolyTime (fun p : List Bool × List Bool => (([] : List Bool), trim p.1)) :=
    isPolyTime_pair (isPolyTime_const []) (isPolyTime_comp' isPolyTime_trim isPolyTime_fst)
  have h := isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty hb') hzero (isPolyTime_pair hq hr)
  exact h

/- ### 7. `modGcdA` -/

lemma isPolyTime_xgcdStep : IsPolyTime xgcdStep := by
  let S := List Bool × List Bool × List Bool × List Bool × List Bool
  have hr : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have hr' : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hs : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hs' : IsPolyTime (fun s : S => s.2.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hphi : IsPolyTime (fun s : S => s.2.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hstop := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hr))
      (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hphi)))
  have hdm := isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hr' hr)
  have hqMod := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst hdm) hphi))
  have hqs := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair hqMod hs)) hphi))
  have hsNew := isPolyTime_ite
    (isPolyTime_comp' isPolyTime_leBits (isPolyTime_pair hqs hs'))
    (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hs' hqs))
    (isPolyTime_comp' isPolyTime_subBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair hs' hphi)) hqs))
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_snd hdm)
    (isPolyTime_pair hr (isPolyTime_pair hsNew (isPolyTime_pair hs hphi)))
  exact isPolyTime_ite hstop isPolyTime_id hbody

lemma isPolyTime_modGcdA : IsPolyTime modGcdA := by
  have hiter := isPolyTime_iterate_bounded xgcdStep isPolyTime_xgcdStep
    (𝒰 5 * 𝒠) (fun ⟨⟨r, r', s, s', phi⟩, fuel⟩ i _ => by
      have hlen := xgcdStep_lengths i r r' s s' phi
      dsimp only at hlen
      rcases hEq : xgcdStep^[i] (r, r', s, s', phi) with ⟨r1, r2, s1, s2, p1⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, 𝒬, 𝒽, 𝒦]
      omega)
  have hpub : IsPolyTime (fun p : List Bool × List Bool => trim p.1) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_fst
  have hphi : IsPolyTime (fun p : List Bool × List Bool => trim p.2) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_snd
  have hs0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair (isPolyTime_const [true]) hphi))
  have hinit := isPolyTime_pair hpub
    (isPolyTime_pair hphi (isPolyTime_pair hs0 (isPolyTime_pair (isPolyTime_const (α := List Bool × List Bool) ([] : List Bool)) hphi)))
  have hp1 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair isPolyTime_fst isPolyTime_fst)
  have hp2 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hp1 isPolyTime_snd)
  have hp3 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2 ++ p.2) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hp2 isPolyTime_snd)
  have hfuel : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2 ++ p.2 ++ [true, true, true, true]) :=
    isPolyTime_comp' isPolyTime_append
      (isPolyTime_pair hp3 (isPolyTime_const [true, true, true, true]))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit hfuel)
  have hs'fin := isPolyTime_comp'
    (isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))) hfin
  have h := isPolyTime_comp' isPolyTime_trim hs'fin
  exact h

/- ### 8. `modPowBits` -/

lemma isPolyTime_modPowStep : IsPolyTime modPowStep := by
  let S := List Bool × List Bool × List Bool × List Bool
  have he : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have ha : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hN : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hstop := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_isEmpty he)
      (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hN)))
  have ha' := isPolyTime_ite (isPolyTime_comp' isPolyTime_headD he)
    (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' isPolyTime_divModBits
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair ha hb)) hN)))
    ha
  have hb' := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair hb hb)) hN))
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail he)
    (isPolyTime_pair hb' (isPolyTime_pair ha' hN))
  exact isPolyTime_ite hstop isPolyTime_id hbody

lemma isPolyTime_modPowBits : IsPolyTime modPowBits := by
  have hiter := isPolyTime_iterate_bounded modPowStep isPolyTime_modPowStep
    (𝒰 4 * 𝒠) (fun ⟨⟨eRem, base, acc, modN⟩, fuel⟩ i _ => by
      have hlen := modPowStep_lengths i eRem base acc modN
      dsimp only at hlen
      rcases hEq : modPowStep^[i] (eRem, base, acc, modN) with ⟨e', b', a', n'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, 𝒬, 𝒽, 𝒦]
      omega)
  let P := List Bool × List Bool × List Bool
  have hy : IsPolyTime (fun p : P => p.1) := isPolyTime_fst
  have hpriv : IsPolyTime (fun p : P => trim p.2.1) :=
    isPolyTime_comp' isPolyTime_trim (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hN : IsPolyTime (fun p : P => trim p.2.2) :=
    isPolyTime_comp' isPolyTime_trim (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hb0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hy hN))
  have ha0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair (isPolyTime_const [true]) hN))
  have hinit := isPolyTime_pair hpriv (isPolyTime_pair hb0 (isPolyTime_pair ha0 hN))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit hpriv)
  have hafin := isPolyTime_comp'
    (isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin
  have h := isPolyTime_comp' isPolyTime_trim hafin
  exact h

/- ### 9. `rsaDecBits` -/

def rsaDecBits (q : List Bool × List Bool × List Bool × List Bool) : List Bool :=
  let N := q.1
  let pub := q.2.1
  let y := q.2.2.1
  let d := q.2.2.2
  let dm := divModBits (N, d)
  if ltBits ([true], d) && ltBits (d, N) && dm.2.isEmpty then
    let phi := mulBits (subBits (d, [true]), subBits (dm.1, [true]))
    let priv := modGcdA (pub, phi)
    modPowBits (y, priv, N)
  else []

lemma isPolyTime_rsaDecBits : IsPolyTime rsaDecBits := by
  let Q := List Bool × List Bool × List Bool × List Bool
  have hN : IsPolyTime (fun q : Q => q.1) := isPolyTime_fst
  have hpub : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hy : IsPolyTime (fun q : Q => q.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hd : IsPolyTime (fun q : Q => q.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hdm := isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hN hd)
  have hc1 := isPolyTime_comp' isPolyTime_ltBits (isPolyTime_pair (isPolyTime_const [true]) hd)
  have hc2 := isPolyTime_comp' isPolyTime_ltBits (isPolyTime_pair hd hN)
  have hc3 := isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_snd hdm)
  have hcond := isPolyTime_comp' isPolyTime_and
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hc1 hc2)) hc3)
  have hphi := isPolyTime_comp' isPolyTime_mulBits
    (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hd (isPolyTime_const [true])))
      (isPolyTime_comp' isPolyTime_subBits
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst hdm) (isPolyTime_const [true]))))
  have hpriv := isPolyTime_comp' isPolyTime_modGcdA (isPolyTime_pair hpub hphi)
  have hpow := isPolyTime_comp' isPolyTime_modPowBits
    (isPolyTime_pair hy (isPolyTime_pair hpriv hN))
  exact isPolyTime_ite hcond hpow (isPolyTime_const [])

lemma rsaDecBits_eq (q : List Bool × List Bool × List Bool × List Bool) :
    rsaDecBits q =
      let N := val q.1
      let pub := val q.2.1
      let y := val q.2.2.1
      let d := val q.2.2.2
      if 1 < d ∧ d < N ∧ d ∣ N then
        let φ := (d - 1) * (N / d - 1)
        let priv := (𝓗 pub φ % (φ : ℤ)).toNat
        encodeNat (y ^ priv % N)
      else [] := by
  rcases q with ⟨q1, q2, q3, q4⟩
  unfold rsaDecBits
  simp only [divModBits_eq, ltBits_eq]
  have h1 : val [true] = 1 := rfl
  rw [h1]
  have hemp : (encodeNat (val q1 % val q4)).isEmpty = decide (val q4 ∣ val q1) := by
    by_cases hdvd : val q4 ∣ val q1
    · have h0 : val q1 % val q4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hdvd, decide_true, h0]; rfl
    · have hne : val q1 % val q4 ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hne' : encodeNat (val q1 % val q4) ≠ [] := by
        rw [ne_eq, encodeNat_eq_nil_iff]; exact hne
      cases h : encodeNat (val q1 % val q4) with
      | nil => exact absurd h hne'
      | cons _ _ => simp [hdvd]
  rw [hemp]
  by_cases hcond : 1 < val q4 ∧ val q4 < val q1 ∧ val q4 ∣ val q1
  · rcases hcond with ⟨h1d, hdN, hdvd⟩
    simp only [h1d, hdN, hdvd, decide_true, Bool.and_self, ↓reduceIte, and_self]
    have hdiv_ge2 : 2 ≤ val q1 / val q4 := by
      rcases hdvd with ⟨k, hk⟩
      have hk_eq : val q1 / val q4 = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
      rw [hk_eq]
      by_contra hlt
      have : k ≤ 1 := by omega
      have : val q1 ≤ val q4 := by rw [hk]; nlinarith
      omega
    have hphi_pos : 0 < (val q4 - 1) * (val q1 / val q4 - 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hphi_eq : mulBits (subBits (q4, [true]), subBits (encodeNat (val q1 / val q4), [true])) =
        encodeNat ((val q4 - 1) * (val q1 / val q4 - 1)) := by
      rw [mulBits_eq, subBits_eq, subBits_eq, val_encodeNat, val_encodeNat, val_encodeNat, h1]
    rw [hphi_eq]
    have hphi_val : 0 < val (encodeNat ((val q4 - 1) * (val q1 / val q4 - 1))) := by
      rw [val_encodeNat]; exact hphi_pos
    rw [modGcdA_eq _ _ hphi_val, val_encodeNat]
    rw [modPowBits_eq _ _ _ (by omega), val_encodeNat]
  · have hb : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) = false := by
      by_contra ht
      have ht' : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) = true := by
        cases h : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact hcond ⟨ht'.1.1, ht'.1.2, ht'.2⟩
    simp only [hb, 𝒯, ↓reduceIte, hcond]

end RSADecPoly


/- Final assembly of OMA.solution -/




namespace OMA.W7NoisyDot

open ComplexityTheory BitstringEncoding Turing Computability Function StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1
open OMA.PolyTimeLib WitnessMachinePrimitives PnpBitLists BoundedWitness CounterMachine
open OMA.R1BoundedIteration (isPolyTime_iterate_bounded)
open RSADecAdapters (isPolyTime_isEmpty isPolyTime_headD)
open RSADecArith (val val_nil val_cons val_append val_encodeNat val_lt_two_pow addBits addBits_eq
  subBits subBits_eq mulBits mulBits_eq leBits leBits_eq eqBits eqBits_eq trim trim_eq_encodeNat)
open RSADecPoly (isPolyTime_and isPolyTime_or isPolyTime_addBits isPolyTime_subBits isPolyTime_mulBits
  isPolyTime_leBits isPolyTime_eqBits isPolyTime_trim)

/- ### 1. General `TM2ComputableInPolyTime` reindexing and side-channel runner -/

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, he₁⟩ := h₁
  obtain ⟨n₂, hn₂, he₂⟩ := h₂
  refine ⟨n₁ + n₂, by omega, ?_⟩
  rw [add_comm, Function.iterate_add_apply, he₁, he₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hle : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hle, he⟩

private lemma iterate_none {σ : Type} (f : σ → Option σ) : ∀ k : ℕ, (flip bind f)^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact iterate_none f k

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma bitEncode_list_bool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [List.length_cons, ih]; omega

private lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

def tm2_reindex {α β γ δ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List αΓ} {ec : γ → List βΓ} {ed : δ → List βΓ}
    {f : α → δ} {g : β → γ} {φ : α → β} {ψ : δ → γ}
    (hg : TM2ComputableInPolyTime eb ec g)
    (hea : ∀ a, ea a = eb (φ a))
    (hed : ∀ d, ed d = ec (ψ d))
    (hcomm : ∀ a, ψ (f a) = g (φ a)) :
    TM2ComputableInPolyTime ea ed f where
  tm := hg.tm
  inputAlphabet := hg.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hg.time
  outputsFun := fun a => by
    change EvalsToInTime hg.tm.step (initList hg.tm (List.map hg.inputAlphabet.invFun (ea a)))
      (some (haltList hg.tm (List.map hg.outputAlphabet.invFun (ed (f a)))))
      (hg.time.eval (ea a).length)
    rw [hea a, hed (f a), hcomm a]
    exact hg.outputsFun (φ a)

def pairEnc {α γ : Type} [BitstringEncoding γ] (ea : α → List (Option Bool)) (p : α × γ) :
    List (Option (Option Bool)) :=
  (ea p.1).map some ++ [none] ++ (bitEncode p.2).map (fun b => some (some b))

theorem tm2_run_with_side {α γ : Type} [BitstringEncoding γ]
    {ea : α → List (Option Bool)} {f : α → List Bool}
    (hf : TM2ComputableInPolyTime ea id f) :
    Nonempty (TM2ComputableInPolyTime (pairEnc ea) (bitEncode : List Bool × γ → List Bool)
      (fun p => (f p.1, p.2))) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  -- Polynomial bound on `(f a).length` in terms of `(ea a).length`:
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1) (fun _ _ _ n => n) (fun _ _ _ n => n)
      (fun _ _ n => n) (fun _ _ _ n₁ n₂ => max n₁ n₂) (fun _ => 0) 0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih => intro v S k; exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih => intro v S k; exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k; dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn => intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt => intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k; simp only [Function.iterate_zero, id_eq] at h
      injection h with h; subst h; simp
    | succ n ih =>
      intro c c' h k; rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs; subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only; omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : α, (f a).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (f a))).stk hf.tm.k₁).length =
        (f a).length := by simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk k).length ≤
        (ea a).length := by
      intro k; unfold initList; dsimp only; split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    dsimp only [id] at hlen
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  -- Stack family `Γhost` on `Fin 5 ⊕ hf.tm.K`:
  let Γhost : (Fin 5 ⊕ hf.tm.K) → Type := fun k => match k with
    | Sum.inl ⟨0, _⟩ => Option (Option Bool)
    | Sum.inl ⟨1, _⟩ => Option Bool
    | Sum.inl ⟨2, _⟩ => Bool
    | Sum.inl ⟨3, _⟩ => Bool
    | Sum.inl ⟨4, _⟩ => Bool
    | Sum.inr k₁ => hf.tm.Γ k₁
  let comb : List (Option (Option Bool)) → List (Option Bool) → List Bool → List Bool → List Bool →
      (∀ k, List (hf.tm.Γ k)) → ∀ k, List (Γhost k) :=
    fun s0 s1 s2 s3 s4 Sf k => match k with
      | Sum.inl ⟨0, _⟩ => s0
      | Sum.inl ⟨1, _⟩ => s1
      | Sum.inl ⟨2, _⟩ => s2
      | Sum.inl ⟨3, _⟩ => s3
      | Sum.inl ⟨4, _⟩ => s4
      | Sum.inr k₁ => Sf k₁
  have hcomb0 : ∀ s0 s1 s2 s3 s4 Sf, comb s0 s1 s2 s3 s4 Sf (Sum.inl 0) = s0 := fun _ _ _ _ _ _ => rfl
  have hcomb1 : ∀ s0 s1 s2 s3 s4 Sf, comb s0 s1 s2 s3 s4 Sf (Sum.inl 1) = s1 := fun _ _ _ _ _ _ => rfl
  have hcomb2 : ∀ s0 s1 s2 s3 s4 Sf, comb s0 s1 s2 s3 s4 Sf (Sum.inl 2) = s2 := fun _ _ _ _ _ _ => rfl
  have hcomb3 : ∀ s0 s1 s2 s3 s4 Sf, comb s0 s1 s2 s3 s4 Sf (Sum.inl 3) = s3 := fun _ _ _ _ _ _ => rfl
  have hcomb4 : ∀ s0 s1 s2 s3 s4 Sf, comb s0 s1 s2 s3 s4 Sf (Sum.inl 4) = s4 := fun _ _ _ _ _ _ => rfl
  have hcombf : ∀ s0 s1 s2 s3 s4 Sf k₁, comb s0 s1 s2 s3 s4 Sf (Sum.inr k₁) = Sf k₁ := fun _ _ _ _ _ _ _ => rfl
  have hupd0 : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s0' s1 s2 s3 s4 Sf,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inl 0) s0' =
        comb s0' s1 s2 s3 s4 Sf := by
    intro d s0 s0' s1 s2 s3 s4 Sf; funext k
    rcases k with i | k₁
    · fin_cases i
      · exact @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inl 0) s0' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 1) (Sum.inl 0) (by simp) s0' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 2) (Sum.inl 0) (by simp) s0' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 3) (Sum.inl 0) (by simp) s0' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 4) (Sum.inl 0) (by simp) s0' _
    · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁) (Sum.inl 0) (by simp) s0' _
  have hupd1 : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s1 s1' s2 s3 s4 Sf,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inl 1) s1' =
        comb s0 s1' s2 s3 s4 Sf := by
    intro d s0 s1 s1' s2 s3 s4 Sf; funext k
    rcases k with i | k₁
    · fin_cases i
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 0) (Sum.inl 1) (by simp) s1' _
      · exact @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inl 1) s1' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 2) (Sum.inl 1) (by simp) s1' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 3) (Sum.inl 1) (by simp) s1' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 4) (Sum.inl 1) (by simp) s1' _
    · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁) (Sum.inl 1) (by simp) s1' _
  have hupd2 : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s1 s2 s2' s3 s4 Sf,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inl 2) s2' =
        comb s0 s1 s2' s3 s4 Sf := by
    intro d s0 s1 s2 s2' s3 s4 Sf; funext k
    rcases k with i | k₁
    · fin_cases i
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 0) (Sum.inl 2) (by simp) s2' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 1) (Sum.inl 2) (by simp) s2' _
      · exact @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inl 2) s2' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 3) (Sum.inl 2) (by simp) s2' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 4) (Sum.inl 2) (by simp) s2' _
    · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁) (Sum.inl 2) (by simp) s2' _
  have hupd3 : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s1 s2 s3 s3' s4 Sf,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inl 3) s3' =
        comb s0 s1 s2 s3' s4 Sf := by
    intro d s0 s1 s2 s3 s3' s4 Sf; funext k
    rcases k with i | k₁
    · fin_cases i
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 0) (Sum.inl 3) (by simp) s3' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 1) (Sum.inl 3) (by simp) s3' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 2) (Sum.inl 3) (by simp) s3' _
      · exact @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inl 3) s3' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 4) (Sum.inl 3) (by simp) s3' _
    · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁) (Sum.inl 3) (by simp) s3' _
  have hupd4 : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s1 s2 s3 s4 s4' Sf,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inl 4) s4' =
        comb s0 s1 s2 s3 s4' Sf := by
    intro d s0 s1 s2 s3 s4 s4' Sf; funext k
    rcases k with i | k₁
    · fin_cases i
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 0) (Sum.inl 4) (by simp) s4' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 1) (Sum.inl 4) (by simp) s4' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 2) (Sum.inl 4) (by simp) s4' _
      · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl 3) (Sum.inl 4) (by simp) s4' _
      · exact @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inl 4) s4' _
    · exact @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁) (Sum.inl 4) (by simp) s4' _
  have hupdf : ∀ (d : DecidableEq (Fin 5 ⊕ hf.tm.K)) s0 s1 s2 s3 s4 Sf (k₁ : hf.tm.K) v,
      @Function.update _ (fun k => List (Γhost k)) d (comb s0 s1 s2 s3 s4 Sf) (Sum.inr k₁) v =
        comb s0 s1 s2 s3 s4 (Function.update Sf k₁ v) := by
    intro d s0 s1 s2 s3 s4 Sf k₁ v; funext k
    rcases k with i | k₁'
    · rw [@Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inl i) (Sum.inr k₁) (by simp) v (comb s0 s1 s2 s3 s4 Sf)]
      fin_cases i <;> rfl
    · by_cases h : k₁' = k₁
      · subst h
        have hl := @Function.update_self _ (fun k => List (Γhost k)) d (Sum.inr k₁') v (comb s0 s1 s2 s3 s4 Sf)
        rw [hl]; exact (Function.update_self k₁' v Sf).symm
      · have hl := @Function.update_of_ne _ (fun k => List (Γhost k)) d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb s0 s1 s2 s3 s4 Sf)
        rw [hl]; exact (Function.update_of_ne h v Sf).symm
  -- Lift `hf.tm` statements into the host machine:
  let liftF : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt Γhost (Fin 6 ⊕ hf.tm.Λ) (Option (Option (Option Bool)) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => .push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => .peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => .pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => .load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => .branch (fun s => fn s.2) r₁ r₂)
      (fun fn => .goto (fun s => Sum.inr (fn s.2)))
      (.goto (fun _ => Sum.inl 3))
  have hstepF : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option (Option (Option Bool)))
      (vf : hf.tm.σ) s0 s1 s2 s3 s4 Sf,
      TM2.stepAux (liftF q) (vc, vf) (comb s0 s1 s2 s3 s4 Sf) =
        let res := TM2.stepAux q vf Sf
        ⟨some ((res.l.map Sum.inr).getD (Sum.inl 3)), (vc, res.var), comb s0 s1 s2 s3 s4 res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc vf s0 s1 s2 s3 s4 Sf; dsimp only [liftF, TM2.stepAux]; rw [hupdf _]
      exact ih vc vf s0 s1 s2 s3 s4 _
    | peek k fn q ih => intro vc vf s0 s1 s2 s3 s4 Sf; exact ih vc (fn vf (Sf k).head?) s0 s1 s2 s3 s4 Sf
    | pop k fn q ih =>
      intro vc vf s0 s1 s2 s3 s4 Sf; dsimp only [liftF, TM2.stepAux]; rw [hupdf _]
      exact ih vc (fn vf (Sf k).head?) s0 s1 s2 s3 s4 _
    | load fn q ih => intro vc vf s0 s1 s2 s3 s4 Sf; exact ih vc (fn vf) s0 s1 s2 s3 s4 Sf
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc vf s0 s1 s2 s3 s4 Sf; dsimp only [liftF, TM2.stepAux]
      cases fn vf
      · exact ih₂ vc vf s0 s1 s2 s3 s4 Sf
      · exact ih₁ vc vf s0 s1 s2 s3 s4 Sf
    | goto fn => intro vc vf s0 s1 s2 s3 s4 Sf; rfl
    | halt => intro vc vf s0 s1 s2 s3 s4 Sf; rfl
  let prog : (Fin 6 ⊕ hf.tm.Λ) →
      TM2.Stmt Γhost (Fin 6 ⊕ hf.tm.Λ) (Option (Option (Option Bool)) × hf.tm.σ)
    | Sum.inl ⟨0, _⟩ =>
      .pop (Sum.inl 0) (fun s o => (o, s.2))
        (.branch (fun s => match s.1 with | some (some _) => true | _ => false)
          (.push (Sum.inl 1) (fun s => match s.1 with | some (some x) => x | _ => none)
            (.goto fun _ => Sum.inl 0))
          (.goto fun _ => Sum.inl 1))
    | Sum.inl ⟨1, _⟩ =>
      .pop (Sum.inl 1) (fun s o => (o.map some, s.2))
        (.branch (fun s => match s.1 with | some (some _) => true | _ => false)
          (.push (Sum.inr hf.tm.k₀)
            (fun s => hf.inputAlphabet.invFun (match s.1 with | some (some x) => x | _ => none))
            (.goto fun _ => Sum.inl 1))
          (.goto fun _ => Sum.inl 2))
    | Sum.inl ⟨2, _⟩ =>
      .pop (Sum.inl 0) (fun s o => (o, s.2))
        (.branch (fun s => match s.1 with | some (some (some _)) => true | _ => false)
          (.push (Sum.inl 2) (fun s => match s.1 with | some (some (some b)) => b | _ => false)
            (.goto fun _ => Sum.inl 2))
          (.load (fun _ => (none, hf.tm.initialState)) (.goto fun _ => Sum.inr hf.tm.main)))
    | Sum.inl ⟨3, _⟩ =>
      .pop (Sum.inr hf.tm.k₁) (fun s o => (o.map (fun x => some (some (hf.outputAlphabet x))), s.2))
        (.branch (fun s => match s.1 with | some (some (some _)) => true | _ => false)
          (.push (Sum.inl 3) (fun _ => true)
            (.push (Sum.inl 3) (fun _ => true)
              (.push (Sum.inl 3) (fun _ => true)
                (.push (Sum.inl 3) (fun s => match s.1 with | some (some (some b)) => b | _ => false)
                  (.push (Sum.inl 3) (fun _ => true)
                    (.push (Sum.inl 3) (fun _ => false) (.goto fun _ => Sum.inl 3)))))))
          (.push (Sum.inl 3) (fun _ => false) (.goto fun _ => Sum.inl 4)))
    | Sum.inl ⟨4, _⟩ =>
      .pop (Sum.inl 2) (fun s o => (o.map (fun b => some (some b)), s.2))
        (.branch (fun s => match s.1 with | some (some (some _)) => true | _ => false)
          (.push (Sum.inl 4) (fun s => match s.1 with | some (some (some b)) => b | _ => false)
            (.goto fun _ => Sum.inl 4))
          (.goto fun _ => Sum.inl 5))
    | Sum.inl ⟨5, _⟩ =>
      .pop (Sum.inl 3) (fun s o => (o.map (fun b => some (some b)), s.2))
        (.branch (fun s => match s.1 with | some (some (some _)) => true | _ => false)
          (.push (Sum.inl 4) (fun s => match s.1 with | some (some (some b)) => b | _ => false)
            (.goto fun _ => Sum.inl 5))
          (.load (fun _ => (none, hf.tm.initialState)) .halt))
    | Sum.inr l => liftF (hf.tm.m l)
  -- Phase 0: read `ea` up to `[none]` onto `stk 1` reversed
  have hph0 : ∀ (xs : List (Option Bool)) (rest : List (Option (Option Bool))) (acc : List (Option Bool))
      (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ xs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 0), (vc, vf), comb (xs.map some ++ [none] ++ rest) acc [] [] [] (fun _ => [])⟩) =
        some ⟨some (Sum.inl 1), (some none, vf), comb rest (xs.reverse ++ acc) [] [] [] (fun _ => [])⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest acc vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 0), (vc, vf), comb (none :: rest) acc [] [] [] (fun _ => [])⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcomb0, List.head?_cons, List.tail_cons, cond_false]
      rw [hupd0 _]; simp
    | cons x t ih =>
      intro rest acc vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 0), (vc, vf),
          comb (some x :: (t.map some ++ [none] ++ rest)) acc [] [] [] (fun _ => [])⟩ =
          some ⟨some (Sum.inl 0), (some (some x), vf),
            comb (t.map some ++ [none] ++ rest) (x :: acc) [] [] [] (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb0, hcomb1, List.head?_cons, List.tail_cons, cond_true]
        rw [hupd0 _, hupd1 _]
      have h2 := ih rest (x :: acc) (some (some x)) vf
      rw [show t.reverse ++ x :: acc = (x :: t).reverse ++ acc by simp] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Phase 1: move `stk 1` into `hf.tm.k₀` (unreversing!)
  let sIn : ∀ (l : List (hf.tm.Γ hf.tm.k₀)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₀ then h ▸ l else []
  have hph1 : ∀ (xs : List (Option Bool)) (rest : List (Option (Option Bool)))
      (acc : List (hf.tm.Γ hf.tm.k₀)) (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ xs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 1), (vc, vf), comb rest xs [] [] [] (sIn acc)⟩) =
        some ⟨some (Sum.inl 2), (none, vf),
          comb rest [] [] [] [] (sIn ((xs.map hf.inputAlphabet.invFun).reverse ++ acc))⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro rest acc vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 1), (vc, vf), comb rest [] [] [] [] (sIn acc)⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcomb1, List.head?_nil, List.tail_nil, Option.map_none, cond_false]
      rw [hupd1 _]; simp
    | cons x t ih =>
      intro rest acc vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 1), (vc, vf), comb rest (x :: t) [] [] [] (sIn acc)⟩ =
          some ⟨some (Sum.inl 1), (some (some x), vf),
            comb rest t [] [] [] (sIn (hf.inputAlphabet.invFun x :: acc))⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb1, hcombf, List.head?_cons, List.tail_cons, Option.map_some, cond_true]
        rw [hupd1 _, hupdf _]
        have hs0 : sIn acc hf.tm.k₀ = acc := by simp [sIn]
        have hseq : Function.update (sIn acc) hf.tm.k₀ (hf.inputAlphabet.invFun x :: sIn acc hf.tm.k₀) =
            sIn (hf.inputAlphabet.invFun x :: acc) := by
          rw [hs0]; funext k
          by_cases hk : k = hf.tm.k₀
          · subst hk; simp [Function.update_self, sIn]
          · rw [Function.update_of_ne hk]; simp [sIn, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inl 1)) (some (some x), vf)
          (comb rest t [] [] [] S))) hseq
      have h2 := ih rest (hf.inputAlphabet.invFun x :: acc) (some (some x)) vf
      have hcat : (t.map hf.inputAlphabet.invFun).reverse ++ hf.inputAlphabet.invFun x :: acc =
          ((x :: t).map hf.inputAlphabet.invFun).reverse ++ acc := by simp
      rw [hcat] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Phase 2: drain remaining `stk 0` (`(bitEncode c).map (some ∘ some)`) into `stk 2` reversed
  have hph2 : ∀ (bs : List Bool) (acc : List Bool) (Sf : ∀ k, List (hf.tm.Γ k))
      (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ bs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 2), (vc, vf), comb (bs.map (fun b => some (some b))) [] acc [] [] Sf⟩) =
        some ⟨some (Sum.inr hf.tm.main), (none, hf.tm.initialState),
          comb [] [] (bs.reverse ++ acc) [] [] Sf⟩ := by
    intro bs
    induction bs with
    | nil =>
      intro acc Sf vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 2), (vc, vf), comb [] [] acc [] [] Sf⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcomb0, List.head?_nil, List.tail_nil, cond_false]
      rw [hupd0 _]; simp
    | cons b t ih =>
      intro acc Sf vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 2), (vc, vf),
          comb (some (some b) :: t.map (fun b => some (some b))) [] acc [] [] Sf⟩ =
          some ⟨some (Sum.inl 2), (some (some (some b)), vf),
            comb (t.map (fun b => some (some b))) [] (b :: acc) [] [] Sf⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb0, hcomb2, List.head?_cons, List.tail_cons, cond_true]
        rw [hupd0 _, hupd2 _]
      have h2 := ih (b :: acc) Sf (some (some (some b))) vf
      rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Phase F: run `hf.tm` untouched while preserving `stk 2`
  have hrunF : ∀ (steps : ℕ) (vc : Option (Option (Option Bool))) (s2 : List Bool)
      (l : hf.tm.Λ) (v v_end : hf.tm.σ) (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr l), (vc, v), comb [] [] s2 [] [] S⟩) =
        some ⟨some (Sum.inl 3), (vc, v_end), comb [] [] s2 [] [] S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc s2 l v v_end S S_end heq; simp only [Function.iterate_zero, id_eq] at heq; cases heq
    | succ k ih =>
      intro vc s2 l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr l), (vc, v), comb [] [] s2 [] [] S⟩) =
          some (TM2.stepAux (liftF (hf.tm.m l)) (vc, v) (comb [] [] s2 [] [] S)) := rfl
      rw [hhost, hstepF]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih vc s2 l1 v' v_end S' S_end heq
  -- Phase 3: pop `hf.tm.k₁` into `stk 3` as `(delimit (bitEncode (f a))).reverse`
  let sOut : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  have hph3 : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (s2 acc : List Bool)
      (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ xs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 3), (vc, vf), comb [] [] s2 acc [] (sOut xs)⟩) =
        some ⟨some (Sum.inl 4), (none, vf),
          comb [] [] s2 ((delimit (bitEncode (xs.map hf.outputAlphabet))).reverse ++ acc) [] (fun _ => [])⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro s2 acc vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 3), (vc, vf), comb [] [] s2 acc [] (sOut [])⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcombf, hcomb3]
      have hs0 : sOut [] hf.tm.k₁ = [] := by simp [sOut]
      rw [hs0]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, cond_false]
      rw [hupdf _, hupd3 _]
      have hs_eq : Function.update (sOut []) hf.tm.k₁ [] = fun _ => [] := by
        funext k; by_cases hk : k = hf.tm.k₁
        · subst hk; simp [Function.update_self]
        · rw [Function.update_of_ne hk]; simp [sOut, hk]
      rw [hs_eq]; rfl
    | cons x t ih =>
      intro s2 acc vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 3), (vc, vf), comb [] [] s2 acc [] (sOut (x :: t))⟩ =
          some ⟨some (Sum.inl 3), (some (some (some (hf.outputAlphabet x))), vf),
            comb [] [] s2 (false :: true :: hf.outputAlphabet x :: true :: true :: true :: acc) [] (sOut t)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcombf, hcomb3]
        have hsc : sOut (x :: t) hf.tm.k₁ = x :: t := by simp [sOut]
        rw [hsc]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, cond_true]
        rw [hupdf _, hupd3 _, hupd3 _, hupd3 _, hupd3 _, hupd3 _, hupd3 _]
        have hs_eq : Function.update (sOut (x :: t)) hf.tm.k₁ t = sOut t := by
          funext k; by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update_self, sOut]
          · rw [Function.update_of_ne hk]; simp [sOut, hk]
        rw [hs_eq]
      have h2 := ih s2 (false :: true :: hf.outputAlphabet x :: true :: true :: true :: acc)
        (some (some (some (hf.outputAlphabet x)))) vf
      have hcat : (delimit (bitEncode (t.map hf.outputAlphabet))).reverse ++
          false :: true :: hf.outputAlphabet x :: true :: true :: true :: acc =
          (delimit (bitEncode ((x :: t).map hf.outputAlphabet))).reverse ++ acc := by
        rw [List.map_cons, delimit_bitEncode_cons]
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Phase 4: reverse `stk 2` onto `stk 4`
  have hph4 : ∀ (xs s3 acc : List Bool) (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ xs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 4), (vc, vf), comb [] [] xs s3 acc (fun _ => [])⟩) =
        some ⟨some (Sum.inl 5), (none, vf), comb [] [] [] s3 (xs.reverse ++ acc) (fun _ => [])⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro s3 acc vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 4), (vc, vf), comb [] [] [] s3 acc (fun _ => [])⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcomb2, List.head?_nil, List.tail_nil, Option.map_none, cond_false]
      rw [hupd2 _]; simp
    | cons b t ih =>
      intro s3 acc vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 4), (vc, vf), comb [] [] (b :: t) s3 acc (fun _ => [])⟩ =
          some ⟨some (Sum.inl 4), (some (some (some b)), vf), comb [] [] t s3 (b :: acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb2, hcomb4, List.head?_cons, List.tail_cons, Option.map_some, cond_true]
        rw [hupd2 _, hupd4 _]
      have h2 := ih s3 (b :: acc) (some (some (some b))) vf
      rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Phase 5: reverse `stk 3` onto `stk 4` and halt
  let tmHost : FinTM2 := {
    K := Fin 5 ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inl 0
    k₁ := Sum.inl 4
    Γ := Γhost
    Λ := Fin 6 ⊕ hf.tm.Λ
    main := Sum.inl 0
    ΛFin := inferInstance
    σ := Option (Option (Option Bool)) × hf.tm.σ
    initialState := (none, hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := inferInstance
    m := prog
  }
  have hph5 : ∀ (xs acc : List Bool) (vc : Option (Option (Option Bool))) (vf : hf.tm.σ),
      ∃ n ≤ xs.length + 1,
        (flip bind (TM2.step prog))^[n]
          (some ⟨some (Sum.inl 5), (vc, vf), comb [] [] [] xs acc (fun _ => [])⟩) =
        some (haltList tmHost (xs.reverse ++ acc)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc vc vf
      refine ⟨1, le_rfl, ?_⟩
      change TM2.step prog ⟨some (Sum.inl 5), (vc, vf), comb [] [] [] [] acc (fun _ => [])⟩ = _
      simp only [TM2.step, prog, TM2.stepAux, hcomb3, List.head?_nil, List.tail_nil, Option.map_none, cond_false]
      rw [hupd3 _]
      congr 1; unfold haltList; congr 1; funext k
      rcases k with ⟨i, hi⟩ | k₁
      · match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => simp [tmHost, comb]
      · rfl
    | cons b t ih =>
      intro acc vc vf
      have h1 : TM2.step prog ⟨some (Sum.inl 5), (vc, vf), comb [] [] [] (b :: t) acc (fun _ => [])⟩ =
          some ⟨some (Sum.inl 5), (some (some (some b)), vf), comb [] [] [] t (b :: acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb3, hcomb4, List.head?_cons, List.tail_cons, Option.map_some, cond_true]
        rw [hupd3 _, hupd4 _]
      have h2 := ih (b :: acc) (some (some (some b))) vf
      rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  let Tpoly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + hf.time + Polynomial.C 7 * outPoly + Polynomial.C 10
  exact {
    tm := tmHost
    inputAlphabet := Equiv.refl (Option (Option Bool))
    outputAlphabet := Equiv.refl Bool
    time := Tpoly
    outputsFun := fun p => Classical.choice (by
      rcases p with ⟨a, c⟩
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmHost (List.map id (pairEnc ea (a, c))))
        (some (haltList tmHost (List.map id (bitEncode (f a, c)))))
        (Tpoly.eval (pairEnc ea (a, c)).length))
      simp only [List.map_id]
      have hinit : initList tmHost (pairEnc ea (a, c)) =
          ⟨some (Sum.inl 0), (none, hf.tm.initialState),
            comb ((ea a).map some ++ [none] ++ (bitEncode c).map (fun b => some (some b))) [] [] [] [] (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k
        rcases k with ⟨i, hi⟩ | k₁
        · match i, hi with
          | 0, _ => simp [tmHost, comb, pairEnc]
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => rfl
          | 4, _ => rfl
        · rfl
      rw [hinit]
      have h0 := hph0 (ea a) ((bitEncode c).map (fun b => some (some b))) [] none hf.tm.initialState
      simp only [List.append_nil] at h0
      have hsIn0 : sIn [] = fun _ => [] := by funext k; simp only [sIn]; split_ifs with h <;> [subst h; skip] <;> rfl
      have h1 := hph1 (ea a).reverse ((bitEncode c).map (fun b => some (some b))) [] (some none) hf.tm.initialState
      rw [hsIn0, List.length_reverse, ← List.map_reverse, List.reverse_reverse, List.append_nil] at h1
      have hstkIn : sIn ((ea a).map hf.inputAlphabet.invFun) =
          (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk := by
        funext k; unfold initList; dsimp only [sIn]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstkIn] at h1
      have h2 := hph2 (bitEncode c) [] (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk
        none hf.tm.initialState
      simp only [List.append_nil] at h2
      have hfa := hf.outputsFun a
      have hF : ∃ n ≤ hf.time.eval (ea a).length,
          (flip bind (TM2.step prog))^[n]
            (some ⟨some (Sum.inr hf.tm.main), (none, hf.tm.initialState),
              comb [] [] (bitEncode c).reverse [] [] (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩) =
          some ⟨some (Sum.inl 3), (none, hf.tm.initialState),
            comb [] [] (bitEncode c).reverse [] [] (haltList hf.tm (List.map hf.outputAlphabet.invFun (f a))).stk⟩ :=
        ⟨hfa.steps, hfa.steps_le_m,
          hrunF hfa.steps none (bitEncode c).reverse hf.tm.main hf.tm.initialState hf.tm.initialState _ _ hfa.evals_in_steps⟩
      have hstkOut : (haltList hf.tm (List.map hf.outputAlphabet.invFun (f a))).stk =
          sOut (List.map hf.outputAlphabet.invFun (f a)) := by
        funext k; unfold haltList; dsimp only [sOut]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstkOut] at hF
      have h3 := hph3 (List.map hf.outputAlphabet.invFun (f a)) (bitEncode c).reverse [] none hf.tm.initialState
      have hmap : (List.map hf.outputAlphabet.invFun (f a)).map hf.outputAlphabet = f a := by simp [List.map_map]
      rw [hmap, List.length_map, List.append_nil] at h3
      have h4 := hph4 (bitEncode c).reverse (delimit (bitEncode (f a))).reverse [] none hf.tm.initialState
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h4
      have h5 := hph5 (delimit (bitEncode (f a))).reverse (bitEncode c) none hf.tm.initialState
      simp only [List.length_reverse, List.reverse_reverse] at h5
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) hF) h3) (rIn_trans h4 h5)
      have hpLen : (pairEnc ea (a, c)).length = (ea a).length + 1 + (bitEncode c).length := by
        simp [pairEnc]; omega
      have hDelLen : (delimit (bitEncode (f a))).length = 6 * (f a).length + 1 := by
        rw [length_delimit, bitEncode_list_bool_len]; omega
      have hfaLen : (f a).length ≤ outPoly.eval (pairEnc ea (a, c)).length :=
        (hout_len a).trans (poly_eval_mono outPoly (by omega))
      have htimeF : hf.time.eval (ea a).length ≤ hf.time.eval (pairEnc ea (a, c)).length :=
        poly_eval_mono hf.time (by omega)
      have hbound : (ea a).length + 1 + ((ea a).length + 1) + ((bitEncode c).length + 1) +
          hf.time.eval (ea a).length + ((f a).length + 1) +
          ((bitEncode c).length + 1 + ((delimit (bitEncode (f a))).length + 1)) ≤
          Tpoly.eval (pairEnc ea (a, c)).length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [hDelLen]
        omega
      obtain ⟨n, hn, he⟩ := rIn_mono hchain hbound
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }


private lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := by
  cases b <;> rfl

private lemma bitEncode_prod_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private def dropByStep (s : List Bool × List Bool) : List Bool × List Bool :=
  if s.1.isEmpty then s else (s.1.tail, s.2.tail)

private theorem time_dropByStep : IsPolyTime dropByStep := by
  have hc : IsPolyTime (fun s : List Bool × List Bool => s.1.isEmpty) :=
    isPolyTime_comp' isPolyTime_isEmpty isPolyTime_fst
  have hbr : IsPolyTime (fun s : List Bool × List Bool => (s.1.tail, s.2.tail)) :=
    isPolyTime_pair (isPolyTime_comp' isPolyTime_tail isPolyTime_fst)
      (isPolyTime_comp' isPolyTime_tail isPolyTime_snd)
  convert isPolyTime_ite hc isPolyTime_id hbr using 1
  funext s; rfl

private lemma dropByStep_iter (k : ℕ) (u l : List Bool) :
    dropByStep^[k] (u, l) = (u.drop k, l.drop (min k u.length)) := by
  induction k generalizing u l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      change dropByStep^[k] ([], l) = ([], l.drop 0)
      simpa using ih [] l
    | cons _ u' =>
      change dropByStep^[k] (u', l.tail) = _
      rw [ih u' l.tail]
      simp only [List.drop_succ_cons, List.length_cons, Nat.succ_min_succ, List.drop_tail]

private def dropBy (p : List Bool × List Bool) : List Bool :=
  (dropByStep^[p.1.length] p).2

private lemma dropBy_eq (u l : List Bool) : dropBy (u, l) = l.drop u.length := by
  simp [dropBy, dropByStep_iter]

private theorem time_dropBy : IsPolyTime dropBy := by
  have hiter : IsPolyTime (fun q : (List Bool × List Bool) × List Bool => dropByStep^[q.2.length] q.1) := by
    refine isPolyTime_iterate_bounded dropByStep time_dropByStep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro ⟨⟨u, l⟩, fuel⟩ i _
    rw [dropByStep_iter]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, List.length_drop]
    omega
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' hiter (isPolyTime_pair isPolyTime_id isPolyTime_fst))
  convert h using 1
  funext ⟨u, l⟩; rfl

private def takePadStep (s : List Bool × List Bool × List Bool) : List Bool × List Bool × List Bool :=
  if s.1.isEmpty then s else (s.1.tail, s.2.1.tail, s.2.1.headD false :: s.2.2)

private theorem time_takePadStep : IsPolyTime takePadStep := by
  have hc : IsPolyTime (fun s : List Bool × List Bool × List Bool => s.1.isEmpty) :=
    isPolyTime_comp' isPolyTime_isEmpty isPolyTime_fst
  have hu : IsPolyTime (fun s : List Bool × List Bool × List Bool => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have hl : IsPolyTime (fun s : List Bool × List Bool × List Bool => s.2.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hacc : IsPolyTime (fun s : List Bool × List Bool × List Bool => s.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hcons : IsPolyTime (fun s : List Bool × List Bool × List Bool => s.2.1.headD false :: s.2.2) :=
    isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_comp' isPolyTime_headD hl) hacc)
  have hbr : IsPolyTime (fun s : List Bool × List Bool × List Bool =>
      (s.1.tail, s.2.1.tail, s.2.1.headD false :: s.2.2)) :=
    isPolyTime_pair hu (isPolyTime_pair (isPolyTime_comp' isPolyTime_tail hl) hcons)
  convert isPolyTime_ite hc isPolyTime_id hbr using 1
  funext s; rfl

private lemma takePadStep_len (i : ℕ) (u l acc : List Bool) :
    let res := takePadStep^[i] (u, l, acc)
    res.1.length ≤ u.length ∧ res.2.1.length ≤ l.length ∧ res.2.2.length ≤ acc.length + u.length := by
  induction i generalizing u l acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      have hst : takePadStep ([], l, acc) = ([], l, acc) := rfl
      rw [hst]
      exact ih [] l acc
    | cons b u' =>
      have hst : takePadStep (b :: u', l, acc) = (u', l.tail, l.headD false :: acc) := rfl
      rw [hst]
      have h := ih u' l.tail (l.headD false :: acc)
      simp only [List.length_cons, List.length_tail] at h ⊢
      omega

private lemma takePadStep_exact (u l acc : List Bool) :
    (takePadStep^[u.length] (u, l, acc)).2.2 =
      (List.ofFn fun j : Fin u.length => l[j.val]?.getD false).reverse ++ acc := by
  induction u generalizing l acc with
  | nil => simp
  | cons _ u' ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (takePadStep^[u'.length] (u', l.tail, l.headD false :: acc)).2.2 = _
    rw [ih l.tail (l.headD false :: acc)]
    have hhead : l.headD false = l[0]?.getD false := by cases l <;> rfl
    have hofFn : (List.ofFn fun j : Fin (u'.length + 1) => l[j.val]?.getD false) =
        l.headD false :: (List.ofFn fun j : Fin u'.length => l.tail[j.val]?.getD false) := by
      rw [List.ofFn_succ, hhead]
      congr 1; congr 1; funext j; cases l <;> simp
    rw [hofFn, List.reverse_cons, List.append_assoc, List.singleton_append]

private def takePad (p : List Bool × List Bool) : List Bool :=
  (takePadStep^[p.1.length] (p.1, p.2, [])).2.2.reverse

private lemma takePad_eq (u l : List Bool) :
    takePad (u, l) = List.ofFn fun j : Fin u.length => l[j.val]?.getD false := by
  simp [takePad, takePadStep_exact]

private lemma takePad_eq_take (u l : List Bool) (hle : u.length ≤ l.length) :
    takePad (u, l) = l.take u.length := by
  rw [takePad_eq]
  apply List.ext_getElem
  · simp [hle]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem?_eq_getElem (by omega : i < l.length),
      Option.getD_some]

private theorem time_takePad : IsPolyTime takePad := by
  have hiter : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × List Bool => takePadStep^[q.2.length] q.1) := by
    refine isPolyTime_iterate_bounded takePadStep time_takePadStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) ?_
    intro ⟨⟨u, l, acc⟩, fuel⟩ i _
    have h := takePadStep_len i u l acc
    set res := takePadStep^[i] (u, l, acc)
    have h1 : (bitEncode res).length =
        2 * (3 * res.1.length) + 1 + (2 * (3 * res.2.1.length) + 1 + 3 * res.2.2.length) := by
      rw [← Prod.mk.eta (p := res), bitEncode_prod_len, ← Prod.mk.eta (p := res.2), bitEncode_prod_len,
          bitEncode_list_bool_len, bitEncode_list_bool_len, bitEncode_list_bool_len]
    have h0 : (bitEncode (u, l, acc)).length =
        2 * (3 * u.length) + 1 + (2 * (3 * l.length) + 1 + 3 * acc.length) := by
      simp only [bitEncode_prod_len, bitEncode_list_bool_len]
    have hp := bitEncode_prod_len (u, l, acc) fuel
    rw [h1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hp, h0]
    omega
  have h := isPolyTime_comp' isPolyTime_reverse
    (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' hiter
        (isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const [])))
          isPolyTime_fst))))
  convert h using 1
  funext ⟨u, l⟩; rfl

/-! ### 3. Computing `D = List.replicate (x.length.sqrt / 2) false` in Polynomial Time -/

private def lenBitsStep (s : List Bool × List Bool) : List Bool × List Bool :=
  if s.1.isEmpty then s else (s.1.tail, addBits (s.2, [true]))

private theorem time_lenBitsStep : IsPolyTime lenBitsStep := by
  have hc : IsPolyTime (fun s : List Bool × List Bool => s.1.isEmpty) :=
    isPolyTime_comp' isPolyTime_isEmpty isPolyTime_fst
  have hbr : IsPolyTime (fun s : List Bool × List Bool => (s.1.tail, addBits (s.2, [true]))) :=
    isPolyTime_pair (isPolyTime_comp' isPolyTime_tail isPolyTime_fst)
      (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair isPolyTime_snd (isPolyTime_const [true])))
  convert isPolyTime_ite hc isPolyTime_id hbr using 1
  funext s; rfl

private lemma lenBitsStep_iter (k : ℕ) (xs acc : List Bool) (hacc : acc = encodeNat (val acc)) :
    lenBitsStep^[k] (xs, acc) = (xs.drop k, encodeNat (val acc + min k xs.length)) := by
  induction k generalizing xs acc with
  | zero => simpa using hacc
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      change lenBitsStep^[k] ([], acc) = ([], encodeNat (val acc + 0))
      simpa using ih [] acc hacc
    | cons _ t =>
      change lenBitsStep^[k] (t, addBits (acc, [true])) = _
      have hadd : addBits (acc, [true]) = encodeNat (val acc + 1) := by
        rw [addBits_eq]; rfl
      rw [hadd]
      have hrec := ih t (encodeNat (val acc + 1)) (by rw [val_encodeNat])
      rw [hrec, val_encodeNat]
      simp only [List.drop_succ_cons, List.length_cons, Nat.succ_min_succ]
      congr 2; omega

private lemma encodeNat_length_le_self (n : ℕ) : (encodeNat n).length ≤ n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  exact RSADecArith.encodeNat_length_le h

private lemma lenBitsStep_len_le (i : ℕ) (xs acc : List Bool) :
    (lenBitsStep^[i] (xs, acc)).1.length ≤ xs.length ∧
    (lenBitsStep^[i] (xs, acc)).2.length ≤ acc.length + i := by
  induction i generalizing xs acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have hst : lenBitsStep ([], acc) = ([], acc) := rfl
      rw [hst]
      have h := ih [] acc
      omega
    | cons b t =>
      have hst : lenBitsStep (b :: t, acc) = (t, addBits (acc, [true])) := rfl
      rw [hst]
      have h1 : (addBits (acc, [true])).length ≤ acc.length + 1 := by
        rw [addBits_eq]
        have hlt : val acc + 1 < 2 ^ (acc.length + 1) := by
          have := val_lt_two_pow acc
          rw [pow_succ']
          have : 1 ≤ 2 ^ acc.length := Nat.one_le_pow _ _ (by decide)
          omega
        exact RSADecArith.encodeNat_length_le hlt
      have h := ih t (addBits (acc, [true]))
      simp only [List.length_cons] at h ⊢
      omega

private def lenBits (xs : List Bool) : List Bool :=
  (lenBitsStep^[xs.length] (xs, [])).2

private lemma lenBits_eq (xs : List Bool) : lenBits xs = encodeNat xs.length := by
  unfold lenBits
  rw [lenBitsStep_iter xs.length xs [] rfl]
  simp

private theorem time_lenBits : IsPolyTime lenBits := by
  have hiter : IsPolyTime (fun q : (List Bool × List Bool) × List Bool => lenBitsStep^[q.2.length] q.1) := by
    refine isPolyTime_iterate_bounded lenBitsStep time_lenBitsStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) ?_
    intro ⟨⟨xs, acc⟩, fuel⟩ i hi
    dsimp only at hi
    have h := lenBitsStep_len_le i xs acc
    set res := lenBitsStep^[i] (xs, acc)
    have h1 : (bitEncode res).length = 2 * (3 * res.1.length) + 1 + 3 * res.2.length := by
      rw [← Prod.mk.eta (p := res), bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_list_bool_len]
    have h0 : (bitEncode (xs, acc)).length = 2 * (3 * xs.length) + 1 + 3 * acc.length := by
      simp only [bitEncode_prod_len, bitEncode_list_bool_len]
    have hp : (bitEncode ((xs, acc), fuel)).length = 2 * (bitEncode (xs, acc)).length + 1 + 3 * fuel.length := by
      rw [bitEncode_prod_len, bitEncode_list_bool_len]
    rw [h1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hp, h0]
    omega
  have h := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' hiter (isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_const [])) isPolyTime_id))
  convert h using 1
  funext xs; rfl

-- Compute `D = List.replicate (x.length.sqrt / 2) false`:
-- State: `(nBits, D, kBits)` where each step checks `4 * (k+1)^2 ≤ val nBits`
private def sqrtStep (s : List Bool × List Bool × List Bool) : List Bool × List Bool × List Bool :=
  let nBits := s.1
  let D := s.2.1
  let kBits := s.2.2
  let k1 := addBits (kBits, [true])
  let sq := mulBits (k1, k1)
  let fourSq := mulBits ([false, false, true], sq)
  if leBits (fourSq, nBits) then (nBits, false :: D, k1) else s

private theorem time_sqrtStep : IsPolyTime sqrtStep := by
  let S := List Bool × List Bool × List Bool
  have hn : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have hD : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hk : IsPolyTime (fun s : S => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hk1 : IsPolyTime (fun s : S => addBits (s.2.2, [true])) :=
    isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair hk (isPolyTime_const [true]))
  have hsq : IsPolyTime (fun s : S => mulBits (addBits (s.2.2, [true]), addBits (s.2.2, [true]))) :=
    isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair hk1 hk1)
  have h4sq : IsPolyTime (fun s : S => mulBits ([false, false, true],
      mulBits (addBits (s.2.2, [true]), addBits (s.2.2, [true])))) :=
    isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair (isPolyTime_const [false, false, true]) hsq)
  have hc : IsPolyTime (fun s : S => leBits (mulBits ([false, false, true],
      mulBits (addBits (s.2.2, [true]), addBits (s.2.2, [true]))), s.1)) :=
    isPolyTime_comp' isPolyTime_leBits (isPolyTime_pair h4sq hn)
  have hfD : IsPolyTime (fun s : S => false :: s.2.1) := by
    convert isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) hD) using 1
  have hbr : IsPolyTime (fun s : S => (s.1, false :: s.2.1, addBits (s.2.2, [true]))) :=
    isPolyTime_pair hn (isPolyTime_pair hfD hk1)
  convert isPolyTime_ite hc hbr isPolyTime_id using 1
  funext s; rfl

private lemma sqrtStep_len_le (i : ℕ) (nBits D kBits : List Bool) :
    let res := sqrtStep^[i] (nBits, D, kBits)
    res.1 = nBits ∧ res.2.1.length ≤ D.length + i ∧ res.2.2.length ≤ kBits.length + i := by
  induction i generalizing D kBits with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set k1 := addBits (kBits, [true])
    have hk1_len : k1.length ≤ kBits.length + 1 := by
      dsimp only [k1]; rw [addBits_eq]
      have hlt : val kBits + 1 < 2 ^ (kBits.length + 1) := by
        have := val_lt_two_pow kBits
        rw [pow_succ']
        have : 1 ≤ 2 ^ kBits.length := Nat.one_le_pow _ _ (by decide)
        omega
      exact RSADecArith.encodeNat_length_le hlt
    have hst : sqrtStep (nBits, D, kBits) =
        if leBits (mulBits ([false, false, true], mulBits (k1, k1)), nBits) then
          (nBits, false :: D, k1)
        else (nBits, D, kBits) := rfl
    rw [hst]
    split_ifs
    · have h := ih (false :: D) k1
      simp only [List.length_cons] at h ⊢
      exact ⟨h.1, by omega, by omega⟩
    · have h := ih D kBits
      exact ⟨h.1, by omega, by omega⟩

private lemma sqrtStep_exact (steps : ℕ) (n k : ℕ) (hk : k ≤ n.sqrt / 2) :
    sqrtStep^[steps] (encodeNat n, List.replicate k false, encodeNat k) =
      (encodeNat n, List.replicate (min (k + steps) (n.sqrt / 2)) false,
        encodeNat (min (k + steps) (n.sqrt / 2))) := by
  induction steps generalizing k with
  | zero => simp [hk]
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    have h4 : val [false, false, true] = 4 := rfl
    have hk1 : addBits (encodeNat k, [true]) = encodeNat (k + 1) := by
      rw [addBits_eq, val_encodeNat]; rfl
    have hsq : mulBits (encodeNat (k + 1), encodeNat (k + 1)) = encodeNat ((k + 1) * (k + 1)) := by
      rw [mulBits_eq, val_encodeNat]
    have h4sq : mulBits ([false, false, true], encodeNat ((k + 1) * (k + 1))) =
        encodeNat (4 * ((k + 1) * (k + 1))) := by
      rw [mulBits_eq, val_encodeNat, h4]
    have hle_iff : 4 * ((k + 1) * (k + 1)) ≤ n ↔ k + 1 ≤ n.sqrt / 2 := by
      constructor
      · intro h
        have h2 : (2 * (k + 1)) * (2 * (k + 1)) ≤ n := by linarith
        have hs : 2 * (k + 1) ≤ n.sqrt := Nat.le_sqrt.mpr h2
        omega
      · intro h
        have h2 : 2 * (k + 1) ≤ n.sqrt := by omega
        have h3 := (Nat.mul_self_le_mul_self h2).trans (Nat.sqrt_le n)
        linarith
    have hstep : sqrtStep (encodeNat n, List.replicate k false, encodeNat k) =
        if k + 1 ≤ n.sqrt / 2 then
          (encodeNat n, List.replicate (k + 1) false, encodeNat (k + 1))
        else (encodeNat n, List.replicate k false, encodeNat k) := by
      unfold sqrtStep
      dsimp only
      rw [hk1, hsq, h4sq, leBits_eq, val_encodeNat, val_encodeNat]
      by_cases h : k + 1 ≤ n.sqrt / 2
      · have htrue : decide (4 * ((k + 1) * (k + 1)) ≤ n) = true := decide_eq_true (hle_iff.mpr h)
        rw [if_pos htrue, if_pos h, List.replicate_succ]
      · have hfalse : decide (4 * ((k + 1) * (k + 1)) ≤ n) = false :=
          decide_eq_false (fun hc => h (hle_iff.mp hc))
        rw [if_neg (by rw [hfalse]; decide), if_neg h]
    rw [hstep]
    split_ifs with hlt
    · rw [ih (k + 1) hlt]
      have hm : min (k + 1 + s) (n.sqrt / 2) = min (k + (s + 1)) (n.sqrt / 2) := by omega
      rw [hm]
    · have hkeq : k = n.sqrt / 2 := by omega
      rw [ih k hk]
      have hm : min (k + s) (n.sqrt / 2) = min (k + (s + 1)) (n.sqrt / 2) := by omega
      rw [hm]

private def halfSqrtUnary (x : List Bool) : List Bool :=
  (sqrtStep^[x.length] (lenBits x, [], [])).2.1

private lemma halfSqrtUnary_eq (x : List Bool) :
    halfSqrtUnary x = List.replicate (x.length.sqrt / 2) false := by
  unfold halfSqrtUnary
  rw [lenBits_eq]
  have h := sqrtStep_exact x.length x.length 0 (Nat.zero_le _)
  change (sqrtStep^[x.length] (encodeNat x.length, List.replicate 0 false, encodeNat 0)).2.1 = _
  rw [h]
  have hle : x.length.sqrt / 2 ≤ x.length := (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  simp [min_eq_right hle]

private theorem time_halfSqrtUnary : IsPolyTime halfSqrtUnary := by
  have hiter : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × List Bool => sqrtStep^[q.2.length] q.1) := by
    refine isPolyTime_iterate_bounded sqrtStep time_sqrtStep (Polynomial.C 6 * Polynomial.X + Polynomial.C 20) ?_
    intro ⟨⟨nB, D, kB⟩, fuel⟩ i hi
    dsimp only at hi
    have h := sqrtStep_len_le i nB D kB
    set res := sqrtStep^[i] (nB, D, kB)
    have h1 : (bitEncode res).length =
        2 * (3 * res.1.length) + 1 + (2 * (3 * res.2.1.length) + 1 + 3 * res.2.2.length) := by
      rw [← Prod.mk.eta (p := res), bitEncode_prod_len, ← Prod.mk.eta (p := res.2), bitEncode_prod_len,
          bitEncode_list_bool_len, bitEncode_list_bool_len, bitEncode_list_bool_len]
    have h0 : (bitEncode (nB, D, kB)).length =
        2 * (3 * nB.length) + 1 + (2 * (3 * D.length) + 1 + 3 * kB.length) := by
      simp only [bitEncode_prod_len, bitEncode_list_bool_len]
    have hp : (bitEncode ((nB, D, kB), fuel)).length =
        2 * (bitEncode (nB, D, kB)).length + 1 + 3 * fuel.length := by
      rw [bitEncode_prod_len, bitEncode_list_bool_len]
    rw [h1, h.1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hp, h0]
    omega
  have h := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' hiter
      (isPolyTime_pair (isPolyTime_pair time_lenBits (isPolyTime_const ([], []))) isPolyTime_id)))
  convert h using 1
  funext x; rfl

/-! ### 4. Computing `List.ofFn (fun j : Fin d => (score d a mask).testBit j.val)` in Poly-Time -/

abbrev SumState := (List Bool × List Bool) × (List Bool × List Bool)

-- State = `((D, remA), (remMask, acc))`
private def sumStep (s : SumState) : SumState :=
  let D := s.1.1
  let remA := s.1.2
  let remM := s.2.1
  let acc := s.2.2
  let coeff := takePad (D, remA)
  let nextA := dropBy (D, remA)
  let nextAcc := if remM.headD false then takePad (D, addBits (acc, coeff)) else acc
  ((D, nextA), (remM.tail, nextAcc))

private theorem time_sumStep : IsPolyTime sumStep := by
  have hD : IsPolyTime (fun s : SumState => s.1.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have hA : IsPolyTime (fun s : SumState => s.1.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have hM : IsPolyTime (fun s : SumState => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hacc : IsPolyTime (fun s : SumState => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hcoeff := isPolyTime_comp' time_takePad (isPolyTime_pair hD hA)
  have hnextA := isPolyTime_comp' time_dropBy (isPolyTime_pair hD hA)
  have hsum := isPolyTime_comp' time_takePad
    (isPolyTime_pair hD (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair hacc hcoeff)))
  have hnextAcc := isPolyTime_ite (isPolyTime_comp' isPolyTime_headD hM) hsum hacc
  exact isPolyTime_pair (isPolyTime_pair hD hnextA)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_tail hM) hnextAcc)

private lemma sumStep_len_le (i : ℕ) (D remA remM acc : List Bool) :
    let res := sumStep^[i] ((D, remA), (remM, acc))
    res.1.1 = D ∧ res.1.2.length ≤ remA.length ∧ res.2.1.length ≤ remM.length ∧
    res.2.2.length ≤ max acc.length D.length := by
  induction i generalizing remA remM acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : sumStep ((D, remA), (remM, acc)) =
        ((D, dropBy (D, remA)), (remM.tail,
          if remM.headD false then takePad (D, addBits (acc, takePad (D, remA))) else acc)) := rfl
    rw [hstep]
    have hdrop : (dropBy (D, remA)).length ≤ remA.length := by rw [dropBy_eq]; simp [List.length_drop]
    have hacc_len : (if remM.headD false then takePad (D, addBits (acc, takePad (D, remA))) else acc).length ≤
        max acc.length D.length := by
      split_ifs
      · rw [takePad_eq, List.length_ofFn]; exact le_max_right _ _
      · exact le_max_left _ _
    have h := ih (dropBy (D, remA)) remM.tail
      (if remM.headD false then takePad (D, addBits (acc, takePad (D, remA))) else acc)
    refine ⟨h.1, h.2.1.trans hdrop, h.2.2.1.trans (by simp), ?_⟩
    have := h.2.2.2
    omega

private lemma val_ofFn_getElem (d : ℕ) (l : List Bool) :
    val (List.ofFn fun j : Fin d => l[j.val]?.getD false) =
      ∑ j ∈ Finset.range d, (l[j]?.getD false).toNat * 2 ^ j := by
  induction d generalizing l with
  | zero => simp [val]
  | succ d ih =>
    rw [List.ofFn_succ, val_cons, Finset.sum_range_succ']
    simp only [Fin.val_succ, Fin.val_zero]
    have htail : (List.ofFn fun j : Fin d => l[j.val + 1]?.getD false) =
        (List.ofFn fun j : Fin d => l.tail[j.val]?.getD false) := by
      congr 1; funext j; cases l <;> simp
    rw [htail, ih l.tail]
    have hsum : ∑ j ∈ Finset.range d, (l.tail[j]?.getD false).toNat * 2 ^ j =
        ∑ j ∈ Finset.range d, (l[j + 1]?.getD false).toNat * 2 ^ j := by
      apply Finset.sum_congr rfl; intro j _; cases l <;> simp
    rw [hsum]
    have h2 : 2 * ∑ j ∈ Finset.range d, (l[j + 1]?.getD false).toNat * 2 ^ j =
        ∑ j ∈ Finset.range d, (l[j + 1]?.getD false).toNat * 2 ^ (j + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    rw [h2]
    cases l[0]?.getD false <;> simp <;> ring

private lemma val_ofFn_testBit (d n : ℕ) :
    val (List.ofFn fun j : Fin d => n.testBit j.val) = n % 2 ^ d := by
  induction d generalizing n with
  | zero => simp [val, Nat.mod_one]
  | succ d ih =>
    rw [List.ofFn_succ, val_cons]
    simp only [Fin.val_succ, Fin.val_zero]
    have h1 : (List.ofFn fun j : Fin d => n.testBit (j.val + 1)) =
        List.ofFn fun j : Fin d => (n / 2).testBit j.val := by
      congr 1; funext j; simp [Nat.testBit_succ]
    rw [h1, ih (n / 2), Nat.testBit_zero, pow_succ']
    have hmod : n % (2 * 2 ^ d) = 2 * ((n / 2) % 2 ^ d) + n % 2 := by
      have hlt : 2 * ((n / 2) % 2 ^ d) + n % 2 < 2 * 2 ^ d := by
        have := Nat.mod_lt (n / 2) (by positivity : 0 < 2 ^ d)
        omega
      have hdiv1 := Nat.div_add_mod (n / 2) (2 ^ d)
      have hdiv2 := Nat.div_add_mod n 2
      have hrec : n = (2 * 2 ^ d) * (n / 2 / 2 ^ d) + (2 * ((n / 2) % 2 ^ d) + n % 2) := by
        nlinarith
      conv_lhs => rw [hrec]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    cases hn : decide (n % 2 = 1) with
    | false =>
      have : n % 2 = 0 := by simp at hn; omega
      simp [hmod, this]
    | true =>
      have : n % 2 = 1 := by simpa using hn
      simp [hmod, this]

private lemma val_takePad_eq_mod (D l : List Bool) :
    val (takePad (D, l)) = val l % 2 ^ D.length := by
  rw [takePad_eq]
  have hbit : ∀ (k : ℕ) (l : List Bool), l[k]?.getD false = (val l).testBit k := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons b t ih =>
      rw [val_cons]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.getD_some, Nat.testBit_zero]
        cases b <;> simp [Nat.mul_add_mod]
      | succ k =>
        simp only [List.getElem?_cons_succ, Nat.testBit_succ]
        have hdiv : (2 * val t + cond b 1 0) / 2 = val t := by cases b <;> simp <;> omega
        rw [hdiv]
        exact ih k
  have heq : (List.ofFn fun j : Fin D.length => l[j.val]?.getD false) =
      List.ofFn fun j : Fin D.length => (val l).testBit j.val := by
    congr 1; funext j; exact hbit j.val l
  rw [heq, val_ofFn_testBit]

private lemma sumStep_iter_spec (k : ℕ) (D remA remM acc : List Bool) (hacc_len : acc.length = D.length) :
    let res := sumStep^[k] ((D, remA), (remM, acc))
    res.2.2.length = D.length ∧
    val res.2.2 = (val acc +
      ∑ i ∈ Finset.range k, (remM[i]?.getD false).toNat *
        ∑ j ∈ Finset.range D.length, (remA[i * D.length + j]?.getD false).toNat * 2 ^ j) % 2 ^ D.length := by
  induction k generalizing remA remM acc with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨hacc_len, (Nat.mod_eq_of_lt (by rw [← hacc_len]; exact val_lt_two_pow acc)).symm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set nextAcc := if remM.headD false then takePad (D, addBits (acc, takePad (D, remA))) else acc
    have hst : sumStep ((D, remA), (remM, acc)) = ((D, dropBy (D, remA)), (remM.tail, nextAcc)) := rfl
    rw [hst]
    have hnext_len : nextAcc.length = D.length := by
      dsimp only [nextAcc]
      split_ifs
      · rw [takePad_eq, List.length_ofFn]
      · exact hacc_len
    have hnext_val : val nextAcc = (val acc +
        (remM[0]?.getD false).toNat *
          ∑ j ∈ Finset.range D.length, (remA[j]?.getD false).toNat * 2 ^ j) % 2 ^ D.length := by
      have hhead : remM.headD false = remM[0]?.getD false := by cases remM <;> rfl
      dsimp only [nextAcc]
      rw [hhead]
      cases remM[0]?.getD false
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, add_zero]
        exact (Nat.mod_eq_of_lt (by rw [← hacc_len]; exact val_lt_two_pow acc)).symm
      · simp only [↓reduceIte, Bool.toNat_true, one_mul]
        rw [val_takePad_eq_mod, addBits_eq, val_encodeNat, takePad_eq, val_ofFn_getElem]
    have hrec := ih (dropBy (D, remA)) remM.tail nextAcc hnext_len
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2, hnext_val, Nat.mod_add_mod, Finset.sum_range_succ']
    have hsum_shift : ∑ i ∈ Finset.range k, (remM.tail[i]?.getD false).toNat *
          ∑ j ∈ Finset.range D.length, ((dropBy (D, remA))[i * D.length + j]?.getD false).toNat * 2 ^ j =
        ∑ i ∈ Finset.range k, (remM[i + 1]?.getD false).toNat *
          ∑ j ∈ Finset.range D.length, (remA[(i + 1) * D.length + j]?.getD false).toNat * 2 ^ j := by
      apply Finset.sum_congr rfl
      intro i _
      have hm : remM.tail[i]? = remM[i + 1]? := by cases remM <;> simp
      rw [hm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [dropBy_eq, List.getElem?_drop, show D.length + (i * D.length + j) = (i + 1) * D.length + j by ring]
    rw [hsum_shift]
    congr 1
    simp [add_assoc, add_left_comm, add_comm]

private theorem time_runSum :
    IsPolyTime (fun q : SumState × List Bool => sumStep^[q.2.length] q.1) := by
  refine isPolyTime_iterate_bounded sumStep time_sumStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 20) ?_
  intro ⟨⟨⟨D, remA⟩, ⟨remM, acc⟩⟩, fuel⟩ i _
  have h := sumStep_len_le i D remA remM acc
  set res := sumStep^[i] ((D, remA), (remM, acc))
  have h1 : (bitEncode res).length =
      2 * (2 * (3 * res.1.1.length) + 1 + 3 * res.1.2.length) + 1 +
      (2 * (3 * res.2.1.length) + 1 + 3 * res.2.2.length) := by
    rw [← Prod.mk.eta (p := res), bitEncode_prod_len, ← Prod.mk.eta (p := res.1), bitEncode_prod_len,
        ← Prod.mk.eta (p := res.2), bitEncode_prod_len, bitEncode_list_bool_len,
        bitEncode_list_bool_len, bitEncode_list_bool_len, bitEncode_list_bool_len]
  have h0 : (bitEncode ((D, remA), (remM, acc))).length =
      2 * (2 * (3 * D.length) + 1 + 3 * remA.length) + 1 +
      (2 * (3 * remM.length) + 1 + 3 * acc.length) := by
    simp only [bitEncode_prod_len, bitEncode_list_bool_len]
  have hp := bitEncode_prod_len ((D, remA), (remM, acc)) fuel
  have hacc' : res.2.2.length ≤ acc.length + D.length := by have := h.2.2.2; omega
  rw [h1, h.1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hp, h0]
  omega


private lemma val_replicate_false (k : ℕ) : val (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val_cons, ih]

private lemma list_bool_eq_of_val_eq (u v : List Bool) (hl : u.length = v.length) (hv : val u = val v) :
    u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp at hl ⊢
  | cons a u' ih =>
    cases v with
    | nil => simp at hl
    | cons b v' =>
      simp only [val_cons] at hv
      have hab : a = b := by
        have hmod := congrArg (· % 2) hv
        cases a <;> cases b <;> simp [Nat.mul_add_mod] at hmod ⊢
      subst hab
      have huv : val u' = val v' := by cases a <;> simp at hv <;> omega
      rw [ih v' (by simp at hl; omega) huv]



/- ### 2. 4-field `enc4 → bitEncode` and 3-field `bitEncode → pairEnc` adapters -/

abbrev B := List Bool
abbrev B3 := B × B × B
abbrev B4 := B × B × B × B

private def inputF (p : ℕ × B × B) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

private def encT (p : ℕ × B × B × B) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some

private def enc3 (q : B3) : List (Option Bool) :=
  q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++ q.2.2.map some

private def enc4 (q : B4) : List (Option Bool) :=
  q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++ q.2.2.1.map some ++ [none] ++ q.2.2.2.map some

private abbrev enc4Gamma : Fin 3 → Type
  | ⟨0, _⟩ => Option Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool

private def stkE4 (s0 : List (Option Bool)) (s1 s2 : List Bool) : (k : Fin 3) → List (enc4Gamma k)
  | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2

private lemma stkE4_upd0 (s0 s0' : List (Option Bool)) (s1 s2 : List Bool) :
    Function.update (stkE4 s0 s1 s2) 0 s0' = stkE4 s0' s1 s2 := by funext k; fin_cases k <;> rfl
private lemma stkE4_upd1 (s0 : List (Option Bool)) (s1 s1' s2 : List Bool) :
    Function.update (stkE4 s0 s1 s2) 1 s1' = stkE4 s0 s1' s2 := by funext k; fin_cases k <;> rfl
private lemma stkE4_upd2 (s0 : List (Option Bool)) (s1 s2 s2' : List Bool) :
    Function.update (stkE4 s0 s1 s2) 2 s2' = stkE4 s0 s1 s2' := by funext k; fin_cases k <;> rfl

private def readField4 (cur next : Fin 5) : TM2.Stmt enc4Gamma (Fin 5) (Option (Option Bool)) :=
  .pop 0 (fun _ o => o)
    (.branch (fun v => match v with | some (some _) => true | _ => false)
      (.push 1 (fun _ => true) (.push 1 (fun _ => true) (.push 1 (fun _ => true)
        (.push 1 (fun v => match v with | some (some b) => b | _ => false)
          (.push 1 (fun _ => true) (.push 1 (fun _ => false) (.goto fun _ => cur)))))))
      (.push 1 (fun _ => false) (.goto fun _ => next)))

private abbrev enc4TM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := enc4Gamma
  Λ := Fin 5
  main := 0
  σ := Option (Option Bool)
  initialState := none
  m
    | ⟨0, _⟩ => readField4 0 1
    | ⟨1, _⟩ => readField4 1 2
    | ⟨2, _⟩ => readField4 2 3
    | ⟨3, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => match v with | some (some _) => true | _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (some b) => b | _ => false)
              (.push 1 (fun _ => false) (.goto fun _ => 3))))
          (.load (fun _ => none) (.goto fun _ => 4)))
    | ⟨4, _⟩ =>
      .pop 1 (fun _ o => o.map some)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => match v with | some (some b) => b | _ => false) (.goto fun _ => 4))
          (.load (fun _ => none) .halt))

private lemma enc4_readField (cur next : Fin 5) (hcur : enc4TM.m cur = readField4 cur next)
    (xs : List Bool) (rest : List (Option Bool)) (acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind enc4TM.step)^[n] (some ⟨some cur, v, stkE4 (xs.map some ++ [none] ++ rest) acc []⟩) =
        some ⟨some next, some none, stkE4 rest ((delimit (bitEncode xs)).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change some (TM2.stepAux (enc4TM.m cur) v (stkE4 (none :: rest) acc [])) = _
    rw [hcur]
    simp only [readField4, TM2.stepAux, stkE4, List.head?_cons, List.tail_cons, cond_false, stkE4_upd0, stkE4_upd1]; rfl
  | cons b t ih =>
    have h1 : enc4TM.step ⟨some cur, v, stkE4 (some b :: (t.map some ++ [none] ++ rest)) acc []⟩ =
        some ⟨some cur, some (some b),
          stkE4 (t.map some ++ [none] ++ rest) (false :: true :: b :: true :: true :: true :: acc) []⟩ := by
      change some (TM2.stepAux (enc4TM.m cur) v (stkE4 (some b :: (t.map some ++ [none] ++ rest)) acc [])) = _
      rw [hcur]
      simp only [readField4, TM2.stepAux, stkE4, List.head?_cons, List.tail_cons, cond_true, stkE4_upd0, stkE4_upd1]; rfl
    have h2 := ih (false :: true :: b :: true :: true :: true :: acc) (some (some b))
    have hcat : (delimit (bitEncode t)).reverse ++ false :: true :: b :: true :: true :: true :: acc =
        (delimit (bitEncode (b :: t))).reverse ++ acc := by
      rw [delimit_bitEncode_cons]; simp [List.reverse_cons, List.append_assoc]
    rw [hcat] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma enc4_readLast (xs acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind enc4TM.step)^[n] (some ⟨some (3 : Fin 5), v, stkE4 (xs.map some) acc []⟩) =
        some ⟨some (4 : Fin 5), none, stkE4 [] ((bitEncode xs).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change enc4TM.step ⟨some (3 : Fin 5), v, stkE4 [] acc []⟩ = some ⟨some (4 : Fin 5), none, stkE4 [] acc []⟩
    simp only [FinTM2.step, TM2.step, enc4TM, TM2.stepAux, stkE4, List.head?_nil, List.tail_nil, cond_false, stkE4_upd0]; rfl
  | cons b t ih =>
    have h1 : enc4TM.step ⟨some (3 : Fin 5), v, stkE4 (some b :: t.map some) acc []⟩ =
        some ⟨some (3 : Fin 5), some (some b), stkE4 (t.map some) (false :: b :: true :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, enc4TM, TM2.stepAux, stkE4, List.head?_cons, List.tail_cons, cond_true, stkE4_upd0, stkE4_upd1]; rfl
    have h2 := ih (false :: b :: true :: acc) (some (some b))
    have hcat : (bitEncode t).reverse ++ false :: b :: true :: acc = (bitEncode (b :: t)).reverse ++ acc := by
      change (bitEncode t).reverse ++ false :: b :: true :: acc = (true :: b :: false :: bitEncode t).reverse ++ acc
      simp [List.reverse_cons, List.append_assoc]
    rw [hcat] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma enc4_revOut (xs acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind enc4TM.step)^[n] (some ⟨some (4 : Fin 5), v, stkE4 [] xs acc⟩) =
        some (haltList enc4TM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change enc4TM.step ⟨some (4 : Fin 5), v, stkE4 [] [] acc⟩ = some (haltList enc4TM acc)
    simp only [FinTM2.step, TM2.step, enc4TM, TM2.stepAux, stkE4, List.head?_nil, List.tail_nil,
      Option.map_none, Option.isSome_none, cond_false, stkE4_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons b t ih =>
    have h1 : enc4TM.step ⟨some (4 : Fin 5), v, stkE4 [] (b :: t) acc⟩ =
        some ⟨some (4 : Fin 5), some (some b), stkE4 [] t (b :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, enc4TM, TM2.stepAux, stkE4, List.head?_cons, List.tail_cons,
        Option.map_some, Option.isSome_some, cond_true, stkE4_upd1, stkE4_upd2]; rfl
    have h2 := ih (b :: acc) (some (some b))
    rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private theorem enc4ToBitEncode_poly :
    Nonempty (TM2ComputableInPolyTime enc4 (bitEncode : B4 → List Bool) id) := by
  refine ⟨{
    tm := enc4TM
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 7 * Polynomial.X + Polynomial.C 10
    outputsFun := fun q => Classical.choice (by
      rcases q with ⟨q1, q2, q3, q4⟩
      change Nonempty (EvalsToInTime enc4TM.step
        (initList enc4TM (List.map id (enc4 (q1, q2, q3, q4))))
        (some (haltList enc4TM (List.map id (bitEncode (q1, q2, q3, q4)))))
        ((Polynomial.C 7 * Polynomial.X + Polynomial.C 10).eval (enc4 (q1, q2, q3, q4)).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hAssoc : enc4 (q1, q2, q3, q4) =
          q1.map some ++ [none] ++ (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) := by
        simp [enc4, List.append_assoc]
      have hinit : initList enc4TM (enc4 (q1, q2, q3, q4)) =
          ⟨some (0 : Fin 5), none, stkE4 (q1.map some ++ [none] ++ (q2.map some ++ [none] ++
            (q3.map some ++ [none] ++ q4.map some))) [] []⟩ := by
        rw [← hAssoc]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := enc4_readField 0 1 rfl q1 (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) [] none
      have h1 := enc4_readField 1 2 rfl q2 (q3.map some ++ [none] ++ q4.map some)
        ((delimit (bitEncode q1)).reverse ++ []) (some none)
      have h2 := enc4_readField 2 3 rfl q3 (q4.map some)
        ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])) (some none)
      have h3 := enc4_readLast q4
        ((delimit (bitEncode q3)).reverse ++ ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])))
        (some none)
      have hBe : bitEncode (q1, q2, q3, q4) =
          delimit (bitEncode q1) ++ delimit (bitEncode q2) ++ delimit (bitEncode q3) ++ bitEncode q4 := by
        change delimit (bitEncode q1) ++ (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode q4)) = _
        simp [List.append_assoc]
      have hRevEq : (bitEncode q4).reverse ++ ((delimit (bitEncode q3)).reverse ++
          ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ []))) =
          (bitEncode (q1, q2, q3, q4)).reverse := by
        rw [hBe]; simp [List.reverse_append, List.append_assoc]
      rw [hRevEq] at h3
      have h4 := enc4_revOut (bitEncode (q1, q2, q3, q4)).reverse [] none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4
      have hBeLen : (bitEncode (q1, q2, q3, q4)).length =
          6 * q1.length + 1 + (6 * q2.length + 1) + (6 * q3.length + 1) + 3 * q4.length := by
        rw [hBe]; simp only [List.length_append, length_delimit, bitEncode_list_bool_len]; omega
      have hEncLen : (enc4 (q1, q2, q3, q4)).length = q1.length + q2.length + q3.length + q4.length + 3 := by
        simp [enc4]; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := 7 * (enc4 (q1, q2, q3, q4)).length + 10)
        hchain (by rw [hBeLen, hEncLen]; omega)
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

-- 3-field `bitEncode : B × B × B × γ → List Bool` to `pairEnc enc3`:
private abbrev b2p3Gamma : Fin 3 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Option (Option Bool)
  | ⟨2, _⟩ => Option (Option Bool)

private def stkP3 (s0 : List Bool) (s1 s2 : List (Option (Option Bool))) :
    (k : Fin 3) → List (b2p3Gamma k)
  | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2

private lemma stkP3_upd0 (s0 s0' : List Bool) (s1 s2 : List (Option (Option Bool))) :
    Function.update (stkP3 s0 s1 s2) 0 s0' = stkP3 s0' s1 s2 := by funext k; fin_cases k <;> rfl
private lemma stkP3_upd1 (s0 : List Bool) (s1 s1' s2 : List (Option (Option Bool))) :
    Function.update (stkP3 s0 s1 s2) 1 s1' = stkP3 s0 s1' s2 := by funext k; fin_cases k <;> rfl
private lemma stkP3_upd2 (s0 : List Bool) (s1 s2 s2' : List (Option (Option Bool))) :
    Function.update (stkP3 s0 s1 s2) 2 s2' = stkP3 s0 s1 s2' := by funext k; fin_cases k <;> rfl

private def decodeDelimit3 (cur next : Fin 5) (sep : Option (Option Bool)) :
    TM2.Stmt b2p3Gamma (Fin 5) (Option (Option (Option Bool))) :=
  .pop 0 (fun _ o => o.map (fun b => some (some b)))
    (.branch (fun v => match v with | some (some (some true)) => true | _ => false)
      (.pop 0 (fun _ _ => none)
        (.pop 0 (fun _ _ => none)
          (.pop 0 (fun _ o => o.map (fun b => some (some b)))
            (.pop 0 (fun v _ => v)
              (.pop 0 (fun v _ => v)
                (.push 1 (fun v => match v with | some x => x | _ => none)
                  (.goto fun _ => cur)))))))
      (.push 1 (fun _ => sep) (.goto fun _ => next)))

private abbrev b2p3TM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := b2p3Gamma
  Λ := Fin 5
  main := 0
  σ := Option (Option (Option Bool))
  initialState := none
  m
    | ⟨0, _⟩ => decodeDelimit3 0 1 (some none)
    | ⟨1, _⟩ => decodeDelimit3 1 2 (some none)
    | ⟨2, _⟩ => decodeDelimit3 2 3 none
    | ⟨3, _⟩ =>
      .pop 0 (fun _ o => o.map (fun b => some (some b)))
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => match v with | some x => x | _ => none) (.goto fun _ => 3))
          (.load (fun _ => none) (.goto fun _ => 4)))
    | ⟨4, _⟩ =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => match v with | some x => x | _ => none) (.goto fun _ => 4))
          (.load (fun _ => none) .halt))

private lemma b2p3_readField (cur next : Fin 5) (sep : Option (Option Bool))
    (hcur : b2p3TM.m cur = decodeDelimit3 cur next sep)
    (xs rest : List Bool) (acc : List (Option (Option Bool))) (v : Option (Option (Option Bool))) :
    ∃ n ≤ xs.length + 1,
      (flip bind b2p3TM.step)^[n] (some ⟨some cur, v, stkP3 (delimit (bitEncode xs) ++ rest) acc []⟩) =
        some ⟨some next, some (some (some false)),
          stkP3 rest (sep :: (xs.map (fun b => some (some b))).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    rw [delimit_bitEncode_nil]
    change some (TM2.stepAux (b2p3TM.m cur) v (stkP3 (false :: rest) acc [])) = _
    rw [hcur]
    simp only [decodeDelimit3, TM2.stepAux, stkP3, List.head?_cons, List.tail_cons, Option.map_some,
      cond_false, stkP3_upd0, stkP3_upd1]; rfl
  | cons b t ih =>
    rw [delimit_bitEncode_cons]
    have h1 : b2p3TM.step ⟨some cur, v,
        stkP3 (true :: true :: true :: b :: true :: false :: (delimit (bitEncode t) ++ rest)) acc []⟩ =
        some ⟨some cur, some (some (some b)),
          stkP3 (delimit (bitEncode t) ++ rest) (some (some b) :: acc) []⟩ := by
      change some (TM2.stepAux (b2p3TM.m cur) v
        (stkP3 (true :: true :: true :: b :: true :: false :: (delimit (bitEncode t) ++ rest)) acc [])) = _
      rw [hcur]
      simp only [decodeDelimit3, TM2.stepAux, stkP3, List.head?_cons, List.tail_cons, Option.map_some,
        cond_true, stkP3_upd0, stkP3_upd1]; rfl
    have h2 := ih (some (some b) :: acc) (some (some (some b)))
    have hcat : sep :: (t.map (fun b => some (some b))).reverse ++ some (some b) :: acc =
        sep :: ((b :: t).map (fun b => some (some b))).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hcat] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma b2p3_readSide (xs : List Bool) (acc : List (Option (Option Bool)))
    (v : Option (Option (Option Bool))) :
    ∃ n ≤ xs.length + 1,
      (flip bind b2p3TM.step)^[n] (some ⟨some (3 : Fin 5), v, stkP3 xs acc []⟩) =
        some ⟨some (4 : Fin 5), none, stkP3 [] ((xs.map (fun b => some (some b))).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change b2p3TM.step ⟨some (3 : Fin 5), v, stkP3 [] acc []⟩ = some ⟨some (4 : Fin 5), none, stkP3 [] acc []⟩
    simp only [FinTM2.step, TM2.step, b2p3TM, TM2.stepAux, stkP3, List.head?_nil, List.tail_nil,
      Option.map_none, Option.isSome_none, cond_false, stkP3_upd0]; rfl
  | cons b t ih =>
    have h1 : b2p3TM.step ⟨some (3 : Fin 5), v, stkP3 (b :: t) acc []⟩ =
        some ⟨some (3 : Fin 5), some (some (some b)), stkP3 t (some (some b) :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, b2p3TM, TM2.stepAux, stkP3, List.head?_cons, List.tail_cons,
        Option.map_some, Option.isSome_some, cond_true, stkP3_upd0, stkP3_upd1]; rfl
    have h2 := ih (some (some b) :: acc) (some (some (some b)))
    rw [show (t.map (fun b => some (some b))).reverse ++ some (some b) :: acc =
      ((b :: t).map (fun b => some (some b))).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma b2p3_revOut (xs acc : List (Option (Option Bool))) (v : Option (Option (Option Bool))) :
    ∃ n ≤ xs.length + 1,
      (flip bind b2p3TM.step)^[n] (some ⟨some (4 : Fin 5), v, stkP3 [] xs acc⟩) =
        some (haltList b2p3TM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change b2p3TM.step ⟨some (4 : Fin 5), v, stkP3 [] [] acc⟩ = some (haltList b2p3TM acc)
    simp only [FinTM2.step, TM2.step, b2p3TM, TM2.stepAux, stkP3, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, stkP3_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons x t ih =>
    have h1 : b2p3TM.step ⟨some (4 : Fin 5), v, stkP3 [] (x :: t) acc⟩ =
        some ⟨some (4 : Fin 5), some x, stkP3 [] t (x :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, b2p3TM, TM2.stepAux, stkP3, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, stkP3_upd1, stkP3_upd2]; rfl
    have h2 := ih (x :: acc) (some x)
    rw [show t.reverse ++ x :: acc = (x :: t).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private theorem bitEncodeToPairEnc3_poly {γ : Type} [BitstringEncoding γ] :
    Nonempty (TM2ComputableInPolyTime
      (bitEncode : B × B × B × γ → List Bool)
      (fun p : B × B × B × γ => pairEnc enc3 ((p.1, p.2.1, p.2.2.1), p.2.2.2))
      id) := by
  refine ⟨{
    tm := b2p3TM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Option (Option Bool))
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 10
    outputsFun := fun p => Classical.choice (by
      rcases p with ⟨q1, q2, q3, side⟩
      set out := pairEnc enc3 ((q1, q2, q3), side)
      change Nonempty (EvalsToInTime b2p3TM.step
        (initList b2p3TM (List.map id (bitEncode (q1, q2, q3, side))))
        (some (haltList b2p3TM (List.map id out)))
        ((Polynomial.C 3 * Polynomial.X + Polynomial.C 10).eval (bitEncode (q1, q2, q3, side)).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hBe : bitEncode (q1, q2, q3, side) =
          delimit (bitEncode q1) ++ (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode side)) := rfl
      have hinit : initList b2p3TM (bitEncode (q1, q2, q3, side)) =
          ⟨some (0 : Fin 5), none, stkP3 (delimit (bitEncode q1) ++
            (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode side))) [] []⟩ := by
        rw [← hBe]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := b2p3_readField 0 1 (some none) rfl q1
        (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode side)) [] none
      have h1 := b2p3_readField 1 2 (some none) rfl q2
        (delimit (bitEncode q3) ++ bitEncode side)
        (some none :: (q1.map (fun b => some (some b))).reverse ++ []) (some (some (some false)))
      have h2 := b2p3_readField 2 3 none rfl q3 (bitEncode side)
        (some none :: (q2.map (fun b => some (some b))).reverse ++
          (some none :: (q1.map (fun b => some (some b))).reverse ++ [])) (some (some (some false)))
      have h3 := b2p3_readSide (bitEncode side)
        (none :: (q3.map (fun b => some (some b))).reverse ++
          (some none :: (q2.map (fun b => some (some b))).reverse ++
            (some none :: (q1.map (fun b => some (some b))).reverse ++ []))) (some (some (some false)))
      have houtRev : ((bitEncode side).map (fun b => some (some b))).reverse ++
          (none :: (q3.map (fun b => some (some b))).reverse ++
            (some none :: (q2.map (fun b => some (some b))).reverse ++
              (some none :: (q1.map (fun b => some (some b))).reverse ++ []))) = out.reverse := by
        dsimp only [out, pairEnc, enc3]
        simp [List.map_append, List.map_map, Function.comp_def, List.reverse_append, List.append_assoc]
      rw [houtRev] at h3
      have h4 := b2p3_revOut out.reverse [] none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4
      have hBeLen : (bitEncode (q1, q2, q3, side)).length =
          6 * q1.length + 1 + (6 * q2.length + 1) + (6 * q3.length + 1) + (bitEncode side).length := by
        rw [hBe]; simp only [List.length_append, length_delimit, bitEncode_list_bool_len]; omega
      have houtLen : out.length = q1.length + q2.length + q3.length + 3 + (bitEncode side).length := by
        dsimp only [out, pairEnc, enc3]; simp; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := 3 * (bitEncode (q1, q2, q3, side)).length + 10)
        hchain (by rw [hBeLen, houtLen]; omega)
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 3. Pure `IsPolyTime` collision + noisy-dot verifier -/

private def dupPrep (q : B4) : B × B × B × B4 :=
  (q.1, q.2.1, q.2.2.1, q)

private theorem time_dupPrep : IsPolyTime dupPrep := by
  have h1 : IsPolyTime (fun q : B4 => q.1) := isPolyTime_fst
  have h2 : IsPolyTime (fun q : B4 => q.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have h3 : IsPolyTime (fun q : B4 => q.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have h := isPolyTime_pair h1 (isPolyTime_pair h2 (isPolyTime_pair h3 isPolyTime_id))
  convert h using 1
  funext q; rfl

private def mul8Bits (l : List Bool) : List Bool := false :: false :: false :: l

private theorem time_mul8Bits : IsPolyTime mul8Bits := by
  have h1 : IsPolyTime (fun l : List Bool => false :: l) := by
    convert isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) using 1
    funext l; rfl
  have h2 : IsPolyTime (fun l : List Bool => false :: false :: l) := by
    convert isPolyTime_comp' h1 h1 using 1
  have h3 : IsPolyTime (fun l : List Bool => false :: false :: false :: l) := by
    convert isPolyTime_comp' h1 h2 using 1
  exact h3


private def checkBits (p : B × B4) : Bool :=
  let w := p.1
  let nU := p.2.1
  let x := p.2.2.1
  let bits := p.2.2.2.2
  let D := halfSqrtUnary nU
  let D2 := D ++ D
  let u := takePad (D2, w)
  let v := takePad (D2, dropBy (nU, w))
  let a := dropBy (D2, x)
  let su := (sumStep^[D2.length] ((D, a), (u, D))).2.2
  let sv := (sumStep^[D2.length] ((D, a), (v, D))).2.2
  let scoreOk := eqBits (su, sv)
  let du := (sumStep^[D2.length] ((D, bits), (u, D))).2.2
  let dv := (sumStep^[D2.length] ((D, bits), (v, D))).2.2
  let pow2D := D ++ [true]
  let delta := takePad (D, addBits (du, subBits (pow2D, dv)))
  let compl := subBits (pow2D, delta)
  let farOk := !(leBits (mul8Bits delta, pow2D) || leBits (mul8Bits compl, pow2D))
  scoreOk && farOk

private theorem time_checkBits : IsPolyTime checkBits := by
  let P := B × B4
  have hw : IsPolyTime (fun p : P => p.1) := isPolyTime_fst
  have hnU : IsPolyTime (fun p : P => p.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hx : IsPolyTime (fun p : P => p.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hbits : IsPolyTime (fun p : P => p.2.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hD : IsPolyTime (fun p : P => halfSqrtUnary p.2.1) := isPolyTime_comp' time_halfSqrtUnary hnU
  have hD2 : IsPolyTime (fun p : P => halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hD hD)
  have hu : IsPolyTime (fun p : P => takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.1)) :=
    isPolyTime_comp' time_takePad (isPolyTime_pair hD2 hw)
  have hv : IsPolyTime (fun p : P =>
      takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, dropBy (p.2.1, p.1))) :=
    isPolyTime_comp' time_takePad (isPolyTime_pair hD2 (isPolyTime_comp' time_dropBy (isPolyTime_pair hnU hw)))
  have ha : IsPolyTime (fun p : P => dropBy (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.2.2.1)) :=
    isPolyTime_comp' time_dropBy (isPolyTime_pair hD2 hx)
  have hsu : IsPolyTime (fun p : P =>
      (sumStep^[(halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1).length]
        ((halfSqrtUnary p.2.1, dropBy (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.2.2.1)),
         (takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.1), halfSqrtUnary p.2.1))).2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' time_runSum (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hD ha) (isPolyTime_pair hu hD)) hD2)))
  have hsv : IsPolyTime (fun p : P =>
      (sumStep^[(halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1).length]
        ((halfSqrtUnary p.2.1, dropBy (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.2.2.1)),
         (takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, dropBy (p.2.1, p.1)), halfSqrtUnary p.2.1))).2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' time_runSum (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hD ha) (isPolyTime_pair hv hD)) hD2)))
  have hscoreOk := isPolyTime_comp' isPolyTime_eqBits (isPolyTime_pair hsu hsv)
  have hdu : IsPolyTime (fun p : P =>
      (sumStep^[(halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1).length]
        ((halfSqrtUnary p.2.1, p.2.2.2.2),
         (takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, p.1), halfSqrtUnary p.2.1))).2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' time_runSum (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hD hbits) (isPolyTime_pair hu hD)) hD2)))
  have hdv : IsPolyTime (fun p : P =>
      (sumStep^[(halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1).length]
        ((halfSqrtUnary p.2.1, p.2.2.2.2),
         (takePad (halfSqrtUnary p.2.1 ++ halfSqrtUnary p.2.1, dropBy (p.2.1, p.1)), halfSqrtUnary p.2.1))).2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' time_runSum (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hD hbits) (isPolyTime_pair hv hD)) hD2)))
  have hpow2D : IsPolyTime (fun p : P => halfSqrtUnary p.2.1 ++ [true]) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hD (isPolyTime_const [true]))
  have hdelta := isPolyTime_comp' time_takePad
    (isPolyTime_pair hD (isPolyTime_comp' isPolyTime_addBits
      (isPolyTime_pair hdu (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hpow2D hdv)))))
  have hcompl := isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hpow2D hdelta)
  have hclose1 := isPolyTime_comp' isPolyTime_leBits
    (isPolyTime_pair (isPolyTime_comp' time_mul8Bits hdelta) hpow2D)
  have hclose2 := isPolyTime_comp' isPolyTime_leBits
    (isPolyTime_pair (isPolyTime_comp' time_mul8Bits hcompl) hpow2D)
  have hfarOk := isPolyTime_comp' isPolyTime_not (isPolyTime_comp' isPolyTime_or (isPolyTime_pair hclose1 hclose2))
  have hall := isPolyTime_comp' isPolyTime_and (isPolyTime_pair hscoreOk hfarOk)
  convert hall using 1
  funext p; rfl

/- ### 4. Correctness lemmas for packed labels and modular residual distance -/

private lemma flatMap_range_len (d : ℕ) (f : ℕ → List Bool) (hf : ∀ i, (f i).length = d) :
    ∀ k : ℕ, ((List.range k).flatMap f).length = k * d := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf k]
    ring

private lemma flatMap_range_getElem (d : ℕ) (f : ℕ → List Bool) (hf : ∀ i, (f i).length = d) :
    ∀ k i j, i < k → j < d →
      (((List.range k).flatMap f)[i * d + j]?).getD false = (f i)[j]?.getD false := by
  intro k
  induction k with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro i j hi hj
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hik : i < k
    · have hlt : i * d + j < ((List.range k).flatMap f).length := by
        rw [flatMap_range_len d f hf k]
        have h1 : (i + 1) * d ≤ k * d := Nat.mul_le_mul_right d hik
        rw [Nat.add_mul, one_mul] at h1
        omega
      rw [List.getElem?_append_left hlt]
      exact ih i j hik hj
    · have hieq : i = k := by omega
      subst hieq
      have hlen : ((List.range i).flatMap f).length = i * d := flatMap_range_len d f hf i
      rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

private lemma val_mul8Bits (l : List Bool) : val (mul8Bits l) = 8 * val l := by
  simp only [mul8Bits, val_cons, cond_false, add_zero]; ring

private lemma val_pow2D (d : ℕ) : val (List.replicate d false ++ [true]) = 2 ^ d := by
  rw [val_append, val_replicate_false, List.length_replicate]
  have h1 : val [true] = 1 := rfl
  rw [h1]; omega

private lemma int_dvd_sub_iff_mod_eq (M A B : ℕ) :
    ((M : ℤ) ∣ (A : ℤ) - (B : ℤ)) ↔ A % M = B % M := by
  rw [show ((M : ℤ) ∣ (A : ℤ) - (B : ℤ)) ↔ (B : ℤ) ≡ (A : ℤ) [ZMOD (M : ℤ)] from
        Int.modEq_iff_dvd.symm,
      Int.natCast_modEq_iff]
  change B % M = A % M ↔ A % M = B % M
  exact eq_comm

private lemma int_close_iff_nat {M : ℕ} (hM : 0 < M) {S : ℤ} {δ : ℕ}
    (hδlt : δ < M) (hcong : (M : ℤ) ∣ S - (δ : ℤ)) :
    (8 * δ ≤ M ∨ 8 * (M - δ) ≤ M) ↔ ∃ l : ℤ, |S - (M : ℤ) * l| ≤ ((M / 8 : ℕ) : ℤ) := by
  rcases hcong with ⟨k, hk⟩
  have hS : S = (M : ℤ) * k + (δ : ℤ) := by linarith
  have hdiv1 : 8 * δ ≤ M ↔ δ ≤ M / 8 := by
    rw [Nat.le_div_iff_mul_le (by decide)]; omega
  have hdiv2 : 8 * (M - δ) ≤ M ↔ M - δ ≤ M / 8 := by
    rw [Nat.le_div_iff_mul_le (by decide)]; omega
  rw [hdiv1, hdiv2]
  constructor
  · rintro (h1 | h2)
    · refine ⟨k, ?_⟩
      rw [hS, show (M : ℤ) * k + (δ : ℤ) - (M : ℤ) * k = (δ : ℤ) by ring,
          abs_of_nonneg (Nat.cast_nonneg δ)]
      exact_mod_cast h1
    · refine ⟨k + 1, ?_⟩
      have hsub : (M : ℤ) * k + (δ : ℤ) - (M : ℤ) * (k + 1) = -((M - δ : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hδlt)]; ring
      rw [hS, hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (M - δ))]
      exact_mod_cast h2
  · rintro ⟨l, hl⟩
    rw [hS, show (M : ℤ) * k + (δ : ℤ) - (M : ℤ) * l = (M : ℤ) * (k - l) + (δ : ℤ) by ring] at hl
    rw [abs_le] at hl
    set t : ℤ := k - l
    have hM8_lt : M / 8 < M := Nat.div_lt_self hM (by decide)
    by_cases ht1 : 1 ≤ t
    · exfalso
      have hMt : (M : ℤ) ≤ (M : ℤ) * t := le_mul_of_one_le_right (Nat.cast_nonneg M) ht1
      have : ((M / 8 : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast hM8_lt
      linarith [hl.2, Nat.cast_nonneg (α := ℤ) δ]
    · by_cases ht0 : t = 0
      · left
        rw [ht0, mul_zero, zero_add] at hl
        exact_mod_cast hl.2
      · by_cases htm1 : t = -1
        · right
          rw [htm1, mul_neg_one] at hl
          have hsub : -((M - δ : ℕ) : ℤ) = -(M : ℤ) + (δ : ℤ) := by
            rw [Nat.cast_sub (le_of_lt hδlt)]; ring
          rw [← hsub] at hl
          have : ((M - δ : ℕ) : ℤ) ≤ ((M / 8 : ℕ) : ℤ) := by linarith [hl.1]
          exact_mod_cast this
        · exfalso
          have ht2 : t ≤ -2 := by omega
          have hMt : (M : ℤ) * t ≤ -2 * (M : ℤ) := by nlinarith
          have hδM : (δ : ℤ) < (M : ℤ) := by exact_mod_cast hδlt
          have hM8M : ((M / 8 : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast hM8_lt
          linarith [hl.1]

/- ### 5. Main proof of `ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H2` -/

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H2 := by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H2]
  intro F hF_ne
  obtain ⟨hF⟩ := hF_ne
  let Dfn : ℕ × B × B × B → Bool := fun q =>
    checkBits (F (q.1, q.2.1, q.2.2.1), (List.replicate q.1 true, q.2.1, q.2.2.1, q.2.2.2))
  refine ⟨Dfn, ?_, ?_⟩
  · -- Polynomial-time computability of `Dfn`
    let toRep4 : ℕ × B × B × B → B4 := fun q => (List.replicate q.1 true, q.2.1, q.2.2.1, q.2.2.2)
    let toRep3Side : (ℕ × B × B) × B4 → B × B × B × B4 := fun p =>
      (List.replicate p.1.1 true, p.1.2.1, p.1.2.2, p.2)
    let prep : ℕ × B × B × B → (ℕ × B × B) × B4 := fun q => ((q.1, q.2.1, q.2.2.1), toRep4 q)
    obtain ⟨h1_raw⟩ := enc4ToBitEncode_poly
    have h1 : TM2ComputableInPolyTime encT (bitEncode ∘ toRep4) id :=
      tm2_reindex h1_raw
        (fun q => by
          rcases q with ⟨n, x, c, bits⟩
          simp [encT, enc4, toRep4, List.map_replicate, List.append_assoc])
        (fun _ => rfl) (fun _ => rfl)
    obtain ⟨h2_raw⟩ := time_dupPrep
    have h2 : TM2ComputableInPolyTime (bitEncode ∘ toRep4) (bitEncode ∘ toRep3Side) prep :=
      tm2_reindex h2_raw (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨h3_raw⟩ := bitEncodeToPairEnc3_poly (γ := B4)
    have h3 : TM2ComputableInPolyTime (bitEncode ∘ toRep3Side) (pairEnc inputF) id :=
      tm2_reindex h3_raw (fun _ => rfl)
        (fun p => by
          rcases p with ⟨⟨n, x, c⟩, side⟩
          simp [pairEnc, inputF, enc3, toRep3Side, List.map_replicate, List.append_assoc])
        (fun _ => rfl)
    obtain ⟨h4⟩ := tm2_run_with_side (γ := B4) (ea := inputF) hF
    obtain ⟨h5_raw⟩ := time_checkBits
    have h5 : TM2ComputableInPolyTime (bitEncode : B × B4 → List Bool) (fun b => [b]) checkBits :=
      tm2_reindex (φ := id) (ψ := id) h5_raw (fun _ => rfl) (fun b => by cases b <;> rfl) (fun _ => rfl)
    obtain ⟨c12⟩ := RSADecComp.tm2_comp_poly h1 h2
    obtain ⟨c123⟩ := RSADecComp.tm2_comp_poly c12 h3
    obtain ⟨c1234⟩ := RSADecComp.tm2_comp_poly c123 h4
    obtain ⟨cAll⟩ := RSADecComp.tm2_comp_poly c1234 h5
    exact ⟨cAll⟩
  · -- Exact correctness
    intro n x c y _hx
    set d := n.sqrt / 2
    set r := 2 * d
    set q : ℕ := 2 ^ d
    set w := F (n, x, c)
    set u := w.take r
    set v := (w.drop n).take r
    set a := x.drop r
    set bits := (List.range r).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
    have hD : halfSqrtUnary (List.replicate n true) = List.replicate d false := by
      rw [halfSqrtUnary_eq, List.length_replicate]
    have hD2 : halfSqrtUnary (List.replicate n true) ++ halfSqrtUnary (List.replicate n true) =
        List.replicate r false := by
      rw [hD, ← List.replicate_add]; congr 1; dsimp only [r]; omega
    have ha_eq : dropBy (List.replicate r false, x) = a := by
      rw [dropBy_eq, List.length_replicate]
    have hu_get : ∀ i < r, (takePad (List.replicate r false, w))[i]?.getD false = u[i]?.getD false := by
      intro i hi
      rw [takePad_eq]
      have hlen : (List.replicate r false).length = r := List.length_replicate
      have h1 : (List.ofFn fun j : Fin (List.replicate r false).length => w[j.val]?.getD false)[i]?.getD false =
          w[i]?.getD false := by
        rw [List.getElem?_ofFn]
        simp only [hlen, hi, ↓reduceDIte, Option.getD_some]
      rw [h1]
      dsimp only [u]
      rw [List.getElem?_take_of_lt hi]
    have hv_get : ∀ i < r,
        (takePad (List.replicate r false, dropBy (List.replicate n true, w)))[i]?.getD false = v[i]?.getD false := by
      intro i hi
      rw [dropBy_eq, List.length_replicate, takePad_eq]
      have hlen : (List.replicate r false).length = r := List.length_replicate
      have h1 : (List.ofFn fun j : Fin (List.replicate r false).length => (w.drop n)[j.val]?.getD false)[i]?.getD false =
          (w.drop n)[i]?.getD false := by
        rw [List.getElem?_ofFn]
        simp only [hlen, hi, ↓reduceDIte, Option.getD_some]
      rw [h1]
      dsimp only [v]
      rw [List.getElem?_take_of_lt hi]
    set uPad := takePad (List.replicate r false, w)
    set vPad := takePad (List.replicate r false, dropBy (List.replicate n true, w))
    have hsu := sumStep_iter_spec r (List.replicate d false) a uPad (List.replicate d false) rfl
    have hsv := sumStep_iter_spec r (List.replicate d false) a vPad (List.replicate d false) rfl
    simp only [List.length_replicate, val_replicate_false, zero_add] at hsu hsv
    have hsu_val : val (sumStep^[r] ((List.replicate d false, a), uPad, List.replicate d false)).2.2 =
        (∑ i ∈ Finset.range r, (u[i]?.getD false).toNat *
          ∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j) % q := by
      rw [hsu.2]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_get i (Finset.mem_range.mp hi)]
    have hsv_val : val (sumStep^[r] ((List.replicate d false, a), vPad, List.replicate d false)).2.2 =
        (∑ i ∈ Finset.range r, (v[i]?.getD false).toNat *
          ∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j) % q := by
      rw [hsv.2]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hv_get i (Finset.mem_range.mp hi)]
    have hscore_iff :
        eqBits ((sumStep^[r] ((List.replicate d false, a), uPad, List.replicate d false)).2.2,
                (sumStep^[r] ((List.replicate d false, a), vPad, List.replicate d false)).2.2) = true ↔
        ((q : ℤ) ∣ ∑ i ∈ Finset.range r,
          (((u[i]?.getD false).toNat : ℤ) - ((v[i]?.getD false).toNat : ℤ)) *
            ((∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ℤ)) := by
      rw [eqBits_eq, decide_eq_true_eq, hsu_val, hsv_val, ← int_dvd_sub_iff_mod_eq]
      have hsum_sub :
          ∑ i ∈ Finset.range r,
            (((u[i]?.getD false).toNat : ℤ) - ((v[i]?.getD false).toNat : ℤ)) *
              ((∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ℤ) =
          ((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat *
              ∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ℤ) -
          ((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat *
              ∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ℤ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
      rw [hsum_sub]
    have hdu := sumStep_iter_spec r (List.replicate d false) bits uPad (List.replicate d false) rfl
    have hdv := sumStep_iter_spec r (List.replicate d false) bits vPad (List.replicate d false) rfl
    simp only [List.length_replicate, val_replicate_false, zero_add] at hdu hdv
    set du := (sumStep^[r] ((List.replicate d false, bits), uPad, List.replicate d false)).2.2
    set dv := (sumStep^[r] ((List.replicate d false, bits), vPad, List.replicate d false)).2.2
    have hbits_sum : ∀ i < r,
        ∑ j ∈ Finset.range d, (bits[i * d + j]?.getD false).toNat * 2 ^ j = y i % q := by
      intro i hi
      have h1 : ∑ j ∈ Finset.range d, (bits[i * d + j]?.getD false).toNat * 2 ^ j =
          ∑ j ∈ Finset.range d, ((y i).testBit j).toNat * 2 ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < d := Finset.mem_range.mp hj
        have hget := flatMap_range_getElem d
          (fun t => List.ofFn fun j' : Fin d => (y t).testBit j'.val)
          (fun _ => List.length_ofFn) r i j hi hjlt
        have hget' : bits[i * d + j]?.getD false = (y i).testBit j := by
          dsimp only [bits]; rw [hget]; simp [hjlt]
        rw [hget']
      rw [h1]
      have h2 : val (List.ofFn fun j : Fin d => (y i).testBit j.val) =
          ∑ j ∈ Finset.range d, ((y i).testBit j).toNat * 2 ^ j := by
        have hget : (List.ofFn fun j : Fin d => (y i).testBit j.val) =
            List.ofFn (fun j : Fin d => (List.ofFn fun j' : Fin d => (y i).testBit j'.val)[j.val]?.getD false) := by
          congr 1; funext j; simp
        rw [hget, val_ofFn_getElem]
        apply Finset.sum_congr rfl; intro j hj
        have hjlt : j < d := Finset.mem_range.mp hj
        simp [hjlt]
      rw [← h2, val_ofFn_testBit]
    have hdu_val : val du = (∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q)) % q := by
      rw [hdu.2]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < r := Finset.mem_range.mp hi
      rw [hu_get i hi', hbits_sum i hi']
    have hdv_val : val dv = (∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q)) % q := by
      rw [hdv.2]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < r := Finset.mem_range.mp hi
      rw [hv_get i hi', hbits_sum i hi']
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hdu_lt : val du < q := by rw [hdu_val]; exact Nat.mod_lt _ hq_pos
    have hdv_lt : val dv < q := by rw [hdv_val]; exact Nat.mod_lt _ hq_pos
    set deltaBits := takePad (List.replicate d false, addBits (du, subBits (List.replicate d false ++ [true], dv)))
    have hdelta_val : val deltaBits = (val du + (q - val dv)) % q := by
      dsimp only [deltaBits]
      rw [val_takePad_eq_mod, List.length_replicate, addBits_eq, subBits_eq, val_encodeNat, val_encodeNat, val_pow2D]
    have hcompl_val : val (subBits (List.replicate d false ++ [true], deltaBits)) = q - val deltaBits := by
      rw [subBits_eq, val_encodeNat, val_pow2D]
    have hdelta_lt : val deltaBits < q := by rw [hdelta_val]; exact Nat.mod_lt _ hq_pos
    set Sy : ℤ := ∑ i ∈ Finset.range r, (((u[i]?.getD false).toNat : ℤ) - ((v[i]?.getD false).toNat : ℤ)) * (y i : ℤ)
    have hcong : (q : ℤ) ∣ Sy - (val deltaBits : ℤ) := by
      have hSy_mod : (q : ℤ) ∣ Sy - ((val du : ℤ) - (val dv : ℤ)) := by
        have h1 : (q : ℤ) ∣ Sy -
            (((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) -
             ((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ)) := by
          have hdiff : Sy -
              (((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) -
               ((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ)) =
              ∑ i ∈ Finset.range r,
                (((u[i]?.getD false).toNat : ℤ) - ((v[i]?.getD false).toNat : ℤ)) *
                  ((y i : ℤ) - ((y i % q : ℕ) : ℤ)) := by
            dsimp only [Sy]
            simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
          rw [hdiff]
          apply Finset.dvd_sum
          intro i _
          apply dvd_mul_of_dvd_right
          have hdiv := Nat.div_add_mod (y i) q
          refine ⟨(y i / q : ℕ), ?_⟩
          have hdivz : (q : ℤ) * ((y i / q : ℕ) : ℤ) + ((y i % q : ℕ) : ℤ) = (y i : ℤ) := by exact_mod_cast hdiv
          linarith
        have h2 : (q : ℤ) ∣ ((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) - (val du : ℤ) := by
          rw [int_dvd_sub_iff_mod_eq, hdu_val, Nat.mod_mod]
        have h3 : (q : ℤ) ∣ ((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) - (val dv : ℤ) := by
          rw [int_dvd_sub_iff_mod_eq, hdv_val, Nat.mod_mod]
        have hcomb := dvd_add h1 (dvd_sub h2 h3)
        have hring : Sy - ((val du : ℤ) - (val dv : ℤ)) =
            (Sy - (((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) -
              ((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ))) +
            ((((∑ i ∈ Finset.range r, (u[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) - (val du : ℤ)) -
              (((∑ i ∈ Finset.range r, (v[i]?.getD false).toNat * (y i % q) : ℕ) : ℤ) - (val dv : ℤ))) := by ring
        rw [hring]; exact hcomb
      have hdelta_mod : (q : ℤ) ∣ ((val du : ℤ) - (val dv : ℤ)) - (val deltaBits : ℤ) := by
        have hsub : (q : ℤ) ∣ ((val du + (q - val dv) : ℕ) : ℤ) - (val deltaBits : ℤ) := by
          rw [int_dvd_sub_iff_mod_eq, hdelta_val, Nat.mod_mod]
        have hcast : ((val du + (q - val dv) : ℕ) : ℤ) = (val du : ℤ) + (q : ℤ) - (val dv : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub (le_of_lt hdv_lt)]; ring
        rw [hcast] at hsub
        have hq_dvd : (q : ℤ) ∣ (q : ℤ) := dvd_refl _
        have hcomb := dvd_sub hsub hq_dvd
        have hring : ((val du : ℤ) - (val dv : ℤ)) - (val deltaBits : ℤ) =
            ((val du : ℤ) + (q : ℤ) - (val dv : ℤ) - (val deltaBits : ℤ)) - (q : ℤ) := by ring
        rw [hring]; exact hcomb
      have hcomb := dvd_add hSy_mod hdelta_mod
      have hring : Sy - (val deltaBits : ℤ) =
          (Sy - ((val du : ℤ) - (val dv : ℤ))) + (((val du : ℤ) - (val dv : ℤ)) - (val deltaBits : ℤ)) := by ring
      rw [hring]; exact hcomb
    have hfar_iff :
        (!(leBits (mul8Bits deltaBits, List.replicate d false ++ [true]) ||
           leBits (mul8Bits (subBits (List.replicate d false ++ [true], deltaBits)),
             List.replicate d false ++ [true]))) = true ↔
        ¬ ∃ l : ℤ, |Sy - (q : ℤ) * l| ≤ ((q / 8 : ℕ) : ℤ) := by
      rw [Bool.not_eq_true', Bool.or_eq_false_iff,
          leBits_eq, leBits_eq, val_mul8Bits, val_mul8Bits, hcompl_val, val_pow2D,
          decide_eq_false_iff_not, decide_eq_false_iff_not, ← not_or,
          int_close_iff_nat hq_pos hdelta_lt hcong]
    dsimp only [Dfn, checkBits]
    rw [hD2, hD, ha_eq, List.length_replicate]
    rw [Bool.and_eq_true]
    exact and_congr hscore_iff hfar_iff

end OMA.W7NoisyDot

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H2 :=
  OMA.W7NoisyDot.main
