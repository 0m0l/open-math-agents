import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib
open Bool renaming and_eq_true → 𝔜,false_eq_true → 𝕓,cond_true → 𝕟,and_comm → 𝕡,not → 𝕩
open Finset renaming univ → 𝒥,mem_filter → 𝒯,range → 𝒶,mem_univ → 𝓆,sum_congr → 𝓐,mem_powersetCard → 𝓑,sum_const → 𝓚,mem_range → 𝓛,card_map → 𝓠,card_univ → 𝓩,filter_map → 𝓷,card_powersetCard → 𝓹,sum_comm → 𝔀,mul_sum → 𝔆,card_le_card → 𝔋,sum_boole → 𝔓,card_union_of_disjoint → 𝔗,sum_sub_distrib → 𝔫,sum_add_distrib → 𝔬,disjoint_filter → 𝔭,cons_eq_insert → 𝔲,card_filter_le → 𝔳,inter_eq_left → 𝔹,filter_insert → 𝔺,disjoint_left → 𝔾,filter_union → 𝕃,mem_biUnion → 𝕇,card_sdiff → 𝕊,sum_union → 𝕎,range_add → 𝕏,mem_union → 𝕐,mem_inter → 𝕑,mem_image → 𝕒,mem_map → 𝕗,univ_nonempty → 𝕱,union_sdiff_of_subset → 𝕲,sum_range_sub → 𝕳,sum_lt_sum_of_nonempty → 𝕴,sum_le_sum → 𝕵,sum_div → 𝕶,sum_bij → 𝕷,subset_univ → 𝕸,single_le_sum → 𝕹,mem_sigma → 𝕺,mem_sdiff → 𝕻,le_sup → 𝕼,inter_subset_right → 𝕽,inter_subset_left → 𝕾,inter_self → 𝕿,exists_subset_card_eq → 𝖀,card_sigma → 𝖁,card_image_of_injOn → 𝖂,card_image_le → 𝖃,card_bij → 𝖄,card_biUnion_le → 𝖅,abs_sum_le_sum_abs → 𝖆
open Fintype renaming card_fin → 𝓏,card → 𝓢,sum_prod_type → 𝓦,card_bool → 𝓵,card_fun → 𝓻,sum_bool → 𝕭,card_prod → 𝕮,card_pos → 𝕯
open Function renaming update → 𝒝,update_of_ne → 𝒨,iterate_succ_apply → 𝒪,update_idem → 𝒱,iterate_succ_apply' → 𝒴,update_eq_self → 𝒹,update_self → 𝓇,iterate_add_apply → 𝓌,iterate_zero_apply → 𝓯,update_apply → 𝔦,iterate_one → 𝔪,comp_apply → 𝔱,Bijective → 𝔸,comp_def → 𝕁,Semiconj → 𝕂,iterate_zero → 𝕪,Surjective → 𝕫,Injective → 𝕬
open List renaming replicate → 𝒜,length_append → 𝒠,map → 𝒡,length_cons → 𝒢,append_assoc → 𝒤,reverse_cons → 𝒦,ofFn → 𝒰,append_nil → 𝒲,length_reverse → 𝒵,singleton_append → 𝒷,map_id → 𝒸,mem_filter → 𝒺,range → 𝒻,reverse_reverse → 𝒽,nil_append → 𝒿,getElem_mem → 𝓁,getElem?_eq_getElem → 𝓄,length_nil → 𝓅,mem_range → 𝓈,replicate_zero → 𝓊,zipWith → 𝓋,reverse_nil → 𝓎,getElem?_cons_succ → 𝓒,length_map → 𝓓,foldl_cons → 𝓔,length_replicate → 𝓗,mem_toFinset → 𝓘,getElem_ofFn → 𝓙,ext_getElem → 𝓜,getElem?_cons_zero → 𝓣,map_reverse → 𝓪,filter_cons → 𝓫,cons_append → 𝓬,eq_nil_of_length_eq_zero → 𝓮,head?_cons → 𝓰,tail_cons → 𝓴,range' → 𝓺,zipWith_cons_cons → 𝔁,take_append_drop → 𝔇,mem_cons_of_mem → 𝔉,getElem_of_mem → 𝔏,mem_cons_self → 𝔑,map_nil → 𝔒,nodup_range → 𝔙,length_take → 𝔚,length_ofFn → 𝔛,range_succ → 𝔡,head?_nil → 𝔢,tail_nil → 𝔧,map_cons → 𝔨,getElem_append_left → 𝔩,tail → 𝔮,map_map → 𝔴,range_succ_eq_map → 𝔵,flatMap_singleton → 𝔶,drop_eq_nil_of_le → 𝔷,length_singleton → 𝕀,range'_1_concat → 𝕄,mem_of_mem_take → 𝕅,getElem_zipWith → 𝕆,flatMap_append → 𝕉,mem_singleton → 𝕍,flatten_cons → 𝕔,getElem_map → 𝕕,all_eq_true → 𝕖,filter_map → 𝕛,count_cons → 𝕜,length → 𝕤
open List.Nodup renaming getElem_inj_iff → 𝓖,filter → 𝔊
open Nat renaming choose → 𝒣,add_comm → 𝒳,mul_le_mul_right → 𝓀,pow_le_pow_right → 𝓉,le_mul_of_pos_left → 𝓍,mul_le_mul_left → 𝓡,zero_add → 𝓧,descFactorial → 𝓨,testBit_succ → 𝓭,two_pow_pos → 𝓱,cast_nonneg → 𝓲,one_le_pow → 𝓶,zero_le → 𝓼,succ → 𝓽,testBit_zero → 𝓿,succ_mul → 𝔂,mul_comm → 𝔃,add_zero → 𝔄,descFactorial_eq_factorial_mul_choose → 𝔈,pow_le_pow_left → 𝔐,mul_zero → 𝔔,cast_pos → 𝔕,testBit_eq_decide_div_mod_eq → 𝔖,add_mul → 𝔟,mul_lt_mul_of_pos_right → 𝔣,mul_le_mul → 𝔤,add_assoc → 𝔯,descFactorial_succ → 𝔿,one_mul → 𝕈,add_le_add_left → 𝕌,min_le_right → 𝕘,min_eq_right → 𝕙,cast_ne_zero → 𝕚,min_eq_left → 𝕝,div_add_mod → 𝕞,choose_pos → 𝕠,zero_mul → 𝕢,mul_succ → 𝕣,mul_two → 𝕥,mul_pos → 𝕦,cast_le → 𝕧
open Option renaming getD_some → 𝒼,isSome → 𝓃,map_some → 𝓾,map → 𝔌,isSome_some → 𝔍,isSome_none → 𝔎,map_none → 𝔘
open Option.some renaming inj → 𝓸
open Polynomial renaming X → 𝒞,eval_add → 𝒧,eval_X → 𝒩,eval_ofNat → 𝒬,eval_mul → 𝒭,eval_one → 𝒾,C → 𝓂,eval_comp → 𝓥,induction_on' → 𝔝,eval_monomial → 𝔞,eval_pow → 𝔥,eval_C → 𝔰


-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (Apache-2.0, @NotoriousPyro)

/-!
# Nisan–Wigderson (1994) Pseudorandom Generator from Exponential Average-Case Hardness in `E`

Proves `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2`:
given a function `F` in `E` (`IsPolyTime F` on unary `2^k`-padded inputs) that no NAND circuit
of size `s` with `s ^ c < 2 ^ k` (`1 ≤ c`) predicts with bias `≥ 1 / (s + 1)`, constructs for
every `d : ℕ` a polynomial `q` and a polynomial-time generator `G : List Bool × ℕ → List Bool`
that fools every well-formed NAND circuit of size `s ≤ n ^ d + d` with error `< 1 / 6`.

* Reuses the Apache-2.0 `FinTM2` polynomial-time combinator, typed list, map, filter, lookup,
  and bounded-iteration libraries from `proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean`
  (@NotoriousPyro, building on `ComplexityTheory.P_eq_BPP.R1` and `ComplexityTheory.P_eq_BPP.R1.H2`).
* **Part 1 (`OMA.NW94Design`)**: Exact LSB-first binary properties of `Computability.encodeNat`,
  pure-`Nat` binomial bound `n * C(A*b, b) * C(K*A*b - b, A*b - b) < C(K*A*b, A*b)`, and
  completeness of the greedy Nisan–Wigderson `(ℓ, r)`-design `greedyDesign n ℓ r t` producing
  `n` subsets of `Fin t` of size `ℓ = A * b` with pairwise overlap `≤ r = b - 1`.
* **Part 2 (`OMA.NW94Poly`)**: Polynomial-time computability of the full NW generator
  `nwGen F A N₀ : List Bool × ℕ → List Bool` via `isPolyTime_iterate_bounded` over the
  polynomially sized seed space `2 ^ t ≤ (2 * n) ^ (K * A)`.
* **Part 3 (`OMA.NW94Security`)**: Periodic wrapping error (`< 1 / 16`), universal binary-MUX
  NAND subcircuit and predictor composition (`s_pred < 2 ^ (b * (d + 7))`), seed splitting
  along mask `S[j]`, Yao hybrid telescoping and distinguisher-to-predictor averaging (`< 1 / 12`),
  yielding total distinguishing error `< 1 / 16 + 1 / 12 = 7 / 48 < 1 / 6`.
-/

namespace OMA.NWPolyBase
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
  rw [𝓌, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using 𝔝 with
  | add p q hp hq => simp only [𝒧]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [𝔞]
    exact 𝓡 _ (𝔐 h _)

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
      𝒝 (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [𝒝, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      𝒝 (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [𝒝, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      𝒝 (mk i a S) (Sum.inr k) v = mk i a (𝒝 S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [𝒝, mk]
    · simp [𝒝, mk]
    · by_cases h : k' = k
      · subst h
        simp [𝒝, mk]
      · simp [𝒝, mk, h]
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
    have hs : 𝕂 (𝔌 liftCfg) (flip bind tm.step) (flip bind N.step) := by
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
          (𝒝 S tm.k₀ (e.symm c :: S tm.k₀))) := by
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
      simpa [BitstringEncoding.delimit, 𝒦, 𝒤, 𝒳] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [𝒳] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState, 𝒝 S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [𝔒, 𝓎, 𝒿, 𝒹]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [𝓇, 𝒱] at this
      simpa [𝒦, 𝒤, 𝒳] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, 𝒝 (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [𝒨 h, dif_neg h]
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
    change (flip bind N.step)^[n] (𝔌 liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (𝔌 liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := 𝒞 + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact 𝒸 _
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
      simp [𝓪, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (𝒞 + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [𝒧, 𝒩, 𝒬]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (𝒡 M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((𝒞 + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end OMA.NWPolyBase


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.NWPolyBase (rIn_single rIn_trans rIn_mono eval_mono)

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
    · rw [𝒨 h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [𝒨 h]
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
  𝒥.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases 𝓸 h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm := 𝕼 (f := fun l => stmtPushes (tm.m l)) (𝓆 l)
    exact 𝕌 this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [𝒪]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [𝕪, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [𝒪] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [𝕣]; omega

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
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := 𝓡 _ hle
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
    𝒝 (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (𝒝 S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒨 (by simpa using h)]
      simp [mkStk, 𝒨 h]
  · rw [𝒨 (by simp)]; rfl
  · rw [𝒨 (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    𝒝 (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (𝒝 S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒨 (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒨 (by simpa using h)]
      simp [mkStk, 𝒨 h]
  · rw [𝒨 (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    𝒝 (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒨 (by simp)]; rfl
  · rw [𝒨 (by simp)]; rfl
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
    cases 𝓸 h
    rfl
  | succ n ih =>
    intro c d h
    rw [𝒪] at h ⊢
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
  have hs : 𝕂 (𝔌 (liftCfg2 M1 M2)) (flip bind M2.step)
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
      some (copyCfg M1 M2 false (some (e1 x)) (𝒝 S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [𝓰, 𝓴, 𝓾, 𝔍, cond_true, 𝒼]
  rw [show mkStk M1 M2 (𝒝 S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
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
  simp only [𝔢, 𝔧, 𝔘, 𝔎, cond_false]
  rw [← h, 𝒹]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (𝒝 S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [𝓰, 𝓴, 𝔍, cond_true, 𝒼]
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
        some (copyCfg M1 M2 true none (𝒝 S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : 𝒝 S1 M1.k₁ [] = S1 := by rw [← h, 𝒹]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (𝒝 S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 2
    · exact 𝒱 _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, 𝒝 S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [𝔒, 𝓎, 𝒿, 𝒹]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (𝒝 S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒱, 𝓇]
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
    (⟨some M2.main, M2.initialState, 𝒝 (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [𝒨 h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    𝒝 (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [𝒨 h]; simp [haltList, h]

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
  let P : Polynomial ℕ := 𝒞 + 𝓂 c * h1.time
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
    simp only [𝒲, 𝓪, 𝒽, 𝔴, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (𝔌 (liftCfg2 M1 M2)) hn2).trans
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
    simp only [T, 𝒧, 𝒭, 𝒬, 𝓥, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [𝒠, 𝒵, 𝓓, 𝓅, 𝔄]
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
    𝒝 (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (𝒝 S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [𝒨 (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [𝒨 (by simpa using h)]
      simp [pmrStk, 𝒨 h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒝 (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒝]
  · rw [𝒨 (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒝 (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒝]
  · rw [𝒨 (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒝 (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒝]
  · rw [𝒨 (by simp)]; rfl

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
  | zero => intro c d h; cases 𝓸 h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒪] at h ⊢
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
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (𝒝 S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (𝒝 S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (𝒝 S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒱]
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
        some (liftCfgP M st ⟨some M.main, M.initialState, 𝒝 S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [𝔒, 𝓎, 𝒿, 𝒹]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (𝒝 S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒱, 𝓇]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒝 S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [𝓎, List.flatMap_nil, 𝒿, 𝒹]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (𝒝 S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒱, 𝓇]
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
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒝 S M.k₁ Z)⟩ :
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
  let T : Polynomial ℕ := 3 * 𝒞 + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact 𝒸 _
  set sB : List (M.Γ M.k₀) := 𝒡 H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) := 𝒡 H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : 𝒝 (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒝 (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, 𝓪]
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
        (𝒝 (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (𝒝 (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [𝒱, 𝓇] at he6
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
    simp only [T, 𝒧, 𝒭, 𝒩, 𝒬, 𝒠, 𝒵, 𝓅]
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
  | zero => intro c d h; cases 𝓸 h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒪] at h ⊢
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
      some (cfgI M 2 (some x) i st [] (𝒝 S M.k₀ (ei x :: S M.k₀))) := by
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
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (𝒝 S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [𝔢, 𝔧, 𝔘, 𝔎, cond_false]
  rw [← h, 𝒹]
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
        some (liftCfgI M i ⟨some M.main, M.initialState, 𝒝 S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [𝔒, 𝓎, 𝒿, 𝒹]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (𝒝 S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 3
    rw [𝒱, 𝓇]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (𝒝 S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : 𝒝 S M.k₁ [] = S := by rw [← h, 𝒹]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (𝒝 S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [𝒢]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact 𝒱 _ _ _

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
      · simp only [𝓅, 𝔔, 𝕢, 𝓧, 𝒵] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [𝕣]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : 𝒝 (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒝 (fun _ => []) M.k₀ (𝒡 H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, 𝓪]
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
        simp [eo, 𝔴]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← 𝒪] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := 𝒵
      have e2 : (𝒡 H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := 𝓓 _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := 𝔂 _ _
      rw [𝒢, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact 𝒞 + 1 + 𝒞 * (2 * (𝓂 (1 + c) * 𝒞) + 3 +
      H.time.comp (𝓂 (1 + c) * 𝒞)) + 𝓂 (1 + c) * 𝒞 + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact 𝒸 _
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
      rw [hLb, 𝔟, 𝕈]
      have : c * p.2.length ≤ c * n := 𝓡 _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [𝒲] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (𝒞 + 1 + 𝒞 * (2 * (𝓂 (1 + c) * 𝒞) + 3 +
          H.time.comp (𝓂 (1 + c) * 𝒞)) + 𝓂 (1 + c) * 𝒞 + 2).eval n := by
      simp only [𝒧, 𝒭, 𝒩, 𝔰, 𝒬, 𝒾, 𝓥]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) := 𝓀 _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (𝒡 (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((𝒞 + 1 + 𝒞 * (2 * (𝓂 (1 + c) * 𝒞) + 3 +
            H.time.comp (𝓂 (1 + c) * 𝒞)) + 𝓂 (1 + c) * 𝒞 + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [𝓾]
        congr 2
        exact (𝒸 _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.NWPolyBase in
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
      have hupd : 𝒝 (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [𝒦, 𝒤]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝓰, 𝓴, 𝔍, 𝕟]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝔢, 𝔧, 𝔎, Bool.cond_false]
    have hupd : 𝒝 (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, 𝒽, 𝒲, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [𝒳] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞 + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change 𝒡 id s = s; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change 𝒡 id target = target; simp
  have hb : s.length + 1 ≤
      (𝒞 + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (𝒞 + 1 : Polynomial ℕ).eval s.length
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

open Turing OMA.NWPolyBase in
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
    simp only [TM2.stepAux, 𝓰, 𝓴, 𝔦, beq_self_eq_true, 𝕟]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝓰, 𝓴, 𝔦]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, 𝒳] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞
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
      (𝒞 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, 𝒩]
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

open Turing OMA.NWPolyBase in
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
      𝒝 (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒝 (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒝 (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [𝒦, 𝒤, 𝒳] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒦, 𝒤, 𝒳] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, 𝒦, 𝒤, 𝒳] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * 𝒞 + 3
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
    simp only [𝒲, 𝒽, 𝒵] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * 𝒞 + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * 𝒞 + 3 : Polynomial ℕ).eval a.length
    simp only [𝒧, 𝒭, 𝒬, 𝒩]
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

open Turing OMA.NWPolyBase in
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
      𝒝 (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒝 (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒝 (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [delimit, 𝒦, 𝒤, 𝒳] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [𝒦, 𝒤, 𝒳] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒦, 𝒤, 𝒳] using h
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
      simpa [delimit, 𝒦, 𝒤, 𝒳] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒞 + 4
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
    simp only [𝒲, 𝒽, 𝒵] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * 𝒞 + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [𝒧, 𝒭, 𝒬, 𝒩]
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

open Turing OMA.NWPolyBase in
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
      𝒝 (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒝 (mk s0 s1) 1 s1' = mk s0 s1' := by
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
      simpa [delimit, 𝒦, 𝒤, 𝒳] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [𝒳] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [𝒦, 𝒤, 𝒳] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, 𝒳] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞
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
      simp only [𝒲, 𝒽, 𝒵] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (𝒞 : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, 𝒩]; omega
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
        (𝒞 : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, 𝒩]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natSucc` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natSucc_incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: isPolyTime_natSucc_incBits rest

open Turing OMA.NWPolyBase in
theorem isPolyTime_natSucc : IsPolyTime 𝓽 := by
  have incBits_encodePosNum (p : PosNum) :
      isPolyTime_natSucc_incBits (Computability.encodePosNum p) =
        Computability.encodePosNum (PosNum.succ p) := by
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih =>
      simp only [Computability.encodePosNum, PosNum.succ, isPolyTime_natSucc_incBits, ih]
  have incBits_encodeNat (n : ℕ) :
      isPolyTime_natSucc_incBits (Computability.encodeNat n) =
        Computability.encodeNat (𝓽 n) := by
    unfold Computability.encodeNat
    have hsucc : ((𝓽 n : ℕ) : Num) = Num.succ (n : Num) := by
      apply Num.to_nat_inj.1
      simp [Num.cast_succ]
    rw [hsucc]
    cases h : (n : Num) with
    | zero => rfl
    | pos p =>
      simp only [Computability.encodeNum, Num.succ, Num.succ']
      exact incBits_encodePosNum p
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.push 1 (fun _ => false) <| .load (fun _ => none) <| .goto fun _ => 0)
          (.push 0 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <| .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      𝒝 (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒝 (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) (true :: rest) s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [true] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) = some (cfg (some 1) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run1 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r)) (ih (c :: s0))
      simpa [𝒦, 𝒤, 𝒳] using h
  have run0 (s s1 : List Bool) :
      ∃ n ≤ 2 * s.length + s1.length + 2, (flip bind N.step)^[n] (some (cfg (some 0) s s1)) =
        some (cfg none (s1.reverse ++ isPolyTime_natSucc_incBits s) []) := by
    induction s generalizing s1 with
    | nil =>
      have h := rIn_trans (rIn_single (step0_nil s1)) (run1 [true] s1)
      exact rIn_mono h (by simp; omega)
    | cons c rest ih =>
      cases c with
      | false =>
        have h := rIn_trans (rIn_single (step0_false rest s1)) (run1 (true :: rest) s1)
        exact rIn_mono h (by simp; omega)
      | true =>
        have h := rIn_trans (rIn_single (step0_true rest s1)) (ih (false :: s1))
        have h' : (false :: s1).reverse ++ isPolyTime_natSucc_incBits rest =
            s1.reverse ++ isPolyTime_natSucc_incBits (true :: rest) := by
          simp [isPolyTime_natSucc_incBits, 𝒦, 𝒤]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒞 + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change 𝒡 id s = s; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (𝓽 n)) = isPolyTime_natSucc_incBits s := by
    change 𝒡 id (Computability.encodeNat (𝓽 n)) = _
    rw [𝒸, incBits_encodeNat]
  have hrun := run0 s []
  simp only [𝓅, 𝓎, 𝒿, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * 𝒞 + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * 𝒞 + 2 : Polynomial ℕ).eval s.length
    simp only [𝒧, 𝒭, 𝒬, 𝒩]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natDouble` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natDouble_bits : List Bool → List Bool
  | [] => []
  | c :: rest => false :: c :: rest

open Turing OMA.NWPolyBase in
theorem isPolyTime_natDouble : IsPolyTime (fun n : ℕ => 2 * n) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .peek () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push () (fun _ => false) <| .load (fun _ => none) .halt)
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
  have step_nil : N.step (cfg (some ()) []) = some (cfg none []) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg none (false :: c :: rest)) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  have encodeNat_double (n : ℕ) :
      Computability.encodeNat (2 * n) =
        isPolyTime_natDouble_bits (Computability.encodeNat n) := by
    unfold Computability.encodeNat
    cases h : (n : Num) with
    | zero =>
      have hn : n = 0 := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      subst hn
      rfl
    | pos p =>
      have hn : (n : ℕ) = (p : ℕ) := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
        apply Num.to_nat_inj.1
        simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hn]
        omega
      rw [h2]
      simp only [Computability.encodeNum]
      cases hp : Computability.encodePosNum p with
      | nil => exact absurd hp (Computability.encodePosNum_nonempty p)
      | cons c rest =>
        simp only [Computability.encodePosNum, hp, isPolyTime_natDouble_bits]
  have run_bits (s : List Bool) :
      ∃ m ≤ 1, (flip bind N.step)^[m] (some (cfg (some ()) s)) =
        some (cfg none (isPolyTime_natDouble_bits s)) := by
    cases s with
    | nil => exact rIn_single step_nil
    | cons c rest => exact rIn_single (step_cons c rest)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : 𝒡 (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change 𝒡 id s = s; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (2 * n)) = isPolyTime_natDouble_bits s := by
    change 𝒡 id (Computability.encodeNat (2 * n)) = _
    rw [𝒸, encodeNat_double n]
  have hb : 1 ≤ (1 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono (run_bits s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryLen` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryLen_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryLen_uEnc k

open Turing OMA.NWPolyBase in
theorem isPolyTime_unaryLen :
    IsPolyTime (fun x : List Bool => 𝒜 x.length false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryLen_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryLen_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryLen_uEnc, 𝓬, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (𝒜 k false) = isPolyTime_unaryLen_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (𝒜 k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [𝒢, ih]; omega
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      𝒝 (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒝 (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (a :: b :: c :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) =
        some (cfg (some 1) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (bitEncode x) (𝒜 k false))) =
        some (cfg (some 1) [] (𝒜 (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) [] _)) = _
      simpa using rIn_single (step0_nil (𝒜 k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (bitEncode (b :: xs)) (𝒜 k false)) =
          some (cfg (some 0) (bitEncode xs) (𝒜 (k + 1) false)) :=
        step0_cons true b false (bitEncode xs) (𝒜 k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) s0 (𝒜 k false))) =
        some (cfg none (isPolyTime_unaryLen_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step1_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 false (𝒜 k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞 + 2
            outputsFun := fun x => ?_ }⟩
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode x) = bitEncode x := by
    change 𝒡 id (bitEncode x) = _; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (𝒜 x.length false)) =
      isPolyTime_unaryLen_uEnc x.length := by
    change 𝒡 id (bitEncode (𝒜 x.length false)) = _
    rw [𝒸, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (x.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (bitEncode x) [])) =
        some (cfg none (isPolyTime_unaryLen_uEnc x.length) []) := by
    have h0 := run0 x 0
    have h1 := run1 [] x.length
    simp only [𝓊, add_zero, 𝒲] at h0 h1
    exact rIn_trans h0 h1
  have hb : (x.length + 1) + (x.length + 1) ≤
      (𝒞 + 2 : Polynomial ℕ).eval ((toEncoding (α := List Bool)).encode x).length := by
    change _ ≤ (𝒞 + 2 : Polynomial ℕ).eval (bitEncode x).length
    rw [bitEncode_len]
    simp only [𝒧, 𝒩, 𝒬]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryAdd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryAdd_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryAdd_uEnc k

open Turing OMA.NWPolyBase in
theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool => 𝒜 (p.1.length + p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryAdd_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryAdd_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryAdd_uEnc, 𝓬, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (𝒜 k false) = isPolyTime_unaryAdd_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (𝒜 k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [𝒢, ih]; omega
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      𝒝 (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒝 (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1) =
        some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) rest s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1) = some (cfg (some 1) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s1 : List Bool) :
      N.step (cfg (some 1) [] s1) = some (cfg (some 2) [] s1) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1)) =
        some (cfg (some 2) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 : List Bool) :
      N.step (cfg (some 2) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (𝒜 k false))) =
        some (cfg (some 1) rest (𝒜 (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _)) = _
      simpa using rIn_single (step0_false rest (𝒜 k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (𝒜 k false)) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest) (𝒜 (k + 1) false)) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest) (𝒜 k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (𝒜 k false))) =
        some (cfg (some 2) [] (𝒜 (y.length + k) false)) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _)) = _
      simpa using rIn_single (step1_nil (𝒜 k false))
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys)) (𝒜 k false)) =
          some (cfg (some 1) (bitEncode ys) (𝒜 (k + 1) false)) :=
        step1_cons true b false (bitEncode ys) (𝒜 k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run2 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (𝒜 k false))) =
        some (cfg none (isPolyTime_unaryAdd_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step2_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 false (𝒜 k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞 + 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change 𝒡 id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (𝒜 (x.length + y.length) false)) =
      isPolyTime_unaryAdd_uEnc (x.length + y.length) := by
    change 𝒡 id (bitEncode (𝒜 (x.length + y.length) false)) = _
    rw [𝒸, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) + (x.length + y.length + 1),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [])) =
        some (cfg none (isPolyTime_unaryAdd_uEnc (x.length + y.length)) []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length
    have h2 := run2 [] (x.length + y.length)
    simp only [𝓊, add_zero, 𝒲] at h0 h1 h2
    rw [𝒳 y.length x.length] at h1
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [𝒠, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) + (x.length + y.length + 1) ≤
      (𝒞 + 3 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [𝒧, 𝒩, 𝒬]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryMul` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryMul_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryMul_uEnc k

open Turing OMA.NWPolyBase in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool => 𝒜 (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, 𝓬, ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, 𝓬, ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (𝒜 k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (𝒜 k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [𝒢, ih]; omega
  let prog : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 5)
    else if q = 3 then
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 3 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 4 then
      .pop 3 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 5)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else if k = 2 then s2 else s3
  have upd0 (s0 s1 s2 s3 s0' : List Bool) :
      𝒝 (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      𝒝 (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      𝒝 (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      𝒝 (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 s3 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2 s3⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3) =
        some (cfg (some 0) rest (false :: s1) s2 s3) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2 s3) = some (cfg (some 1) rest s1 s2 s3) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1 s2 s3) =
        some (cfg (some 1) rest s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) [] s1 s2 s3) = some (cfg (some 2) [] s1 s2 s3) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2 s3) = some (cfg (some 3) s0 s1 s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step2_nil (s0 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 [] s2 s3) = some (cfg (some 5) s0 [] s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2) s3) =
        some (cfg (some 3) (true :: false :: false :: s0) s1 s2 (false :: s3)) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2) s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, upd3, cfg]; rfl
  have step3_nil (s0 s1 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 [] s3) = some (cfg (some 4) s0 s1 [] s3) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [] s3)) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_cons (s0 s1 s2 : List Bool) (c : Bool) (s3 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 (c :: s3)) =
        some (cfg (some 4) s0 s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 (c :: s3))) = _
    simp [prog, TM2.stepAux, mk, upd2, upd3, cfg]; rfl
  have step4_nil (s0 s1 s2 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 []) = some (cfg (some 2) s0 s1 s2 []) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 [])) = _
    simp [prog, TM2.stepAux, mk, upd3, cfg]; rfl
  have step5_cons (s0 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 5) s0 [] (c :: s2) []) = some (cfg (some 5) s0 [] s2 []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] (c :: s2) [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step5_nil (s0 : List Bool) :
      N.step (cfg (some 5) s0 [] [] []) = some (cfg none s0 [] [] []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (𝒜 k false) [] [])) =
        some (cfg (some 1) rest (𝒜 (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (𝒜 k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (𝒜 k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (𝒜 (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (𝒜 k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (𝒜 m false) (𝒜 k false) [])) =
        some (cfg (some 2) [] (𝒜 m false) (𝒜 (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (𝒜 m false) (𝒜 k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (𝒜 m false) (𝒜 k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (𝒜 m false) (𝒜 (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (𝒜 m false) (𝒜 k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (𝒜 r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (𝒜 r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (𝒜 r false) (𝒜 t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (𝒜 (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [𝓊, isPolyTime_unaryMul_uEnc, 𝒿, zero_add]
      exact rIn_single (step3_nil s0 s1 (𝒜 t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (𝒜 (r + 1) false)
            (𝒜 t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (𝒜 r false)
            (𝒜 (t + 1) false)) :=
        step3_cons s0 s1 false (𝒜 r false) (𝒜 t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (𝒜 r false) (𝒜 t false))) =
        some (cfg (some 2) s0 s1 (𝒜 (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [𝓊, zero_add]
      exact rIn_single (step4_nil s0 s1 (𝒜 r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (𝒜 r false)
            (𝒜 (t + 1) false)) =
          some (cfg (some 4) s0 s1 (𝒜 (r + 1) false)
            (𝒜 t false)) :=
        step4_cons s0 s1 (𝒜 r false) false (𝒜 t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (𝒜 m false) (𝒜 r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [𝓊, zero_mul, isPolyTime_unaryMul_uEnc, 𝒿, zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (𝒜 r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (𝒜 m false)
        (𝒜 r false) [])
      have h3 := run3 s0 (𝒜 m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (𝒜 m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [𝓊, add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← 𝒤, uEnc_add, 𝔟, one_mul]
      rw [hcat] at h
      exact rIn_mono h (by
        have : (m + 1) * (2 * r + 3) = m * (2 * r + 3) + (2 * r + 3) := by ring
        omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒞 ^ 2 + 6 * 𝒞 + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change 𝒡 id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (𝒜 (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change 𝒡 id (bitEncode (𝒜 (x.length * y.length) false)) = _
    rw [𝒸, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [𝓊, add_zero, 𝒲] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [𝒠, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * 𝒞 ^ 2 + 6 * 𝒞 + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [𝒧, 𝒭, 𝔥, 𝒬, 𝒩]
    nlinarith
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natLt` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natLt_cmpBits (acc : Bool) : List Bool → List Bool → Bool
  | [], [] => acc
  | [], _ :: _ => true
  | _ :: _, [] => false
  | ba :: sa, bb :: sb =>
      isPolyTime_natLt_cmpBits (if ba == bb then acc else bb) sa sb

open Turing OMA.NWPolyBase in
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hone : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
  have pos_pos : ∀ p : PosNum, 0 < (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih => simp only [PosNum.cast_bit0]; omega
    | bit1 p ih => simp only [PosNum.cast_bit1]; omega
  have cmp_pos (p q : PosNum) (acc : Bool) :
      isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p) (Computability.encodePosNum q) =
        if (p : ℕ) < (q : ℕ) then true else if (p : ℕ) = (q : ℕ) then acc else false := by
    induction p generalizing q acc with
    | one =>
      cases q with
      | one => simp [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
      | bit0 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit1 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
    | bit0 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q') by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits true (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' true]
        simp only [PosNum.cast_bit0, PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' + 1 by omega]
    | bit1 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits false (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' false]
        simp only [PosNum.cast_bit1, PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' by omega]
        · simp [h, show ¬((q' : ℕ) + q' + 1 < q' + q') by omega]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q') by omega,
            show (p' : ℕ) + p' + 1 ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
  have cmp_nat (m n : ℕ) :
      isPolyTime_natLt_cmpBits false (Computability.encodeNat m) (Computability.encodeNat n) =
        decide (m < n) := by
    unfold Computability.encodeNat
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        subst hm0; subst hn0; rfl
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        have hq := pos_pos q
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum q with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hm0, hnq]
          exact (decide_eq_true hq).symm
    | pos p =>
      have hmp : m = (p : ℕ) := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      have hp := pos_pos p
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum p with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hmp, hn0]
          exact (decide_eq_false (by omega)).symm
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum, cmp_pos p q false, hmp, hnq]
        by_cases hlt : (p : ℕ) < (q : ℕ)
        · simp [hlt]
        · simp [hlt]
  let cmpStmt (acc : Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) :=
    .pop 2 (fun _ o => (o, none)) <|
      .pop 0 (fun v o => (v.1, o)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => if v.1 == v.2 then acc else v.2.getD false)
            (.load (fun _ => (none, none)) <| .goto fun _ => 3)
            (.load (fun _ => (none, none)) <| .goto fun _ => 2))
          (.load (fun _ => (none, none)) <| .goto fun _ => 4))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => acc) <| .load (fun _ => (none, none)) .halt))
  let prog : Fin 6 →
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1 == some true)
          (.pop 0 (fun _ o => (o, none)) <|
            .push 1 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 0)
          (.load (fun _ => (none, none)) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 1)
          (.load (fun _ => (none, none)) <| .goto fun _ => 2)
    else if q = 2 then
      cmpStmt false
    else if q = 3 then
      cmpStmt true
    else if q = 4 then
      .pop 2 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 4)
          (.push 0 (fun _ => false) <| .load (fun _ => (none, none)) .halt)
    else
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => true) <| .load (fun _ => (none, none)) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      𝒝 (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒝 (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒝 (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, (none, none), mk s0 s1 s2⟩
  let accLab (acc : Bool) : Fin 6 := if acc then 3 else 2
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) s0 s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, upd2, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) s0 [] s2) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_cons (c : Bool) (sa : List Bool) :
      N.step (cfg (some 4) [] [] (c :: sa)) = some (cfg (some 4) [] [] sa) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] (c :: sa))) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_nil :
      N.step (cfg (some 4) [] [] []) = some (cfg none [false] [] []) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_cons (c : Bool) (sb : List Bool) :
      N.step (cfg (some 5) (c :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk (c :: sb) [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_nil :
      N.step (cfg (some 5) [] [] []) = some (cfg none [true] [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_nil (acc : Bool) :
      N.step (cfg (some (accLab acc)) [] [] []) = some (cfg none [acc] [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_cons (acc bb : Bool) (sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_nil (acc ba : Bool) (sa : List Bool) :
      N.step (cfg (some (accLab acc)) [] [] (ba :: sa)) = some (cfg (some 4) [] [] sa) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_cons (acc ba bb : Bool) (sa sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] (ba :: sa)) =
        some (cfg (some (accLab (if ba == bb then acc else bb))) sb [] sa) := by
    cases acc <;> cases ba <;> cases bb <;> (
      dsimp only [accLab, cfg]
      simp [N, FinTM2.step, TM2.step, prog, cmpStmt, TM2.stepAux, mk]
      congr 2; funext k; fin_cases k <;> rfl)
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, 𝒦, 𝒤, 𝒳] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [𝒦, 𝒤, 𝒳] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [𝒳] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [𝒳] using h
  have run_cmp (sa sb : List Bool) (acc : Bool) :
      ∃ n ≤ sa.length + sb.length + 2,
        (flip bind N.step)^[n] (some (cfg (some (accLab acc)) sb [] sa)) =
          some (cfg none [isPolyTime_natLt_cmpBits acc sa sb] [] []) := by
    induction sa generalizing sb acc with
    | nil =>
      cases sb with
      | nil => exact rIn_mono (rIn_single (step_cmp_nil_nil acc)) (by omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_nil_cons acc bb sb)) (run5 sb)
        exact rIn_mono h (by simp; omega)
    | cons ba sa ih =>
      cases sb with
      | nil =>
        have h := rIn_trans (rIn_single (step_cmp_cons_nil acc ba sa)) (run4 sa)
        exact rIn_mono h (by simp; omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_cons_cons acc ba bb sa sb))
          (ih sb (if ba == bb then acc else bb))
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒞 + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change 𝒡 id (delimit a ++ b) = _; simp
  have hout : 𝒡 (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change 𝒡 id [decide (m < n)] = _
    rw [𝒸, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run_cmp a b false
    simp only [𝒲, 𝒽, 𝒵] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * 𝒞 + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [𝒧, 𝒭, 𝒬, 𝒩]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) :=
  OMA.NWPolyBase.comp_fst (γ := β) id isPolyTime_id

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

theorem isPolyTime_unaryPoly (q : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => 𝒜 (q.eval x.length) false) := by
  induction q using 𝔝 with
  | add p r hp hr =>
    simp only [𝒧]
    simpa using isPolyTime_comp' isPolyTime_unaryAdd (isPolyTime_pair hp hr)
  | monomial k a =>
    simp only [𝔞]
    induction k with
    | zero => simpa using isPolyTime_const (α := List Bool) (𝒜 a false)
    | succ k ih =>
      have h := isPolyTime_comp' isPolyTime_unaryMul (isPolyTime_pair ih isPolyTime_unaryLen)
      simpa [pow_succ, mul_assoc] using h

/- ## Assembly of H2 -/

lemma length_encodePosNum_succ (p : PosNum) :
    (Computability.encodePosNum (PosNum.succ p)).length ≤
      (Computability.encodePosNum p).length + 1 := by
  induction p with
  | one => simp [PosNum.succ, Computability.encodePosNum]
  | bit0 p _ => simp [PosNum.succ, Computability.encodePosNum]
  | bit1 p ih => simp [PosNum.succ, Computability.encodePosNum]; omega

lemma length_encodeNat_succ (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  have : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    apply Num.to_nat_inj.1; simp [Num.cast_succ]
  rw [this]
  cases h : (n : Num) with
  | zero => simp [Num.succ, Num.succ', Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    simpa [Num.succ, Num.succ', Computability.encodeNum] using length_encodePosNum_succ p

end OMA.PolyTimeLib


namespace BoundedWitness

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime 𝕩 := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem iterate_succ_zero (n : ℕ) : 𝓽^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [𝒴, ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (𝕤 : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate 𝓽 isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => 𝓽^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness


/- A linear-time machine for appending two lists in the pinned encoding. -/

namespace PnpBitLists

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.NWPolyBase (rIn_single rIn_trans rIn_mono)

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
      .branch 𝓃
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch 𝓃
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
    𝒝 (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    𝒝 (stackLists input buffer) 1 next = stackLists input next := by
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
    simp only [𝒦, 𝒤, 𝒷]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [𝒦, 𝒤, 𝒷]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [𝒦, encode_append, encode_cons, 𝒤]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞 + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [𝒲] at first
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
    rw [𝒸, 𝒸, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.reverse_append, 𝒽, 𝒲] using path
  · change n ≤ (𝒞 + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [𝒠, 𝒵] at hn
    simp [encode_length]
    omega


end PnpBitLists


/- A linear-time parser for a triple-framed bit-list field and its raw suffix. -/

namespace PnpFrames

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.NWPolyBase (rIn_single rIn_trans rIn_mono)

def splitField : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | [true] => ([], [])
  | [true, b] => ([b], [])
  | true :: b :: _ :: rest => (b :: (splitField rest).1, (splitField rest).2)

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

theorem split_encoded (xs tail : List Bool) :
    splitField (bitEncode xs ++ false :: tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs ++ false :: tail)).1,
      (splitField (bitEncode xs ++ false :: tail)).2) = _
    rw [ih]

theorem split_encoded_end (xs : List Bool) : splitField (bitEncode xs) = (xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs)).1, (splitField (bitEncode xs)).2) = _
    rw [ih]

private abbrev State := Option Bool
private abbrev Mark := Fin 2
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State

private def skipTwo (next : Cmd) : Cmd :=
  .pop 0 (fun previous _ => previous) <| .pop 0 (fun previous _ => previous) next

private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)

private def fieldProg (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <|
      .branch 𝓃
        (.pop 0 (fun _ v => v) <|
          .pop 0 (fun old _ => old) <|
          .branch (· == some true)
            (.pop 0 (fun _ v => v) <|
              .branch 𝓃
                (.pop 0 (fun _ v => v) <|
                  .pop 0 (fun old _ => old) <|
                  .pop 0 (fun old _ => old) <|
                  skipTwo (.push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0)))
                separator)
            separator)
        separator
  else
    .pop 1 (fun _ v => v) <|
      .branch 𝓃
        (.push 0 (fun _ => false) <|
          .push 0 (fun _ => true) <|
          .push 0 (·.getD false) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) .halt)

private abbrev fieldMachine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := fieldProg

private def stateLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_zero (input buffer next : List Bool) :
    𝒝 (stateLists input buffer) 0 next = stateLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_one (input buffer next : List Bool) :
    𝒝 (stateLists input buffer) 1 next = stateLists input next := by
  funext k
  fin_cases k <;> rfl

private def cfg (label : Option Mark) (input buffer : List Bool) : fieldMachine.Cfg :=
  ⟨label, none, stateLists input buffer⟩

private theorem parse_next (b : Bool) (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest.tail) (b :: buffer)) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (true :: b :: rest)) buffer)) = _
  cases b <;> cases rest <;>
    simp [encode_cons, fieldProg, separator, skipTwo, TM2.stepAux,
      stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem parse_empty (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) [] buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists [] buffer)) = _
  simp [fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_short (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_separator (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (false :: rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (false :: rest)) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem return_next (b : Bool) (output buffer : List Bool) :
    fieldMachine.step (cfg (some 1) output (b :: buffer)) =
      some (cfg (some 1) (true :: true :: true :: b :: true :: false :: output) buffer) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output (b :: buffer))) = _
  cases b <;> simp [fieldProg, TM2.stepAux, stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem return_done (output : List Bool) :
    fieldMachine.step (cfg (some 1) output []) = some (cfg none output []) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output [])) = _
  simp [fieldProg, TM2.stepAux, stateLists, update_one, cfg]
  rfl

private theorem run_parse (raw buffer : List Bool) :
    ∃ n ≤ raw.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg (some 1) (false :: bitEncode (splitField raw).2)
        ((splitField raw).1.reverse ++ buffer)) := by
  match raw with
  | [] => exact rIn_single (parse_empty buffer)
  | false :: rest =>
    exact rIn_mono (rIn_single (parse_separator rest buffer)) (by simp)
  | [true] =>
    exact rIn_mono (rIn_single (parse_short buffer)) (by simp)
  | [true, b] =>
    have run := rIn_trans (rIn_single (parse_next b [] buffer)) (rIn_single (parse_empty (b :: buffer)))
    exact rIn_mono run (by simp)
  | true :: b :: c :: rest =>
    have run := rIn_trans (rIn_single (parse_next b (c :: rest) buffer)) (run_parse rest (b :: buffer))
    simp only [splitField, 𝒦, 𝒤, 𝒷]
    exact rIn_mono run (by simp; omega)
termination_by raw.length

private theorem run_return (buffer suffix out : List Bool) :
    ∃ n ≤ buffer.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (buffer.reverse ++ out)) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil => exact rIn_single (return_done _)
  | cons b buffer ih =>
    have step := return_next b (delimit (bitEncode out) ++ suffix) buffer
    change fieldMachine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b :: buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b :: out)) ++ suffix) buffer) at step
    have run := rIn_trans (rIn_single step) (ih (b :: out))
    simp only [𝒦, 𝒤, 𝒷]
    exact rIn_mono run (by simp; omega)

private theorem size_encode (raw : List Bool) : (bitEncode raw).length = 3 * raw.length := by
  induction raw with
  | nil => rfl
  | cons b raw ih => simp [encode_cons, ih]; omega

private theorem size_left (raw : List Bool) : (splitField raw).1.length ≤ raw.length := by
  fun_induction splitField raw <;> simp_all
  all_goals omega

/-- The parser consumes canonical frames until the first separator at a frame boundary.
    Its behavior on every malformed payload is specified by the total `splitField`. -/
theorem isPolyTime_splitField : IsPolyTime splitField := by
  refine ⟨{ tm := fieldMachine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
            time := 𝒞 + 2, outputsFun := fun raw => ?_ }⟩
  have run := rIn_trans (run_parse raw [])
    (show ∃ n ≤ ((splitField raw).1.reverse ++ []).length + 1,
      (flip bind fieldMachine.step)^[n]
        (some (cfg (some 1) (false :: bitEncode (splitField raw).2)
          ((splitField raw).1.reverse ++ []))) = _ from
          run_return ((splitField raw).1.reverse ++ []) (bitEncode (splitField raw).2) [])
  let n := Classical.choose run
  have hn : n ≤ raw.length + 1 + (((splitField raw).1.reverse ++ []).length + 1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · have init_eq (l : List Bool) : initList fieldMachine l = cfg (some 0) l [] := by
      simp only [initList, cfg, fieldMachine]
      rfl
    have halt_eq (l : List Bool) : haltList fieldMachine l = cfg none l [] := by
      simp only [haltList, cfg, fieldMachine]
      rfl
    change (flip bind fieldMachine.step)^[n] (some (initList fieldMachine (𝒡 id (bitEncode raw)))) =
      some (haltList fieldMachine (𝒡 id (delimit (bitEncode (splitField raw).1) ++ bitEncode (splitField raw).2)))
    rw [𝒸, 𝒸, init_eq, halt_eq]
    dsimp only [n]
    simpa only [𝒲, 𝒽] using path
  · change n ≤ (𝒞 + 2 : Polynomial ℕ).eval (bitEncode raw).length
    simp only [𝒲, 𝒵] at hn
    simp [size_encode]
    have := size_left raw
    omega


end PnpFrames


/- Canonical bit-list operations used by bounded witness search. -/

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
      .branch 𝓃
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
    rw [blockStep, ih, 𝒦, 𝕉, 𝔶,
      bitEncode_append, 𝒤]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒞 + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (𝒡 id (bitEncode input))
    (some (𝒡 id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [𝒸]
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
    simpa only [𝒲] using blockRun expand input [] none
  · change input.length + 1 ≤ (𝒞 + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [𝒧, 𝒩, 𝒾]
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

/-- Reframing a bit list as data, with reversed output order. -/
theorem isPolyTime_reverse_bitEncode :
    IsPolyTime (fun input : List Bool => (bitEncode input).reverse) := by
  have h (input : List Bool) : input.reverse.flatMap (block true) = (bitEncode input).reverse := by
    induction input with
    | nil => rfl
    | cons bit rest ih =>
      change (bit :: rest).reverse.flatMap (block true) =
        (true :: bit :: false :: bitEncode rest).reverse
      rw [𝒦, 𝕉, 𝔶, ih]
      simp only [block, if_true, 𝒦, 𝒤, 𝒷]
      rfl
  simpa only [h] using isPolyTime_block true


end WitnessMachinePrimitives


/- Binary addressing in the lexicographic truth-table stream. -/

namespace StreamingAddresses

def index (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2*j + cond b 1 0) 0

private theorem fold_index (addr : List Bool) (a : ℕ) :
    addr.foldl (fun j b => 2*j + cond b 1 0) a = 2^addr.length * a + index addr := by
  induction addr generalizing a with
  | nil => simp [index]
  | cons b addr ih =>
    simp only [𝓔, 𝒢, index, 𝔔, 𝓧]
    rw [ih, ih, pow_succ]
    ring

theorem index_cons (b : Bool) (addr : List Bool) :
    index (b::addr) = 2^addr.length * cond b 1 0 + index addr := by
  simpa only [index, 𝓔, 𝔔, 𝓧] using
    fold_index addr (cond b 1 0)

theorem address_bound (addr : List Bool) : index addr < 2^addr.length := by
  induction addr with
  | nil => decide
  | cons b addr ih =>
    cases b <;> simp [index_cons, pow_succ] <;> omega

theorem address_exists_unique (n i : ℕ) (hi : i < 2^n) :
    ∃! addr : List Bool, addr.length = n ∧ index addr = i := by
  induction n generalizing i with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    exact ⟨[], ⟨rfl, rfl⟩, fun _ h => List.length_eq_zero_iff.mp h.1⟩
  | succ n ih =>
    let bound := 2^n
    have htop : i < bound + bound := by simpa [bound, pow_succ, 𝕥] using hi
    let b : Bool := decide (bound ≤ i)
    let j := i - bound * cond b 1 0
    have hj : j < bound := by
      by_cases high : bound ≤ i
      · simp [j,b,high]; omega
      · simp [j,b,high]; omega
    have hsum : i = bound * cond b 1 0 + j := by
      by_cases high : bound ≤ i
      · simp [j,b,high]
      · simp [j,b,high]
    obtain ⟨addr, ⟨hlen,hidx⟩, unique⟩ := ih _ hj
    refine ⟨b::addr, ⟨by simp [hlen], by rw [index_cons, hlen, hidx, ← hsum]⟩, ?_⟩
    intro other h
    cases other with
    | nil => simp at h
    | cons first tail =>
      have hlen' : tail.length = n := by simpa using h.1
      have hidx' := h.2
      rw [index_cons, hlen'] at hidx'
      have htail := address_bound tail
      rw [hlen'] at htail
      have hb : first = b := by
        cases first <;> simp [b, bound] at * <;> omega
      subst first
      apply congrArg (List.cons b)
      apply unique
      exact ⟨hlen', Nat.add_left_cancel (hidx'.trans hsum)⟩


/-- The address form of the merge query checks exactly the already-read positions.
    The lookup need only agree with its evaluator on the unique in-range addresses. -/
theorem earlier_disagreement_iff
    (n k : ℕ) (hk : k ≤ 2^n)
    (oldCode newCode : List Bool → Bool) (oldBit newBit : ℕ → Bool)
    (old_at : ∀ a : List Bool, a.length = n → oldBit (index a) = oldCode a)
    (new_at : ∀ a : List Bool, a.length = n → newBit (index a) = newCode a) :
    (∃ i < k, oldBit i ≠ newBit i) ↔
      ∃ a : List Bool, a.length = n ∧ index a < k ∧ oldCode a ≠ newCode a := by
  constructor
  · rintro ⟨i, hi, diff⟩
    obtain ⟨a, ⟨ha, index_a⟩, _⟩ := address_exists_unique n i (lt_of_lt_of_le hi hk)
    refine ⟨a, ha, index_a.symm ▸ hi, ?_⟩
    rw [← old_at a ha, ← new_at a ha, index_a]
    exact diff
  · rintro ⟨a, ha, before, diff⟩
    exact ⟨index a, before, by simpa only [old_at a ha, new_at a ha]⟩

end StreamingAddresses


/- A linear-time TM2 for the numeric value of a big-endian Boolean address. -/

namespace AddressMachine

open ComplexityTheory BitstringEncoding Turing Computability StateTransition Function

private def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + cond b 1 0

private theorem encode_digit (n : ℕ) (b : Bool) :
    encodeNat (digit n b) =
      if (!(encodeNat n).isEmpty || b) then b :: encodeNat n else [] := by
  have hBit : digit n b = n.bit b := by cases b <;> simp [digit, Nat.bit]
  change encodeNum (Num.ofNat' (digit n b)) =
    if (!(encodeNum (Num.ofNat' n)).isEmpty || b) then b :: encodeNum (Num.ofNat' n) else []
  rw [hBit, Num.ofNat'_bit]
  cases h : Num.ofNat' n with
  | zero => cases b <;> rfl
  | pos p => cases p <;> cases b <;> rfl

private theorem encode_fold_bound (input : List Bool) (n : ℕ) :
    (encodeNat (input.foldl digit n)).length ≤ input.length + (encodeNat n).length := by
  induction input generalizing n with
  | nil => simp
  | cons b rest ih =>
    simp only [𝓔, 𝒢]
    refine (ih (digit n b)).trans ?_
    rw [encode_digit]
    split <;> simp <;> omega

/-- The binary encoding needs at most one bit per input address bit. -/
theorem index_encodedLength_le (input : List Bool) :
    (encodeNat (StreamingAddresses.index input)).length ≤ input.length := by
  change (encodeNat (input.foldl digit 0)).length ≤ input.length
  have hz : (encodeNat 0).length = 0 := rfl
  simpa only [hz, 𝔄] using encode_fold_bound input 0

/-- An inclusive counter needs room for the endpoint `2^n`, which has `n + 1` bits. -/
theorem counter_encodedLength_le (n k : ℕ) (h : k ≤ 2 ^ n) :
    (encodeNat k).length ≤ n + 1 := by
  have hk : k < 2 ^ (n + 1) := by
    have hPositive : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega
  obtain ⟨addr, ⟨hLen, hIndex⟩, _⟩ := StreamingAddresses.address_exists_unique (n + 1) k hk
  rw [← hIndex, ← hLen]
  exact index_encodedLength_le addr

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Bool
  initialState := (none, false)
  m _ :=
    .pop false (fun old bit => (bit, old.2)) <|
      .branch (fun s => s.1.isSome)
        (.pop false (fun old bit => (bit, old.2)) <|
          .pop false (fun old _ => old) <|
            .peek true (fun old top => (old.1, top.isSome)) <|
              .branch (fun s => s.2 || s.1.getD false)
                (.push true (fun s => s.1.getD false) (.goto fun _ => ()))
                (.goto fun _ => ()))
        (.load (fun _ => (none, false)) .halt)

private def cfg (label : Option Unit) (state : Option Bool × Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private abbrev nextState (b : Bool) (output : List Bool) : Option Bool × Bool :=
  (some b, output.head?.isSome)

private theorem stepDigit (n : ℕ) (b : Bool) (rest : List Bool) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old (bitEncode (b :: rest)) (encodeNat n)) =
      some (cfg (some ()) (nextState b (encodeNat n)) (bitEncode rest) (encodeNat (digit n b))) := by
  rw [encode_digit]
  generalize encodeNat n = output
  cases output <;> cases b <;> apply congrArg some <;> apply cfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem stepStop (n : ℕ) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old [] (encodeNat n)) =
      some (cfg none machine.initialState [] (encodeNat n)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem run (input : List Bool) (n : ℕ) (state : Option Bool × Bool) :
    (flip bind machine.step)^[input.length + 1]
        (some (cfg (some ()) state (bitEncode input) (encodeNat n))) =
      some (cfg none machine.initialState [] (encodeNat (input.foldl digit n))) := by
  induction input generalizing n state with
  | nil => exact stepStop n state
  | cons bit rest ih =>
    rw [𝒢, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (bitEncode (bit :: rest)) (encodeNat n))) = _
    rw [stepDigit]
    exact ih (digit n bit) _

/-- Canonical output is the ordinary little-endian numeral, with zero encoded by `[]`. -/
theorem isPolyTime_index : IsPolyTime StreamingAddresses.index := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒞 + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (𝒡 id (bitEncode input))
    (some (𝒡 id (encodeNat (input.foldl digit 0)))) _
  simp only [𝒸]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) machine.initialState (bitEncode input) (encodeNat 0) := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none machine.initialState [] output := rfl
    change (flip bind machine.step)^[input.length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (encodeNat (input.foldl digit 0)))
    rw [hInit, hHalt]
    exact run input 0 machine.initialState
  · change input.length + 1 ≤ (𝒞 + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [𝒧, 𝒩, 𝒾]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [𝒢, ih]
        omega
    rw [hSize]
    omega


end AddressMachine


/- A linear-time transducer from canonical naturals to big-endian bit lists. -/

namespace CounterMachine

open ComplexityTheory BitstringEncoding Computability Turing StateTransition Function

private abbrev machine : FinTM2 where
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
      .branch 𝓃
        (.push true (fun _ => false) <|
          .push true (fun bit => bit.getD false) <|
            .push true (fun _ => true) (.goto fun _ => ()))
        .halt

private def cfg (label : Option Unit) (state : Option Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem step_bit (b : Bool) (rest output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state (b :: rest) output) =
      some (cfg (some ()) (some b) rest (true :: b :: false :: output)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem step_stop (output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state [] output) = some (cfg none none [] output) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem encode_snoc (xs : List Bool) (b : Bool) :
    bitEncode (xs ++ [b]) = bitEncode xs ++ [true, b, false] := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ [b]) =
      (true :: x :: false :: bitEncode tail) ++ [true, b, false]
    rw [ih]
    rfl

private theorem run (input output : List Bool) (state : Option Bool) :
    (flip bind machine.step)^[input.length + 1] (some (cfg (some ()) state input output)) =
      some (cfg none none [] (bitEncode input.reverse ++ output)) := by
  induction input generalizing output state with
  | nil => exact step_stop output state
  | cons b rest ih =>
    rw [𝒢, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (b :: rest) output)) = _
    rw [step_bit, ih, 𝒦, encode_snoc, 𝒤]
    rfl

/-- Convert a canonical natural to its minimal big-endian bit list. -/
theorem isPolyTime_reverse_bitEncode_nat :
    IsPolyTime (fun k : ℕ => (bitEncode k).reverse) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒞 + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (𝒡 id (bitEncode input))
    (some (𝒡 id (bitEncode (bitEncode input).reverse))) _
  simp only [𝒸]
  refine ⟨⟨(bitEncode input).length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) none (bitEncode input) [] := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none none [] output := rfl
    change (flip bind machine.step)^[(bitEncode input).length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (bitEncode (bitEncode input).reverse))
    rw [hInit, hHalt]
    simpa only [𝒲] using run (bitEncode input) [] none
  · change (bitEncode input).length + 1 ≤ (𝒞 + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [𝒧, 𝒩, 𝒾, le_refl]

private theorem index_snoc (xs : List Bool) (b : Bool) :
    StreamingAddresses.index (xs ++ [b]) = 2 * StreamingAddresses.index xs + cond b 1 0 := by
  simp [StreamingAddresses.index, List.foldl_append]

private theorem index_pos (p : PosNum) :
    StreamingAddresses.index (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, 𝒦, index_snoc, ih, cond_false, 𝔄,
      PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, 𝒦, index_snoc, ih, cond_true, PosNum.cast_bit1,
      two_mul]

/-- The big-endian interpretation recovers the input counter exactly. -/
theorem index_reverse_bitEncode_nat (k : ℕ) :
    StreamingAddresses.index (bitEncode k).reverse = k := by
  change StreamingAddresses.index (encodeNum (k : Num)).reverse = k
  calc
    _ = ((k : Num) : ℕ) := by
      cases (k : Num) with
      | zero => rfl
      | pos p => exact index_pos p
    _ = k := Num.to_of_nat k

/-- Padding the minimal address with zeros preserves its index and fills its width. -/
theorem leftPad_reverse_bitEncode_nat (k width : ℕ) (h : (bitEncode k).length ≤ width) :
    let addr := 𝒜 (width - (bitEncode k).length) false ++ (bitEncode k).reverse
    addr.length = width ∧ StreamingAddresses.index addr = k := by
  have hPad (n : ℕ) (xs : List Bool) :
      StreamingAddresses.index (𝒜 n false ++ xs) = StreamingAddresses.index xs := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, StreamingAddresses.index_cons, ih]
  dsimp only
  constructor
  · simp only [𝒠, 𝓗, 𝒵]
    omega
  · rw [hPad, index_reverse_bitEncode_nat]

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
theorem isPolyTime_tail : IsPolyTime (𝔮 : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (𝒡 id (bitEncode input))
    (some (𝒡 id (bitEncode input.tail))) _
  simp only [𝒸, 𝒾]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩


end CounterMachine


/- A total, polynomial-time codec for three raw bit-list fields. -/

namespace StreamingPayload

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open PnpBitLists PnpFrames WitnessMachinePrimitives

abbrev Payload := List Bool × List Bool × List Bool

def encode (q : Payload) : List Bool :=
  bitEncode q.1 ++ [false] ++ bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2

def decode (q : List Bool) : Payload :=
  ((splitField q).1, (splitField (splitField q).2).1,
    (splitField (splitField (splitField q).2).2).1)

theorem decode_encode (a b c : List Bool) : decode (encode (a,b,c)) = (a,b,c) := by
  unfold decode encode
  dsimp only
  simp only [𝒤, 𝒷]
  have first : splitField (bitEncode a ++ (false :: bitEncode b ++ false :: bitEncode c)) =
      (a, bitEncode b ++ false :: bitEncode c) := split_encoded a _
  rw [first]
  simp only [Prod.fst, Prod.snd]
  have second : splitField (bitEncode b ++ false :: bitEncode c) = (b, bitEncode c) :=
    split_encoded b _
  rw [second]
  simp only [Prod.fst, Prod.snd, split_encoded_end]

theorem bitEncode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    rw [bitEncode_list_bool_cons]
    simp only [𝒢, ih]
    omega

theorem encode_length (a b c : List Bool) :
    (encode (a,b,c)).length = 3*a.length + 3*b.length + 3*c.length + 2 := by
  simp only [encode, 𝒠, 𝒢, 𝓅, bitEncode_length]
  omega

theorem isPolyTime_bitEncode : IsPolyTime (bitEncode : List Bool → List Bool) := by
  simpa only [𝒽, 𝔱] using
    (isPolyTime_comp' isPolyTime_reverse isPolyTime_reverse_bitEncode)

theorem isPolyTime_encode : IsPolyTime encode := by
  have a : IsPolyTime (fun q : Payload => bitEncode q.1) :=
    isPolyTime_comp' isPolyTime_bitEncode isPolyTime_fst
  have b : IsPolyTime (fun q : Payload => bitEncode q.2.1) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have c : IsPolyTime (fun q : Payload => bitEncode q.2.2) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have append {f g : Payload → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun q => f q ++ g q) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hf hg)
  have marker : IsPolyTime (fun _ : Payload => [false]) := isPolyTime_const [false]
  have h := append (append (append (append a marker) b) marker) c
  change IsPolyTime (fun q : Payload => bitEncode q.1 ++ [false] ++
    bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2)
  simpa only [encode, 𝒤] using h

theorem isPolyTime_decode : IsPolyTime decode := by
  have rest : IsPolyTime (fun q : List Bool => (splitField q).2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_splitField
  have second : IsPolyTime (fun q : List Bool => splitField (splitField q).2) :=
    isPolyTime_comp' isPolyTime_splitField rest
  have third : IsPolyTime (fun q : List Bool => splitField (splitField (splitField q).2).2) :=
    isPolyTime_comp' isPolyTime_splitField (isPolyTime_comp' isPolyTime_snd second)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_fst isPolyTime_splitField)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst second)
      (isPolyTime_comp' isPolyTime_fst third))

theorem isPolyTime_nonempty : IsPolyTime (fun l : List Bool => !l.isEmpty) := by
  have h := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) BoundedWitness.time_length)
  convert h using 1
  funext l
  cases l <;> simp


end StreamingPayload


/- Polynomial-time numerical and Boolean wrappers for streaming witness search. -/

namespace StreamingNumbers

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib StreamingAddresses

theorem time_length : IsPolyTime (𝕤 : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime 𝕩 := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem time_nat_eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have notLess : IsPolyTime (fun p : ℕ × ℕ => !decide (p.1 < p.2)) :=
    isPolyTime_comp' time_not isPolyTime_natLt
  have notGreater : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 < p.1)) :=
    isPolyTime_comp' (f := Prod.swap) (g := fun p : ℕ × ℕ => !decide (p.1 < p.2))
      notLess isPolyTime_swap
  have both := isPolyTime_comp' time_and (isPolyTime_pair notLess notGreater)
  convert both using 1
  funext p
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with left | equal | right
  · simp [left, left.ne]
  · subst b
    simp
  · simp [right, right.ne.symm]

end StreamingNumbers

/- Strict parsing of a `BitstringEncoding.delimit` field. -/

namespace R1CanonicalSplitMachine
open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.NWPolyBase (rIn_single rIn_trans rIn_mono)

/-- An empty first output means failure; true followed by a payload means success. -/
def split (raw : List Bool) : List Bool × List Bool :=
  match undelimit raw with
  | none => ([],[])
  | some (payload,rest) => (true :: payload,rest)

theorem split_delimit (payload rest : List Bool) :
    split (delimit payload ++ rest) = (true :: payload,rest) := by
  simp [split]

theorem split_success (raw payload rest : List Bool) :
    split raw = (true :: payload,rest) ↔ undelimit raw = some (payload,rest) := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

theorem split_failure (raw : List Bool) : split raw = ([],[]) ↔ undelimit raw = none := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

private abbrev State := Option Bool
private abbrev Mark := Fin 3
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State
private def error : Cmd := .load (fun _ => none) <| .goto (fun _ => 2)
private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)
private def program (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <| .branch 𝓃
      (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
       .branch (· == some true)
         (.pop 0 (fun _ v => v) <| .branch 𝓃
           (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
            .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
           error)
         separator)
      error
  else if label = 1 then
    .pop 1 (fun _ v => v) <| .branch 𝓃
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) <| .goto (fun _ => 1))
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) .halt)
  else
    .pop 1 (fun _ v => v) <| .branch 𝓃
      (.load (fun _ => none) <| .goto (fun _ => 2))
      (.push 0 (fun _ => false) <| .load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer
private theorem update_zero (input buffer next : List Bool) :
    𝒝 (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k; fin_cases k <;> rfl
private theorem update_one (input buffer next : List Bool) :
    𝒝 (stackLists input buffer) 1 next = stackLists input next := by
  funext k; fin_cases k <;> rfl
private def cfg (label : Option Mark) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩
private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

private theorem step_next (b : Bool) (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest) (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  cases b <;> simp [encode_cons, program, error, separator, TM2.stepAux,
    stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_empty (buffer : List Bool) :
    machine.step (cfg (some 0) [] buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists [] buffer)) = _
  simp [program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_short (buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_separator (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (false::rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  simp [encode_cons, program, separator, TM2.stepAux, stackLists, update_zero, cfg]; rfl

private theorem step_emit (b : Bool) (output buffer : List Bool) :
    machine.step (cfg (some 1) output (b::buffer)) =
      some (cfg (some 1) (true::true::true::b::true::false::output) buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_success (output : List Bool) :
    machine.step (cfg (some 1) output []) =
      some (cfg none (true::true::true::true::true::false::output) []) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl
private theorem step_discard (b : Bool) (buffer : List Bool) :
    machine.step (cfg (some 2) [] (b::buffer)) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_one, cfg]
  all_goals rfl
private theorem step_failure : machine.step (cfg (some 2) [] []) = some (cfg none [false] []) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl

private theorem run_discard (buffer : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 2) [] buffer)) = some (cfg none [false] []) := by
  induction buffer with
  | nil => exact rIn_single step_failure
  | cons b buffer ih =>
    exact rIn_mono (rIn_trans (rIn_single (step_discard b buffer)) ih) (by simp; omega)

private theorem run_emit (buffer suffix out : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (true :: (buffer.reverse ++ out))) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil =>
    have h := step_success (delimit (bitEncode out) ++ suffix)
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) []) =
      some (cfg none (delimit (bitEncode (true::out)) ++ suffix) []) at h
    simpa using rIn_single h
  | cons b buffer ih =>
    have h := step_emit b (delimit (bitEncode out) ++ suffix) buffer
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b::buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b::out)) ++ suffix) buffer) at h
    have run := rIn_trans (rIn_single h) (ih (b::out))
    simp only [𝒦, 𝒤, 𝒷]
    exact rIn_mono run (by simp; omega)

private theorem run_from (raw buffer : List Bool) :
    ∃ t ≤ raw.length+buffer.length+3, (flip bind machine.step)^[t]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg none (match undelimit raw with
        | none => [false]
        | some (payload,rest) => delimit (bitEncode (true::(buffer.reverse ++ payload))) ++ bitEncode rest) []) := by
  match raw with
  | [] =>
    have run := rIn_trans (rIn_single (step_empty buffer)) (run_discard buffer)
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ buffer.length+3 by omega)
    simpa [undelimit, bitEncode, BitstringEncoding.toEncoding] using h
  | false :: rest =>
    have run := rIn_trans (rIn_single (step_separator rest buffer))
      (run_emit buffer (bitEncode rest) [])
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ (false::rest).length+buffer.length+3 by simp; omega)
    simp only [undelimit, 𝒲, 𝒢]
    simpa using h
  | [true] =>
    have run := rIn_trans (rIn_single (step_short buffer)) (run_discard buffer)
    simp only [undelimit, 𝒢, 𝓅]
    exact rIn_mono run (by omega)
  | true :: b :: rest =>
    have run := rIn_trans (rIn_single (step_next b rest buffer)) (run_from rest (b::buffer))
    cases hu : undelimit rest with
    | none =>
      simp only [undelimit, hu, 𝔘, 𝒢] at *
      exact rIn_mono run (by omega)
    | some p =>
      rcases p with ⟨payload,suffix⟩
      simp only [undelimit, hu, 𝓾, 𝒢, 𝒦, 𝒤, 𝒷] at *
      exact rIn_mono run (by omega)
termination_by raw.length

/-- Strict delimiter splitting is linear-time in the canonical encoding of
the raw Boolean input. -/
theorem isPolyTime_split : IsPolyTime split := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒞+3
            outputsFun := fun raw => ?_ }⟩
  exact Classical.choice (by
    have h := run_from raw []
    obtain ⟨t, ht, run⟩ := h
    refine ⟨⟨⟨t, ?_⟩, ?_⟩⟩
    · have hi (l : List Bool) : initList machine l = cfg (some 0) l [] := by
        simp only [initList, cfg, machine]; rfl
      have ho (l : List Bool) : haltList machine l = cfg none l [] := by
        simp only [haltList, cfg, machine]; rfl
      change (flip bind machine.step)^[t] (some (initList machine (𝒡 id (bitEncode raw)))) =
        some (haltList machine (𝒡 id (bitEncode (split raw))))
      rw [𝒸, 𝒸, hi, ho]
      cases hu : undelimit raw with
      | none => simpa [split, hu, bitEncode, BitstringEncoding.toEncoding, delimit] using run
      | some p =>
        rcases p with ⟨payload,rest⟩
        simpa [split, hu, bitEncode, BitstringEncoding.toEncoding] using run
    · change t ≤ (𝒞+3 : Polynomial ℕ).eval (bitEncode raw).length
      have size : ∀ xs : List Bool, xs.length ≤ (bitEncode xs).length := by
        intro xs
        induction xs with
        | nil => simp [bitEncode, BitstringEncoding.toEncoding]
        | cons b xs ih => simp only [encode_cons, 𝒢]; omega
      simp only [𝒧, 𝒩, 𝒬]
      simp only [𝓅, 𝔄] at ht
      have hsize := size raw
      omega)


end R1CanonicalSplitMachine

/- Linear-time bridges between canonical typed inputs and raw Boolean frames. -/

namespace OMA.R1RawEncodingMachine

open Turing BitstringEncoding ComplexityTheory Function
open OMA.PolyTimeLib

private abbrev Stack := Fin 3
private abbrev Label := Bool
private abbrev Register := Option Bool
private abbrev Command := TM2.Stmt (fun _ : Stack => Bool) Label Register

def repr (framed : Bool) (bits : List Bool) : List Bool := if framed then bitEncode bits else bits

private def collect : Command :=
  .push 1 (·.getD false) (.load (fun _ => none) (.goto (fun _ => false)))

private def emit (framed : Bool) : Command :=
  let jump : Command := .load (fun _ => none) (.goto (fun _ => true))
  if framed then
    .push 2 (fun _ => false) (.push 2 (·.getD false) (.push 2 (fun _ => true) jump))
  else .push 2 (·.getD false) jump

private def program (framedInput phase : Bool) : Command :=
  if phase then
    .pop 1 (fun _ b => b) (.branch 𝓃 (emit (!framedInput)) (.load (fun _ => none) .halt))
  else
    .pop 0 (fun _ b => b) (.branch 𝓃
      (if framedInput then .pop 0 (fun _ b => b) (.pop 0 (fun v _ => v) collect) else collect)
      (.load (fun _ => none) (.goto (fun _ => true))))

private abbrev machine (framed : Bool) : FinTM2 where
  K := Stack
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Label
  main := false
  σ := Register
  initialState := none
  m := program framed

private def stackData (input scratch output : List Bool) : Stack → List Bool :=
  fun k => if k = 0 then input else if k = 1 then scratch else output

private theorem upd0 (a b c x : List Bool) :
    𝒝 (stackData a b c) 0 x = stackData x b c := by
  funext k
  fin_cases k <;> rfl

private theorem upd1 (a b c x : List Bool) :
    𝒝 (stackData a b c) 1 x = stackData a x c := by
  funext k
  fin_cases k <;> rfl

private theorem upd2 (a b c x : List Bool) :
    𝒝 (stackData a b c) 2 x = stackData a b x := by
  funext k
  fin_cases k <;> rfl

private def cfg (framed : Bool) (phase : Option Label) (input scratch output : List Bool) :
    (machine framed).Cfg := ⟨phase, none, stackData input scratch output⟩

private theorem step_read (framed b : Bool) (xs scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output) =
      some (cfg framed (some false) (repr framed xs) (b::scratch) output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, collect, stackData, upd0, upd1] <;> rfl

private theorem step_read_end (framed : Bool) (scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) [] scratch output) =
      some (cfg framed (some true) [] scratch output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd0] <;> rfl

private theorem step_write (framed b : Bool) (xs output : List Bool) :
    (machine framed).step (cfg framed (some true) [] (b::xs) output) =
      some (cfg framed (some true) [] xs (repr (!framed) [b] ++ output)) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, emit, stackData, upd1, upd2] <;> rfl

private theorem step_write_end (framed : Bool) (output : List Bool) :
    (machine framed).step (cfg framed (some true) [] [] output) =
      some (cfg framed none [] [] output) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd1] <;> rfl

private theorem repr_nil (framed : Bool) : repr framed [] = [] := by cases framed <;> rfl

private theorem repr_append (b : Bool) (xs ys : List Bool) :
    repr b (xs++ys) = repr b xs ++ repr b ys := by
  cases b
  · rfl
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      change true :: x :: false :: bitEncode (xs++ys) =
        (true :: x :: false :: bitEncode xs) ++ bitEncode ys
      exact congrArg (fun bits => true :: x :: false :: bits) ih

private theorem read_run (framed : Bool) (xs scratch output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some false) (repr framed xs) scratch output)) =
      some (cfg framed (some true) [] (xs.reverse++scratch) output) := by
  induction xs generalizing scratch with
  | nil =>
    simp only [repr_nil, 𝓅, 𝓧, 𝔪, 𝓎, 𝒿]
    exact step_read_end framed scratch output
  | cons b xs ih =>
    rw [𝒢, 𝒪]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output)) = _
    rw [step_read, ih, 𝒦, 𝒤, 𝒷]

private theorem write_run (framed : Bool) (xs output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some true) [] xs output)) =
      some (cfg framed none [] [] (repr (!framed) xs.reverse ++ output)) := by
  induction xs generalizing output with
  | nil =>
    simp only [repr_nil, 𝓅, 𝓧, 𝔪, 𝓎, 𝒿]
    exact step_write_end framed output
  | cons b xs ih =>
    rw [𝒢, 𝒪]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some true) [] (b::xs) output)) = _
    rw [step_write, ih, 𝒦, repr_append, 𝒤]

private theorem repr_length (framed : Bool) (xs : List Bool) : xs.length ≤ (repr framed xs).length := by
  cases framed
  · rfl
  · induction xs with
    | nil => decide
    | cons b xs ih =>
      change (b::xs).length ≤ (true::b::false::bitEncode xs).length
      change xs.length ≤ (bitEncode xs).length at ih
      simp only [𝒢] at *
      omega

noncomputable def reframe (framed : Bool) : TM2ComputableInPolyTime (repr framed) (repr (!framed)) (id : List Bool → List Bool) where
  tm := machine framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*𝒞+2
  outputsFun := fun xs => by
    have hi : initList (machine framed) (repr framed xs) = cfg framed (some false) (repr framed xs) [] [] := by
      simp only [initList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    have ho : haltList (machine framed) (repr (!framed) xs) = cfg framed none [] [] (repr (!framed) xs) := by
      simp only [haltList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    change TM2OutputsInTime (machine framed) (𝒡 id (repr framed xs))
      (some (𝒡 id (repr (!framed) xs))) _
    simp only [𝒸]
    refine ⟨⟨(xs.length+1)+(xs.length+1), ?_⟩, ?_⟩
    · change (flip bind (machine framed).step)^[(xs.length+1)+(xs.length+1)]
        (some (initList (machine framed) (repr framed xs))) =
        some (haltList (machine framed) (repr (!framed) xs))
      rw [hi, ho, 𝓌, read_run, 𝒲]
      simpa only [𝒵, 𝒽, 𝒲] using
        write_run framed xs.reverse []
    · simp only [𝒧, 𝒭, 𝒩, 𝒬]
      have length := repr_length framed xs
      omega

theorem isPolyTime_encode (α : Type) [BitstringEncoding α] :
    IsPolyTime (bitEncode : α → List Bool) := by
  let wrap := reframe false
  refine ⟨{
    tm := wrap.tm
    inputAlphabet := wrap.inputAlphabet
    outputAlphabet := wrap.outputAlphabet
    time := wrap.time
    outputsFun := ?_ }⟩
  intro a
  exact wrap.outputsFun (bitEncode a)

/-- A transform on canonical bytes can be lifted to the corresponding typed function. -/
theorem typed_of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (transform : List Bool → List Bool) (timed : IsPolyTime transform)
    (correct : ∀ a, transform (bitEncode a) = bitEncode (f a)) : IsPolyTime f := by
  obtain ⟨wrap⟩ := isPolyTime_encode α
  obtain ⟨compute⟩ := timed
  obtain ⟨comp⟩ := tm2_comp wrap compute
  obtain ⟨raw⟩ := tm2_comp comp (reframe true)
  refine ⟨{
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime raw.tm (𝒡 raw.inputAlphabet.invFun (bitEncode a))
    (some (𝒡 raw.outputAlphabet.invFun (bitEncode (f a))))
    (raw.time.eval (bitEncode a).length)
  have h := raw.outputsFun a
  change TM2OutputsInTime raw.tm (𝒡 raw.inputAlphabet.invFun (bitEncode a))
    (some (𝒡 raw.outputAlphabet.invFun (transform (bitEncode a))))
    (raw.time.eval (bitEncode a).length) at h
  rwa [correct a] at h

private structure Raw where
  bits : List Bool

private instance : BitstringEncoding Raw where
  encode := Raw.bits
  decode := fun bits => some ⟨bits⟩
  decode_encode x := by cases x; rfl

private theorem pack_raw : IsPolyTime (Raw.mk : List Bool → Raw) := by
  let machine := reframe true
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := fun bits => ?_ }⟩
  exact machine.outputsFun bits

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have pair : IsPolyTime (fun payload : Raw => (payload, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have h := isPolyTime_comp' (isPolyTime_encode (Raw × List Bool))
    (isPolyTime_comp' pair pack_raw)
  convert h using 1
  funext bits
  change delimit bits = delimit bits ++ []
  exact (𝒲 _).symm

end OMA.R1RawEncodingMachine

/- A finite-state TM2 loop with a polynomial bound on every intermediate encoding.
The machine and its simulation lemmas come from the Apache-2.0 Left to Solve
proofs for ComplexityTheory.P_eq_BPP.R1.H2.
-/

namespace OMA.R1BoundedIteration

open ComplexityTheory BitstringEncoding Turing Function
open OMA.PolyTimeLib
open OMA.NWPolyBase (rIn_single rIn_trans rIn_mono eval_mono)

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
      · simp only [𝓅, 𝕢, 𝓧, 𝒵, 𝓯] at hn size ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hsa : ∀ i ≤ u.length, (bitEncode (s^[i] (s a))).length ≤ Lb := by
        intro i hi
        simpa only [𝒪] using hL (i+1) (by simpa using hi)
      have ha' : (bitEncode a).length ≤ Lb := by
        simpa only [𝓯] using hL 0 (𝓼 _)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by
        simpa only [𝓯] using hsa 0 (𝓼 _)
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : 𝒝 (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) = 𝒝 (fun _ => []) M.k₀ (𝒡 H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, 𝓪]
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
        simp [eo, 𝔴]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← 𝒪] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := 𝒵
      have e2 : (𝒡 H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := 𝓓 _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := 𝔂 _ _
      rw [𝒢, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact 𝒞 + 1 + 𝒞 * (2 * bound + 3 +
      H.time.comp bound) +
      bound + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : 𝒡 ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact 𝒸 _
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
    simp only [𝒲] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (𝒞 + 1 + 𝒞 * (2 * bound + 3 +
          H.time.comp bound) +
          bound + 2).eval n := by
      simp only [𝒧, 𝒭, 𝒩, 𝒬, 𝒾, 𝓥]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) := 𝓀 _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (𝒡 (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((𝒞 + 1 + 𝒞 * (2 * bound + 3 +
            H.time.comp bound) +
            bound + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [𝓾]
        congr 2
        exact (𝒸 _).symm)
    exact key _ hin

end OMA.R1BoundedIteration

/- TM2 operations on lists of arbitrary canonically encoded elements. -/

namespace OMA.R1TypedLists

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1RawEncodingMachine OMA.R1BoundedIteration
open OMA.NWPolyBase (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem code_cons (a : α) (xs : List α) :
    bitEncode (a::xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

theorem code_nil : bitEncode ([] : List α) = [] := rfl

theorem code_append (xs ys : List α) : bitEncode (xs++ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [𝓬, code_cons, ih, 𝒤]

theorem length_le_code (xs : List α) : xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [code_cons, 𝒢, 𝒠, length_delimit]; omega

theorem isPolyTime_cons : IsPolyTime (fun p : α × List α => p.1 :: p.2) := by
  exact typed_of_raw _ id isPolyTime_id (by rintro ⟨a,xs⟩; rfl)

private theorem time_append_bits {D : Type} [BitstringEncoding D] {f g : D → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun z => f z ++ g z) :=
  isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair hf hg)

theorem isPolyTime_append : IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw => (split raw).1.tail ++ (split raw).2
  have all := R1CanonicalSplitMachine.isPolyTime_split
  have tagged := isPolyTime_comp' isPolyTime_fst all
  have a := isPolyTime_comp' CounterMachine.isPolyTime_tail tagged
  have b := isPolyTime_comp' isPolyTime_snd all
  have timed : IsPolyTime transform := time_append_bits a b
  apply typed_of_raw _ transform timed
  rintro ⟨xs,ys⟩
  change ((split (delimit (bitEncode xs) ++ bitEncode ys)).1.tail ++
    (split (delimit (bitEncode xs) ++ bitEncode ys)).2) = bitEncode (xs++ys)
  rw [show split (delimit (bitEncode xs) ++ bitEncode ys) = (true::bitEncode xs,bitEncode ys)
    from R1CanonicalSplitMachine.split_delimit _ _, code_append]
  rfl

def headTail (default : α) : List α → α × List α
  | [] => (default,[])
  | a::xs => (a,xs)

theorem isPolyTime_headTail (default : α) : IsPolyTime (headTail default) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw =>
    if !(split raw).1.isEmpty then delimit (split raw).1.tail ++ (split raw).2
    else bitEncode (default, ([] : List α))
  have h := R1CanonicalSplitMachine.isPolyTime_split
  have a := isPolyTime_comp' isPolyTime_fst h
  have tail := isPolyTime_comp' CounterMachine.isPolyTime_tail a
  have delim := isPolyTime_comp' isPolyTime_delimit tail
  have rest := isPolyTime_comp' isPolyTime_snd h
  have tag := isPolyTime_comp' (f := fun raw => (split raw).1) StreamingPayload.isPolyTime_nonempty a
  have yes := time_append_bits delim rest
  have valid : IsPolyTime transform := isPolyTime_ite tag yes (isPolyTime_const _)
  apply typed_of_raw _ transform valid
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    simp [transform, split, R1CanonicalSplitMachine.split_delimit, headTail]
    rfl

theorem isPolyTime_nonempty : IsPolyTime (fun xs : List α => !xs.isEmpty) := by
  have h := isPolyTime_comp' StreamingPayload.isPolyTime_nonempty (isPolyTime_encode (List α))
  convert h using 1
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    cases bitEncode x <;> rfl

def foldStep (f : β × α → β) (p : β × List α) : β × List α :=
  match p.2 with
  | [] => p
  | a::xs => (f (p.1,a),xs)

private theorem time_foldStep (f : β × α → β) (hf : IsPolyTime f) (default : α) :
    IsPolyTime (foldStep f) := by
  have hd : IsPolyTime (fun p : β × List α => headTail default p.2) :=
    isPolyTime_comp' (isPolyTime_headTail default) isPolyTime_snd
  have a := isPolyTime_comp' isPolyTime_fst hd
  have xs := isPolyTime_comp' isPolyTime_snd hd
  have step := isPolyTime_comp' hf (isPolyTime_pair isPolyTime_fst a)
  have tag := isPolyTime_comp' (f := fun p : β × List α => p.2) isPolyTime_nonempty isPolyTime_snd
  have timed := isPolyTime_ite tag (isPolyTime_pair step xs) isPolyTime_id
  convert timed using 1
  funext p
  rcases p with ⟨b,xs⟩
  cases xs <;> rfl

theorem foldStep_iterate (f : β × α → β) (p : β × List α) (i : ℕ) :
    (foldStep f)^[i] p = ((p.2.take i).foldl (fun b a => f (b,a)) p.1,p.2.drop i) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rcases p with ⟨b,xs⟩
    cases xs with
    | nil => rw [𝒪]; simp [foldStep, ih]
    | cons a xs => rw [𝒪]; simp [foldStep, ih]

theorem foldl_bound_from_prefix (f : β × α → β) (hf : IsPolyTime f) (default : α)
    (bound : Polynomial ℕ) (sizes : ∀ p : β × List α, ∀ i : ℕ,
      (bitEncode ((p.2.take i).foldl (fun b a => f (b,a)) p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : β × List α => p.2.foldl (fun b a => f (b,a)) p.1) := by
  let shape : Polynomial ℕ := 2*bound+1+𝒞
  have iterated := isPolyTime_iterate_bounded (foldStep f) (time_foldStep f hf default) shape (by
    intro p n _
    rw [foldStep_iterate]
    let a := (p.1.2.take n).foldl (fun b x => f (b,x)) p.1.1
    let xs := p.1.2
    let k := (bitEncode p).length
    have hsize : (bitEncode p.1).length ≤ k := by
      change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [𝒠, length_delimit]
      omega
    have acc : (bitEncode a).length ≤ bound.eval k := (sizes p.1 n).trans (eval_mono _ hsize)
    have tail : (bitEncode (xs.drop n)).length ≤ k := by
      have e := code_append (xs.take n) (xs.drop n)
      rw [𝔇] at e
      change (bitEncode (xs.drop n)).length ≤ k
      have hh : (bitEncode xs).length ≤ (bitEncode p.1).length := by
        change _ ≤ (delimit (bitEncode p.1.1) ++ bitEncode xs).length
        simp
      simp only [e, 𝒠] at hh
      omega
    change (delimit (bitEncode a) ++ bitEncode (xs.drop n)).length ≤ shape.eval k
    simp only [𝒠, length_delimit, shape, 𝒧, 𝒭, 𝒩, 𝒬, 𝒾]
    omega)
  have counter : IsPolyTime (fun p : β × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have run := isPolyTime_comp' iterated (isPolyTime_pair isPolyTime_id counter)
  have verdict := isPolyTime_comp' isPolyTime_fst run
  convert verdict using 1
  funext p
  change p.2.foldl (fun b a => f (b,a)) p.1 = ((foldStep f)^[(bitEncode p.2).length] p).1
  rw [foldStep_iterate, List.take_of_length_le (length_le_code p.2)]

end OMA.R1TypedLists

/- Polynomial-time maps on canonically encoded lists. -/

namespace OMA.R1ListMapTime

open ComplexityTheory BitstringEncoding Turing
open OMA.PolyTimeLib OMA.R1TypedLists
open OMA.NWPolyBase (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem encoded_output_bound (g : α → β) (ht : IsPolyTime g) :
    ∃ bound : Polynomial ℕ, ∀ x, (bitEncode (g x)).length ≤ bound.eval (bitEncode x).length := by
  obtain ⟨m⟩ := ht
  refine ⟨𝒞 + 𝓂 (maxPushes m.tm)*m.time, ?_⟩
  intro x
  have h := output_length_le m.tm (m.outputsFun x)
  simpa only [𝓓, bitEncode, 𝒧, 𝒩, 𝒭, 𝔰] using h

theorem code_mem_le (xs : List α) (x : α) (hx : x ∈ xs) :
    (bitEncode x).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [code_cons, 𝒠, length_delimit]
    rcases List.mem_cons.mp hx with rfl | hxs
    · omega
    · have h := ih hxs
      omega

theorem map_bound (g : α → β) (dst : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (bitEncode (g x)).length ≤ dst) :
    (bitEncode (xs.map g)).length ≤ xs.length*(2*dst+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have one := h x 𝔑
    have more := ih (fun a ha => h a (𝔉 _ ha))
    simp only [𝔨, code_cons, 𝒠, length_delimit, 𝒢, 𝔟, 𝕈]
    omega

def pushMap (g : α → β) (p : List β × α) : List β := p.1 ++ [g p.2]

private theorem fold_map (g : α → β) (base : List β) (xs : List α) :
    xs.foldl (fun acc a => pushMap g (acc,a)) base = base ++ xs.map g := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [𝓔, ih]
    simp only [pushMap, 𝔨, 𝒤, 𝒷]

theorem isPolyTime_map (g : α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (𝒡 g) := by
  have mapped : IsPolyTime (fun p : List β × α => g p.2) := isPolyTime_comp' time isPolyTime_snd
  have singleton : IsPolyTime (fun p : List β × α => [g p.2]) :=
    isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair mapped (isPolyTime_const []))
  have first : IsPolyTime (fun p : List β × α => p.1) := isPolyTime_fst
  have push : IsPolyTime (pushMap g) := by
    unfold pushMap
    exact isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair first singleton)
  obtain ⟨r,hr⟩ := encoded_output_bound g time
  let bound : Polynomial ℕ := 𝒞 + 𝒞*(2*r+1)
  have fold := foldl_bound_from_prefix (pushMap g) push default bound (by
    intro p i
    rw [fold_map, code_append, 𝒠]
    let n := (bitEncode p).length
    have accLen : (bitEncode p.1).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [𝒠, length_delimit]
      omega
    have inLen : (bitEncode p.2).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    have count : (p.2.take i).length ≤ n := by
      rw [𝔚]
      exact (𝕘 _ _).trans ((length_le_code p.2).trans inLen)
    have hl : ∀ x ∈ p.2.take i, (bitEncode (g x)).length ≤ r.eval n := by
      intro x hx
      exact (hr x).trans (eval_mono _ ((code_mem_le p.2 x (𝕅 hx)).trans inLen))
    have out := (map_bound g _ _ hl).trans (𝓀 (2*r.eval n+1) count)
    change _ ≤ bound.eval n
    simp only [bound, 𝒧, 𝒭, 𝒩, 𝒬, 𝒾]
    omega)
  have h := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert h using 1
  funext xs
  simpa using (fold_map g [] xs).symm

end OMA.R1ListMapTime

/- Number a list in polynomial time without expanding arbitrary integers in unary. -/

namespace OMA.R1ListEnumerate

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1BoundedIteration

def tick (p : ℕ × List ℕ) : ℕ × List ℕ := (p.1+1,p.2++[p.1])

private theorem tick_time : IsPolyTime tick := by
  have n : IsPolyTime (fun p : ℕ × List ℕ => p.1) := isPolyTime_fst
  have xs : IsPolyTime (fun p : ℕ × List ℕ => p.2) := isPolyTime_snd
  have singleton : IsPolyTime (fun p : ℕ × List ℕ => [p.1]) :=
    isPolyTime_comp' (isPolyTime_cons (α := ℕ)) (isPolyTime_pair n (isPolyTime_const []))
  have emit : IsPolyTime (fun p : ℕ × List ℕ => p.2 ++ [p.1]) :=
    isPolyTime_comp' (isPolyTime_append (α := ℕ)) (isPolyTime_pair xs singleton)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc n) emit

theorem tick_iterate (n rounds : ℕ) (xs : List ℕ) :
    tick^[rounds] (n,xs) = (n+rounds,xs++𝓺 n rounds) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [𝒴, ih, tick, 𝕄, 𝒤, Nat.add_succ]
    simp [𝔯]

private theorem nat_size_add (n k : ℕ) : (bitEncode (n+k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n+k)
    change (bitEncode (n+k+1)).length ≤ (bitEncode (n+k)).length+1 at h
    rw [← 𝔯]
    omega

private theorem code_list_bound (xs : List ℕ) (bound : ℕ)
    (sizes : ∀ x ∈ xs, (bitEncode x).length ≤ bound) :
    (bitEncode xs).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have h := sizes x 𝔑
    have ht := ih (fun y hy => sizes y (𝔉 _ hy))
    simp only [code_cons, 𝒠, length_delimit, 𝒢, 𝔟, 𝕈]
    omega

private theorem tick_bound (p : (ℕ × List ℕ) × List Bool) (i : ℕ) (hi : i ≤ p.2.length) :
    (bitEncode (tick^[i] p.1)).length ≤
      (𝒞*(4*𝒞+1)+5*𝒞+1 : Polynomial ℕ).eval (bitEncode p).length := by
  rcases p with ⟨⟨n,xs⟩,fuel⟩
  change i ≤ fuel.length at hi
  let N := (bitEncode ((n,xs),fuel)).length
  have hN : N = 2*(2*(bitEncode n).length+1+(bitEncode xs).length)+1+(bitEncode fuel).length := by
    change (delimit (delimit (bitEncode n) ++ bitEncode xs) ++ bitEncode fuel).length = _
    simp only [𝒠, length_delimit]
  have hf := length_le_code fuel
  have hiN : i ≤ N := by omega
  have ha : (bitEncode (n+i)).length ≤ 2*N := by
    have h := nat_size_add n i
    omega
  have hall : ∀ v ∈ 𝓺 n i, (bitEncode v).length ≤ 2*N := by
    intro v hv
    have ⟨lower,upper⟩ := List.mem_range'_1.mp hv
    have h := nat_size_add n (v-n)
    rw [Nat.add_sub_cancel' lower] at h
    omega
  have hlen := code_list_bound (𝓺 n i) (2*N) hall
  simp only [List.length_range'] at hlen
  rw [show 2*(2*N) = 4*N by omega] at hlen
  have hb := 𝓀 (4*N+1) hiN
  rw [tick_iterate]
  change (delimit (bitEncode (n+i)) ++ bitEncode (xs ++ 𝓺 n i)).length ≤ _
  simp only [code_append, 𝒠, length_delimit, 𝒧, 𝒭, 𝒩, 𝒬, 𝒾]
  change 2*(bitEncode (n+i)).length+1+((bitEncode xs).length+(bitEncode (𝓺 n i)).length) ≤
    N*(4*N+1)+5*N+1
  omega

private theorem range_zero (i : ℕ) : 𝓺 0 i = 𝒻 i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [𝕄, 𝔡, ih, 𝓧]

theorem isPolyTime_range_of_length : IsPolyTime (fun fuel : List Bool => 𝒻 fuel.length) := by
  have loop := isPolyTime_iterate_bounded tick tick_time _ tick_bound
  have start : IsPolyTime (fun fuel : List Bool => (((0 : ℕ), ([] : List ℕ)),fuel)) :=
    isPolyTime_pair (isPolyTime_const (0,[])) isPolyTime_id
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd loop) start
  convert h using 1
  funext fuel
  change 𝒻 fuel.length = ((tick^[fuel.length]) (0,[])).2
  rw [tick_iterate, 𝒿, range_zero]

theorem isPolyTime_range_of_typed_length {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun xs : List α => 𝒻 xs.length) := by
  have mask := OMA.R1ListMapTime.isPolyTime_map (fun _ : α => false) (isPolyTime_const false) default
  have result := isPolyTime_comp' isPolyTime_range_of_length mask
  simpa only [𝓓] using result

end OMA.R1ListEnumerate

/- A polynomial-time list filter with a shared read-only parameter. -/

namespace OMA.R1ListFilterTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists

variable {α κ : Type} [BitstringEncoding α] [BitstringEncoding κ]

theorem code_filter_le (test : α → Bool) (xs : List α) :
    (bitEncode (xs.filter test)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [𝓫]
    by_cases yes : test x = true
    · simp only [yes, if_true, code_cons, 𝒠]
      exact 𝕌 ih _
    · rw [if_neg yes, code_cons, 𝒠]
      omega

private theorem code_take_le (xs : List α) (i : ℕ) :
    (bitEncode (xs.take i)).length ≤ (bitEncode xs).length := by
  have h := code_append (xs.take i) (xs.drop i)
  rw [𝔇] at h
  simp only [h, 𝒠]
  omega

def keep (test : κ × α → Bool) (p : (κ × List α) × α) : κ × List α :=
  if test (p.1.1,p.2) then (p.1.1,p.1.2++[p.2]) else p.1

private theorem fold_keep (test : κ × α → Bool) (k : κ) (base xs : List α) :
    xs.foldl (fun acc x => keep test (acc,x)) (k,base) =
      (k,base ++ xs.filter (fun x => test (k,x))) := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [𝓔, 𝓫]
    by_cases h : test (k,x) = true
    · have hk : keep test ((k,base),x) = (k,base++[x]) := if_pos h
      rw [hk, ih, if_pos h, 𝒤, 𝒷]
    · have hk : keep test ((k,base),x) = (k,base) := if_neg h
      rw [hk, if_neg h]
      exact ih base

theorem isPolyTime_filterWith (test : κ × α → Bool) (time : IsPolyTime test) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.filter (fun x => test (p.1,x))) := by
  let D := (κ × List α) × α
  have orig : IsPolyTime (fun p : D => p.1) := isPolyTime_fst
  have key : IsPolyTime (fun p : D => p.1.1) := isPolyTime_comp' isPolyTime_fst orig
  have base : IsPolyTime (fun p : D => p.1.2) := isPolyTime_comp' isPolyTime_snd orig
  have one : IsPolyTime (fun p : D => [p.2]) := isPolyTime_comp' (isPolyTime_cons (α := α))
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  have next : IsPolyTime (fun p : D => p.1.2++[p.2]) :=
    isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair base one)
  have choose := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have step : IsPolyTime (keep test) := isPolyTime_ite choose (isPolyTime_pair key next) orig
  have fold := foldl_bound_from_prefix (keep test) step default 𝒞 (by
    rintro ⟨⟨k,base⟩,xs⟩ i
    rw [fold_keep]
    change (delimit (bitEncode k) ++ bitEncode (base ++ (xs.take i).filter (fun x => test (k,x)))).length ≤
      𝒞.eval (delimit (delimit (bitEncode k) ++ bitEncode base) ++ bitEncode xs).length
    have hl := (code_filter_le (fun x => test (k,x)) (xs.take i)).trans (code_take_le xs i)
    simp only [𝒩, code_append, 𝒠, length_delimit]
    omega)
  have start : IsPolyTime (fun p : κ × List α => ((p.1,([] : List α)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd fold) start
  convert run using 1
  funext p
  change _ = (List.foldl (fun acc x => keep test (acc,x)) (p.1,[]) p.2).2
  rw [fold_keep, 𝒿]

end OMA.R1ListFilterTime

/- Time-safe conversion of a binary variable index to bounded unary. -/

namespace OMA.R1BoundedUnary

open BitstringEncoding ComplexityTheory Function OMA.PolyTimeLib

def fill (p : ℕ × List Bool) : ℕ × List Bool :=
  if decide (p.2.length < p.1) then (p.1,p.2++[true]) else p

private theorem fill_time : IsPolyTime fill := by
  have size : IsPolyTime (fun p : ℕ × List Bool => p.2.length) :=
    isPolyTime_comp' StreamingNumbers.time_length isPolyTime_snd
  have first : IsPolyTime (fun p : ℕ × List Bool => p.1) := isPolyTime_fst
  have guard := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair size first)
  have more : IsPolyTime (fun p : ℕ × List Bool => p.2 ++ [true]) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair isPolyTime_snd (isPolyTime_const [true]))
  exact isPolyTime_ite guard (isPolyTime_pair first more) isPolyTime_id

private theorem code_pair_length (p : ℕ × List Bool) :
    (bitEncode p).length = 2*(bitEncode p.1).length+1+3*p.2.length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp only [𝒠, length_delimit, StreamingPayload.bitEncode_length]

private theorem fill_size (p : ℕ × List Bool) : (bitEncode (fill p)).length ≤ (bitEncode p).length+3 := by
  unfold fill
  split
  · simp only [code_pair_length, 𝒠, 𝕀]
    omega
  · omega

theorem fill_run (n rounds : ℕ) : fill^[rounds] (n,[]) = (n,𝒜 (min n rounds) true) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [𝒴, ih]
    by_cases h : rounds < n
    · simp [fill, min_eq_right h.le, h, List.replicate_succ']
    · have hle : n ≤ rounds := by omega
      simp [fill, min_eq_left hle, min_eq_left (show n ≤ rounds+1 by omega)]

/-- Produce the unary index, clipped to a supplied list length on every input. -/
def writeUnary (p : ℕ × List Bool) : List Bool := 𝒜 (min p.1 p.2.length) true

theorem isPolyTime_writeUnary : IsPolyTime writeUnary := by
  have start : IsPolyTime (fun p : ℕ × List Bool => ((p.1, ([] : List Bool)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_iterate fill fill_time 3 fill_size) start
  have result := isPolyTime_comp' isPolyTime_snd run
  convert result using 1
  funext p
  exact (congrArg Prod.snd (fill_run p.1 p.2.length)).symm

theorem writeUnary_exact (i : ℕ) (budget : List Bool) (covers : i ≤ budget.length) :
    writeUnary (i,budget) = 𝒜 i true := by simp [writeUnary, min_eq_left covers]

end OMA.R1BoundedUnary

/- Polynomial-time typed list lookup, with numerical indices clipped to the input. -/

namespace OMA.R1ListLookupTime

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1RawEncodingMachine OMA.R1BoundedUnary

variable {α : Type} [BitstringEncoding α]

private theorem tailCode (xs : List α) : (bitEncode xs.tail).length ≤ (bitEncode xs).length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (bitEncode xs).length ≤ (delimit (bitEncode x) ++ bitEncode xs).length
    simp

private theorem tail_iterate (xs : List α) (i : ℕ) : (𝔮^[i]) xs = xs.drop i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    rw [𝒪, ih]
    cases xs <;> simp

theorem isPolyTime_drop (default : α) : IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_headTail default)
  have tail : IsPolyTime (𝔮 : List α → List α) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have loop := isPolyTime_iterate _ tail 0 (by intro xs; simpa only [𝔄] using tailCode xs)
  have code : IsPolyTime (fun p : ℕ × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have fuel := isPolyTime_comp' isPolyTime_writeUnary (isPolyTime_pair isPolyTime_fst code)
  have applied := isPolyTime_comp' loop (isPolyTime_pair isPolyTime_snd fuel)
  convert applied using 1
  funext p
  change p.2.drop p.1 = (𝔮^[(writeUnary (p.1,bitEncode p.2)).length]) p.2
  rw [tail_iterate, writeUnary, 𝓗]
  by_cases h : p.1 ≤ (bitEncode p.2).length
  · rw [min_eq_left h]
  · have e1 : p.2.drop p.1 = [] := 𝔷 ((length_le_code p.2).trans (by omega))
    have e2 : p.2.drop (min p.1 (bitEncode p.2).length) = [] := 𝔷 (le_min ((length_le_code p.2).trans (by omega)) (length_le_code p.2))
    rw [e1,e2]

theorem isPolyTime_getD (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2[p.1]?.getD default) := by
  have h := isPolyTime_comp' isPolyTime_fst (isPolyTime_headTail default)
  have first : IsPolyTime (fun xs : List α => xs.head?.getD default) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have result := isPolyTime_comp' first (isPolyTime_drop default)
  convert result using 1
  funext p
  simp [List.head?_eq_getElem?]

end OMA.R1ListLookupTime

/- A polynomial-time map with one shared input parameter. -/

namespace OMA.R1ListMapWithTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime
open OMA.NWPolyBase (eval_mono)

variable {α β κ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding κ]

def appendMapped (g : κ × α → β) (u : (κ × List β) × α) : κ × List β :=
  (u.1.1,u.1.2 ++ [g (u.1.1,u.2)])

private theorem fold_mapWith (g : κ × α → β) (key : κ) (out : List β) (xs : List α) :
    xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out) = (key,out++xs.map (fun a => g (key,a))) := by
  induction xs generalizing out with
  | nil => simp
  | cons a xs ih =>
    rw [𝓔]
    change xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out++[g (key,a)]) = _
    rw [ih]
    simp only [𝒤, 𝒷, 𝔨]

private theorem stepTime (g : κ × α → β) (time : IsPolyTime g) : IsPolyTime (appendMapped g) := by
  have saved : IsPolyTime (fun p : (κ × List β) × α => p.1) := isPolyTime_fst
  have key := isPolyTime_comp' isPolyTime_fst saved
  have out := isPolyTime_comp' isPolyTime_snd saved
  have elem := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have single := isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair elem (isPolyTime_const []))
  have more := isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair out single)
  exact isPolyTime_pair key more

theorem isPolyTime_mapWith (g : κ × α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.map (fun a => g (p.1,a))) := by
  obtain ⟨r, hr⟩ := encoded_output_bound g time
  let q : Polynomial ℕ := r.comp (3*𝒞+1)
  let bound : Polynomial ℕ := 𝒞 + 𝒞*(2*q+1)
  have timed := foldl_bound_from_prefix (appendMapped g) (stepTime g time) default bound (by
    rintro ⟨⟨key,out⟩,xs⟩ i
    rw [fold_mapWith]
    let k := (bitEncode ((key,out),xs)).length
    have input : k = 2*(2*(bitEncode key).length+1+(bitEncode out).length)+1+(bitEncode xs).length := by
      change (delimit (delimit (bitEncode key) ++ bitEncode out) ++ bitEncode xs).length = _
      simp only [𝒠, length_delimit]
    have values : ∀ a ∈ xs.take i, (bitEncode (g (key,a))).length ≤ r.eval (3*k+1) := by
      intro a ha
      have he := code_mem_le xs a (𝕅 ha)
      have size : (bitEncode (key,a)).length ≤ 3*k+1 := by
        change (delimit (bitEncode key) ++ bitEncode a).length ≤ _
        simp only [𝒠, length_delimit]
        omega
      exact (hr (key,a)).trans (eval_mono _ size)
    have part := map_bound (fun a => g (key,a)) (r.eval (3*k+1)) (xs.take i) values
    have count := length_le_code xs
    have hk : (xs.take i).length ≤ k := by rw [𝔚]; omega
    have most := part.trans (𝓀 (2*r.eval (3*k+1)+1) hk)
    change (delimit (bitEncode key) ++ bitEncode (out ++ (xs.take i).map (fun a => g (key,a)))).length ≤ bound.eval k
    simp only [code_append, 𝒠, length_delimit, bound, q, 𝒧, 𝒭, 𝓥, 𝒩, 𝒬, 𝒾]
    omega)
  have setup : IsPolyTime (fun p : κ × List α => ((p.1,([] : List β)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd timed) setup
  convert run using 1
  funext p
  change _ = (p.2.foldl (fun acc a => appendMapped g (acc,a)) (p.1,[])).2
  rw [fold_mapWith, 𝒿]

end OMA.R1ListMapWithTime

/- Polynomial-time construction of the full occurrence label table. -/

namespace OMA.R1OccurrenceTableTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime

variable {α : Type} [BitstringEncoding α]

private theorem encode_flatten_bound (xs : List (List α)) :
    (bitEncode xs.flatten).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [𝕔, code_append, code_cons, 𝒠, length_delimit]
    omega

private theorem keep_append (a : List α) (xs : List (List α)) :
    xs.foldl (fun base part => base ++ part) a = a ++ xs.flatten := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih => rw [𝓔, ih, 𝕔, 𝒤]

theorem isPolyTime_flatten : IsPolyTime (List.flatten : List (List α) → List α) := by
  have f := foldl_bound_from_prefix (fun q : List α × List α => q.1 ++ q.2)
    (isPolyTime_append (α := α)) ([] : List α) 𝒞 (by
      intro p i
      rw [keep_append, code_append, 𝒠]
      have hs := code_append (p.2.take i) (p.2.drop i)
      rw [𝔇] at hs
      have ht := encode_flatten_bound (p.2.take i)
      change _ ≤ 𝒞.eval (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [𝒩, 𝒠, length_delimit]
      simp only [hs, 𝒠] at ht ⊢
      omega)
  have done := isPolyTime_comp' f (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert done using 1
  funext xs
  simpa using (keep_append [] xs).symm

end OMA.R1OccurrenceTableTime

/- A prefix bounded by the input list, even when the requested length is binary. -/

namespace OMA.GapListTakeTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

private theorem filter_range_lt (k n : ℕ) :
    (𝒻 n).filter (fun i => decide (i < k)) = 𝒻 (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝔡, List.filter_append, ih]
    by_cases h : n < k
    · rw [𝕙 (by omega : n ≤ k), 𝕙 (by omega : n+1 ≤ k), 𝔡]
      simp [h]
    · rw [𝕝 (by omega : k ≤ n), 𝕝 (by omega : k ≤ n+1)]
      simp [h]

private theorem take_as_lookup {α : Type} (default : α) (xs : List α) (k : ℕ) :
    ((𝒻 (min k xs.length)).map (fun i => xs[i]?.getD default)) = xs.take k := by
  apply 𝓜
  · simp
  · intro i hi hj
    rw [𝔚] at hj
    have hxs : i < xs.length := lt_of_lt_of_le hj (𝕘 _ _)
    simp only [𝕕, List.getElem_range, List.getElem_take, 𝓄 hxs, 𝒼]

theorem isPolyTime_take {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2.take p.1) := by
  let small : ℕ × ℕ → Bool := fun p => decide (p.2 < p.1)
  have swap : IsPolyTime (fun p : ℕ × ℕ => (p.2,p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have smallTime : IsPolyTime small := isPolyTime_comp' isPolyTime_natLt swap
  have range := isPolyTime_comp' (R1ListEnumerate.isPolyTime_range_of_typed_length default)
    (isPolyTime_snd (α := ℕ) (β := List α))
  have indices := isPolyTime_comp' (R1ListFilterTime.isPolyTime_filterWith small smallTime 0)
    (isPolyTime_pair isPolyTime_fst range)
  let read : List α × ℕ → α := fun p => p.1[p.2]?.getD default
  have readTime : IsPolyTime read :=
    isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD default)
      (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have composed := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith read readTime 0)
    (isPolyTime_pair isPolyTime_snd indices)
  convert composed using 1
  funext p
  symm
  change ((𝒻 p.2.length).filter (fun i => decide (i < p.1))).map
    (fun i => p.2[i]?.getD default) = p.2.take p.1
  rw [filter_range_lt]
  exact take_as_lookup default p.2 p.1

end OMA.GapListTakeTime


namespace OMA.NW94Design

open ComplexityTheory BitstringEncoding

/- ### 1. Exact LSB-first binary properties of `bitEncode : ℕ → List Bool` -/

private theorem encodePosNum_getD (p : PosNum) (j : ℕ) :
    (Computability.encodePosNum p)[j]?.getD false = (p : ℕ).testBit j := by
  induction p generalizing j with
  | one =>
    cases j with
    | zero => decide
    | succ j =>
      simp only [Computability.encodePosNum, 𝓒, List.getElem?_nil,
        Option.getD_none]
      change false = (1 : ℕ).testBit (j + 1)
      rw [𝓭]; simp
  | bit0 p ih =>
    have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      change (p : ℕ) + (p : ℕ) = 2 * (p : ℕ); omega
    cases j with
    | zero =>
      simp only [Computability.encodePosNum, 𝓣, 𝒼, hval]
      simp [𝓿]
    | succ j =>
      simp only [Computability.encodePosNum, 𝓒, hval]
      rw [ih j, 𝓭]
      simp
  | bit1 p ih =>
    have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      change (p : ℕ) + (p : ℕ) + 1 = 2 * (p : ℕ) + 1; omega
    cases j with
    | zero =>
      simp only [Computability.encodePosNum, 𝓣, 𝒼, hval]
      simp [𝓿]
    | succ j =>
      simp only [Computability.encodePosNum, 𝓒, hval]
      rw [ih j, 𝓭]
      have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
      rw [hdiv]

theorem bitEncode_nat_getD (m j : ℕ) :
    (bitEncode m)[j]?.getD false = m.testBit j := by
  change (Computability.encodeNat m)[j]?.getD false = m.testBit j
  cases hm : (m : Num) with
  | zero =>
    have h0 : m = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hm
      simpa using this
    subst h0
    simp [Computability.encodeNat, Computability.encodeNum]
  | pos p =>
    have hp : m = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hm
      simpa using this
    rw [Computability.encodeNat, hm, hp]
    exact encodePosNum_getD p j

private theorem encodePosNum_length_bounds (p : PosNum) :
    1 ≤ (Computability.encodePosNum p).length ∧
    2 ^ ((Computability.encodePosNum p).length - 1) ≤ (p : ℕ) ∧
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one =>
    simp [Computability.encodePosNum]
  | bit0 p ih =>
    have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      change (p : ℕ) + (p : ℕ) = 2 * (p : ℕ); omega
    obtain ⟨h1, hlo, hhi⟩ := ih
    simp only [Computability.encodePosNum, 𝒢, hval]
    have hsub : (Computability.encodePosNum p).length + 1 - 1 =
        (Computability.encodePosNum p).length - 1 + 1 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub, pow_succ]; omega
    · rw [pow_succ]; omega
  | bit1 p ih =>
    have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      change (p : ℕ) + (p : ℕ) + 1 = 2 * (p : ℕ) + 1; omega
    obtain ⟨h1, hlo, hhi⟩ := ih
    simp only [Computability.encodePosNum, 𝒢, hval]
    have hsub : (Computability.encodePosNum p).length + 1 - 1 =
        (Computability.encodePosNum p).length - 1 + 1 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub, pow_succ]; omega
    · rw [pow_succ]; omega

theorem bitEncode_nat_length_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ (bitEncode n).length ∧
    2 ^ ((bitEncode n).length - 1) ≤ n ∧
    n < 2 ^ (bitEncode n).length ∧
    2 ^ (bitEncode n).length ≤ 2 * n := by
  change 1 ≤ (Computability.encodeNat n).length ∧
    2 ^ ((Computability.encodeNat n).length - 1) ≤ n ∧
    n < 2 ^ (Computability.encodeNat n).length ∧
    2 ^ (Computability.encodeNat n).length ≤ 2 * n
  cases hnum : (n : Num) with
  | zero =>
    have h0 : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this
    omega
  | pos p =>
    have hp : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this
    rw [Computability.encodeNat, hnum, hp]
    simp only [Computability.encodeNum]
    obtain ⟨h1, hlo, hhi⟩ := encodePosNum_length_bounds p
    refine ⟨h1, hlo, hhi, ?_⟩
    have hpow : 2 ^ (Computability.encodePosNum p).length =
        2 * 2 ^ ((Computability.encodePosNum p).length - 1) := by
      have hsucc : (Computability.encodePosNum p).length =
          (Computability.encodePosNum p).length - 1 + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ']
    omega

/- ### 2. `natToBits` and bijection between `Fin (2^t)` and `Fin t → Bool` -/

def natToBits (t m : ℕ) : List Bool :=
  (𝒻 t).map (fun j => (bitEncode m)[j]?.getD false)

theorem natToBits_length (t m : ℕ) : (natToBits t m).length = t := by
  simp [natToBits]

theorem natToBits_getElem (t m j : ℕ) (hj : j < t) :
    (natToBits t m)[j]'(by rw [natToBits_length]; exact hj) = m.testBit j := by
  simp [natToBits, bitEncode_nat_getD]

theorem natToBits_add_mul (t q u : ℕ) :
    natToBits t (q * 2 ^ t + u) = natToBits t u := by
  apply 𝓜
  · simp [natToBits]
  · intro j h1 h2
    have hj : j < t := by simpa [natToBits_length] using h1
    rw [natToBits_getElem t (q * 2 ^ t + u) j hj, natToBits_getElem t u j hj]
    rw [𝔖, 𝔖]
    have hpow : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
    have hdiv : (q * 2 ^ t + u) / 2 ^ j = q * 2 ^ (t - j) + u / 2 ^ j := by
      rw [hpow, show q * (2 ^ j * 2 ^ (t - j)) = (q * 2 ^ (t - j)) * 2 ^ j by ring, 𝒳, Nat.add_mul_div_right _ _ (𝓱 j), 𝒳]
    have heven : 2 ∣ 2 ^ (t - j) := by
      have hpos : 1 ≤ t - j := by omega
      exact dvd_pow_self 2 (by omega)
    rcases heven with ⟨k, hk⟩
    rw [hdiv, hk]
    have hmod : (q * (2 * k) + u / 2 ^ j) % 2 = (u / 2 ^ j) % 2 := by
      rw [show q * (2 * k) = 2 * (q * k) by ring, Nat.mul_add_mod]
    rw [hmod]

theorem natToBits_mod (t m : ℕ) : natToBits t (m % 2 ^ t) = natToBits t m := by
  have hdiv := 𝕞 m (2 ^ t)
  conv_rhs => rw [← hdiv, 𝔃]
  exact (natToBits_add_mul t (m / 2 ^ t) (m % 2 ^ t)).symm

def bitsToNat : ∀ {t : ℕ}, (Fin t → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ)

theorem bitsToNat_lt {t : ℕ} (f : Fin t → Bool) : bitsToNat f < 2 ^ t := by
  induction t with
  | zero => simp [bitsToNat]
  | succ t ih =>
    simp only [bitsToNat, pow_succ']
    have h := ih (fun i => f i.succ)
    cases f 0 <;> simp <;> omega

theorem bitsToNat_testBit {t : ℕ} (f : Fin t → Bool) (j : Fin t) :
    (bitsToNat f).testBit j.val = f j := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [bitsToNat, Fin.val_zero, 𝓿]
      cases f 0 <;> simp
    · simp only [bitsToNat, Fin.val_succ, 𝓭]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat (fun k => f k.succ)) / 2 =
          bitsToNat (fun k => f k.succ) := by
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun k => f k.succ) i

theorem natToBits_bitsToNat {t : ℕ} (f : Fin t → Bool) :
    natToBits t (bitsToNat f) = 𝒰 f := by
  apply 𝓜
  · simp [natToBits_length]
  · intro j h1 h2
    have hj : j < t := by simpa [natToBits_length] using h1
    rw [natToBits_getElem t (bitsToNat f) j hj, 𝓙]
    exact bitsToNat_testBit f ⟨j, hj⟩

theorem bitsToNat_natToBits {t : ℕ} (m : ℕ) (hm : m < 2 ^ t) :
    bitsToNat (fun j : Fin t => m.testBit j.val) = m := by
  induction t generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [bitsToNat]; omega
  | succ t ih =>
    simp only [bitsToNat, Fin.val_zero, Fin.val_succ]
    have hdiv : m / 2 < 2 ^ t := by
      rw [pow_succ'] at hm; omega
    have hrec := ih (m / 2) hdiv
    have hfun : (fun i : Fin t => m.testBit (i.val + 1)) = (fun i : Fin t => (m / 2).testBit i.val) := by
      funext i; rw [𝓭]
    rw [hfun, hrec]
    simp only [𝓿]
    by_cases hmod : m % 2 = 1
    · simp [hmod]; omega
    · have h0 : m % 2 = 0 := by omega
      simp [h0]; omega

/- ### 3. Binomial Counting Bound for Nisan–Wigderson Designs -/

private theorem pow_mul_descFactorial_le (K ℓ m : ℕ) (hK : 1 ≤ K) :
    K ^ m * 𝓨 ℓ m ≤ 𝓨 (K * ℓ) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, 𝔿, 𝔿]
    have hfactor : K * (ℓ - m) ≤ K * ℓ - m := by
      by_cases hml : m ≤ ℓ
      · rw [Nat.mul_sub]
        have : m ≤ K * m := 𝓍 m hK
        omega
      · have h0 : ℓ - m = 0 := by omega
        rw [h0, 𝔔]; exact 𝓼 _
    calc
      K ^ m * K * ((ℓ - m) * 𝓨 ℓ m)
          = (K * (ℓ - m)) * (K ^ m * 𝓨 ℓ m) := by ring
      _ ≤ (K * ℓ - m) * 𝓨 (K * ℓ) m := 𝔤 hfactor ih

private theorem pow_mul_choose_le (K ℓ m : ℕ) (hK : 1 ≤ K) :
    K ^ m * 𝒣 ℓ m ≤ 𝒣 (K * ℓ) m := by
  have h1 := pow_mul_descFactorial_le K ℓ m hK
  rw [𝔈, 𝔈] at h1
  have hfac : 0 < m.factorial := Nat.factorial_pos m
  have h2 : m.factorial * (K ^ m * 𝒣 ℓ m) ≤ m.factorial * 𝒣 (K * ℓ) m := by
    calc m.factorial * (K ^ m * 𝒣 ℓ m)
        = K ^ m * (m.factorial * 𝒣 ℓ m) := by ring
      _ ≤ m.factorial * 𝒣 (K * ℓ) m := h1
  exact Nat.le_of_mul_le_mul_left h2 hfac

private theorem choose_mul_choose_eq (t ℓ m : ℕ) (hml : m ≤ ℓ) (_hlt : ℓ ≤ t) :
    𝒣 t ℓ * 𝒣 ℓ m = 𝒣 t m * 𝒣 (t - m) (ℓ - m) :=
  Nat.choose_mul hml

private theorem choose_le_two_pow (ℓ m : ℕ) : 𝒣 ℓ m ≤ 2 ^ ℓ := by
  by_cases hm : m ≤ ℓ
  · have hmem : m ∈ 𝒶 (ℓ + 1) := 𝓛.mpr (by omega)
    calc 𝒣 ℓ m
        ≤ ∑ i ∈ 𝒶 (ℓ + 1), 𝒣 ℓ i := 𝕹 (fun _ _ => 𝓼 _) hmem
      _ = 2 ^ ℓ := Nat.sum_range_choose ℓ
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact 𝓼 _

theorem nw_choose_bound (n b A : ℕ) (hn : n < 2 ^ b) (_hb : 1 ≤ b) (hA : 1 ≤ A) :
    let ℓ := A * b
    let K := 2 ^ (A + 1)
    let t := K * ℓ
    n * 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b) < 𝒣 t ℓ := by
  dsimp only
  set ℓ := A * b
  set K := 2 ^ (A + 1)
  set t := K * ℓ
  have hbl : b ≤ ℓ := 𝓍 b hA
  have hK1 : 1 ≤ K := 𝓶 _ _ (by omega)
  have hlt : ℓ ≤ t := 𝓍 ℓ hK1
  have hpos_cl : 0 < 𝒣 ℓ b := 𝕠 hbl
  have hpos_cr : 0 < 𝒣 (t - b) (ℓ - b) := 𝕠 (by omega)
  have h1 : n * (𝒣 ℓ b * 𝒣 ℓ b) < 𝒣 t b := by
    have hc_le : 𝒣 ℓ b ≤ 2 ^ ℓ := choose_le_two_pow ℓ b
    have hK_pow : K ^ b = 2 ^ b * 2 ^ ℓ := by
      dsimp only [K, ℓ]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hmul : K ^ b * 𝒣 ℓ b ≤ 𝒣 t b := pow_mul_choose_le K ℓ b hK1
    calc n * (𝒣 ℓ b * 𝒣 ℓ b)
        ≤ n * (2 ^ ℓ * 𝒣 ℓ b) := 𝓡 n (𝓀 _ hc_le)
      _ < 2 ^ b * (2 ^ ℓ * 𝒣 ℓ b) := 𝔣 hn (𝕦 (𝓱 ℓ) hpos_cl)
      _ = K ^ b * 𝒣 ℓ b := by rw [hK_pow]; ring
      _ ≤ 𝒣 t b := hmul
  have h2 : 𝒣 ℓ b * (n * 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) < 𝒣 ℓ b * 𝒣 t ℓ := by
    have hid := choose_mul_choose_eq t ℓ b hbl hlt
    calc 𝒣 ℓ b * (n * 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b))
        = (n * (𝒣 ℓ b * 𝒣 ℓ b)) * 𝒣 (t - b) (ℓ - b) := by ring
      _ < 𝒣 t b * 𝒣 (t - b) (ℓ - b) := 𝔣 h1 hpos_cr
      _ = 𝒣 ℓ b * 𝒣 t ℓ := by rw [← hid, 𝔃]
  exact Nat.lt_of_mul_lt_mul_left h2

/- ### 4. Greedy Nisan–Wigderson Design Construction and Completeness -/

def maskWeight (m : List Bool) : ℕ := m.count true

def maskOverlap (a b : List Bool) : ℕ := (𝓋 (· && ·) a b).count true

def goodCand (ℓ r : ℕ) (chosen : List (List Bool)) (cand : List Bool) : Bool :=
  decide (maskWeight cand = ℓ) && chosen.all (fun s => decide (maskOverlap cand s ≤ r))

def greedyStep (n ℓ r t : ℕ) (st : ℕ × List (List Bool)) : ℕ × List (List Bool) :=
  let cand := natToBits t st.1
  if decide (st.2.length < n) && goodCand ℓ r st.2 cand then
    (st.1 + 1, st.2 ++ [cand])
  else (st.1 + 1, st.2)

def greedyDesign (n ℓ r t : ℕ) : List (List Bool) :=
  ((greedyStep n ℓ r t)^[2 ^ t] (0, [])).2

private theorem greedyStep_fst (n ℓ r t k : ℕ) (st : ℕ × List (List Bool)) :
    ((greedyStep n ℓ r t)^[k] st).1 = st.1 + k := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [𝒪, ih]
    dsimp only [greedyStep]
    split_ifs <;> simp <;> omega

private theorem greedyStep_prefix (n ℓ r t k : ℕ) (st : ℕ × List (List Bool)) :
    ∀ s ∈ st.2, s ∈ ((greedyStep n ℓ r t)^[k] st).2 := by
  induction k generalizing st with
  | zero => intro s hs; exact hs
  | succ k ih =>
    intro s hs
    rw [𝒪]
    apply ih
    dsimp only [greedyStep]
    split_ifs
    · exact List.mem_append_left _ hs
    · exact hs

theorem greedyStep_invariants (n ℓ r t k : ℕ) :
    let L := ((greedyStep n ℓ r t)^[k] (0, [])).2
    L.length ≤ n ∧
    (∀ m ∈ L, m.length = t ∧ maskWeight m = ℓ) ∧
    (∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      maskOverlap L[i] L[j] ≤ r) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨hlen, hmem, hov⟩ := ih
    rw [𝒴]
    set st := (greedyStep n ℓ r t)^[k] (0, [])
    dsimp only [greedyStep]
    by_cases hcond : (decide (st.2.length < n) && goodCand ℓ r st.2 (natToBits t st.1)) = true
    · rw [if_pos hcond]
      simp only [𝔜, decide_eq_true_eq, goodCand, 𝕖] at hcond
      obtain ⟨hlt, hw, hall⟩ := hcond
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hmem m hm
        · simp only [𝕍] at hm
          subst hm
          exact ⟨natToBits_length t st.1, hw⟩
      · intro i j hi hj hij
        simp only [𝒠, 𝕀] at hi hj
        have hi' : i < st.2.length := by omega
        rw [𝔩 hi']
        by_cases hj' : j < st.2.length
        · rw [𝔩 hj']
          exact hov i j hi' hj' hij
        · have hjeq : j = st.2.length := by omega
          subst hjeq
          have hget : (st.2 ++ [natToBits t st.1])[st.2.length]'(by simp) = natToBits t st.1 := by
            simp
          rw [hget]
          have hsymm : ∀ a b : List Bool, maskOverlap a b = maskOverlap b a := by
            intro a b
            dsimp only [maskOverlap]
            have hzip : 𝓋 (· && ·) a b = 𝓋 (· && ·) b a := by
              induction a generalizing b with
              | nil => cases b <;> rfl
              | cons x xs iha =>
                cases b with
                | nil => rfl
                | cons y ys => simp [𝔁, 𝕡, iha ys]
            rw [hzip]
          rw [hsymm]
          exact hall st.2[i] (𝓁 hi')
    · rw [if_neg hcond]
      exact ⟨hlen, hmem, hov⟩

private theorem maskToFinset_card {t : ℕ} (m : List Bool) (hm : m.length = t) :
    (𝒥.filter fun j : Fin t => m[j.val]'(by omega) = true).card = maskWeight m := by
  dsimp only [maskWeight]
  induction t generalizing m with
  | zero =>
    have : m = [] := 𝓮 hm
    subst this; simp
  | succ t ih =>
    cases m with
    | nil => simp at hm
    | cons b bs =>
      have hbs : bs.length = t := by simp at hm; omega
      rw [𝕜, ← ih bs hbs]
      have hsplit :
          (𝒥.filter fun j : Fin (t + 1) => (b :: bs)[j.val]'(by simp [hbs]; omega) = true).card =
          (if b = true then 1 else 0) +
          (𝒥.filter fun j : Fin t => bs[j.val]'(by omega) = true).card := by
        rw [Fin.univ_succ, 𝔲, 𝔺, 𝓷]
        have hnotmem : (0 : Fin (t + 1)) ∉ (𝒥.filter
            (fun j : Fin t => (b :: bs)[(Fin.succEmb t j).val]'(by simp [hbs]) = true)).map
            (Fin.succEmb t) := by
          simp
        cases b with
        | false =>
          simp [𝓠]
        | true =>
          simp [𝓠, 𝒳]
      rw [hsplit]
      cases b <;> simp <;> omega

private theorem maskOverlap_eq_inter_card {t : ℕ} (a b : List Bool) (ha : a.length = t) (hb : b.length = t) :
    maskOverlap a b =
      ((𝒥.filter fun j : Fin t => a[j.val]'(by omega) = true) ∩
       (𝒥.filter fun j : Fin t => b[j.val]'(by omega) = true)).card := by
  have hzip_len : (𝓋 (· && ·) a b).length = t := by simp [ha, hb]
  rw [show maskOverlap a b = maskWeight (𝓋 (· && ·) a b) from rfl]
  rw [← maskToFinset_card (𝓋 (· && ·) a b) hzip_len]
  congr 1
  ext j
  simp only [𝒯, 𝓆, true_and, 𝕑, 𝕆, 𝔜]

private theorem bad_subsets_card_le {t ℓ b : ℕ} (A : Finset (Fin t)) (hA : A.card = ℓ) :
    ((𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ A).card).card ≤ 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b) := by
  let S := (A.powersetCard b).sigma fun I => ((𝒥 \ I).powersetCard (ℓ - b))
  have hsub : ((𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ A).card) ⊆
      S.image (fun p => p.1 ∪ p.2) := by
    intro B hB
    rw [𝒯, 𝓑] at hB
    obtain ⟨⟨_, hBcard⟩, hle⟩ := hB
    obtain ⟨I, hIsub, hIcard⟩ := 𝖀 hle
    have hIA : I ⊆ A := hIsub.trans 𝕽
    have hIB : I ⊆ B := hIsub.trans 𝕾
    refine 𝕒.mpr ⟨⟨I, B \ I⟩, ?_, 𝕲 hIB⟩
    rw [𝕺, 𝓑, 𝓑]
    refine ⟨⟨hIA, hIcard⟩, ?_, ?_⟩
    · intro x hx
      rw [𝕻] at hx ⊢
      exact ⟨𝓆 x, hx.2⟩
    · rw [𝕊, 𝔹.mpr hIB, hBcard, hIcard]
  calc ((𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ A).card).card
      ≤ (S.image (fun p => p.1 ∪ p.2)).card := 𝔋 hsub
    _ ≤ S.card := 𝖃
    _ = ∑ I ∈ A.powersetCard b, ((𝒥 \ I).powersetCard (ℓ - b)).card := 𝖁 _ _
    _ = ∑ I ∈ A.powersetCard b, 𝒣 (t - b) (ℓ - b) := by
        apply 𝓐 rfl
        intro I hI
        rw [𝓑] at hI
        rw [𝓹, 𝕊, 𝔹.mpr (𝕸 I), 𝓩, 𝓏, hI.2]
    _ = (A.powersetCard b).card * 𝒣 (t - b) (ℓ - b) := by
        rw [𝓚, smul_eq_mul]
    _ = 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b) := by
        rw [𝓹, hA]

theorem greedyDesign_complete (n b A : ℕ) (hn : n < 2 ^ b) (hb : 1 ≤ b) (hA : 1 ≤ A) :
    let ℓ := A * b
    let r := b - 1
    let K := 2 ^ (A + 1)
    let t := K * ℓ
    (greedyDesign n ℓ r t).length = n ∧
    (∀ m ∈ greedyDesign n ℓ r t, m.length = t ∧ maskWeight m = ℓ) ∧
    (∀ i j (hi : i < (greedyDesign n ℓ r t).length) (hj : j < (greedyDesign n ℓ r t).length),
      i ≠ j → maskOverlap (greedyDesign n ℓ r t)[i] (greedyDesign n ℓ r t)[j] ≤ r) := by
  dsimp only
  set ℓ := A * b
  set r := b - 1
  set K := 2 ^ (A + 1)
  set t := K * ℓ
  obtain ⟨hlen, hmem, hov⟩ := greedyStep_invariants n ℓ r t (2 ^ t)
  change (greedyDesign n ℓ r t).length ≤ n at hlen
  change ∀ m ∈ greedyDesign n ℓ r t, m.length = t ∧ maskWeight m = ℓ at hmem
  change ∀ i j (hi : i < (greedyDesign n ℓ r t).length) (hj : j < (greedyDesign n ℓ r t).length),
    i < j → maskOverlap (greedyDesign n ℓ r t)[i] (greedyDesign n ℓ r t)[j] ≤ r at hov
  have hlen_eq : (greedyDesign n ℓ r t).length = n := by
    by_contra hne
    have hlt : (greedyDesign n ℓ r t).length < n := by omega
    -- Every ℓ-subset B of Fin t must have overlap ≥ b with some s ∈ greedyDesign n ℓ r t
    let toSet : List Bool → Finset (Fin t) := fun m =>
      if hm : m.length = t then 𝒥.filter fun j : Fin t => m[j.val]'(by omega) = true else ∅
    have hcover : 𝒥.powersetCard ℓ ⊆
        (greedyDesign n ℓ r t).toFinset.biUnion (fun s =>
          (𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ toSet s).card) := by
      intro B hB
      have hB' := hB
      rw [𝓑] at hB'
      let f : Fin t → Bool := fun j => decide (j ∈ B)
      let m := bitsToNat f
      have hm_lt : m < 2 ^ t := bitsToNat_lt f
      let st_m := (greedyStep n ℓ r t)^[m] (0, [])
      have hst_fst : st_m.1 = m := by simpa [st_m] using greedyStep_fst n ℓ r t m (0, [])
      have hsub_st : ∀ s ∈ st_m.2, s ∈ greedyDesign n ℓ r t := by
        intro s hs
        have hdecomp : 2 ^ t = (2 ^ t - m) + m := by omega
        change s ∈ ((greedyStep n ℓ r t)^[2 ^ t] (0, [])).2
        rw [hdecomp, 𝓌]
        exact greedyStep_prefix n ℓ r t (2 ^ t - m) st_m s hs
      have hcand_eq : natToBits t m = 𝒰 f := natToBits_bitsToNat f
      have hcand_set : toSet (natToBits t m) = B := by
        have hml : (natToBits t m).length = t := natToBits_length t m
        simp only [toSet, dif_pos hml]
        ext j
        simp only [𝒯, 𝓆, true_and, hcand_eq, 𝓙, f,
          decide_eq_true_eq]
      have hcand_w : maskWeight (natToBits t m) = ℓ := by
        rw [← maskToFinset_card (natToBits t m) (natToBits_length t m)]
        have hset : (𝒥.filter fun j : Fin t =>
            (natToBits t m)[j.val]'(by rw [natToBits_length]; exact j.isLt) = true) = B := by
          simpa [toSet, natToBits_length] using hcand_set
        rw [hset, hB'.2]
      have hstep_len_le : st_m.2.length ≤ (greedyDesign n ℓ r t).length := by
        have hdecomp : 2 ^ t = (2 ^ t - m) + m := by omega
        change st_m.2.length ≤ ((greedyStep n ℓ r t)^[2 ^ t] (0, [])).2.length
        rw [hdecomp, 𝓌]
        have hmono : ∀ (q : ℕ) (st : ℕ × List (List Bool)),
            st.2.length ≤ ((greedyStep n ℓ r t)^[q] st).2.length := by
          intro q
          induction q with
          | zero => intro st; exact le_rfl
          | succ q ihq =>
            intro st
            rw [𝒪]
            have h1 : st.2.length ≤ (greedyStep n ℓ r t st).2.length := by
              dsimp only [greedyStep]; split_ifs <;> simp
            exact h1.trans (ihq _)
        exact hmono (2 ^ t - m) st_m
      -- If natToBits t m were accepted at step m, it would belong to greedyDesign n ℓ r t (overlap = ℓ ≥ b)
      -- Otherwise, goodCand failed, so some s ∈ st_m.2 ⊆ greedyDesign has overlap > r, i.e., ≥ b!
      by_cases hgood : goodCand ℓ r st_m.2 (natToBits t m) = true
      · have hin : natToBits t m ∈ greedyDesign n ℓ r t := by
          have hdecomp : 2 ^ t = (2 ^ t - (m + 1)) + (m + 1) := by omega
          change natToBits t m ∈ ((greedyStep n ℓ r t)^[2 ^ t] (0, [])).2
          rw [hdecomp, 𝓌, 𝒴]
          apply greedyStep_prefix n ℓ r t (2 ^ t - (m + 1))
          dsimp only [greedyStep]
          change natToBits t m ∈ (if decide (st_m.2.length < n) && goodCand ℓ r st_m.2 (natToBits t st_m.1) then
              (st_m.1 + 1, st_m.2 ++ [natToBits t st_m.1]) else (st_m.1 + 1, st_m.2)).2
          rw [hst_fst, if_pos (by simp [show st_m.2.length < n by omega, hgood])]
          exact List.mem_append_right _ (𝕍.mpr rfl)
        rw [𝕇]
        refine ⟨natToBits t m, 𝓘.mpr hin, ?_⟩
        rw [𝒯, hcand_set, 𝕿, hB'.2]
        exact ⟨hB, 𝓍 b hA⟩
      · simp only [goodCand, hcand_w, decide_true, Bool.true_and, 𝕖,
          decide_eq_true_eq, not_forall, not_le] at hgood
        obtain ⟨s, hs_st, hgt⟩ := hgood
        have hs_des : s ∈ greedyDesign n ℓ r t := hsub_st s hs_st
        have hs_len : s.length = t := (hmem s hs_des).1
        rw [𝕇]
        refine ⟨s, 𝓘.mpr hs_des, ?_⟩
        rw [𝒯]
        refine ⟨hB, ?_⟩
        have hov_eq := maskOverlap_eq_inter_card (natToBits t m) s (natToBits_length t m) hs_len
        have hB_eq : (𝒥.filter fun j : Fin t =>
            (natToBits t m)[j.val]'(by rw [natToBits_length]; exact j.isLt) = true) = B := by
          simpa [toSet, natToBits_length] using hcand_set
        have hs_eq : (𝒥.filter fun j : Fin t =>
            s[j.val]'(by omega) = true) = toSet s := by
          simp [toSet, dif_pos hs_len]
        rw [hB_eq, hs_eq] at hov_eq
        omega
    have hcard_le : 𝒣 t ℓ ≤
        (greedyDesign n ℓ r t).length * (𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) := by
      have htot : (𝒥.powersetCard ℓ : Finset (Finset (Fin t))).card = 𝒣 t ℓ := by
        rw [𝓹, 𝓩, 𝓏]
      rw [← htot]
      calc (𝒥.powersetCard ℓ : Finset (Finset (Fin t))).card
          ≤ ((greedyDesign n ℓ r t).toFinset.biUnion fun s =>
              (𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ toSet s).card).card := 𝔋 hcover
        _ ≤ ∑ s ∈ (greedyDesign n ℓ r t).toFinset,
              ((𝒥.powersetCard ℓ).filter fun B : Finset (Fin t) => b ≤ (B ∩ toSet s).card).card := 𝖅
        _ ≤ ∑ _s ∈ (greedyDesign n ℓ r t).toFinset, (𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) := by
            apply 𝕵
            intro s hs
            have hs' := 𝓘.mp hs
            have hsl := (hmem s hs').1
            have hsw := (hmem s hs').2
            have hscard : (toSet s).card = ℓ := by
              simp only [toSet, dif_pos hsl]
              rw [maskToFinset_card s hsl, hsw]
            exact bad_subsets_card_le (toSet s) hscard
        _ = (greedyDesign n ℓ r t).toFinset.card * (𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) := by
            rw [𝓚, smul_eq_mul]
        _ ≤ (greedyDesign n ℓ r t).length * (𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) := 𝓀 _ (List.toFinset_card_le _)
    have hstrict : n * 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b) < 𝒣 t ℓ :=
      nw_choose_bound n b A hn hb hA
    have hle_n : (greedyDesign n ℓ r t).length * (𝒣 ℓ b * 𝒣 (t - b) (ℓ - b)) ≤
        n * 𝒣 ℓ b * 𝒣 (t - b) (ℓ - b) := by
      rw [Nat.mul_assoc]
      exact 𝓀 _ (le_of_lt hlt)
    omega
  refine ⟨hlen_eq, hmem, fun i j hi hj hne => ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact hov i j (by omega) (by omega) hij
  · have hsymm : ∀ a b : List Bool, maskOverlap a b = maskOverlap b a := by
      intro a b
      dsimp only [maskOverlap]
      have hzip : 𝓋 (· && ·) a b = 𝓋 (· && ·) b a := by
        induction a generalizing b with
        | nil => cases b <;> rfl
        | cons x xs iha =>
          cases b with
          | nil => rfl
          | cons y ys => simp [𝔁, 𝕡, iha ys]
      rw [hzip]
    rw [hsymm]
    exact hov j i (by omega) (by omega) hji

/- ### 5. Bit Selection along a Mask -/

def selectBits (seed mask : List Bool) : List Bool :=
  ((𝒻 mask.length).filter (fun j => mask[j]?.getD false)).map
    (fun j => seed[j]?.getD false)

theorem selectBits_length (seed mask : List Bool) :
    (selectBits seed mask).length = maskWeight mask := by
  dsimp only [selectBits, maskWeight]
  rw [𝓓]
  have haux : ∀ (l : List Bool),
      ((𝒻 l.length).filter (fun j => l[j]?.getD false)).length = l.count true := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      rw [𝒢, 𝔵, 𝓫, 𝕛]
      simp only [𝓣, 𝒼, 𝕁, 𝓒]
      cases b <;> simp [ih]
  exact haux mask

end OMA.NW94Design

namespace OMA.NW94Poly

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime OMA.R1ListEnumerate
open OMA.R1ListFilterTime OMA.R1ListLookupTime OMA.R1ListMapWithTime
open OMA.R1OccurrenceTableTime OMA.R1RawEncodingMachine OMA.R1BoundedIteration
open OMA.NW94Design StreamingNumbers

private theorem nat_size_add (n k : ℕ) : (bitEncode (n + k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n + k)
    change (bitEncode (n + k + 1)).length ≤ (bitEncode (n + k)).length + 1 at h
    rw [← 𝔯]
    omega

/- ### 1. Constant repetition, guarded `2 ^ b`, and polynomial power lists -/

def repList : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, l => l ++ repList k l

theorem repList_length (k : ℕ) (l : List Bool) : (repList k l).length = k * l.length := by
  induction k with
  | zero => simp [repList]
  | succ k ih =>
    simp only [repList, 𝒠, ih, 𝔂]
    omega

theorem isPolyTime_repList : ∀ k : ℕ, IsPolyTime (repList k)
  | 0 => isPolyTime_const []
  | k + 1 => by
      have h := isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_append (α := Bool))
        (isPolyTime_pair isPolyTime_id (isPolyTime_repList k))
      exact h

def pow2Step (s : List Bool × List Bool) : List Bool × List Bool :=
  if decide (s.2.length < s.1.length) then (s.1, s.2 ++ s.2) else s

private theorem isPolyTime_pow2Step : IsPolyTime pow2Step := by
  let D := List Bool × List Bool
  have b : IsPolyTime (Prod.fst : D → List Bool) := isPolyTime_fst
  have a : IsPolyTime (Prod.snd : D → List Bool) := isPolyTime_snd
  have cond := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_comp' time_length a) (isPolyTime_comp' time_length b))
  have dbl := isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_append (α := Bool)) (isPolyTime_pair a a)
  exact isPolyTime_ite cond (isPolyTime_pair b dbl) isPolyTime_id

private theorem pow2Step_iterate_len (i : ℕ) (budget acc : List Bool) :
    (pow2Step^[i] (budget, acc)).1 = budget ∧
    (pow2Step^[i] (budget, acc)).2.length ≤ max acc.length (2 * budget.length) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [𝒴]
    obtain ⟨h1, h2⟩ := ih
    set st := pow2Step^[i] (budget, acc)
    dsimp only [pow2Step]
    by_cases hlt : st.2.length < st.1.length
    · rw [if_pos (decide_eq_true hlt)]
      refine ⟨h1, ?_⟩
      simp only [𝒠, h1] at hlt ⊢
      omega
    · rw [if_neg (by simp [hlt])]
      exact ⟨h1, h2⟩

private theorem pow2Step_iterate_exact (budget : List Bool) (j : ℕ)
    (h : ∀ m < j, 2 ^ m < budget.length) :
    pow2Step^[j] (budget, [false]) = (budget, 𝒜 (2 ^ j) false) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [𝒴, ih (fun m hm => h m (by omega))]
    dsimp only [pow2Step]
    have hlt : (𝒜 (2 ^ j) false).length < budget.length := by
      simpa using h j (Nat.lt_succ_self j)
    rw [if_pos (decide_eq_true hlt)]
    congr 1
    rw [pow_succ, 𝕥, List.replicate_add]

def pow2List (p : List Bool × List Bool) : List Bool :=
  (pow2Step^[p.2.length] (p.1, [false])).2

theorem isPolyTime_pow2List : IsPolyTime pow2List := by
  have loop := isPolyTime_iterate_bounded pow2Step isPolyTime_pow2Step (2 * 𝒞 + 4) (by
    rintro ⟨⟨budget, acc⟩, fuel⟩ i _
    obtain ⟨h1, h2⟩ := pow2Step_iterate_len i budget acc
    let N := (bitEncode ((budget, acc), fuel)).length
    have hN : N = 2 * (6 * budget.length + 1 + 3 * acc.length) + 1 + 3 * fuel.length := by
      change (delimit (delimit (bitEncode budget) ++ bitEncode acc) ++ bitEncode fuel).length = _
      simp only [𝒠, length_delimit, StreamingPayload.bitEncode_length]
      omega
    change (delimit (bitEncode (pow2Step^[i] (budget, acc)).1) ++
      bitEncode (pow2Step^[i] (budget, acc)).2).length ≤ (2 * 𝒞 + 4).eval N
    simp only [𝒠, length_delimit, StreamingPayload.bitEncode_length, h1, 𝒧, 𝒭, 𝒩, 𝒬]
    omega)
  have init : IsPolyTime (fun p : List Bool × List Bool => ((p.1, [false]), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [false])) isPolyTime_snd
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' loop init)
  exact h

theorem pow2List_exact (x : List Bool) (hx : 1 ≤ x.length) :
    pow2List (x ++ x, bitEncode x.length) = 𝒜 (2 ^ (bitEncode x.length).length) false := by
  obtain ⟨h1, hlo, _, _⟩ := bitEncode_nat_length_bounds x.length hx
  dsimp only [pow2List]
  rw [pow2Step_iterate_exact (x ++ x) (bitEncode x.length).length]
  intro m hm
  have hle : 2 ^ m ≤ 2 ^ ((bitEncode x.length).length - 1) := 𝓉 (by omega) (by omega)
  simp only [𝒠]
  omega

def powList : ℕ → List Bool → List Bool
  | 0, _ => [false]
  | e + 1, l => (l.map (fun _ => powList e l)).flatten

theorem powList_replicate (e m : ℕ) :
    powList e (𝒜 m false) = 𝒜 (m ^ e) false := by
  induction e with
  | zero => simp [powList]
  | succ e ih =>
    simp only [powList, ih, List.map_replicate, List.flatten_replicate_replicate, pow_succ']

theorem isPolyTime_powList : ∀ e : ℕ, IsPolyTime (powList e)
  | 0 => isPolyTime_const [false]
  | e + 1 => by
      have prev := isPolyTime_powList e
      have hmap := isPolyTime_comp'
        (isPolyTime_mapWith (fun p : List Bool × Bool => p.1) isPolyTime_fst false)
        (isPolyTime_pair prev isPolyTime_id)
      have hflat := isPolyTime_comp' (isPolyTime_flatten (α := Bool)) hmap
      convert hflat using 1
      funext x; rfl

/- ### 2. `natToBits`, `maskWeight`, `maskOverlap`, `goodCand`, `selectBits` -/

theorem isPolyTime_natToBitsList :
    IsPolyTime (fun p : List Bool × ℕ => natToBits p.1.length p.2) := by
  have rng := isPolyTime_comp' isPolyTime_range_of_length
    (isPolyTime_fst : IsPolyTime (Prod.fst : List Bool × ℕ → List Bool))
  have bits := isPolyTime_comp' (isPolyTime_encode ℕ)
    (isPolyTime_snd : IsPolyTime (Prod.snd : List Bool × ℕ → ℕ))
  have readBit : IsPolyTime (fun q : List Bool × ℕ => q.1[q.2]?.getD false) :=
    isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have h := isPolyTime_comp' (isPolyTime_mapWith (fun q : List Bool × ℕ => q.1[q.2]?.getD false) readBit 0)
    (isPolyTime_pair bits rng)
  exact h

theorem isPolyTime_maskWeight : IsPolyTime maskWeight := by
  have hfilt := isPolyTime_comp' (isPolyTime_filterWith (fun p : Bool × Bool => p.2) isPolyTime_snd false)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id)
  have hlen := isPolyTime_comp' time_length hfilt
  convert hlen using 1
  funext m
  change m.count true = (m.filter (fun b => b)).length
  induction m with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

def maskOverlapFast (p : List Bool × List Bool) : ℕ :=
  ((𝒻 p.1.length).filter (fun j => p.1[j]?.getD false && p.2[j]?.getD false)).length

theorem isPolyTime_maskOverlapFast : IsPolyTime maskOverlapFast := by
  let K := List Bool × List Bool
  have rng := isPolyTime_comp' isPolyTime_range_of_length
    (isPolyTime_comp' isPolyTime_fst (isPolyTime_id : IsPolyTime (id : K → K)))
  let test : K × ℕ → Bool := fun q => q.1.1[q.2]?.getD false && q.1.2[q.2]?.getD false
  have testTime : IsPolyTime test := by
    have q1 : IsPolyTime (Prod.fst : K × ℕ → K) := isPolyTime_fst
    have a := isPolyTime_comp' (isPolyTime_getD false)
      (isPolyTime_pair isPolyTime_snd (isPolyTime_comp' isPolyTime_fst q1))
    have b := isPolyTime_comp' (isPolyTime_getD false)
      (isPolyTime_pair isPolyTime_snd (isPolyTime_comp' isPolyTime_snd q1))
    exact isPolyTime_comp' time_and (isPolyTime_pair a b)
  have hfilt := isPolyTime_comp' (isPolyTime_filterWith test testTime 0)
    (isPolyTime_pair isPolyTime_id rng)
  have hmask := isPolyTime_comp' (isPolyTime_map (fun _ : ℕ => false) (isPolyTime_const false) 0) hfilt
  have hlen := isPolyTime_comp' time_length hmask
  convert hlen using 1
  funext p
  simp [maskOverlapFast, test]

theorem maskOverlapFast_eq (a b : List Bool) (hlen : a.length = b.length) :
    maskOverlapFast (a, b) = maskOverlap a b := by
  dsimp only [maskOverlapFast, maskOverlap]
  induction a generalizing b with
  | nil =>
    have : b = [] := 𝓮 hlen.symm
    subst this; simp
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : xs.length = ys.length := by simp at hlen; omega
      rw [𝒢, 𝔵, 𝓫, 𝕛]
      simp only [𝓣, 𝒼, 𝕁, 𝓒, 𝔁]
      cases x <;> cases y <;> simp [ih ys hxy]

def goodCandFast (p : (ℕ × ℕ) × List (List Bool) × List Bool) : Bool :=
  let ℓ := p.1.1
  let r := p.1.2
  let chosen := p.2.1
  let cand := p.2.2
  decide (maskWeight cand = ℓ) &&
    (chosen.filter (fun s => decide (r < maskOverlapFast (cand, s)))).isEmpty

theorem isPolyTime_goodCandFast : IsPolyTime goodCandFast := by
  let D := (ℕ × ℕ) × List (List Bool) × List Bool
  have hℓ : IsPolyTime (fun p : D => p.1.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have hr : IsPolyTime (fun p : D => p.1.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have hch : IsPolyTime (fun p : D => p.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hca : IsPolyTime (fun p : D => p.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hw := isPolyTime_comp' time_nat_eq (isPolyTime_pair (isPolyTime_comp' isPolyTime_maskWeight hca) hℓ)
  let bad : (ℕ × List Bool) × List Bool → Bool := fun q => decide (q.1.1 < maskOverlapFast (q.1.2, q.2))
  have badTime : IsPolyTime bad := by
    let Q := (ℕ × List Bool) × List Bool
    have q1 : IsPolyTime (Prod.fst : Q → ℕ × List Bool) := isPolyTime_fst
    have ov := isPolyTime_comp' isPolyTime_maskOverlapFast
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_snd q1) isPolyTime_snd)
    exact isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst q1) ov)
  have hfilt := isPolyTime_comp' (isPolyTime_filterWith bad badTime ([] : List Bool))
    (isPolyTime_pair (isPolyTime_pair hr hca) hch)
  have hemp := isPolyTime_comp' time_not
    (isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_nonempty (α := List Bool)) hfilt)
  have h := isPolyTime_comp' time_and (isPolyTime_pair hw hemp)
  convert h using 1
  funext p
  simp [goodCandFast, bad]

theorem goodCandFast_eq (ℓ r : ℕ) (chosen : List (List Bool)) (cand : List Bool)
    (hlen : ∀ s ∈ chosen, cand.length = s.length) :
    goodCandFast ((ℓ, r), chosen, cand) = goodCand ℓ r chosen cand := by
  dsimp only [goodCandFast, goodCand]
  congr 1
  induction chosen with
  | nil => rfl
  | cons s ss ih =>
    have hs := hlen s 𝔑
    have hss := ih (fun u hu => hlen u (𝔉 _ hu))
    rw [𝓫, List.all_cons, maskOverlapFast_eq cand s hs]
    by_cases hle : maskOverlap cand s ≤ r
    · have hnot : ¬ r < maskOverlap cand s := by omega
      simp [hle, hnot, hss]
    · have hgt : r < maskOverlap cand s := by omega
      simp [hle, hgt]

theorem isPolyTime_selectBits : IsPolyTime (fun p : List Bool × List Bool => selectBits p.1 p.2) := by
  let D := List Bool × List Bool
  have seed : IsPolyTime (Prod.fst : D → List Bool) := isPolyTime_fst
  have mask : IsPolyTime (Prod.snd : D → List Bool) := isPolyTime_snd
  have rng := isPolyTime_comp' isPolyTime_range_of_length mask
  have readBit : IsPolyTime (fun q : List Bool × ℕ => q.1[q.2]?.getD false) :=
    isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have idxs := isPolyTime_comp' (isPolyTime_filterWith (fun q : List Bool × ℕ => q.1[q.2]?.getD false) readBit 0)
    (isPolyTime_pair mask rng)
  have h := isPolyTime_comp' (isPolyTime_mapWith (fun q : List Bool × ℕ => q.1[q.2]?.getD false) readBit 0)
    (isPolyTime_pair seed idxs)
  exact h

/- ### 3. Polynomial-Time Greedy Design Builder -/

abbrev GParams := (ℕ × ℕ × ℕ) × List Bool
abbrev GState := GParams × (ℕ × List (List Bool))

def gStep (s : GState) : GState :=
  let n := s.1.1.1
  let ℓ := s.1.1.2.1
  let r := s.1.1.2.2
  let t_list := s.1.2
  let m := s.2.1
  let chosen := s.2.2
  let cand := natToBits t_list.length m
  if decide (chosen.length < n) && goodCandFast ((ℓ, r), chosen, cand) then
    (s.1, (m + 1, chosen ++ [cand]))
  else (s.1, (m + 1, chosen))

private theorem isPolyTime_gStep : IsPolyTime gStep := by
  have pars : IsPolyTime (Prod.fst : GState → GParams) := isPolyTime_fst
  have n := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_fst pars)
  have ℓ := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_fst pars))
  have r := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_fst pars))
  have tl := isPolyTime_comp' isPolyTime_snd pars
  have m := isPolyTime_comp' isPolyTime_fst (isPolyTime_snd : IsPolyTime (Prod.snd : GState → ℕ × List (List Bool)))
  have ch := isPolyTime_comp' isPolyTime_snd (isPolyTime_snd : IsPolyTime (Prod.snd : GState → ℕ × List (List Bool)))
  have cand := isPolyTime_comp' isPolyTime_natToBitsList (isPolyTime_pair tl m)
  have chLen := isPolyTime_comp' time_length
    (isPolyTime_comp' (isPolyTime_map (fun _ : List Bool => false) (isPolyTime_const false) []) ch)
  have hlt := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair chLen n)
  have hgd := isPolyTime_comp' isPolyTime_goodCandFast
    (isPolyTime_pair (isPolyTime_pair ℓ r) (isPolyTime_pair ch cand))
  have hcond := isPolyTime_comp' time_and (isPolyTime_pair hlt hgd)
  have m1 := isPolyTime_comp' isPolyTime_natSucc m
  have single := isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_cons (α := List Bool))
    (isPolyTime_pair cand (isPolyTime_const []))
  have chNext := isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_append (α := List Bool))
    (isPolyTime_pair ch single)
  have yes := isPolyTime_pair pars (isPolyTime_pair m1 chNext)
  have no := isPolyTime_pair pars (isPolyTime_pair m1 ch)
  have h := isPolyTime_ite hcond yes no
  convert h using 1
  funext s
  simp [gStep]

private theorem gStep_iterate_size (i : ℕ) (s : GState) :
    (gStep^[i] s).1 = s.1 ∧
    (gStep^[i] s).2.1 = s.2.1 + i ∧
    (bitEncode (gStep^[i] s).2.2).length ≤ (bitEncode s.2.2).length + i * (6 * s.1.2.length + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [𝒴]
    obtain ⟨h1, h2, h3⟩ := ih
    set st := gStep^[i] s
    dsimp only [gStep]
    by_cases hc : (decide (st.2.2.length < st.1.1.1) &&
        goodCandFast ((st.1.1.2.1, st.1.1.2.2), st.2.2, natToBits st.1.2.length st.2.1)) = true
    · rw [if_pos hc]
      refine ⟨h1, by dsimp only; omega, ?_⟩
      dsimp only
      have happ : (bitEncode (st.2.2 ++ [natToBits st.1.2.length st.2.1])).length =
          (bitEncode st.2.2).length + (6 * s.1.2.length + 1) := by
        rw [code_append, code_cons, code_nil, 𝒠, 𝒠,
          length_delimit, StreamingPayload.bitEncode_length, natToBits_length, h1, 𝓅]
        omega
      have hmul : (i + 1) * (6 * s.1.2.length + 1) =
          i * (6 * s.1.2.length + 1) + (6 * s.1.2.length + 1) := by ring
      rw [happ, hmul]
      omega
    · rw [if_neg hc]
      refine ⟨h1, by dsimp only; omega, ?_⟩
      dsimp only
      have hmul : (i + 1) * (6 * s.1.2.length + 1) =
          i * (6 * s.1.2.length + 1) + (6 * s.1.2.length + 1) := by ring
      rw [hmul]
      omega

private theorem gStep_eq_greedyStep (n ℓ r : ℕ) (t_list : List Bool) (k : ℕ) :
    gStep^[k] (((n, ℓ, r), t_list), (0, [])) =
      (((n, ℓ, r), t_list), (greedyStep n ℓ r t_list.length)^[k] (0, [])) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [𝒴, 𝒴, ih]
    set st := (greedyStep n ℓ r t_list.length)^[k] (0, [])
    have hinv := (greedyStep_invariants n ℓ r t_list.length k).2.1
    have hlen : ∀ s ∈ st.2, (natToBits t_list.length st.1).length = s.length := by
      intro s hs
      rw [natToBits_length, (hinv s hs).1]
    dsimp only [gStep, greedyStep]
    rw [goodCandFast_eq ℓ r st.2 (natToBits t_list.length st.1) hlen]
    split_ifs <;> rfl

def greedyDesignFast (p : GParams × List Bool) : List (List Bool) :=
  (gStep^[p.2.length] (p.1, (0, []))).2.2

theorem isPolyTime_greedyDesignFast : IsPolyTime greedyDesignFast := by
  let B : Polynomial ℕ := 6 * 𝒞 * 𝒞 + 8 * 𝒞 + 4
  have loop := isPolyTime_iterate_bounded gStep isPolyTime_gStep B (by
    rintro ⟨s, fuel⟩ i hi
    obtain ⟨h1, h2, h3⟩ := gStep_iterate_size i s
    let N := (bitEncode (s, fuel)).length
    have hN : N = 2 * (2 * (bitEncode s.1).length + 1 +
        (2 * (bitEncode s.2.1).length + 1 + (bitEncode s.2.2).length)) + 1 + 3 * fuel.length := by
      change (delimit (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++ bitEncode s.2.2)) ++
        bitEncode fuel).length = _
      simp only [𝒠, length_delimit, StreamingPayload.bitEncode_length]
    have htl : s.1.2.length ≤ (bitEncode s.1).length := by
      change s.1.2.length ≤ (delimit (bitEncode s.1.1) ++ bitEncode s.1.2).length
      simp only [𝒠, length_delimit, StreamingPayload.bitEncode_length]
      omega
    have hiN : i ≤ N := by change i ≤ fuel.length at hi; omega
    have hm_enc : (bitEncode (s.2.1 + i)).length ≤ (bitEncode s.2.1).length + i := nat_size_add s.2.1 i
    have hmul : i * (6 * s.1.2.length + 1) ≤ 6 * N * N + N := by
      have hle := 𝔤 hiN (show 6 * s.1.2.length + 1 ≤ 6 * N + 1 by omega)
      have heq : N * (6 * N + 1) = 6 * N * N + N := by ring
      omega
    change (delimit (bitEncode (gStep^[i] s).1) ++
      (delimit (bitEncode (gStep^[i] s).2.1) ++ bitEncode (gStep^[i] s).2.2)).length ≤ B.eval N
    simp only [𝒠, length_delimit, h1, h2, B, 𝒧, 𝒭, 𝒩, 𝒬]
    omega)
  have init : IsPolyTime (fun p : GParams × List Bool => ((p.1, ((0 : ℕ), ([] : List (List Bool)))), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ((0 : ℕ), ([] : List (List Bool))))) isPolyTime_snd
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' loop init))
  exact h

/- ### 4. Complete Polynomial-Time NW Generator `nwGen` -/

def nwGen (F : List Bool × List Bool → Bool) (A N₀ : ℕ) (p : List Bool × ℕ) : List Bool :=
  let x := p.1
  let i := p.2
  let n := x.length
  if decide (n < N₀) then
    natToBits n i
  else
    let b_bits := bitEncode n
    let ℓ_list := repList A b_bits
    let t_list := repList (2 ^ (A + 1) * A) b_bits
    let r := (headTail false b_bits).2.length
    let pow2b := pow2List (x ++ x, b_bits)
    let pad := powList A pow2b
    let seedSpace := powList (2 ^ (A + 1) * A) pow2b
    let design := greedyDesignFast (((n, ℓ_list.length, r), t_list), seedSpace)
    let seed := natToBits t_list.length i
    design.map (fun mask => F (pad, selectBits seed mask))

theorem isPolyTime_nwGen (F : List Bool × List Bool → Bool) (hF : IsPolyTime F) (A N₀ : ℕ) :
    IsPolyTime (nwGen F A N₀) := by
  let D := List Bool × ℕ
  have hx : IsPolyTime (Prod.fst : D → List Bool) := isPolyTime_fst
  have hi : IsPolyTime (Prod.snd : D → ℕ) := isPolyTime_snd
  have hn := isPolyTime_comp' time_length hx
  have hsmallCond := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair hn (isPolyTime_const N₀))
  have hsmall := isPolyTime_natToBitsList
  have hbb := isPolyTime_comp' (isPolyTime_encode ℕ) hn
  have hℓl := isPolyTime_comp' (isPolyTime_repList A) hbb
  have htl := isPolyTime_comp' (isPolyTime_repList (2 ^ (A + 1) * A)) hbb
  have hℓ := isPolyTime_comp' time_length hℓl
  have hr := isPolyTime_comp' time_length (isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' (isPolyTime_headTail false) hbb))
  have hxx := isPolyTime_comp' (OMA.R1TypedLists.isPolyTime_append (α := Bool)) (isPolyTime_pair hx hx)
  have hpow2b := isPolyTime_comp' isPolyTime_pow2List (isPolyTime_pair hxx hbb)
  have hpad := isPolyTime_comp' (isPolyTime_powList A) hpow2b
  have hss := isPolyTime_comp' (isPolyTime_powList (2 ^ (A + 1) * A)) hpow2b
  have hdes := isPolyTime_comp' isPolyTime_greedyDesignFast
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hn (isPolyTime_pair hℓ hr)) htl) hss)
  have hseed := isPolyTime_comp' isPolyTime_natToBitsList (isPolyTime_pair htl hi)
  let evalMask : (List Bool × List Bool) × List Bool → Bool :=
    fun q => F (q.1.1, selectBits q.1.2 q.2)
  have evalMaskTime : IsPolyTime evalMask := by
    let Q := (List Bool × List Bool) × List Bool
    have q1 : IsPolyTime (Prod.fst : Q → List Bool × List Bool) := isPolyTime_fst
    have hsel := isPolyTime_comp' isPolyTime_selectBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_snd q1) isPolyTime_snd)
    exact isPolyTime_comp' hF (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst q1) hsel)
  have hlarge := isPolyTime_comp' (isPolyTime_mapWith evalMask evalMaskTime ([] : List Bool))
    (isPolyTime_pair (isPolyTime_pair hpad hseed) hdes)
  exact isPolyTime_ite hsmallCond hsmall hlarge

theorem nwGen_small (F : List Bool × List Bool → Bool) (A N₀ n i : ℕ) (hn : n < N₀) :
    nwGen F A N₀ (𝒜 n false, i) = natToBits n i := by
  simp [nwGen, hn]

theorem nwGen_large (F : List Bool × List Bool → Bool) (A N₀ n i : ℕ)
    (hN : 2 ≤ N₀) (hn : N₀ ≤ n) :
    let b := (bitEncode n).length
    let ℓ := A * b
    let r := b - 1
    let t := 2 ^ (A + 1) * ℓ
    nwGen F A N₀ (𝒜 n false, i) =
      (greedyDesign n ℓ r t).map
        (fun mask => F (𝒜 (2 ^ ℓ) false, selectBits (natToBits t i) mask)) := by
  dsimp only
  set b := (bitEncode n).length
  set ℓ := A * b
  set r := b - 1
  set t := 2 ^ (A + 1) * ℓ
  have hnot : ¬ n < N₀ := by omega
  have h1 : 1 ≤ (𝒜 n false).length := by simp; omega
  have hb_pos : 1 ≤ b := (bitEncode_nat_length_bounds n (by omega)).1
  have hr_eq : (headTail false (bitEncode n)).2.length = r := by
    cases h : bitEncode n with
    | nil => simp [b, h] at hb_pos
    | cons _ tl => simp [b, r, h, headTail]
  have hpow2 : pow2List (𝒜 n false ++ 𝒜 n false, bitEncode n) = 𝒜 (2 ^ b) false := by
    simpa [𝓗, b] using pow2List_exact (𝒜 n false) h1
  have hpad : powList A (𝒜 (2 ^ b) false) = 𝒜 (2 ^ ℓ) false := by
    rw [powList_replicate, ← pow_mul, show b * A = ℓ by dsimp [ℓ]; ring]
  have hss : powList (2 ^ (A + 1) * A) (𝒜 (2 ^ b) false) = 𝒜 (2 ^ t) false := by
    rw [powList_replicate, ← pow_mul, show b * (2 ^ (A + 1) * A) = t by dsimp [t, ℓ]; ring]
  have hℓl : (repList A (bitEncode n)).length = ℓ := repList_length A (bitEncode n)
  have htl : (repList (2 ^ (A + 1) * A) (bitEncode n)).length = t := by
    rw [repList_length]; dsimp [t, ℓ]; ring
  dsimp only [nwGen]
  simp only [𝓗, hnot, decide_false, 𝕓, ↓reduceIte,
    hpow2, hpad, hss, hr_eq, hℓl]
  dsimp only [greedyDesignFast]
  rw [𝓗, gStep_eq_greedyStep, htl]
  rfl

end OMA.NW94Poly

namespace OMA.NW94Security

open ComplexityTheory BitstringEncoding OMA.NW94Design OMA.NW94Poly

/- ### 1. Periodic Wrapping Frequency Lemmas -/

private theorem filter_range_mul_card (M k : ℕ) (f : ℕ → Bool)
    (hper : ∀ q u, f (q * M + u) = f u) :
    ((𝒶 (k * M)).filter (fun i => f i = true)).card =
      k * ((𝒶 M).filter (fun i => f i = true)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝔂, 𝕏, 𝕃]
    have hdisj : Disjoint
        ((𝒶 (k * M)).filter (fun i => f i = true))
        (((𝒶 M).map (addLeftEmbedding (k * M))).filter (fun i => f i = true)) := by
      rw [𝔾]
      intro x hx1 hx2
      simp only [𝒯, 𝓛, 𝕗, addLeftEmbedding_apply] at hx1 hx2
      rcases hx2.1 with ⟨y, _, rfl⟩
      omega
    rw [𝔗 hdisj, ih, 𝓷, 𝓠]
    have hfilt : (𝒶 M).filter ((fun i => f i = true) ∘ ⇑(addLeftEmbedding (k * M))) =
        (𝒶 M).filter (fun y => f y = true) := by
      ext y
      simp only [𝒯, 𝔱, addLeftEmbedding_apply, hper k y]
    rw [hfilt, 𝔂]

private theorem periodic_div_freq (M Q : ℕ) (hM : 0 < M) (hQ : 0 < Q) (hdvd : M ∣ Q)
    (f : ℕ → Bool) (hper : ∀ q u, f (q * M + u) = f u) :
    (((𝒶 Q).filter (fun i => f i = true)).card : ℚ) / (Q : ℚ) =
      (((𝒶 M).filter (fun i => f i = true)).card : ℚ) / (M : ℚ) := by
  rcases hdvd with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this; simp at hk; omega
  have hQeq : Q = k * M := by rw [hk, 𝔃]
  rw [hQeq, filter_range_mul_card M k f hper]
  push_cast
  have hk0 : (k : ℚ) ≠ 0 := 𝕚.mpr (by omega)
  have hM0 : (M : ℚ) ≠ 0 := 𝕚.mpr (by omega)
  field_simp [hk0, hM0]

private theorem periodic_rem_freq (M Q : ℕ) (hM : 0 < M) (h16 : 16 * M ≤ Q)
    (f : ℕ → Bool) (hper : ∀ q u, f (q * M + u) = f u) :
    |(((𝒶 Q).filter (fun i => f i = true)).card : ℚ) / (Q : ℚ) -
      (((𝒶 M).filter (fun i => f i = true)).card : ℚ) / (M : ℚ)| < (1 : ℚ) / 16 := by
  set k := Q / M
  set r := Q % M
  have hdiv : k * M + r = Q := by
    dsimp only [k, r]
    rw [𝔃]
    exact 𝕞 Q M
  have hrlt : r < M := Nat.mod_lt Q hM
  have hQ_pos : 0 < Q := by omega
  have hsplit : ((𝒶 Q).filter (fun i => f i = true)).card =
      k * ((𝒶 M).filter (fun i => f i = true)).card +
      ((𝒶 r).filter (fun u => f (k * M + u) = true)).card := by
    rw [← hdiv, 𝕏, 𝕃]
    have hdisj : Disjoint
        ((𝒶 (k * M)).filter (fun i => f i = true))
        (((𝒶 r).map (addLeftEmbedding (k * M))).filter (fun i => f i = true)) := by
      rw [𝔾]
      intro x hx1 hx2
      simp only [𝒯, 𝓛, 𝕗, addLeftEmbedding_apply] at hx1 hx2
      rcases hx2.1 with ⟨y, _, rfl⟩
      omega
    rw [𝔗 hdisj, filter_range_mul_card M k f hper, 𝓷, 𝓠]
    rfl
  set A := ((𝒶 M).filter (fun i => f i = true)).card
  set B := ((𝒶 r).filter (fun u => f (k * M + u) = true)).card
  have hA_le : A ≤ M := (𝔳 _ _).trans (by simp)
  have hB_le : B ≤ r := (𝔳 _ _).trans (by simp)
  rw [hsplit]
  have hQ0 : (0 : ℚ) < (Q : ℚ) := 𝔕.mpr hQ_pos
  have hM0 : (0 : ℚ) < (M : ℚ) := 𝔕.mpr hM
  have hdiff : (((k * A + B : ℕ) : ℚ) / (Q : ℚ) - (A : ℚ) / (M : ℚ)) =
      ((B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ)) / ((Q : ℚ) * (M : ℚ)) := by
    have hdivQ : (Q : ℚ) = (k : ℚ) * (M : ℚ) + (r : ℚ) := by exact_mod_cast hdiv.symm
    rw [hdivQ]
    push_cast
    have h1 : (k : ℚ) * (M : ℚ) + (r : ℚ) ≠ 0 := by linarith
    have h2 : (M : ℚ) ≠ 0 := ne_of_gt hM0
    field_simp [h1, h2]
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hQ0 hM0), div_lt_iff₀ (mul_pos hQ0 hM0)]
  have hnum_ub : (B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ) ≤ (r : ℚ) * (M : ℚ) := by
    have hBM : (B : ℚ) * (M : ℚ) ≤ (r : ℚ) * (M : ℚ) :=
      mul_le_mul_of_nonneg_right (𝕧.mpr hB_le) (le_of_lt hM0)
    have hAr : (0 : ℚ) ≤ (A : ℚ) * (r : ℚ) := mul_nonneg (𝓲 _) (𝓲 _)
    linarith
  have hnum_lb : -((r : ℚ) * (M : ℚ)) ≤ (B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ) := by
    have hAr : (A : ℚ) * (r : ℚ) ≤ (M : ℚ) * (r : ℚ) :=
      mul_le_mul_of_nonneg_right (𝕧.mpr hA_le) (𝓲 _)
    have hBM : (0 : ℚ) ≤ (B : ℚ) * (M : ℚ) := mul_nonneg (𝓲 _) (𝓲 _)
    linarith
  have habs_le : |(B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ)| ≤ (r : ℚ) * (M : ℚ) :=
    abs_le.mpr ⟨hnum_lb, hnum_ub⟩
  have hrM_lt : (r : ℚ) * (M : ℚ) < (M : ℚ) * (M : ℚ) :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hrlt) hM0
  have h16Q : (16 : ℚ) * (M : ℚ) ≤ (Q : ℚ) := by exact_mod_cast h16
  have hrhs : (M : ℚ) * (M : ℚ) ≤ (1 : ℚ) / 16 * ((Q : ℚ) * (M : ℚ)) := by
    have : (16 : ℚ) * (M : ℚ) * (M : ℚ) ≤ (Q : ℚ) * (M : ℚ) :=
      mul_le_mul_of_nonneg_right h16Q (le_of_lt hM0)
    linarith
  linarith

private theorem range_two_pow_eq_fin_fun (t : ℕ) (P : List Bool → Bool) :
    ((𝒶 (2 ^ t)).filter (fun i => P (natToBits t i) = true)).card =
      (𝒥.filter (fun v : Fin t → Bool => P (𝒰 v) = true)).card := by
  refine 𝖄 (fun i _ => fun j : Fin t => i.testBit j.val) ?_ ?_ ?_
  · intro i hi
    simp only [𝒯, 𝓛, 𝓆, true_and] at hi ⊢
    have heq : 𝒰 (fun j : Fin t => i.testBit j.val) = natToBits t i := by
      apply 𝓜
      · simp [natToBits_length]
      · intro j h1 _
        have hj : j < t := by simpa using h1
        rw [𝓙, natToBits_getElem t i j hj]
    rw [heq]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [𝒯, 𝓛] at hi₁ hi₂
    have h1 := bitsToNat_natToBits i₁ hi₁.1
    have h2 := bitsToNat_natToBits i₂ hi₂.1
    rw [← h1, ← h2, heq]
  · intro v hv
    simp only [𝒯, 𝓆, true_and] at hv
    refine ⟨bitsToNat v, ?_, ?_⟩
    · simp only [𝒯, 𝓛]
      exact ⟨bitsToNat_lt v, by rw [natToBits_bitsToNat]; exact hv⟩
    · funext j
      exact bitsToNat_testBit v j

/- ### 2. Generalized Indexed NAND MUX Circuits and Circuit Composition -/

private lemma nand_mux_eval (sel w0 w1 : Bool) :
    (!(!(sel && w1) && !(!(sel && sel) && w0))) = if sel then w1 else w0 := by
  cases sel <;> cases w0 <;> cases w1 <;> decide

private theorem exists_nand_mux_indexed (m : ℕ) (base : ℕ) (idx : Fin m → ℕ)
    (hidx : ∀ i, idx i ≤ base) (f : (Fin m → Bool) → Bool) :
    ∃ (s : ℕ) (g : ℕ → ℕ × ℕ), 1 ≤ s ∧ s ≤ 6 * 2 ^ m - 4 ∧
      (∀ t, base < t → t ≤ base + s → (g t).1 < t ∧ (g t).2 < t) ∧
      ∀ (v : ℕ → Bool), v 0 = true →
        (∀ t, base < t → t ≤ base + s → v t = !(v (g t).1 && v (g t).2)) →
        v (base + s) = f (fun i => v (idx i)) := by
  induction m generalizing base with
  | zero =>
    cases hb : f Fin.elim0 with
    | false =>
      refine ⟨1, fun _ => (0, 0), le_rfl, by omega, fun t ht _ => by dsimp only; omega,
        fun v hv0 hvg => ?_⟩
      have h1 := hvg (base + 1) (by omega) le_rfl
      rw [h1, hv0]
      have hfun : (fun i : Fin 0 => v (idx i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [hfun, hb]; rfl
    | true =>
      refine ⟨2, fun t => if t = base + 1 then (0, 0) else (base + 1, base + 1), by omega,
        by omega, fun t ht hle => ?_, fun v hv0 hvg => ?_⟩
      · dsimp only
        by_cases h1 : t = base + 1
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; omega
      · have h1 := hvg (base + 1) (by omega) (by omega)
        have h2 := hvg (base + 2) (by omega) le_rfl
        simp only [↓reduceIte] at h1
        have hne : base + 2 ≠ base + 1 := by omega
        simp only [hne, ↓reduceIte] at h2
        rw [h2, h1, hv0]
        have hfun : (fun i : Fin 0 => v (idx i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
        rw [hfun, hb]; rfl
  | succ m ih =>
    let idx' : Fin m → ℕ := fun i => idx i.castSucc
    let sel := idx (Fin.last m)
    have hsel_le : sel ≤ base := hidx (Fin.last m)
    let f0 : (Fin m → Bool) → Bool := fun x => f (Fin.snoc x false)
    let f1 : (Fin m → Bool) → Bool := fun x => f (Fin.snoc x true)
    obtain ⟨s0, g0, hs0, hs0_le, hwf0, hev0⟩ := ih base idx' (fun i => hidx i.castSucc) f0
    obtain ⟨s1, g1, hs1, hs1_le, hwf1, hev1⟩ :=
      ih (base + s0) idx' (fun i => by dsimp only [idx']; have := hidx i.castSucc; omega) f1
    let w0 := base + s0
    let w1 := base + s0 + s1
    let g : ℕ → ℕ × ℕ := fun t =>
      if t ≤ w0 then g0 t
      else if t ≤ w1 then g1 t
      else if t = w1 + 1 then (sel, sel)
      else if t = w1 + 2 then (sel, w1)
      else if t = w1 + 3 then (w1 + 1, w0)
      else (w1 + 2, w1 + 3)
    have hpow : 1 ≤ 2 ^ m := 𝓶 m 2 (by omega)
    have hsize : s0 + s1 + 4 ≤ 6 * 2 ^ (m + 1) - 4 := by
      rw [pow_succ]; omega
    refine ⟨s0 + s1 + 4, g, by omega, hsize, fun t ht hle => ?_, fun v hv0 hvg => ?_⟩
    · dsimp only [g]
      by_cases h1 : t ≤ w0
      · rw [if_pos h1]; exact hwf0 t ht h1
      · rw [if_neg h1]
        by_cases h2 : t ≤ w1
        · rw [if_pos h2]; exact hwf1 t (by omega) h2
        · rw [if_neg h2]
          by_cases h3 : t = w1 + 1
          · rw [if_pos h3]; omega
          · rw [if_neg h3]
            by_cases h4 : t = w1 + 2
            · rw [if_pos h4]; omega
            · rw [if_neg h4]
              by_cases h5 : t = w1 + 3
              · rw [if_pos h5]; omega
              · rw [if_neg h5]; omega
    · have hv0' : v w0 = f0 (fun i => v (idx' i)) := by
        apply hev0 v hv0
        intro t ht hle
        have hg_eq : g t = g0 t := by dsimp only [g]; rw [if_pos hle]
        rw [← hg_eq]; exact hvg t ht (by omega)
      have hv1' : v w1 = f1 (fun i => v (idx' i)) := by
        apply hev1 v hv0
        intro t ht hle
        have hg_eq : g t = g1 t := by
          dsimp only [g]; rw [if_neg (by omega : ¬ t ≤ w0), if_pos hle]
        rw [← hg_eq]; exact hvg t (by omega) (by omega)
      have hgt1 : v (w1 + 1) = !(v sel && v sel) := by
        have h := hvg (w1 + 1) (by omega) (by omega)
        have hge : g (w1 + 1) = (sel, sel) := by
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt2 : v (w1 + 2) = !(v sel && v w1) := by
        have h := hvg (w1 + 2) (by omega) (by omega)
        have hge : g (w1 + 2) = (sel, w1) := by
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt3 : v (w1 + 3) = !(v (w1 + 1) && v w0) := by
        have h := hvg (w1 + 3) (by omega) (by omega)
        have hge : g (w1 + 3) = (w1 + 1, w0) := by
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt4 : v (w1 + 4) = !(v (w1 + 2) && v (w1 + 3)) := by
        have h := hvg (w1 + 4) (by omega) (by omega)
        have hge : g (w1 + 4) = (w1 + 2, w1 + 3) := by
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [h, hge]
      have hidx_eq : base + (s0 + s1 + 4) = w1 + 4 := by dsimp only [w1]; omega
      rw [hidx_eq, hgt4, hgt2, hgt3, hgt1, nand_mux_eval (v sel) (v w0) (v w1), hv0', hv1']
      have hsnoc : (fun i : Fin (m + 1) => v (idx i)) = Fin.snoc (fun i : Fin m => v (idx' i)) (v sel) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc, sel]
        · simp [Fin.snoc, idx']
      cases hvs : v sel
      · simp only [𝕓, ↓reduceIte, f0]; rw [hsnoc, hvs]
      · simp only [↓reduceIte, f1]; rw [hsnoc, hvs]

private theorem build_subcircuits (ℓ n r : ℕ) (fs : Fin n → (Fin ℓ → Bool) → Bool)
    (hdep : ∀ p : Fin n, ∃ (m : ℕ), m ≤ r ∧ ∃ (idx : Fin m → Fin ℓ) (fp : (Fin m → Bool) → Bool),
      ∀ z : Fin ℓ → Bool, fs p z = fp (fun i => z (idx i))) :
    ∃ (s_sub : ℕ) (g_sub : ℕ → ℕ × ℕ) (outW : Fin n → ℕ),
      s_sub ≤ 6 * n * 2 ^ r ∧
      (∀ p : Fin n, outW p ≤ ℓ + s_sub) ∧
      (∀ t, ℓ < t → t ≤ ℓ + s_sub → (g_sub t).1 < t ∧ (g_sub t).2 < t) ∧
      ∀ (z : Fin ℓ → Bool) (v : ℕ → Bool), v 0 = true →
        (∀ i : Fin ℓ, v (i.val + 1) = z i) →
        (∀ t, ℓ < t → t ≤ ℓ + s_sub → v t = !(v (g_sub t).1 && v (g_sub t).2)) →
        ∀ p : Fin n, v (outW p) = fs p z := by
  induction n with
  | zero =>
    refine ⟨0, fun _ => (0, 0), Fin.elim0, by simp, fun p => Fin.elim0 p,
      fun t h1 h2 => by omega, fun _ _ _ _ _ p => Fin.elim0 p⟩
  | succ n ih =>
    obtain ⟨s0, g0, out0, hs0, hout0, hwf0, hev0⟩ :=
      ih (fun p => fs p.castSucc) (fun p => hdep p.castSucc)
    obtain ⟨m, hm, idx, fp, hfp⟩ := hdep (Fin.last n)
    let widx : Fin m → ℕ := fun i => (idx i).val + 1
    have hwidx_le : ∀ i, widx i ≤ ℓ + s0 := fun i => by have := (idx i).isLt; dsimp [widx]; omega
    obtain ⟨s1, g1, _, hs1, hwf1, hev1⟩ := exists_nand_mux_indexed m (ℓ + s0) widx hwidx_le fp
    have hs1_le : s1 ≤ 6 * 2 ^ r := by
      have hpow : 2 ^ m ≤ 2 ^ r := 𝓉 (by omega) hm
      omega
    let g_sub : ℕ → ℕ × ℕ := fun t => if t ≤ ℓ + s0 then g0 t else g1 t
    let outW : Fin (n + 1) → ℕ := Fin.snoc out0 (ℓ + s0 + s1)
    have htotal : s0 + s1 ≤ 6 * (n + 1) * 2 ^ r := by
      have : 6 * (n + 1) * 2 ^ r = 6 * n * 2 ^ r + 6 * 2 ^ r := by ring
      omega
    refine ⟨s0 + s1, g_sub, outW, htotal, ?_, ?_, ?_⟩
    · intro p
      refine Fin.lastCases ?_ (fun j => ?_) p
      · simp only [outW, Fin.snoc_last]; omega
      · simp only [outW, Fin.snoc_castSucc]; have := hout0 j; omega
    · intro t ht hle
      dsimp only [g_sub]
      by_cases h1 : t ≤ ℓ + s0
      · rw [if_pos h1]; exact hwf0 t ht h1
      · rw [if_neg h1]; exact hwf1 t (by omega) (by omega)
    · intro z v hv0 hvz hvg p
      have hsub0 : ∀ t, ℓ < t → t ≤ ℓ + s0 → v t = !(v (g0 t).1 && v (g0 t).2) := by
        intro t ht hle
        have : g_sub t = g0 t := by dsimp [g_sub]; rw [if_pos hle]
        rw [← this]; exact hvg t ht (by omega)
      have hsub1 : ∀ t, ℓ + s0 < t → t ≤ ℓ + s0 + s1 → v t = !(v (g1 t).1 && v (g1 t).2) := by
        intro t ht hle
        have : g_sub t = g1 t := by dsimp [g_sub]; rw [if_neg (by omega)]
        rw [← this]; exact hvg t (by omega) (by omega)
      refine Fin.lastCases ?_ (fun j => ?_) p
      · simp only [outW, Fin.snoc_last]
        rw [hev1 v hv0 hsub1, hfp z]
        congr 1; funext i; exact hvz (idx i)
      · simp only [outW, Fin.snoc_castSucc]
        exact hev0 z v hv0 hvz hsub0 j

private theorem compose_predictor_circuit (ℓ n s_sub s pad : ℕ)
    (g_sub g : ℕ → ℕ × ℕ) (outW : Fin n → ℕ)
    (fs : Fin n → (Fin ℓ → Bool) → Bool) (h : List Bool → Bool) (b₀ : Bool)
    (hout_le : ∀ p : Fin n, outW p ≤ ℓ + s_sub)
    (hwf_sub : ∀ t, ℓ < t → t ≤ ℓ + s_sub → (g_sub t).1 < t ∧ (g_sub t).2 < t)
    (hev_sub : ∀ (z : Fin ℓ → Bool) (v : ℕ → Bool), v 0 = true →
      (∀ i : Fin ℓ, v (i.val + 1) = z i) →
      (∀ t, ℓ < t → t ≤ ℓ + s_sub → v t = !(v (g_sub t).1 && v (g_sub t).2)) →
      ∀ p : Fin n, v (outW p) = fs p z)
    (hwf_g : ∀ t, n < t → t ≤ n + s → (g t).1 < t ∧ (g t).2 < t)
    (hev_g : ∀ (x : Fin n → Bool) (w : ℕ → Bool), w 0 = true →
      (∀ p : Fin n, w (p.val + 1) = x p) →
      (∀ t, n < t → t ≤ n + s → w t = !(w (g t).1 && w (g t).2)) →
      w (n + s) = h (𝒰 x)) :
    ∃ (s_pred : ℕ) (g_pred : ℕ → ℕ × ℕ),
      pad ≤ s_pred ∧ s_pred ≤ s_sub + s + pad + 2 ∧
      (∀ t, ℓ < t → t ≤ ℓ + s_pred → (g_pred t).1 < t ∧ (g_pred t).2 < t) ∧
      ∀ (z : Fin ℓ → Bool) (v : ℕ → Bool), v 0 = true →
        (∀ i : Fin ℓ, v (i.val + 1) = z i) →
        (∀ t, ℓ < t → t ≤ ℓ + s_pred → v t = !(v (g_pred t).1 && v (g_pred t).2)) →
        v (ℓ + s_pred) = (if h (𝒰 (fun p => fs p z)) = true then b₀ else !b₀) := by
  let B := ℓ + s_sub
  let remap : ℕ → ℕ := fun u =>
    if u = 0 then 0
    else if hu : u - 1 < n then outW ⟨u - 1, hu⟩
    else B + (u - n)
  have hremap_lt : ∀ {u w : ℕ}, n < w → u < w → remap u < B + (w - n) := by
    intro u w hwn huw
    dsimp only [remap]
    by_cases h0 : u = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases hu : u - 1 < n
      · rw [dif_pos hu]; have := hout_le ⟨u - 1, hu⟩; dsimp [B]; omega
      · rw [dif_neg hu]; omega
  let w_out := remap (n + s)
  have hw_out_le : w_out ≤ B + s := by
    dsimp only [w_out, remap]
    by_cases h0 : n + s = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases hu : n + s - 1 < n
      · rw [dif_pos hu]; have := hout_le ⟨n + s - 1, hu⟩; dsimp [B]; omega
      · rw [dif_neg hu]; omega
  let w_pad := B + s + pad
  let g_pred : ℕ → ℕ × ℕ := fun t =>
    if t ≤ B then g_sub t
    else if t ≤ B + s then
      let p := g (n + (t - B))
      (remap p.1, remap p.2)
    else if t ≤ w_pad then (0, 0)
    else if t = w_pad + 1 then (w_out, w_out)
    else (w_pad + 1, w_pad + 1)
  have hwf_pred : ∀ t, ℓ < t → t ≤ w_pad + 2 → (g_pred t).1 < t ∧ (g_pred t).2 < t := by
    intro t ht hle
    dsimp only [g_pred]
    by_cases h1 : t ≤ B
    · rw [if_pos h1]; exact hwf_sub t ht h1
    · rw [if_neg h1]
      by_cases h2 : t ≤ B + s
      · rw [if_pos h2]
        have hgt := hwf_g (n + (t - B)) (by omega) (by omega)
        have hlt1 := hremap_lt (by omega : n < n + (t - B)) hgt.1
        have hlt2 := hremap_lt (by omega : n < n + (t - B)) hgt.2
        exact ⟨by omega, by omega⟩
      · rw [if_neg h2]
        by_cases h3 : t ≤ w_pad
        · rw [if_pos h3]; dsimp only; omega
        · rw [if_neg h3]
          by_cases h4 : t = w_pad + 1
          · rw [if_pos h4]; dsimp only; omega
          · rw [if_neg h4]; dsimp only; omega
  have hev_out : ∀ (z : Fin ℓ → Bool) (v : ℕ → Bool), v 0 = true →
      (∀ i : Fin ℓ, v (i.val + 1) = z i) →
      (∀ t, ℓ < t → t ≤ B + s → v t = !(v (g_pred t).1 && v (g_pred t).2)) →
      v w_out = h (𝒰 (fun p => fs p z)) := by
    intro z v hv0 hvz hvg
    have hsub : ∀ p : Fin n, v (outW p) = fs p z := by
      apply hev_sub z v hv0 hvz
      intro t ht hle
      have : g_pred t = g_sub t := by dsimp [g_pred]; rw [if_pos hle]
      rw [← this]; exact hvg t ht (by omega)
    let w : ℕ → Bool := fun u => v (remap u)
    have hw0 : w 0 = true := by simpa [w, remap] using hv0
    have hwx : ∀ p : Fin n, w (p.val + 1) = fs p z := by
      intro p
      have hp : p.val + 1 ≠ 0 := by omega
      have hlt : p.val + 1 - 1 < n := by simp [p.isLt]
      dsimp only [w, remap]
      rw [if_neg hp, dif_pos hlt]
      simpa using hsub p
    have hwg : ∀ u, n < u → u ≤ n + s → w u = !(w (g u).1 && w (g u).2) := by
      intro u hu hle
      have hu0 : u ≠ 0 := by omega
      have hunot : ¬ u - 1 < n := by omega
      have hrem_u : remap u = B + (u - n) := by
        dsimp only [remap]; rw [if_neg hu0, dif_neg hunot]
      have hg_eq : g_pred (B + (u - n)) = (remap (g u).1, remap (g u).2) := by
        dsimp only [g_pred]
        rw [if_neg (by omega : ¬ B + (u - n) ≤ B), if_pos (by omega : B + (u - n) ≤ B + s)]
        have hidx : n + (B + (u - n) - B) = u := by omega
        rw [hidx]
      have hstep := hvg (B + (u - n)) (by omega) (by omega)
      rw [hg_eq] at hstep
      dsimp only [w]
      rw [hrem_u]
      exact hstep
    exact hev_g (fun p => fs p z) w hw0 hwx hwg
  cases b₀ with
  | false =>
    refine ⟨s_sub + s + pad + 1, g_pred, by omega, by omega,
      fun t ht hle => hwf_pred t ht (by omega), fun z v hv0 hvz hvg => ?_⟩
    have hout := hev_out z v hv0 hvz (fun t ht hle => hvg t ht (by omega))
    have hlast : ℓ + (s_sub + s + pad + 1) = w_pad + 1 := by dsimp [w_pad, B]; omega
    have hnot : v (w_pad + 1) = !(v w_out && v w_out) := by
      have hstep := hvg (w_pad + 1) (by dsimp [w_pad, B]; omega) (by dsimp [w_pad, B]; omega)
      have hg_eq : g_pred (w_pad + 1) = (w_out, w_out) := by
        dsimp only [g_pred]
        rw [if_neg (by dsimp [w_pad]; omega), if_neg (by dsimp [w_pad]; omega),
          if_neg (by omega), if_pos rfl]
      rw [hstep, hg_eq]
    rw [hlast, hnot, hout]
    cases h (𝒰 (fun p => fs p z)) <;> decide
  | true =>
    refine ⟨s_sub + s + pad + 2, g_pred, by omega, by omega,
      fun t ht hle => hwf_pred t ht (by omega), fun z v hv0 hvz hvg => ?_⟩
    have hout := hev_out z v hv0 hvz (fun t ht hle => hvg t ht (by omega))
    have hlast : ℓ + (s_sub + s + pad + 2) = w_pad + 2 := by dsimp [w_pad, B]; omega
    have hnot1 : v (w_pad + 1) = !(v w_out && v w_out) := by
      have hstep := hvg (w_pad + 1) (by dsimp [w_pad, B]; omega) (by dsimp [w_pad, B]; omega)
      have hg_eq : g_pred (w_pad + 1) = (w_out, w_out) := by
        dsimp only [g_pred]
        rw [if_neg (by dsimp [w_pad]; omega), if_neg (by dsimp [w_pad]; omega),
          if_neg (by omega), if_pos rfl]
      rw [hstep, hg_eq]
    have hnot2 : v (w_pad + 2) = !(v (w_pad + 1) && v (w_pad + 1)) := by
      have hstep := hvg (w_pad + 2) (by dsimp [w_pad, B]; omega) (by dsimp [w_pad, B]; omega)
      have hg_eq : g_pred (w_pad + 2) = (w_pad + 1, w_pad + 1) := by
        dsimp only [g_pred]
        rw [if_neg (by dsimp [w_pad]; omega), if_neg (by dsimp [w_pad]; omega),
          if_neg (by omega), if_neg (by omega)]
      rw [hstep, hg_eq]
    rw [hlast, hnot2, hnot1, hout]
    cases h (𝒰 (fun p => fs p z)) <;> decide

/- ### 3. Seed Splitting along a Mask and Overlap Dependency Bound -/

private theorem filter_range_pos_len (mask : List Bool) :
    ((𝒻 mask.length).filter (fun u => mask[u]?.getD false)).length = maskWeight mask := by
  have h := selectBits_length [] mask
  simpa [selectBits] using h

private theorem filter_range_neg_len (mask : List Bool) :
    ((𝒻 mask.length).filter (fun u => !(mask[u]?.getD false))).length =
      mask.length - maskWeight mask := by
  have hsum : ((𝒻 mask.length).filter (fun u => mask[u]?.getD false)).length +
      ((𝒻 mask.length).filter (fun u => !(mask[u]?.getD false))).length = mask.length := by
    have haux : ∀ (l : List ℕ) (p : ℕ → Bool),
        (l.filter p).length + (l.filter (fun u => !p u)).length = l.length := by
      intro l p
      induction l with
      | nil => simp
      | cons a as ih =>
        cases hp : p a <;> simp [hp] <;> omega
    simpa [List.length_range] using haux (𝒻 mask.length) (fun u => mask[u]?.getD false)
  rw [filter_range_pos_len] at hsum
  omega

private theorem filter_range_nodup (t : ℕ) (p : ℕ → Bool) :
    ((𝒻 t).filter p).Nodup := 𝔊 p 𝔙

private theorem maskToFinset_card' {t : ℕ} (m : List Bool) (hm : m.length = t) :
    (𝒥.filter fun j : Fin t => m[j.val]'(by omega) = true).card = maskWeight m := by
  dsimp only [maskWeight]
  induction t generalizing m with
  | zero =>
    have : m = [] := 𝓮 hm
    subst this; simp
  | succ t ih =>
    cases m with
    | nil => simp at hm
    | cons b bs =>
      have hbs : bs.length = t := by simp at hm; omega
      rw [𝕜, ← ih bs hbs]
      have hsplit :
          (𝒥.filter fun j : Fin (t + 1) => (b :: bs)[j.val]'(by simp [hbs]; omega) = true).card =
          (if b = true then 1 else 0) +
          (𝒥.filter fun j : Fin t => bs[j.val]'(by omega) = true).card := by
        rw [Fin.univ_succ, 𝔲, 𝔺, 𝓷]
        cases b with
        | false =>
          simp [𝓠]
        | true =>
          simp [𝓠, 𝒳]
      rw [hsplit]
      cases b
      · simp
      · simp; omega

private theorem maskOverlap_eq_inter_card' {t : ℕ} (a b : List Bool) (ha : a.length = t) (hb : b.length = t) :
    maskOverlap a b =
      ((𝒥.filter fun j : Fin t => a[j.val]'(by omega) = true) ∩
       (𝒥.filter fun j : Fin t => b[j.val]'(by omega) = true)).card := by
  have hzip_len : (𝓋 (· && ·) a b).length = t := by simp [ha, hb]
  rw [show maskOverlap a b = maskWeight (𝓋 (· && ·) a b) from rfl]
  rw [← maskToFinset_card' (𝓋 (· && ·) a b) hzip_len]
  congr 1
  ext j
  simp only [𝒯, 𝓆, true_and, 𝕑, 𝕆, 𝔜]

private theorem exists_seed_split {t ℓ : ℕ} (mask : List Bool)
    (hml : mask.length = t) (hmw : maskWeight mask = ℓ) :
    ∃ (combine : (Fin ℓ → Bool) × (Fin (t - ℓ) → Bool) → (Fin t → Bool)), 𝔸 combine ∧
      (∀ z y, selectBits (𝒰 (combine (z, y))) mask = 𝒰 z) ∧
      (∀ (mask' : List Bool) (r : ℕ), mask'.length = t → maskOverlap mask' mask ≤ r →
        ∀ (y : Fin (t - ℓ) → Bool),
          ∃ (m : ℕ), m ≤ r ∧ ∃ (idx : Fin m → Fin ℓ) (φ : (Fin m → Bool) → List Bool),
            ∀ z : Fin ℓ → Bool,
              selectBits (𝒰 (combine (z, y))) mask' = φ (fun i => z (idx i))) := by
  let pos := (𝒻 t).filter (fun u => mask[u]?.getD false)
  let comp := (𝒻 t).filter (fun u => !(mask[u]?.getD false))
  have hpos_len : pos.length = ℓ := by
    dsimp only [pos]; rw [← hml, filter_range_pos_len, hmw]
  have hcomp_len : comp.length = t - ℓ := by
    dsimp only [comp]; rw [← hml, filter_range_neg_len, hml, hmw]
  have hpos_lt : ∀ i : Fin ℓ, pos[i.val]'(by omega) < t := by
    intro i
    have hmem : pos[i.val]'(by omega) ∈ pos := 𝓁 (by omega)
    exact 𝓈.mp (𝒺.mp hmem).1
  have hcomp_lt : ∀ i : Fin (t - ℓ), comp[i.val]'(by omega) < t := by
    intro i
    have hmem : comp[i.val]'(by omega) ∈ comp := 𝓁 (by omega)
    exact 𝓈.mp (𝒺.mp hmem).1
  have hpos_nodup : pos.Nodup := filter_range_nodup t _
  have hcomp_nodup : comp.Nodup := filter_range_nodup t _
  -- Build explicit bijection Fin ℓ ⊕ Fin (t - ℓ) ≃ Fin t
  let toFin : Fin ℓ ⊕ Fin (t - ℓ) → Fin t
    | Sum.inl i => ⟨pos[i.val]'(by omega), hpos_lt i⟩
    | Sum.inr j => ⟨comp[j.val]'(by omega), hcomp_lt j⟩
  have htoFin_inj : 𝕬 toFin := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · simp only [toFin, Fin.mk.injEq] at heq
      have := (𝓖 hpos_nodup).mp heq
      exact congrArg Sum.inl (Fin.ext this)
    · simp only [toFin, Fin.mk.injEq] at heq
      have h1 := (𝒺.mp (𝓁 (show i₁.val < pos.length by omega))).2
      have h2 := (𝒺.mp (𝓁 (show j₂.val < comp.length by omega))).2
      rw [heq] at h1
      simp [h1] at h2
    · simp only [toFin, Fin.mk.injEq] at heq
      have h1 := (𝒺.mp (𝓁 (show j₁.val < comp.length by omega))).2
      have h2 := (𝒺.mp (𝓁 (show i₂.val < pos.length by omega))).2
      rw [heq] at h1
      simp [h2] at h1
    · simp only [toFin, Fin.mk.injEq] at heq
      have := (𝓖 hcomp_nodup).mp heq
      exact congrArg Sum.inr (Fin.ext this)
  have htoFin_surj : 𝕫 toFin := by
    intro u
    cases hm : mask[u.val]?.getD false with
    | true =>
      have hmem : u.val ∈ pos := 𝒺.mpr ⟨𝓈.mpr u.isLt, hm⟩
      obtain ⟨i, hi, hget⟩ := 𝔏 hmem
      exact ⟨Sum.inl ⟨i, by omega⟩, Fin.ext hget⟩
    | false =>
      have hmem : u.val ∈ comp := 𝒺.mpr ⟨𝓈.mpr u.isLt, by simp [hm]⟩
      obtain ⟨j, hj, hget⟩ := 𝔏 hmem
      exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext hget⟩
  let e : Fin ℓ ⊕ Fin (t - ℓ) ≃ Fin t := Equiv.ofBijective toFin ⟨htoFin_inj, htoFin_surj⟩
  let combine : (Fin ℓ → Bool) × (Fin (t - ℓ) → Bool) → (Fin t → Bool) :=
    fun p u => Sum.elim p.1 p.2 (e.symm u)
  have hcomb_bij : 𝔸 combine := by
    have heq : combine = fun p => (Equiv.sumArrowEquivProdArrow _ _ _).symm p ∘ e.symm := by
      funext ⟨z, y⟩ u; rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ h
      have h1 : z₁ = z₂ := by
        funext i
        have := congrFun h (e (Sum.inl i))
        simpa [combine] using this
      have h2 : y₁ = y₂ := by
        funext j
        have := congrFun h (e (Sum.inr j))
        simpa [combine] using this
      rw [h1, h2]
    · intro seed
      refine ⟨(fun i => seed (e (Sum.inl i)), fun j => seed (e (Sum.inr j))), ?_⟩
      funext u
      dsimp only [combine]
      cases hs : e.symm u with
      | inl i =>
        have : e (Sum.inl i) = u := by rw [← hs, Equiv.apply_symm_apply]
        simp [this]
      | inr j =>
        have : e (Sum.inr j) = u := by rw [← hs, Equiv.apply_symm_apply]
        simp [this]
  refine ⟨combine, hcomb_bij, ?_, ?_⟩
  · intro z y
    apply 𝓜
    · rw [selectBits_length, hmw, 𝔛]
    · intro i h1 h2
      have hi : i < ℓ := by simpa using h2
      dsimp only [selectBits]
      have hfilt_eq : (𝒻 mask.length).filter (fun u => mask[u]?.getD false) = pos := by
        rw [hml]
      simp only [hfilt_eq, 𝕕, 𝓙]
      have hlt : pos[i]'(by omega) < t := hpos_lt ⟨i, hi⟩
      rw [𝓄 (by rw [𝔛]; exact hlt), 𝒼, 𝓙]
      have he_eq : (⟨pos[i]'(by omega), hlt⟩ : Fin t) = e (Sum.inl ⟨i, hi⟩) := rfl
      rw [he_eq]
      simp [combine]
  · intro mask' r hml' hov y
    let interPos := (𝒻 ℓ).filter (fun a => mask'[pos[a]?.getD t]?.getD false)
    have hinter_le : interPos.length ≤ r := by
      -- Map each a ∈ interPos to ⟨pos[a], ...⟩ ∈ {u : Fin t | mask'[u] = true} ∩ {u : Fin t | mask[u] = true}
      have hcard : interPos.toFinset.card ≤ maskOverlap mask' mask := by
        by_cases ht0 : t = 0
        · subst ht0
          have hℓ0 : ℓ = 0 := by
            have := filter_range_pos_len mask
            have : pos.length ≤ 0 := by dsimp only [pos]; simp
            omega
          subst hℓ0
          simp [interPos]
        · rw [maskOverlap_eq_inter_card' mask' mask hml' hml]
          let S_inter := (𝒥.filter fun u : Fin t => mask'[u.val]'(by omega) = true) ∩
              (𝒥.filter fun u : Fin t => mask[u.val]'(by omega) = true)
          have hsub : interPos.toFinset.image (fun a =>
              if ha : a < ℓ then (⟨pos[a]'(by omega), hpos_lt ⟨a, ha⟩⟩ : Fin t) else ⟨0, by omega⟩) ⊆ S_inter := by
            intro u hu
            rcases 𝕒.mp hu with ⟨a, ha, rfl⟩
            have ha_mem := 𝒺.mp (𝓘.mp ha)
            have ha_lt : a < ℓ := 𝓈.mp ha_mem.1
            rw [dif_pos ha_lt]
            have hget_pos : pos[a]?.getD t = pos[a]'(by omega) := by
              rw [𝓄 (by omega), 𝒼]
            have hpa_lt : pos[a]'(by omega) < t := hpos_lt ⟨a, ha_lt⟩
            have hm'_t : mask'[pos[a]'(by omega)]'(by omega) = true := by
              have h2 := ha_mem.2
              rw [hget_pos, 𝓄 (by omega), 𝒼] at h2
              exact h2
            have hm_t : mask[pos[a]'(by omega)]'(by omega) = true := by
              have h2 := (𝒺.mp (𝓁 (show a < pos.length by omega))).2
              rw [𝓄 (by omega), 𝒼] at h2
              exact h2
            simp [S_inter, hm'_t, hm_t]
          have hinj : Set.InjOn (fun a =>
              if ha : a < ℓ then (⟨pos[a]'(by omega), hpos_lt ⟨a, ha⟩⟩ : Fin t) else ⟨0, by omega⟩)
              interPos.toFinset := by
            intro a₁ ha₁ a₂ ha₂ heq
            have h1 : a₁ < ℓ := 𝓈.mp (𝒺.mp (𝓘.mp ha₁)).1
            have h2 : a₂ < ℓ := 𝓈.mp (𝒺.mp (𝓘.mp ha₂)).1
            dsimp only at heq
            rw [dif_pos h1, dif_pos h2] at heq
            simp only [Fin.mk.injEq] at heq
            exact (𝓖 hpos_nodup).mp heq
          rw [← 𝖂 hinj]
          exact 𝔋 hsub
      have hnodup : interPos.Nodup := 𝔊 _ 𝔙
      rw [← List.toFinset_card_of_nodup hnodup]
      exact hcard.trans hov
    let m := interPos.length
    have hinter_lt : ∀ i : Fin m, interPos[i.val] < ℓ := fun i =>
      𝓈.mp (𝒺.mp (𝓁 i.isLt)).1
    let idx : Fin m → Fin ℓ := fun i => ⟨interPos[i.val], hinter_lt i⟩
    -- Build φ : (Fin m → Bool) → List Bool by reading bits from `v : Fin m → Bool` on interPos and from `y` on comp
    let φ : (Fin m → Bool) → List Bool := fun w =>
      ((𝒻 t).filter (fun u => mask'[u]?.getD false)).map fun u =>
        if hu : u < t then
          match e.symm ⟨u, hu⟩ with
          | Sum.inr j => y j
          | Sum.inl a =>
            match interPos.idxOf? a.val with
            | some k => if hk : k < m then w ⟨k, hk⟩ else false
            | none => false
        else false
    refine ⟨m, hinter_le, idx, φ, fun z => ?_⟩
    dsimp only [selectBits, φ]
    rw [hml']
    apply List.map_congr_left
    intro u hu
    have hu_mem := 𝒺.mp hu
    have hu_lt : u < t := 𝓈.mp hu_mem.1
    rw [𝓄 (by rw [𝔛]; exact hu_lt), 𝒼, 𝓙, dif_pos hu_lt]
    dsimp only [combine]
    cases hs : e.symm ⟨u, hu_lt⟩ with
    | inr j => rfl
    | inl a =>
      have he_eq : e (Sum.inl a) = ⟨u, hu_lt⟩ := by rw [← hs, Equiv.apply_symm_apply]
      have hpos_a : pos[a.val]'(by omega) = u := congrArg Fin.val he_eq
      have ha_inter : a.val ∈ interPos := by
        refine 𝒺.mpr ⟨𝓈.mpr a.isLt, ?_⟩
        have hpa : pos[a.val]?.getD t = u := by
          rw [𝓄 (by omega), 𝒼, hpos_a]
        rw [hpa]
        exact hu_mem.2
      obtain ⟨k, hk_lt, hk_get⟩ := 𝔏 ha_inter
      have hnodup_ip : interPos.Nodup := 𝔊 _ 𝔙
      have hk_idx : interPos.idxOf? a.val = some k := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hk_lt, hk_get, fun j hj => ?_⟩
        intro heq
        have := (𝓖 hnodup_ip).mp (heq.trans hk_get.symm)
        omega
      dsimp only
      rw [hk_idx]
      dsimp only
      rw [dif_pos hk_lt]
      exact congrArg z (Fin.ext hk_get.symm)

/- ### 4. Yao Hybrid Telescoping and Distinguisher-to-Predictor Averaging -/

private lemma yao_pointwise_id (a d0 d1 : Bool) :
    let pred := fun b d => if d = true then b else !b
    ((if pred false d0 = a then (1 : ℚ) else 0) + (if pred true d1 = a then (1 : ℚ) else 0)) - 1 =
      2 * (if (if a then d1 else d0) = true then (1 : ℚ) else 0) -
        ((if d0 = true then (1 : ℚ) else 0) + (if d1 = true then (1 : ℚ) else 0)) := by
  cases a <;> cases d0 <;> cases d1 <;> norm_num

private lemma exists_large_abs_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (ε : ℚ)
    (h : ε ≤ |(∑ x : α, f x) / (𝓢 α : ℚ)|) :
    ∃ x : α, ε ≤ |f x| := by
  by_contra hall
  push Not at hall
  have hpos : (0 : ℚ) < (𝓢 α : ℚ) := 𝔕.mpr 𝕯
  have hlt : |∑ x : α, f x| < (𝓢 α : ℚ) * ε := by
    calc |∑ x : α, f x|
        ≤ ∑ x : α, |f x| := 𝖆 _ _
      _ < ∑ _x : α, ε := 𝕴 𝕱 (fun x _ => hall x)
      _ = (𝓢 α : ℚ) * ε := by simp [𝓚, nsmul_eq_mul]
  rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at h
  linarith

private lemma fin_fun_update_sum {n : ℕ} (j : Fin n) (φ : (Fin n → Bool) → ℚ) :
    ∑ u : Fin n → Bool, (φ (𝒝 u j false) + φ (𝒝 u j true)) =
      2 * ∑ u : Fin n → Bool, φ u := by
  have hsplit : ∀ b : Bool,
      ∑ u : Fin n → Bool, φ (𝒝 u j b) =
        2 * ∑ u ∈ 𝒥.filter (fun u : Fin n → Bool => u j = b), φ u := by
    intro b
    have hpart : (𝒥 : Finset (Fin n → Bool)) =
        (𝒥.filter (fun u => u j = b)) ∪ (𝒥.filter (fun u => u j = !b)) := by
      ext u; simp only [𝓆, 𝕐, 𝒯, true_and, true_iff]
      cases b <;> cases u j <;> simp
    have hdisj : Disjoint (𝒥.filter (fun u : Fin n → Bool => u j = b))
        (𝒥.filter (fun u : Fin n → Bool => u j = !b)) := by
      rw [𝔭]; intro u _ h1 h2; rw [h1] at h2; cases b <;> cases h2
    conv_lhs => rw [hpart, 𝕎 hdisj]
    have h1 : ∑ u ∈ 𝒥.filter (fun u : Fin n → Bool => u j = b), φ (𝒝 u j b) =
        ∑ u ∈ 𝒥.filter (fun u : Fin n → Bool => u j = b), φ u := by
      apply 𝓐 rfl
      intro u hu
      have hub : u j = b := (𝒯.mp hu).2
      rw [← hub, 𝒹]
    have h2 : ∑ u ∈ 𝒥.filter (fun u : Fin n → Bool => u j = !b), φ (𝒝 u j b) =
        ∑ u ∈ 𝒥.filter (fun u : Fin n → Bool => u j = b), φ u := by
      refine 𝕷 (fun u _ => 𝒝 u j b) ?_ ?_ ?_ ?_
      · intro u _; simp
      · intro u₁ hu₁ u₂ hu₂ heq
        funext p
        by_cases hp : p = j
        · subst hp
          rw [(𝒯.mp hu₁).2, (𝒯.mp hu₂).2]
        · have := congrFun heq p
          simpa [𝒨 hp] using this
      · intro u hu
        have hub : u j = b := (𝒯.mp hu).2
        refine ⟨𝒝 u j (!b), by simp, ?_⟩
        funext p
        by_cases hp : p = j
        · subst hp; simp [hub]
        · simp [𝒨 hp]
      · intro u _; rfl
    rw [h1, h2]; ring
  rw [𝔬, hsplit false, hsplit true]
  have hpart : (𝒥 : Finset (Fin n → Bool)) =
      (𝒥.filter (fun u => u j = false)) ∪ (𝒥.filter (fun u => u j = true)) := by
    ext u; simp only [𝓆, 𝕐, 𝒯, true_and, true_iff]
    cases u j <;> simp
  have hdisj : Disjoint (𝒥.filter (fun u : Fin n → Bool => u j = false))
      (𝒥.filter (fun u : Fin n → Bool => u j = true)) := by
    rw [𝔭]; intro u _ h1 h2; rw [h1] at h2; cases h2
  conv_rhs => rw [hpart, 𝕎 hdisj]
  ring

/- ### 5. Hybrid Security Lemma and Main Theorem: Nisan–Wigderson (1994) -/

private lemma abs_sub_lt_of_mid {x y z a b : ℚ} (h1 : |x - y| < a) (h2 : |y - z| < b) :
    |x - z| < a + b := by
  have htri := abs_add_le (x - y) (y - z)
  have hsub : (x - y) + (y - z) = x - z := by ring
  rw [hsub] at htri
  linarith

private lemma rat_bias_sum_identity (x y z : ℚ) (hz : z ≠ 0) :
    (x / z - (1 : ℚ) / 2) + (y / z - (1 : ℚ) / 2) = (x + y - z) / z := by
  field_simp [hz]; ring

private lemma rat_avg_identity (S1 S0 a b c : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (2 * S1 - 2 * S0) / b / (a * c * 2) = S1 / (a * b * c) - S0 / (a * b * c) := by
  field_simp [ha, hb, hc]

private theorem nw94_hybrid_security
    (F : List Bool × List Bool → Bool) (c k₀ d A n b ℓ r t s : ℕ)
    (S : List (List Bool)) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool)
    (hc : 1 ≤ c)
    (hAk0 : k₀ ≤ A) (hAc : c * (d + 7) + 1 ≤ A)
    (hn2 : 2 ≤ n) (hnd : d + 1 ≤ n) (hb1 : 1 ≤ b) (hblo : 2 ^ r ≤ n) (hbhi : n < 2 ^ b)
    (hℓ_eq : ℓ = A * b) (hℓ_le_t : ℓ ≤ t)
    (hdes_len : S.length = n)
    (hdes_mem : ∀ m ∈ S, m.length = t ∧ maskWeight m = ℓ)
    (hdes_ov : ∀ i j (hi : i < S.length) (hj : j < S.length), i ≠ j → maskOverlap S[i] S[j] ≤ r)
    (hs : s ≤ n ^ d + d)
    (hwf_g : ∀ k, n < k → k ≤ n + s → (g k).1 < k ∧ (g k).2 < k)
    (hev_g : ∀ (x : Fin n → Bool) (v : ℕ → Bool), v 0 = true →
      (∀ i : Fin n, v (i.val + 1) = x i) →
      (∀ k, n < k → k ≤ n + s → v k = !(v (g k).1 && v (g k).2)) →
      v (n + s) = h (𝒰 x))
    (havg : ∀ m, k₀ ≤ m → ∀ (s' : ℕ) (g' : ℕ → ℕ × ℕ) (h' : List Bool → Bool),
      s' ^ c < 2 ^ m →
      (∀ k, m < k → k ≤ m + s' → (g' k).1 < k ∧ (g' k).2 < k) →
      (∀ (x : Fin m → Bool) (v : ℕ → Bool), v 0 = true →
        (∀ i : Fin m, v (i.val + 1) = x i) →
        (∀ k, m < k → k ≤ m + s' → v k = !(v (g' k).1 && v (g' k).2)) →
        v (m + s') = h' (𝒰 x)) →
      |((𝒥.filter fun x : Fin m → Bool =>
            h' (𝒰 x) = F (𝒜 (2 ^ m) false, 𝒰 x)).card : ℚ) /
          (2 : ℚ) ^ m - (1 : ℚ) / 2| * ((s' + 1 : ℕ) : ℚ) < 1) :
    let nwOut : List Bool → List Bool := fun seed =>
      S.map (fun mask => F (𝒜 (2 ^ ℓ) false, selectBits seed mask))
    |((𝒥.filter fun seed : Fin t → Bool => h (nwOut (𝒰 seed)) = true).card : ℚ) /
        (2 : ℚ) ^ t -
      ((𝒥.filter fun u : Fin n → Bool => h (𝒰 u) = true).card : ℚ) /
        (2 : ℚ) ^ n| < (1 : ℚ) / 12 := by
  intro nwOut
  by_contra hbad
  push Not at hbad
  let Fℓ : (Fin ℓ → Bool) → Bool := fun z => F (𝒜 (2 ^ ℓ) false, 𝒰 z)
  let evalCoord : Fin n → (Fin t → Bool) → Bool := fun p seed =>
    F (𝒜 (2 ^ ℓ) false, selectBits (𝒰 seed) (S[p.val]'(by omega)))
  have hnw_ofFn : ∀ seed : Fin t → Bool,
      nwOut (𝒰 seed) = 𝒰 (fun p : Fin n => evalCoord p seed) := by
    intro seed
    apply 𝓜
    · simp [nwOut, hdes_len]
    · intro i h1 h2
      simp [nwOut, evalCoord]
  let hyb : ℕ → (Fin t → Bool) → (Fin n → Bool) → (Fin n → Bool) := fun j seed u p =>
    if p.val < j then evalCoord p seed else u p
  let probH : ℕ → ℚ := fun j =>
    (∑ seed : Fin t → Bool, ∑ u : Fin n → Bool,
      if h (𝒰 (hyb j seed u)) = true then (1 : ℚ) else 0) / ((2 : ℚ) ^ t * (2 : ℚ) ^ n)
  have h2t_pos : (0 : ℚ) < (2 : ℚ) ^ t := pow_pos (by norm_num) t
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := pow_pos (by norm_num) n
  have hprob0 : probH 0 =
      ((𝒥.filter fun u : Fin n → Bool => h (𝒰 u) = true).card : ℚ) / (2 : ℚ) ^ n := by
    dsimp only [probH]
    have hhyb0 : ∀ seed u, hyb 0 seed u = u := fun _ _ => by funext p; simp [hyb]
    simp only [hhyb0, 𝓚, 𝓩, 𝓻, 𝓵, 𝓏, nsmul_eq_mul, 𝔓]
    push_cast
    exact mul_div_mul_left _ _ (ne_of_gt h2t_pos)
  have hprobn : probH n =
      ((𝒥.filter fun seed : Fin t → Bool => h (nwOut (𝒰 seed)) = true).card : ℚ) / (2 : ℚ) ^ t := by
    dsimp only [probH]
    have hhybn : ∀ seed u, 𝒰 (hyb n seed u) = nwOut (𝒰 seed) := fun seed u => by
      rw [hnw_ofFn]; congr 1; funext p; simp [hyb, p.isLt]
    simp only [hhybn, 𝓚, 𝓩, 𝓻, 𝓵, 𝓏, nsmul_eq_mul, ← 𝔆, 𝔓]
    push_cast
    rw [mul_comm ((2 : ℚ) ^ n)]
    exact mul_div_mul_right _ _ (ne_of_gt h2n_pos)
  have htele : probH n - probH 0 = ∑ j ∈ 𝒶 n, (probH (j + 1) - probH j) :=
    (𝕳 probH n).symm
  have hex_j : ∃ j : Fin n, (1 : ℚ) / (12 * (n : ℚ)) ≤ |probH (j.val + 1) - probH j.val| := by
    have hn_pos : (0 : ℚ) < (n : ℚ) := 𝔕.mpr (by omega)
    have hsum_ge : (1 : ℚ) / 12 ≤ |∑ j : Fin n, (probH (j.val + 1) - probH j.val)| := by
      rw [Fin.sum_univ_eq_sum_range (fun j => probH (j + 1) - probH j), ← htele, hprobn, hprob0]
      exact hbad
    have havg_ge : (1 : ℚ) / (12 * (n : ℚ)) ≤
        |(∑ j : Fin n, (probH (j.val + 1) - probH j.val)) / (𝓢 (Fin n) : ℚ)| := by
      rw [𝓏, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
      have : (1 : ℚ) / (12 * (n : ℚ)) * (n : ℚ) = 1 / 12 := by
        have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn0]
      linarith
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact exists_large_abs_avg (fun j : Fin n => probH (j.val + 1) - probH j.val)
      ((1 : ℚ) / (12 * (n : ℚ))) havg_ge
  obtain ⟨j, hj_adv⟩ := hex_j
  set mask_j := S[j.val]'(by omega)
  have hmj_mem : mask_j ∈ S := 𝓁 (by omega)
  obtain ⟨hmj_len, hmj_w⟩ := hdes_mem mask_j hmj_mem
  obtain ⟨combine, hcomb_bij, hcomb_sel, hcomb_dep⟩ := exists_seed_split mask_j hmj_len hmj_w
  let D : (Fin (t - ℓ) → Bool) → (Fin n → Bool) → (Fin ℓ → Bool) → Bool → Bool :=
    fun y u z b_bit =>
      h (𝒰 (fun p : Fin n =>
        if p.val < j.val then evalCoord p (combine (z, y))
        else if p.val = j.val then b_bit
        else u p))
  let pred : (Fin (t - ℓ) → Bool) → (Fin n → Bool) → Bool → (Fin ℓ → Bool) → Bool :=
    fun y u b_bit z => if D y u z b_bit = true then b_bit else !b_bit
  have hhyb_j : ∀ z y u,
      h (𝒰 (hyb j.val (combine (z, y)) u)) = D y u z (u j) := by
    intro z y u
    dsimp only [D, hyb]
    congr 1; congr 1; funext p
    by_cases h1 : p.val < j.val
    · simp [h1]
    · by_cases h2 : p.val = j.val
      · have hpj : p = j := Fin.ext h2
        subst hpj; simp
      · simp [h1, h2]
  have hhyb_j1 : ∀ z y u,
      h (𝒰 (hyb (j.val + 1) (combine (z, y)) u)) = D y u z (Fℓ z) := by
    intro z y u
    dsimp only [D, hyb]
    congr 1; congr 1; funext p
    by_cases h1 : p.val < j.val
    · have h1' : p.val < j.val + 1 := by omega
      simp [h1, h1']
    · by_cases h2 : p.val = j.val
      · have h1' : p.val < j.val + 1 := by omega
        have hpj : p = j := Fin.ext h2
        subst hpj
        simp only [h1', ↓reduceIte, h1]
        dsimp only [evalCoord, Fℓ]
        rw [show S[p.val]'(by omega) = mask_j from rfl, hcomb_sel z y]
      · have h1' : ¬ p.val < j.val + 1 := by omega
        simp [h1, h2, h1']
  let eComb : (Fin ℓ → Bool) × (Fin (t - ℓ) → Bool) ≃ (Fin t → Bool) :=
    Equiv.ofBijective combine hcomb_bij
  have hsum_j1 : ∑ seed : Fin t → Bool, ∑ u : Fin n → Bool,
        (if h (𝒰 (hyb (j.val + 1) seed u)) = true then (1 : ℚ) else 0) =
      ∑ y : Fin (t - ℓ) → Bool, ∑ u : Fin n → Bool, ∑ z : Fin ℓ → Bool,
        (if D y u z (Fℓ z) = true then (1 : ℚ) else 0) := by
    rw [← Equiv.sum_comp eComb]
    simp only [eComb, Equiv.ofBijective_apply, hhyb_j1]
    rw [𝓦]
    rw [𝔀]
    apply 𝓐 rfl; intro y _
    rw [𝔀]
  have hsum_j : 2 * ∑ seed : Fin t → Bool, ∑ u : Fin n → Bool,
        (if h (𝒰 (hyb j.val seed u)) = true then (1 : ℚ) else 0) =
      ∑ y : Fin (t - ℓ) → Bool, ∑ u : Fin n → Bool, ∑ z : Fin ℓ → Bool,
        ((if D y u z false = true then (1 : ℚ) else 0) +
         (if D y u z true = true then (1 : ℚ) else 0)) := by
    rw [← Equiv.sum_comp eComb]
    simp only [eComb, Equiv.ofBijective_apply, hhyb_j]
    rw [𝓦, 𝔆]
    conv_lhs =>
      arg 2; ext z
      rw [𝔆]
      arg 2; ext y
      rw [← fin_fun_update_sum j (fun u => if D y u z (u j) = true then (1 : ℚ) else 0)]
    have hupd : ∀ y z u b_bit, D y (𝒝 u j b_bit) z ((𝒝 u j b_bit) j) = D y u z b_bit := by
      intro y z u b_bit
      simp only [𝓇]
      dsimp only [D]
      congr 1; congr 1; funext p
      by_cases h1 : p.val < j.val
      · simp [h1]
      · by_cases h2 : p.val = j.val
        · simp [h2]
        · have hpne : p ≠ j := fun heq => h2 (congrArg Fin.val heq)
          simp [h1, h2, 𝒨 hpne]
    simp only [hupd]
    rw [𝔀]
    apply 𝓐 rfl; intro y _
    rw [𝔀]
  have h2t_split : (2 : ℚ) ^ t = (2 : ℚ) ^ (t - ℓ) * (2 : ℚ) ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓ_le_t]
  let bias : ((Fin (t - ℓ) → Bool) × (Fin n → Bool) × Bool) → ℚ := fun p =>
    ((𝒥.filter fun z : Fin ℓ → Bool => pred p.1 p.2.1 p.2.2 z = Fℓ z).card : ℚ) /
      (2 : ℚ) ^ ℓ - (1 : ℚ) / 2
  have havg_eq : (∑ p : (Fin (t - ℓ) → Bool) × (Fin n → Bool) × Bool, bias p) /
        (𝓢 ((Fin (t - ℓ) → Bool) × (Fin n → Bool) × Bool) : ℚ) =
      probH (j.val + 1) - probH j.val := by
    have hcard_dom : (𝓢 ((Fin (t - ℓ) → Bool) × (Fin n → Bool) × Bool) : ℚ) =
        (2 : ℚ) ^ (t - ℓ) * (2 : ℚ) ^ n * 2 := by
      simp only [𝕮, 𝓻, 𝓵, 𝓏]
      push_cast; ring
    have h2ℓ_pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := pow_pos (by norm_num) ℓ
    have hbias_sum : ∀ y u, bias (y, u, false) + bias (y, u, true) =
        (∑ z : Fin ℓ → Bool,
          (((if pred y u false z = Fℓ z then (1 : ℚ) else 0) +
            (if pred y u true z = Fℓ z then (1 : ℚ) else 0)) - 1)) / (2 : ℚ) ^ ℓ := by
      intro y u
      dsimp only [bias]
      simp only [𝔫, 𝔬, 𝔓, 𝓚, 𝓩, 𝓻, 𝓵, 𝓏, nsmul_eq_mul, mul_one]
      push_cast
      exact rat_bias_sum_identity _ _ ((2 : ℚ) ^ ℓ) (ne_of_gt h2ℓ_pos)
    have htot_sum : ∑ p : (Fin (t - ℓ) → Bool) × (Fin n → Bool) × Bool, bias p =
        (∑ y : Fin (t - ℓ) → Bool, ∑ u : Fin n → Bool, ∑ z : Fin ℓ → Bool,
          (2 * (if D y u z (Fℓ z) = true then (1 : ℚ) else 0) -
            ((if D y u z false = true then (1 : ℚ) else 0) +
             (if D y u z true = true then (1 : ℚ) else 0)))) / (2 : ℚ) ^ ℓ := by
      rw [𝓦]
      simp only [𝓦, 𝕭, add_comm (bias (_, _, true)) (bias (_, _, false))]
      simp only [hbias_sum, ← 𝕶]
      congr 1
      apply 𝓐 rfl; intro y _
      apply 𝓐 rfl; intro u _
      apply 𝓐 rfl; intro z _
      have hid := yao_pointwise_id (Fℓ z) (D y u z false) (D y u z true)
      have hd_eq : (if Fℓ z then D y u z true else D y u z false) = D y u z (Fℓ z) := by
        cases Fℓ z <;> rfl
      rw [hd_eq] at hid
      exact hid
    rw [htot_sum, hcard_dom]
    simp only [𝔫, ← 𝔆]
    rw [← hsum_j1, ← hsum_j]
    dsimp only [probH]
    rw [h2t_split]
    exact rat_avg_identity _ _ ((2 : ℚ) ^ (t - ℓ)) ((2 : ℚ) ^ ℓ) ((2 : ℚ) ^ n)
      (ne_of_gt (pow_pos (by norm_num) _)) (ne_of_gt h2ℓ_pos) (ne_of_gt h2n_pos)
  obtain ⟨⟨y₀, u₀, b₀⟩, hbias_ge⟩ := exists_large_abs_avg bias ((1 : ℚ) / (12 * (n : ℚ)))
    (by rw [havg_eq]; exact hj_adv)
  let fs : Fin n → (Fin ℓ → Bool) → Bool := fun p z =>
    if p.val < j.val then evalCoord p (combine (z, y₀))
    else if p.val = j.val then b₀
    else u₀ p
  have hdep : ∀ p : Fin n, ∃ (m : ℕ), m ≤ r ∧ ∃ (idx : Fin m → Fin ℓ) (fp : (Fin m → Bool) → Bool),
      ∀ z : Fin ℓ → Bool, fs p z = fp (fun i => z (idx i)) := by
    intro p
    by_cases hlt : p.val < j.val
    · set mask_p := S[p.val]'(by omega)
      have hmp_len : mask_p.length = t := (hdes_mem mask_p (𝓁 (by omega))).1
      have hmp_ov : maskOverlap mask_p mask_j ≤ r :=
        hdes_ov p.val j.val (by omega) (by omega) (by omega)
      obtain ⟨m, hm, idx, φ, hφ⟩ := hcomb_dep mask_p r hmp_len hmp_ov y₀
      refine ⟨m, hm, idx, fun w => F (𝒜 (2 ^ ℓ) false, φ w), fun z => ?_⟩
      simp only [fs, hlt, ↓reduceIte, evalCoord]
      rw [show S[p.val]'(by omega) = mask_p from rfl, hφ z]
    · refine ⟨0, 𝓼 r, Fin.elim0, fun _ => if p.val = j.val then b₀ else u₀ p, fun z => ?_⟩
      simp only [fs, hlt, ↓reduceIte]
  obtain ⟨s_sub, g_sub, outW, hs_sub, hout_le, hwf_sub, hev_sub⟩ :=
    build_subcircuits ℓ n r fs hdep
  obtain ⟨s_pred, g_pred, hpad_le, hs_pred_le, hwf_pred, hev_pred⟩ :=
    compose_predictor_circuit ℓ n s_sub s (12 * n) g_sub g outW fs h b₀
      hout_le hwf_sub hev_sub hwf_g hev_g
  have hℓ_ge_k0 : k₀ ≤ ℓ := by rw [hℓ_eq]; exact le_trans hAk0 (Nat.le_mul_of_pos_right A hb1)
  have hs_pred_lt : s_pred ^ c < 2 ^ ℓ := by
    have hs_sub_le : s_sub ≤ 6 * n ^ 2 := by
      calc s_sub ≤ 6 * n * 2 ^ r := hs_sub
        _ ≤ 6 * n * n := 𝓡 _ hblo
        _ = 6 * n ^ 2 := by ring
    have hn2_le : n ^ 2 ≤ n ^ (d + 2) := 𝓉 (by omega) (by omega)
    have hnd_le : n ^ d ≤ n ^ (d + 2) := 𝓉 (by omega) (by omega)
    have hn1_le : n ≤ n ^ (d + 2) := by
      simpa using 𝓉 (by omega : 1 ≤ n) (show 1 ≤ d + 2 by omega)
    have h1_le : 1 ≤ n ^ (d + 2) := 𝓶 _ _ (by omega)
    have hs_lt_pow : s_pred < 2 ^ (b * (d + 7)) := by
      have h22 : s_pred < 32 * n ^ (d + 2) := by omega
      have h32 : 32 ≤ (2 ^ b) ^ 5 := by
        rw [← pow_mul]
        exact le_trans (by decide : 32 ≤ 2 ^ 5) (𝓉 (by omega) (by omega))
      have hnd2 : n ^ (d + 2) ≤ (2 ^ b) ^ (d + 2) := 𝔐 (le_of_lt hbhi) _
      calc s_pred < 32 * n ^ (d + 2) := h22
        _ ≤ (2 ^ b) ^ 5 * (2 ^ b) ^ (d + 2) := 𝔤 h32 hnd2
        _ = 2 ^ (b * (d + 7)) := by rw [← pow_add, ← pow_mul]; congr 1; ring
    calc s_pred ^ c < (2 ^ (b * (d + 7))) ^ c := Nat.pow_lt_pow_left hs_lt_pow (by omega)
      _ = 2 ^ (c * (d + 7) * b) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ ℓ := by rw [hℓ_eq]; exact 𝓉 (by omega) (𝓀 b (by omega))
  let h_pred : List Bool → Bool := fun w =>
    if h (𝒰 (fun p => fs p (fun i => w[i.val]?.getD false))) = true then b₀ else !b₀
  have hev_pred' : ∀ (z : Fin ℓ → Bool) (v : ℕ → Bool), v 0 = true →
      (∀ i : Fin ℓ, v (i.val + 1) = z i) →
      (∀ k, ℓ < k → k ≤ ℓ + s_pred → v k = !(v (g_pred k).1 && v (g_pred k).2)) →
      v (ℓ + s_pred) = h_pred (𝒰 z) := by
    intro z v hv0 hvz hvg
    rw [hev_pred z v hv0 hvz hvg]
    have hz : (fun i : Fin ℓ => (𝒰 z)[i.val]?.getD false) = z := by
      funext i; simp
    simp only [h_pred, hz]
  have havg_contra := havg ℓ hℓ_ge_k0 s_pred g_pred h_pred hs_pred_lt hwf_pred hev_pred'
  have hfilter_eq : (𝒥.filter fun z : Fin ℓ → Bool =>
        h_pred (𝒰 z) = F (𝒜 (2 ^ ℓ) false, 𝒰 z)) =
      (𝒥.filter fun z : Fin ℓ → Bool => pred y₀ u₀ b₀ z = Fℓ z) := by
    ext z
    simp only [𝒯, 𝓆, true_and, h_pred, pred, D, fs, Fℓ]
    have hz : (fun i : Fin ℓ => (𝒰 z)[i.val]?.getD false) = z := by
      funext i; simp
    rw [hz]
  rw [hfilter_eq] at havg_contra
  have hpad_gt : (12 * (n : ℚ)) < ((s_pred + 1 : ℕ) : ℚ) := by
    have : 12 * n < s_pred + 1 := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℚ) < 12 * (n : ℚ) := by positivity
  have hge1 : (1 : ℚ) ≤ |((𝒥.filter fun z : Fin ℓ → Bool =>
      pred y₀ u₀ b₀ z = Fℓ z).card : ℚ) / (2 : ℚ) ^ ℓ - (1 : ℚ) / 2| * ((s_pred + 1 : ℕ) : ℚ) := by
    calc (1 : ℚ) = ((1 : ℚ) / (12 * (n : ℚ))) * (12 * (n : ℚ)) := by
          have : 12 * (n : ℚ) ≠ 0 := ne_of_gt hn_pos
          field_simp [this]
      _ ≤ |((𝒥.filter fun z : Fin ℓ → Bool =>
            pred y₀ u₀ b₀ z = Fℓ z).card : ℚ) / (2 : ℚ) ^ ℓ - (1 : ℚ) / 2| * ((s_pred + 1 : ℕ) : ℚ) :=
          mul_le_mul hbias_ge (le_of_lt hpad_gt) (le_of_lt hn_pos) (abs_nonneg _)
  linarith

theorem nw94_solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨F, c, k₀, hc, hF, havg⟩ d
  let A : ℕ := max (c * (d + 7) + 1) k₀
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hAk0 : k₀ ≤ A := le_max_right _ _
  have hAc : c * (d + 7) + 1 ≤ A := le_max_left _ _
  let K : ℕ := 2 ^ (A + 1)
  let KA : ℕ := K * A
  let N₀ : ℕ := max 2 (d + 1)
  have hN0_2 : 2 ≤ N₀ := le_max_left _ _
  have hN0_d : d + 1 ≤ N₀ := le_max_right _ _
  let q : Polynomial ℕ := 𝓂 (2 ^ N₀) * (𝓂 16 * (𝓂 2 * 𝒞) ^ KA + 1)
  let G : List Bool × ℕ → List Bool := nwGen F A N₀
  refine ⟨q, G, isPolyTime_nwGen F hF A N₀, fun n => ?_⟩
  have hq_eval : q.eval n = 2 ^ N₀ * (16 * (2 * n) ^ KA + 1) := by
    simp [q, 𝒭, 𝒧, 𝔥, 𝒩]
  have hq_pos : 0 < q.eval n := by
    rw [hq_eval]
    exact 𝕦 (𝓱 N₀) (by omega)
  by_cases hsmall : n < N₀
  · -- Small n < N₀: exact uniform sampling via natToBits n i with 2^n ∣ q.eval n
    refine ⟨hq_pos, fun i _ => ?_, fun s g h _ _ _ => ?_⟩
    · rw [show G (𝒜 n false, i) = natToBits n i from nwGen_small F A N₀ n i hsmall]
      exact natToBits_length n i
    · have hGeq : ∀ i, h (G (𝒜 n false, i)) = h (natToBits n i) := fun i =>
        congrArg h (nwGen_small F A N₀ n i hsmall)
      have hper : ∀ k u, h (natToBits n (k * 2 ^ n + u)) = h (natToBits n u) := fun k u =>
        congrArg h (natToBits_add_mul n k u)
      have hdvd : 2 ^ n ∣ q.eval n := by
        rw [hq_eval]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (le_of_lt hsmall)) _
      have hfreq := periodic_div_freq (2 ^ n) (q.eval n) (𝓱 n) hq_pos hdvd
        (fun i => h (natToBits n i)) hper
      have hcard := range_two_pow_eq_fin_fun n h
      simp only [hGeq]
      rw [hfreq, hcard]
      push_cast
      norm_num
  · -- Large n ≥ N₀: full Nisan–Wigderson design + Yao hybrid security argument
    have hn : N₀ ≤ n := Nat.le_of_not_lt hsmall
    have hn2 : 2 ≤ n := le_trans hN0_2 hn
    have hnd : d + 1 ≤ n := le_trans hN0_d hn
    set b := (bitEncode n).length
    obtain ⟨hb1, hblo, hbhi, hb2n⟩ := bitEncode_nat_length_bounds n (by omega)
    set ℓ := A * b
    set r := b - 1
    set t := K * ℓ
    have ht_eq : t = KA * b := by dsimp [t, KA, ℓ]; ring
    have hℓ_le_t : ℓ ≤ t := 𝓍 ℓ (𝓶 _ _ (by omega))
    obtain ⟨hdes_len, hdes_mem, hdes_ov⟩ := greedyDesign_complete n b A hbhi hb1 hA1
    set S := greedyDesign n ℓ r t
    have hG_eq : ∀ i, G (𝒜 n false, i) =
        S.map (fun mask => F (𝒜 (2 ^ ℓ) false, selectBits (natToBits t i) mask)) :=
      fun i => nwGen_large F A N₀ n i hN0_2 hn
    refine ⟨hq_pos, fun i _ => by rw [hG_eq i, 𝓓, hdes_len], fun s g h hs hwf_g hev_g => ?_⟩
    -- Step A: Wrapping error from q.eval n to exact 2^t is < 1/16
    have h2t_le : 2 ^ t ≤ (2 * n) ^ KA := by
      rw [ht_eq, 𝔃, pow_mul]
      exact 𝔐 hb2n KA
    have h16_le : 16 * 2 ^ t ≤ q.eval n := by
      rw [hq_eval]
      have h1 : 1 ≤ 2 ^ N₀ := 𝓶 N₀ 2 (by omega)
      have h2 : 16 * 2 ^ t ≤ 16 * (2 * n) ^ KA + 1 := by omega
      exact le_trans h2 (𝓍 _ h1)
    let nwOut : List Bool → List Bool := fun seed =>
      S.map (fun mask => F (𝒜 (2 ^ ℓ) false, selectBits seed mask))
    have hG_nw : ∀ i, h (G (𝒜 n false, i)) = h (nwOut (natToBits t i)) := fun i =>
      congrArg h (hG_eq i)
    have hwrap : |(((𝒶 (q.eval n)).filter fun i => h (G (𝒜 n false, i)) = true).card : ℚ) /
          ((q.eval n : ℕ) : ℚ) -
        ((𝒥.filter fun seed : Fin t → Bool => h (nwOut (𝒰 seed)) = true).card : ℚ) /
          (2 : ℚ) ^ t| < (1 : ℚ) / 16 := by
      simp only [hG_nw]
      have hper : ∀ k u, h (nwOut (natToBits t (k * 2 ^ t + u))) = h (nwOut (natToBits t u)) :=
        fun k u => congrArg (fun x => h (nwOut x)) (natToBits_add_mul t k u)
      have h1 := periodic_rem_freq (2 ^ t) (q.eval n) (𝓱 t) h16_le
        (fun i => h (nwOut (natToBits t i))) hper
      have h2 := range_two_pow_eq_fin_fun t (fun seed => h (nwOut seed))
      rw [h2] at h1
      simpa using h1
    -- Step B: NW advantage over exact seed space Fin t → Bool is < 1/12
    have hnw_adv : |((𝒥.filter fun seed : Fin t → Bool => h (nwOut (𝒰 seed)) = true).card : ℚ) /
          (2 : ℚ) ^ t -
        ((𝒥.filter fun u : Fin n → Bool => h (𝒰 u) = true).card : ℚ) /
          (2 : ℚ) ^ n| < (1 : ℚ) / 12 :=
      nw94_hybrid_security F c k₀ d A n b ℓ r t s S g h hc hAk0 hAc hn2 hnd hb1 hblo hbhi rfl hℓ_le_t
        hdes_len hdes_mem hdes_ov hs hwf_g hev_g havg
    -- Step C: Triangle inequality: total error < 1/16 + 1/12 = 7/48 < 1/6
    exact lt_trans (abs_sub_lt_of_mid hwrap hnw_adv) (by norm_num)

end OMA.NW94Security

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 :=
  OMA.NW94Security.nw94_solution
