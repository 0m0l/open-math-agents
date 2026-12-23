import OMAReductions.R_ComplexityTheory_P_ne_NP_R2
import Mathlib
open Bool renaming not → 𝓶,not_false → 𝓸,cond_true → 𝓹,cond_false → 𝔔,and_assoc → 𝔖
open Function renaming update → 𝒞,update_of_ne → 𝒪,update_idem → 𝒰,update_eq_self → 𝒶,iterate_succ_apply → 𝒻,update_self → 𝓁,update_apply → 𝓨,Semiconj → 𝓯,iterate_zero → 𝔁,iterate_succ_apply' → 𝔂,iterate_add_apply → 𝔃,comp_apply → 𝔄
open List renaming replicate → 𝒜,map → 𝒥,reverse_cons → 𝒦,append_assoc → 𝒩,length_cons → 𝒬,append_nil → 𝒴,length_reverse → 𝒵,map_id → 𝒷,length_append → 𝒸,reverse_reverse → 𝒹,replicate_zero → 𝒾,singleton_append → 𝓀,nil_append → 𝓂,reverse_nil → 𝓆,length_nil → 𝓉,head?_cons → 𝓊,foldl_cons → 𝓋,tail_cons → 𝓌,foldl_append → 𝓍,map_reverse → 𝓎,cons_append → 𝓏,length_replicate → 𝓐,map_nil → 𝓘,head?_nil → 𝓜,getElem?_append_right → 𝓣,getElem?_append_left → 𝓧,tail_nil → 𝓩,flatMap_singleton → 𝓪,length_singleton → 𝓮,length → 𝓰,flatMap_append → 𝓱,reverseRecOn → 𝓴,length_map → 𝓵,foldl_nil → 𝓷,map_map → 𝓺,tail → 𝓾,reverse_append → 𝔊,reverse → 𝔍,replicate_succ → 𝔎,map_flatMap → 𝔏,length_eq_zero_iff → 𝔐,getElem?_eq_getElem → 𝔑,flatMap_nil → 𝔒,cons → 𝔓
open Nat renaming add_comm → 𝒲,succ → 𝓈,mul_le_mul_right → 𝓑,pow_le_pow_left → 𝓖,mul_le_mul_left → 𝓗,zero_add → 𝓫,mul_zero → 𝓬,add_zero → 𝓭,mul_succ → 𝓻,add_mul → 𝓼,le_pow → 𝓽
open Option renaming isSome → 𝓇,map → 𝓒,isSome_some → 𝓓,isSome_none → 𝓔,getD_some → 𝓙,isSome_iff_exists → 𝓢,bind_eq_some_iff → 𝓦,map_some → 𝓲,map_none → 𝓳,elim_some → 𝔅
open Option.some renaming inj → 𝓅,injEq → 𝓿
open Polynomial renaming X → 𝒢,eval_add → 𝒯,eval_X → 𝒱,eval_ofNat → 𝒳,eval_mul → 𝒽,C → 𝒿,eval_one → 𝓃,induction_on' → 𝓚,eval_monomial → 𝓛,eval_comp → 𝓠,eval_pow → 𝓥,eval_C → 𝔀


-- Credit: @NotoriousPyro

/-!
One-pass recognition from uniform bounded witness search.
The general FinTM2 combinators reuse the Apache-2.0 Left to Solve proofs
by stochastic-parrot-ftw and contributors in ComplexityTheory.P_eq_BPP.R1
and ComplexityTheory.P_eq_BPP.R1.H2 at 656751016ccd101f2101b6c4e7a788b754f8814c.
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
  rw [𝔃                         , e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using 𝓚                        with
  | add p q hp hq => simp only [𝒯                  ]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [𝓛                       ]
    exact 𝓗                   _ (𝓖                   h _)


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
    · rw [𝒪                     h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [𝒪                     h]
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
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases 𝓅               h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [𝒻                          ]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [𝔁                    , id, 𝓿                ] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [𝒻                          ] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [𝓻           ]; omega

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
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := 𝓗                   _ hle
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
    𝒞               (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (𝒞               S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒪                     (by simpa using h)]
      simp [mkStk, 𝒪                     h]
  · rw [𝒪                     (by simp)]; rfl
  · rw [𝒪                     (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    𝒞               (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (𝒞               S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒪                     (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [𝒪                     (by simpa using h)]
      simp [mkStk, 𝒪                     h]
  · rw [𝒪                     (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    𝒞               (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [𝒪                     (by simp)]; rfl
  · rw [𝒪                     (by simp)]; rfl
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
    cases 𝓅               h
    rfl
  | succ n ih =>
    intro c d h
    rw [𝒻                          ] at h ⊢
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
  have hs : 𝓯                 (𝓒          (liftCfg2 M1 M2)) (flip bind M2.step)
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
      some (copyCfg M1 M2 false (some (e1 x)) (𝒞               S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [𝓊              , 𝓌             , 𝓲              , 𝓓                 , cond_true,
    𝓙               ]
  rw [show mkStk M1 M2 (𝒞               S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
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
  simp only [𝓜             , 𝓩            , 𝓳              , 𝓔                 , cond_false]
  rw [← h, 𝒶                      ]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (𝒞               S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [𝓊              , 𝓌             , 𝓓                 , cond_true, 𝓙               ]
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
        some (copyCfg M1 M2 true none (𝒞               S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : 𝒞               S1 M1.k₁ [] = S1 := by rw [← h, 𝒶                      ]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (𝒞               S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 2
    · exact 𝒰                    _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          𝒞               S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [𝓘           , 𝓆               , 𝓂              , 𝒶                      ]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (𝒞               S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 3
    rw [𝒰                   , 𝓁                   ]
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
    (⟨some M2.main, M2.initialState, 𝒞               (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [𝒪                     h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    𝒞               (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [𝒪                     h]; simp [haltList, h]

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
  let P : Polynomial ℕ := 𝒢            + 𝒿            c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := 𝒥        h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := 𝒥        h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := 𝒥        h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := 𝒥        h2.outputAlphabet.invFun (ec (g (f a))) with hout2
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
    simp only [𝒴              , 𝓎               , 𝒹                   , 𝓺           , hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (𝓒          (liftCfg2 M1 M2)) hn2).trans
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
    simp only [T, 𝒯                  , 𝒽                  , 𝒳                    ,
      𝓠                   , hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [𝒸                 , 𝒵                  , 𝓵              , 𝓉              ,
      𝓭           ]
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
    𝒞               (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (𝒞               S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [𝒪                     (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [𝒪                     (by simpa using h)]
      simp [pmrStk, 𝒪                     h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒞               (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒞              ]
  · rw [𝒪                     (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒞               (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒞              ]
  · rw [𝒪                     (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    𝒞               (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, 𝒞              ]
  · rw [𝒪                     (by simp)]; rfl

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
  | zero => intro c d h; cases 𝓅               h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒻                          ] at h ⊢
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
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (𝒞               S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (𝒞               S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (𝒞               S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, 𝒰                   ]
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
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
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
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          𝒞               S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [𝓘           , 𝓆               , 𝓂              , 𝒶                      ]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (𝒞               S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 3
    rw [𝒰                   , 𝓁                   ]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒞               S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [𝓆               , 𝔒               , 𝓂              , 𝒶                      ]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (𝒞               S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 3
    rw [𝒰                   , 𝓁                   ]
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
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (𝒞               S M.k₁ Z)⟩ :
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
  let T : Polynomial ℕ := 3 * 𝒢            + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : 𝒥        ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact 𝒷           _
  set sB : List (M.Γ M.k₀) := 𝒥        H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    𝒥        H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : 𝒞               (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        𝒞               (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, 𝓎               ]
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
        (𝒞               (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (𝒞               (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [𝒰                   , 𝓁                   ] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      𝒥        H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = 𝒥        H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, 𝔏               ]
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
    simp only [T, 𝒯                  , 𝒽                  , 𝒱                ,
      𝒳                    , 𝒸                 , 𝒵                  , 𝓉              ]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (𝒥        H.outputAlphabet.invFun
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
  | zero => intro c d h; cases 𝓅               h; rfl
  | succ n ih =>
    intro c d h
    rw [𝒻                          ] at h ⊢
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
      some (cfgI M 2 (some x) i st [] (𝒞               S M.k₀ (ei x :: S M.k₀))) := by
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
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (𝒞               S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [𝓜             , 𝓩            , 𝓳              , 𝓔                 , cond_false]
  rw [← h, 𝒶                      ]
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
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          𝒞               S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [𝓘           , 𝓆               , 𝓂              , 𝒶                      ]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (𝒞               S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 3
    rw [𝒰                   , 𝓁                   ]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (𝒞               S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : 𝒞               S M.k₁ [] = S := by rw [← h, 𝒶                      ]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (𝒞               S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact 𝒰                    _ _ _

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
    refine ⟨n, by simp only [𝒬               ]; omega, he.trans ?_⟩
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
  have hrunM : ∀ a : α, TM2OutputsInTime M (𝒥        H.inputAlphabet.invFun (bitEncode a))
      (some (𝒥        H.outputAlphabet.invFun (bitEncode (s a))))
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
      · simp only [𝓉              , 𝓬           , Nat.zero_mul, 𝓫           ,
          𝒵                  ] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [𝓻           ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : 𝒞               (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            𝒞               (fun _ => []) M.k₀ (𝒥        H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, 𝓎               ]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (𝒥        H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (𝒥        H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (𝒥        H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((𝒥        H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, 𝓺           ]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← 𝒻                          ] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := 𝒵                  
      have e2 : (𝒥        H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := 𝓵               _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [𝒬               , e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact 𝒢            + 1 + 𝒢            * (2 * (𝒿            (1 + c) * 𝒢           ) + 3 +
      H.time.comp (𝒿            (1 + c) * 𝒢           )) +
      𝒿            (1 + c) * 𝒢            + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : 𝒥        ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact 𝒷           _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [𝒬               ]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, 𝓼          , Nat.one_mul]
      have : c * p.2.length ≤ c * n := 𝓗                   _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [𝒴              ] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (𝒢            + 1 + 𝒢            * (2 * (𝒿            (1 + c) * 𝒢           ) + 3 +
          H.time.comp (𝒿            (1 + c) * 𝒢           )) +
          𝒿            (1 + c) * 𝒢            + 2).eval n := by
      simp only [𝒯                  , 𝒽                  , 𝒱                , 𝔀                ,
        𝒳                    , 𝓃                  , 𝓠                   ]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        𝓑                    _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (𝒥        (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((𝒢            + 1 + 𝒢            * (2 * (𝒿            (1 + c) * 𝒢           ) + 3 +
            H.time.comp (𝒿            (1 + c) * 𝒢           )) +
            𝒿            (1 + c) * 𝒢            + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [𝓲              ]
        congr 2
        exact (𝒷           _).symm)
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
      have hupd : 𝒞               (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [𝒦                , 𝒩                ]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝓊              , 𝓌             , 𝓓                 , 𝓹             ]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝓜             , 𝓩            , 𝓔                 , 𝔔              ]
    have hupd : 𝒞               (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, 𝒹                   , 𝒴              , cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [𝒲           ] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒢            + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : 𝒥        (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change 𝒥        id s = s; simp
  have hout : 𝒥        (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change 𝒥        id target = target; simp
  have hb : s.length + 1 ≤
      (𝒢            + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (𝒢            + 1 : Polynomial ℕ).eval s.length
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
    simp only [TM2.stepAux, 𝓊              , 𝓌             , 𝓨                    , beq_self_eq_true,
      𝓹             ]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, 𝓊              , 𝓌             , 𝓨                    ]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, 𝒲           ] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒢           
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change 𝒥        id (delimit s ++ t) = _
    simp
  have hout : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change 𝒥        id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (𝒢            : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, 𝒱                ]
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
      𝒞               (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒞               (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒞               (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [𝒦                , 𝒩                , 𝒲           ] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒦                , 𝒩                , 𝒲           ] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, 𝒦                , 𝒩                , 𝒲           ] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * 𝒢            + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : 𝒥        (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change 𝒥        id a = a; simp
  have hout : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change 𝒥        id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [𝒴              , 𝒹                   , 𝒵                  ] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * 𝒢            + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * 𝒢            + 3 : Polynomial ℕ).eval a.length
    simp only [𝒯                  , 𝒽                  , 𝒳                    , 𝒱                ]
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
      𝒞               (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      𝒞               (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      𝒞               (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [delimit, 𝒦                , 𝒩                , 𝒲           ] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [𝒦                , 𝒩                , 𝒲           ] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [𝒦                , 𝒩                , 𝒲           ] using h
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
      simpa [delimit, 𝒦                , 𝒩                , 𝒲           ] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * 𝒢            + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change 𝒥        id (delimit a ++ b) = _; simp
  have hout : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change 𝒥        id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [𝒴              , 𝒹                   , 𝒵                  ] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * 𝒢            + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [𝒯                  , 𝒽                  , 𝒳                    , 𝒱                ]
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
      𝒞               (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      𝒞               (mk s0 s1) 1 s1' = mk s0 s1' := by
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
      simpa [delimit, 𝒦                , 𝒩                , 𝒲           ] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [𝒲           ] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [𝒦                , 𝒩                , 𝒲           ] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, 𝒲           ] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒢           
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change 𝒥        id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : 𝒥        (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change 𝒥        id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [𝒴              , 𝒹                   , 𝒵                  ] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (𝒢            : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, 𝒱                ]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : 𝒥        (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change 𝒥        id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (𝒢            : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, 𝒱                ]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryMul_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryMul_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool =>
      𝒜              (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, 𝓏               , ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, 𝓏               , ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (𝒜              k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (𝒜              k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [𝒬               , ih]; omega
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
      𝒞               (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      𝒞               (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      𝒞               (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      𝒞               (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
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
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (𝒜              k false) [] [])) =
        some (cfg (some 1) rest (𝒜              (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (𝒜              k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (𝒜              k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (𝒜              (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (𝒜              k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (𝒜              m false) (𝒜              k false) [])) =
        some (cfg (some 2) [] (𝒜              m false) (𝒜              (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (𝒜              m false) (𝒜              k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (𝒜              m false) (𝒜              k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (𝒜              m false) (𝒜              (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (𝒜              m false) (𝒜              k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (𝒜              r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (𝒜              r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (𝒜              r false) (𝒜              t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (𝒜              (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [𝒾                  , isPolyTime_unaryMul_uEnc, 𝓂              , zero_add]
      exact rIn_single (step3_nil s0 s1 (𝒜              t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (𝒜              (r + 1) false)
            (𝒜              t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (𝒜              r false)
            (𝒜              (t + 1) false)) :=
        step3_cons s0 s1 false (𝒜              r false) (𝒜              t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (𝒜              r false) (𝒜              t false))) =
        some (cfg (some 2) s0 s1 (𝒜              (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [𝒾                  , zero_add]
      exact rIn_single (step4_nil s0 s1 (𝒜              r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (𝒜              r false)
            (𝒜              (t + 1) false)) =
          some (cfg (some 4) s0 s1 (𝒜              (r + 1) false)
            (𝒜              t false)) :=
        step4_cons s0 s1 (𝒜              r false) false (𝒜              t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (𝒜              m false) (𝒜              r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [𝒾                  , zero_mul, isPolyTime_unaryMul_uEnc, 𝓂              , zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (𝒜              r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (𝒜              m false)
        (𝒜              r false) [])
      have h3 := run3 s0 (𝒜              m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (𝒜              m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [𝒾                  , add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← 𝒩                , uEnc_add, 𝓼          , one_mul]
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
            time := 2 * 𝒢            ^ 2 + 6 * 𝒢            + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change 𝒥        id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : 𝒥        (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (𝒜              (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change 𝒥        id (bitEncode (𝒜              (x.length * y.length) false)) = _
    rw [𝒷          , bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [𝒾                  , add_zero, 𝒴              ] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [𝒸                 , length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * 𝒢            ^ 2 + 6 * 𝒢            + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [𝒯                  , 𝒽                  , 𝓥                  ,
      𝒳                    , 𝒱                ]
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

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) := by
  have h := isPolyTime_comp (isPolyTime_swap (α := α) (β := β)) (isPolyTime_snd (α := β) (β := α))
  convert h using 1
  funext ⟨_, _⟩; rfl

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

theorem isPolyTime_not : IsPolyTime 𝓶        := by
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
      .branch 𝓇            
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch 𝓇            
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
    𝒞               (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    𝒞               (stackLists input buffer) 1 next = stackLists input next := by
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
    simp only [𝒦                , 𝒩                , 𝓀                    ]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [𝒦                , 𝒩                , 𝓀                    ]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [𝒦                , encode_append, encode_cons, 𝒩                ]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 𝒢            + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [𝒴              ] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (𝒥        id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (𝒥        id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [𝒷          , 𝒷          , init_eq, halt_eq]
    dsimp only [n]
    simpa only [𝔊                  , 𝒹                   , 𝒴              ] using path
  · change n ≤ (𝒢            + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [𝒸                 , 𝒵                  ] at hn
    simp [encode_length]
    omega


end PnpBitLists


/- A linear-time parser for a triple-framed bit-list field and its raw suffix. -/

namespace PnpFrames

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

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
      .branch 𝓇            
        (.pop 0 (fun _ v => v) <|
          .pop 0 (fun old _ => old) <|
          .branch (· == some true)
            (.pop 0 (fun _ v => v) <|
              .branch 𝓇            
                (.pop 0 (fun _ v => v) <|
                  .pop 0 (fun old _ => old) <|
                  .pop 0 (fun old _ => old) <|
                  skipTwo (.push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0)))
                separator)
            separator)
        separator
  else
    .pop 1 (fun _ v => v) <|
      .branch 𝓇            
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
    𝒞               (stateLists input buffer) 0 next = stateLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_one (input buffer next : List Bool) :
    𝒞               (stateLists input buffer) 1 next = stateLists input next := by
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
    simp only [splitField, 𝒦                , 𝒩                , 𝓀                    ]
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
    simp only [𝒦                , 𝒩                , 𝓀                    ]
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
            time := 𝒢            + 2, outputsFun := fun raw => ?_ }⟩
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
    change (flip bind fieldMachine.step)^[n] (some (initList fieldMachine (𝒥        id (bitEncode raw)))) =
      some (haltList fieldMachine (𝒥        id (delimit (bitEncode (splitField raw).1) ++ bitEncode (splitField raw).2)))
    rw [𝒷          , 𝒷          , init_eq, halt_eq]
    dsimp only [n]
    simpa only [𝒴              , 𝒹                   ] using path
  · change n ≤ (𝒢            + 2 : Polynomial ℕ).eval (bitEncode raw).length
    simp only [𝒴              , 𝒵                  ] at hn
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
      .branch 𝓇            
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
    rw [𝒬               , iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, 𝒦                , 𝓱                  , 𝓪                     ,
      bitEncode_append, 𝒩                ]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 𝒢            + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (𝒥        id (bitEncode input))
    (some (𝒥        id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [𝒷          ]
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
    simpa only [𝒴              ] using blockRun expand input [] none
  · change input.length + 1 ≤ (𝒢            + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [𝒯                  , 𝒱                , 𝓃                  ]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [𝒬               , ih]
        omega
    rw [hSize]
    omega

/-- Reversing an ordinary bit list is polynomial-time under the canonical encoding. -/
theorem isPolyTime_reverse : IsPolyTime (𝔍            : List Bool → List Bool) := by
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
      rw [𝒦                , 𝓱                  , 𝓪                     , ih]
      simp only [block, if_true, 𝒦                , 𝒩                , 𝓀                    ]
      rfl
  simpa only [h] using isPolyTime_block true


end WitnessMachinePrimitives


/- Binary addressing in the lexicographic truth-table stream. -/

namespace StreamingAddresses

def index (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2*j + cond b 1 0) 0

theorem fold_index (addr : List Bool) (a : ℕ) :
    addr.foldl (fun j b => 2*j + cond b 1 0) a = 2^addr.length * a + index addr := by
  induction addr generalizing a with
  | nil => simp [index]
  | cons b addr ih =>
    simp only [𝓋              , 𝒬               , index, 𝓬           , 𝓫           ]
    rw [ih, ih, pow_succ]
    ring

theorem index_cons (b : Bool) (addr : List Bool) :
    index (b::addr) = 2^addr.length * cond b 1 0 + index addr := by
  simpa only [index, 𝓋              , 𝓬           , 𝓫           ] using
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
    exact ⟨[], ⟨rfl, rfl⟩, fun _ h => 𝔐.mp                       h.1⟩
  | succ n ih =>
    let bound := 2^n
    have htop : i < bound + bound := by simpa [bound, pow_succ, Nat.mul_two] using hi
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
      apply congrArg (𝔓         b)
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


namespace CounterMachine

open ComplexityTheory BitstringEncoding Turing Computability StateTransition Function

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
theorem isPolyTime_tail : IsPolyTime (𝓾         : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (𝒥        id (bitEncode input))
    (some (𝒥        id (bitEncode input.tail))) _
  simp only [𝒷          , 𝓃                  ]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩



def firstBit (d : Bool) : List Bool → Bool
  | [] => d
  | b :: _ => b

open OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_firstBit (d : Bool) : IsPolyTime (firstBit d) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Bool => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop false (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop false (fun _ o => o) <|
            .push true (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push true (fun _ => d) <| .load (fun _ => none) .halt)
    else
      .pop false (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Bool
      k₀ := false
      k₁ := true
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Bool → List Bool := fun k => if k then s1 else s0
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have cfg_ext {a b : N.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
      (hs : ∀ k, a.stk k = b.stk k) : a = b := by
    cases a; cases b; cases hl; cases hv; congr 1; exact funext hs
  have step0_nil : N.step (cfg (some 0) [] []) = some (cfg none [] [d]) := by
    apply congrArg some; apply cfg_ext; rfl; rfl; intro k; cases k <;> rfl
  have step0_cons (b : Bool) (rest : List Bool) :
      N.step (cfg (some 0) (true :: b :: rest) []) = some (cfg (some 1) rest [b]) := by
    apply congrArg some; apply cfg_ext; rfl; rfl; intro k; cases k <;> rfl
  have step1_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1) = some (cfg (some 1) rest s1) := by
    apply congrArg some; apply cfg_ext; rfl; rfl; intro k; cases k <;> rfl
  have step1_nil (s1 : List Bool) :
      N.step (cfg (some 1) [] s1) = some (cfg none [] s1) := by
    apply congrArg some; apply cfg_ext; rfl; rfl; intro k; cases k <;> rfl
  have run1 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) t s1)) =
        some (cfg none [] s1) := by
    induction t with
    | nil => exact rIn_single (step1_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step1_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; congr 1; funext k; cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none [] l := rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun xs => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := List Bool)).encode xs) =
      bitEncode xs := by
    change List.map id (bitEncode xs) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := Bool)).encode (firstBit d xs)) =
      [firstBit d xs] := by
    change List.map id [firstBit d xs] = _; simp
  rw [hin, hout]
  cases xs with
  | nil =>
    have hb : 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool)).encode ([] : List Bool)).length := by simp
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono (rIn_single step0_nil) hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | cons b rest =>
    have hrun := rIn_trans (rIn_single (step0_cons b (false :: bitEncode rest)))
      (run1 (false :: bitEncode rest) [b])
    have hb : 1 + ((false :: bitEncode rest).length + 1) ≤
        (Polynomial.X + 1 : Polynomial ℕ).eval
          ((toEncoding (α := List Bool)).encode (b :: rest)).length := by
      change 1 + ((false :: bitEncode rest).length + 1) ≤
        (Polynomial.X + 1 : Polynomial ℕ).eval (true :: b :: false :: bitEncode rest).length
      simp; omega
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end CounterMachine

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
  simp only [𝒩                , 𝓀                    ]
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
    simp only [𝒬               , ih]
    omega

theorem encode_length (a b c : List Bool) :
    (encode (a,b,c)).length = 3*a.length + 3*b.length + 3*c.length + 2 := by
  simp only [encode, 𝒸                 , 𝒬               , 𝓉              , bitEncode_length]
  omega

theorem isPolyTime_bitEncode : IsPolyTime (bitEncode : List Bool → List Bool) := by
  simpa only [𝒹                   , 𝔄                  ] using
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
  simpa only [encode, 𝒩                ] using h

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



theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p; rcases p with ⟨a, b⟩; cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem isPolyTime_nonempty : IsPolyTime (fun l : List Bool => !l.isEmpty) := by
  have h := isPolyTime_comp' time_bool_eq
    (isPolyTime_pair (CounterMachine.isPolyTime_firstBit false)
      (CounterMachine.isPolyTime_firstBit true))
  convert h using 1
  funext l; cases l with | nil => rfl | cons b _ => cases b <;> rfl

end StreamingPayload

namespace StreamingDescriptions

variable {Code : Type}

def fits (read : Code → ℕ → Bool) (xs : List Bool) (c : Code) : Prop :=
  ∀ i, i < xs.length → xs[i]? = some (read c i)

private theorem fits_snoc (read : Code → ℕ → Bool) (xs : List Bool) (b : Bool) (c : Code) :
    fits read (xs ++ [b]) c ↔ fits read xs c ∧ read c xs.length = b := by
  unfold fits
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← 𝓧                         hi (l₂ := [b])]
      exact h i (by simp; omega)
    · have hlast := h xs.length (by simp)
      simpa [𝓣                          (le_refl xs.length)] using hlast.symm
  · rintro ⟨hp, hb⟩ i hi
    by_cases hi' : i < xs.length
    · rw [𝓧                         hi']
      exact hp i hi'
    · have he : i = xs.length := by simpa using (show i = xs.length by simp at hi; omega)
      subst i
      rw [𝓣                          (by rfl)]
      simp [hb]

/-- Extension uses only a description of the old prefix, its length, and the next bit.
    A code is admissible when it fits the given description budget. -/
theorem streaming_correct
    (read : Code → ℕ → Bool) (admissible : Code → Prop)
    (start : Code) (hstart : admissible start)
    (extend : Code → ℕ → Bool → Option Code)
    (limit : ℕ)
    (correct : ∀ c k b, k < limit →
      (∀ d, extend c k b = some d →
        admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) ∧
      ((∃ d, admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) →
        (extend c k b).isSome)) :
    let run := fun xs : List Bool =>
      xs.foldl (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
        (0, some start)
    ∀ xs : List Bool, xs.length ≤ limit →
      (run xs).1 = xs.length ∧
      (∀ c, (run xs).2 = some c → admissible c ∧ fits read xs c) ∧
      ((∃ c, admissible c ∧ fits read xs c) ↔ (run xs).2.isSome) := by
  dsimp
  intro xs
  induction xs using 𝓴                 with
  | nil => simp [fits, hstart, show ∃ c, admissible c from ⟨start, hstart⟩]
  | append_singleton xs b ih =>
    intro bound
    have inside : xs.length < limit := by simp only [𝒸                 , 𝓮                    ] at bound; omega
    rw [𝓍                ]
    simp only [𝓋              , 𝓷             , 𝒸                 , 𝓮                    ]
    let state := xs.foldl
      (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
      (0, some start)
    have passed := ih inside.le
    change state.1 = xs.length ∧ _ at passed
    obtain ⟨hlen, hsound, hcomplete⟩ := passed
    change state.1 + 1 = xs.length + 1 ∧ _ ∧ _
    rw [hlen]
    refine ⟨rfl, ?_, ?_⟩
    · intro d hd
      obtain ⟨c, hc, hcd⟩ := 𝓦.mp                       hd
      obtain ⟨_, hfit⟩ := hsound c hc
      obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
      refine ⟨ha, (fits_snoc read xs b d).mpr ⟨fun i hi => ?_,hb⟩⟩
      rw [hold i hi]
      exact hfit i hi
    · constructor
      · rintro ⟨d, ha, hd⟩
        obtain ⟨hp, hb⟩ := (fits_snoc read xs b d).mp hd
        have hs := hcomplete.mp ⟨d, ha, hp⟩
        obtain ⟨c, hc⟩ := 𝓢.mp                        hs
        have hfit := (hsound c hc).2
        have he : ∀ i < xs.length, read d i = read c i :=
          fun i hi => 𝓅               ((hp i hi).symm.trans (hfit i hi))
        have hn := (correct c xs.length b inside).2 ⟨d, ha, he, hb⟩
        simpa [hc] using hn
      · intro h
        obtain ⟨d, hd⟩ := 𝓢.mp                        h
        obtain ⟨c, hc, hcd⟩ := 𝓦.mp                       hd
        obtain ⟨_, hfit⟩ := hsound c hc
        obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
        refine ⟨d,ha,(fits_snoc read xs b d).mpr ⟨fun i hi => ?_, hb⟩⟩
        rw [hold i hi]
        exact hfit i hi


end StreamingDescriptions


namespace StreamingQueries

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open StreamingPayload StreamingAddresses CounterMachine WitnessMachinePrimitives

structure Program (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  run : α → β
  time : IsPolyTime run

namespace Program

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def map (g : Program β γ) (f : Program α β) : Program α γ :=
  ⟨fun a => g.run (f.run a), isPolyTime_comp' g.time f.time⟩

def zip (f : Program α β) (g : Program α γ) : Program α (β × γ) :=
  ⟨fun a => (f.run a, g.run a), isPolyTime_pair f.time g.time⟩

def select (test : Program α Bool) (yes no : Program α β) : Program α β :=
  ⟨fun a => if test.run a then yes.run a else no.run a,
    isPolyTime_ite test.time yes.time no.time⟩

def first : Program (α × β) α := ⟨Prod.fst, isPolyTime_fst⟩
def second : Program (α × β) β := ⟨Prod.snd, isPolyTime_snd⟩
def identity : Program α α := ⟨id, isPolyTime_id⟩
def constant (c : β) : Program α β := ⟨fun _ => c, isPolyTime_const c⟩

def both (f g : Program α Bool) : Program α Bool :=
  map ⟨fun p : Bool × Bool => p.1 && p.2, time_and⟩ (zip f g)

def negate (f : Program α Bool) : Program α Bool :=
  map ⟨Bool.not, time_not⟩ f

end Program

abbrev Input := List Bool × List Bool

def boolEq : Program (Bool × Bool) Bool := ⟨fun p => p.1 == p.2, time_bool_eq⟩
def encodeP : Program Payload (List Bool) := ⟨encode, isPolyTime_encode⟩
def decodeP : Program (List Bool) Payload := ⟨decode, isPolyTime_decode⟩
def nonempty : Program (List Bool) Bool := ⟨fun l => !l.isEmpty, isPolyTime_nonempty⟩
def tailP : Program (List Bool) (List Bool) := ⟨List.tail, isPolyTime_tail⟩
def consP : Program (Bool × List Bool) (List Bool) := ⟨fun p => p.1 :: p.2, isPolyTime_cons⟩
def revP : Program (List Bool) (List Bool) := ⟨List.reverse, isPolyTime_reverse⟩
def head0P : Program (List Bool) Bool := ⟨firstBit false, isPolyTime_firstBit false⟩
def uMulP : Program (List Bool × List Bool) (List Bool) :=
  ⟨fun p => List.replicate (p.1.length * p.2.length) false, isPolyTime_unaryMul⟩

def sqP : Program (List Bool) (List Bool) := uMulP.map (Program.identity.zip Program.identity)
def pad1P : Program (List Bool) (List Bool) := consP.map ((Program.constant false).zip Program.identity)
def reserve : Program (List Bool) (List Bool) := sqP.map (sqP.map pad1P)
def budget (u : List Bool) : List Bool := reserve.run u

theorem budget_length (u : List Bool) : (budget u).length = (u.length + 1) ^ 4 := by
  change (List.replicate ((List.replicate ((false :: u).length * (false :: u).length) false).length *
    (List.replicate ((false :: u).length * (false :: u).length) false).length) false).length = _
  simp only [List.length_replicate, List.length_cons]
  ring

abbrev IncState := List Bool × (Bool × List Bool)

def incStepP : Program IncState IncState :=
  let rem : Program IncState (List Bool) := Program.first
  let carry : Program IncState Bool := Program.first.map Program.second
  let acc : Program IncState (List Bool) := Program.second.map Program.second
  let b := head0P.map rem
  let carry' := carry.both b
  let bit' := (boolEq.map (carry.zip b)).negate
  let next := (tailP.map rem).zip (carry'.zip (consP.map (bit'.zip acc)))
  Program.select (nonempty.map rem) next Program.identity

private theorem incStep_size (s : IncState) :
    (bitEncode (incStepP.run s)).length ≤ (bitEncode s).length + 0 := by
  rcases s with ⟨rem, carry, acc⟩
  cases rem with
  | nil =>
    change (bitEncode (([], (carry, acc)) : IncState)).length ≤ _
    omega
  | cons b rs =>
    have hlen (x : List Bool) (c : Bool) (y : List Bool) :
        (bitEncode ((x, (c, y)) : IncState)).length = 6 * x.length + 3 * y.length + 4 := by
      change (delimit (bitEncode x) ++ (delimit (bitEncode c) ++ bitEncode y)).length = _
      have one : (bitEncode c).length = 1 := rfl
      simp only [List.length_append, length_delimit, bitEncode_length, one]
      omega
    change (bitEncode ((rs, (carry && b, (!(carry == b)) :: acc)) : IncState)).length ≤
      (bitEncode ((b :: rs, (carry, acc)) : IncState)).length + 0
    rw [hlen, hlen]
    simp only [List.length_cons]
    omega

def incLoopP : Program (IncState × List Bool) IncState :=
  ⟨fun p => incStepP.run^[p.2.length] p.1,
    isPolyTime_iterate incStepP.run incStepP.time 0 incStep_size⟩

def increment : Program (List Bool) (List Bool) :=
  let initSt : Program (List Bool) IncState :=
    revP.zip ((Program.constant true).zip (Program.constant []))
  let res := Program.second.map (incLoopP.map (initSt.zip revP))
  let carry := Program.first.map res
  let out := Program.second.map res
  Program.select carry (consP.map ((Program.constant true).zip out)) out

def nextAddr (w : List Bool) : List Bool := increment.run w

private def incRev : List Bool → Bool → List Bool → Bool × List Bool
  | [], c, acc => (c, acc)
  | b :: rs, c, acc => incRev rs (c && b) ((!(c == b)) :: acc)

private theorem incStep_iter (r : List Bool) (c : Bool) (acc : List Bool) :
    incStepP.run^[r.length] (r, (c, acc)) = ([], incRev r c acc) := by
  induction r generalizing c acc with
  | nil => rfl
  | cons b rs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih (c && b) ((!(c == b)) :: acc)

private theorem incRev_len (r : List Bool) (c : Bool) (acc : List Bool) :
    (incRev r c acc).2.length = r.length + acc.length := by
  induction r generalizing c acc with
  | nil => simp [incRev]
  | cons b rs ih =>
    simp only [incRev, ih, List.length_cons]
    omega

private theorem index_append (u v : List Bool) :
    index (u ++ v) = 2 ^ v.length * index u + index v := by
  unfold index
  rw [List.foldl_append]
  exact fold_index v (u.foldl (fun j b => 2 * j + cond b 1 0) 0)

private theorem incRev_val (r : List Bool) (c : Bool) (acc : List Bool) :
    2 ^ (r.length + acc.length) * cond (incRev r c acc).1 1 0 + index (incRev r c acc).2 =
      index (r.reverse ++ acc) + 2 ^ acc.length * cond c 1 0 := by
  induction r generalizing c acc with
  | nil => simp [incRev, Nat.add_comm]
  | cons b rs ih =>
    simp only [incRev, List.length_cons]
    have h1 : rs.length + 1 + acc.length = rs.length + ((!(c == b)) :: acc).length := by
      simp only [List.length_cons]; omega
    rw [h1, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [index_append rs.reverse ((!(c == b)) :: acc), index_append rs.reverse (b :: acc)]
    simp only [List.length_cons, index_cons, pow_succ]
    cases c <;> cases b <;> simp <;> ring

theorem nextAddr_spec (w : List Bool) :
    (nextAddr w).length ≤ w.length + 1 ∧
      (index w + 1 < 2 ^ w.length →
        (nextAddr w).length = w.length ∧ index (nextAddr w) = index w + 1) := by
  have heq : nextAddr w =
      let p := incRev w.reverse true []
      if p.1 then true :: p.2 else p.2 := by
    change (let p := (incStepP.run^[w.reverse.length] (w.reverse, (true, []))).2
      if p.1 then true :: p.2 else p.2) = _
    rw [incStep_iter]
  rw [heq]
  dsimp only
  have hlen := incRev_len w.reverse true []
  simp only [List.length_reverse, List.length_nil, Nat.add_zero] at hlen
  have hval := incRev_val w.reverse true []
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse,
    List.append_nil, pow_zero, Bool.cond_true, Nat.mul_one] at hval
  constructor
  · cases (incRev w.reverse true []).1 <;> simp [hlen]
  · intro hlt
    cases hc : (incRev w.reverse true []).1 with
    | false =>
      rw [hc] at hval
      simp only [Bool.cond_false, Nat.mul_zero, Nat.zero_add] at hval ⊢
      exact ⟨hlen, hval⟩
    | true =>
      rw [hc] at hval
      simp only [Bool.cond_true, Nat.mul_one] at hval
      omega

abbrev LtState := List Bool × (List Bool × (Bool × Bool))

def nextFlags : Program LtState (Bool × Bool) :=
  let remA : Program LtState (List Bool) := Program.first
  let remW : Program LtState (List Bool) := Program.first.map Program.second
  let flags : Program LtState (Bool × Bool) := Program.second.map Program.second
  let ok := Program.first.map flags
  let lt := Program.second.map flags
  let b := head0P.map remA
  let c := head0P.map remW
  let dead : Program LtState (Bool × Bool) := Program.constant (false, false)
  let win : Program LtState (Bool × Bool) := Program.constant (true, true)
  let tie : Program LtState (Bool × Bool) := Program.constant (true, false)
  Program.select ((nonempty.map remA).both (nonempty.map remW))
    (Program.select ok
      (Program.select lt win
        (Program.select (boolEq.map (b.zip c)) tie
          (Program.select c win dead)))
      dead)
    dead

def ltStepP : Program LtState LtState :=
  let remA : Program LtState (List Bool) := Program.first
  let remW : Program LtState (List Bool) := Program.first.map Program.second
  (tailP.map remA).zip ((tailP.map remW).zip nextFlags)

private theorem ltStep_size (s : LtState) :
    (bitEncode (ltStepP.run s)).length ≤ (bitEncode s).length + 0 := by
  rcases s with ⟨a, w, f1, f2⟩
  have hlen (x y : List Bool) (p : Bool × Bool) :
      (bitEncode ((x, (y, p)) : LtState)).length = 6 * x.length + 6 * y.length + 6 := by
    rcases p with ⟨g1, g2⟩
    change (delimit (bitEncode x) ++
      (delimit (bitEncode y) ++ (delimit (bitEncode g1) ++ bitEncode g2))).length = _
    have o1 : (bitEncode g1).length = 1 := rfl
    have o2 : (bitEncode g2).length = 1 := rfl
    simp only [List.length_append, length_delimit, bitEncode_length, o1, o2]
    omega
  change (bitEncode ((a.tail, (w.tail, nextFlags.run (a, (w, (f1, f2))))) : LtState)).length ≤
    (bitEncode ((a, (w, (f1, f2))) : LtState)).length + 0
  rw [hlen, hlen]
  have ha : a.tail.length ≤ a.length := by cases a <;> simp
  have hw : w.tail.length ≤ w.length := by cases w <;> simp
  omega

def ltLoopP : Program (LtState × List Bool) LtState :=
  ⟨fun p => ltStepP.run^[p.2.length] p.1,
    isPolyTime_iterate ltStepP.run ltStepP.time 0 ltStep_size⟩

def addrLtP : Program (List Bool × List Bool) Bool :=
  let a := Program.first
  let w := Program.second
  let initSt : Program (List Bool × List Bool) LtState :=
    a.zip (w.zip (Program.constant (true, false)))
  let res := ltLoopP.map (initSt.zip w)
  let remA := Program.first.map res
  let flags := Program.second.map (Program.second.map res)
  ((nonempty.map remA).negate).both (Program.second.map flags)

def addrLt (p : List Bool × List Bool) : Bool := addrLtP.run p

private def ltFinish (s : LtState) : Bool :=
  !(!s.1.isEmpty) && s.2.2.2

private theorem ltLoop_dead (a w : List Bool) :
    ltFinish (ltStepP.run^[w.length] (a, (w, (false, false)))) = false := by
  induction w generalizing a with
  | nil => simp [ltFinish]
  | cons c ws ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : ltStepP.run (a, (c :: ws, (false, false))) = (a.tail, (ws, (false, false))) := by
      cases a <;> rfl
    rw [hstep]
    exact ih a.tail

private theorem ltLoop_win (a w : List Bool) :
    ltFinish (ltStepP.run^[w.length] (a, (w, (true, true)))) = true ↔ a.length = w.length := by
  induction w generalizing a with
  | nil =>
    cases a <;> simp [ltFinish]
  | cons c ws ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases a with
    | nil =>
      have hstep : ltStepP.run ([], (c :: ws, (true, true))) = ([], (ws, (false, false))) := rfl
      rw [hstep, ltLoop_dead]
      simp
    | cons b as =>
      have hstep : ltStepP.run (b :: as, (c :: ws, (true, true))) = (as, (ws, (true, true))) := rfl
      rw [hstep, ih]
      simp

theorem addrLt_spec (a w : List Bool) :
    addrLt (a, w) = true ↔ a.length = w.length ∧ index a < index w := by
  change ltFinish (ltStepP.run^[w.length] (a, (w, (true, false)))) = true ↔ _
  induction w generalizing a with
  | nil =>
    simp [ltFinish, index]
  | cons c ws ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases a with
    | nil =>
      have hstep : ltStepP.run ([], (c :: ws, (true, false))) = ([], (ws, (false, false))) := rfl
      rw [hstep, ltLoop_dead]
      simp
    | cons b as =>
      cases b <;> cases c
      · have hstep : ltStepP.run (false :: as, (false :: ws, (true, false))) =
            (as, (ws, (true, false))) := rfl
        rw [hstep, ih]
        simp [index_cons]
      · have hstep : ltStepP.run (false :: as, (true :: ws, (true, false))) =
            (as, (ws, (true, true))) := rfl
        rw [hstep, ltLoop_win]
        constructor
        · intro hlen
          refine ⟨by simp [hlen], ?_⟩
          have hb := address_bound as
          rw [hlen] at hb
          simp only [index_cons, Bool.cond_false, Bool.cond_true, Nat.mul_zero, Nat.mul_one,
            Nat.zero_add]
          omega
        · intro h; simp at h; exact h.1
      · have hstep : ltStepP.run (true :: as, (false :: ws, (true, false))) =
            (as, (ws, (false, false))) := rfl
        rw [hstep, ltLoop_dead]
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hlen
        have heq : as.length = ws.length := by simpa using hlen
        have hb := address_bound ws
        simp only [index_cons, Bool.cond_true, Bool.cond_false, Nat.mul_one, Nat.mul_zero,
          Nat.zero_add, heq]
        omega
      · have hstep : ltStepP.run (true :: as, (true :: ws, (true, false))) =
            (as, (ws, (true, false))) := rfl
        rw [hstep, ih]
        constructor
        · rintro ⟨hlen, hlt⟩
          refine ⟨by simp [hlen], ?_⟩
          simp only [index_cons, Bool.cond_true, Nat.mul_one, hlen]
          omega
        · rintro ⟨hlen, hlt⟩
          have heq : as.length = ws.length := by simpa using hlen
          refine ⟨heq, ?_⟩
          simp only [index_cons, Bool.cond_true, Nat.mul_one, heq] at hlt
          omega

def tag : Program Bool (List Bool) :=
  Program.select Program.identity (Program.constant [true]) (Program.constant [])

def pack {α : Type} [BitstringEncoding α] (a b c : Program α (List Bool)) : Program α (List Bool) :=
  encodeP.map (a.zip (b.zip c))

def out1 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.first.map p

def out2 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.first.map (Program.second.map p)

def out3 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.second.map (Program.second.map p)

def fields : Program Input Payload := decodeP.map Program.first

def badQuery (u w c d : List Bool) : List Bool :=
  encode (u, w, encode (c, d, []))

def badTest (eval : Program Input Bool) : Program Input Bool :=
  let addr : Program Input (List Bool) := Program.second
  let codes := decodeP.map (out3 fields)
  let old := eval.map ((out1 codes).zip addr)
  let new := eval.map ((out2 codes).zip addr)
  let before := addrLtP.map (addr.zip (out2 fields))
  before.both ((boolEq.map (old.zip new)).negate)

set_option maxHeartbeats 800000 in
theorem badTest_query (eval : Program Input Bool) (u w c d a : List Bool) :
    (badTest eval).run (badQuery u w c d, a) = true ↔
      (a.length = w.length ∧ index a < index w) ∧ eval.run (c, a) ≠ eval.run (d, a) := by
  let q := badQuery u w c d
  change (addrLt (a, (decode q).2.1) &&
    !(eval.run ((decode (decode q).2.2).1, a) == eval.run ((decode (decode q).2.2).2.1, a))) = true ↔ _
  simp only [q, badQuery, decode_encode, Bool.and_eq_true, addrLt_spec, Bool.not_eq_true',
    beq_eq_false_iff_ne]

def mergeQuery (u w c : List Bool) (b : Bool) : List Bool :=
  encode (u, w, encode (c, if b then [true] else [], []))

def mergeTest (eval : Program Input Bool) (findBad : Program Input (List Bool)) : Program Input Bool :=
  let new : Program Input (List Bool) := Program.second
  let detail := decodeP.map (out3 fields)
  let input := pack (out1 fields) (out2 fields)
    (pack (out1 detail) new (Program.constant []))
  let reduced := findBad.map (input.zip (out1 fields))
  let oldAgrees := (nonempty.map reduced).negate
  let actual := eval.map (new.zip (out2 fields))
  let expected := nonempty.map (out2 detail)
  oldAgrees.both (boolEq.map (actual.zip expected))

set_option maxHeartbeats 800000 in
theorem mergeTest_query (eval : Program Input Bool) (findBad : Program Input (List Bool))
    (u w c d : List Bool) (b : Bool) :
    (mergeTest eval findBad).run (mergeQuery u w c b, d) = true ↔
      findBad.run (badQuery u w c d, u) = [] ∧ eval.run (d, w) = b := by
  let q := mergeQuery u w c b
  let detail := decode (decode q).2.2
  change ((!(!(findBad.run (encode ((decode q).1, (decode q).2.1, encode (detail.1, d, [])),
      (decode q).1)).isEmpty)) &&
    (eval.run (d, (decode q).2.1) == !detail.2.1.isEmpty)) = true ↔ _
  cases b <;> simp [q, detail, mergeQuery, badQuery, decode_encode]

end StreamingQueries


namespace StreamingCore

open StreamingAddresses StreamingDescriptions StreamingQueries
open BitstringEncoding

abbrev Evaluator := (List Bool × List Bool) → Bool

def addrOf (u : List Bool) (k : ℕ) : List Bool :=
  nextAddr^[k] u

theorem index_replicate_false (n : ℕ) : index (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, index_cons, ih]

theorem addrOf_spec (u : List Bool) (h0 : index u = 0) (k : ℕ) :
    (k < 2 ^ u.length → (addrOf u k).length = u.length ∧ index (addrOf u k) = k) ∧
      (k ≤ 2 ^ u.length → (addrOf u k).length ≤ u.length + 1) := by
  have hmain : ∀ m : ℕ, m < 2 ^ u.length →
      (addrOf u m).length = u.length ∧ index (addrOf u m) = m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlen, hidx⟩ := ih (Nat.lt_of_succ_lt hm)
      have hstep : addrOf u (m + 1) = nextAddr (addrOf u m) :=
        Function.iterate_succ_apply' nextAddr m u
      rw [hstep]
      have hlt : index (addrOf u m) + 1 < 2 ^ (addrOf u m).length := by
        rw [hlen, hidx]; exact hm
      obtain ⟨nl, ni⟩ := (nextAddr_spec (addrOf u m)).2 hlt
      exact ⟨nl.trans hlen, ni.trans (by rw [hidx])⟩
  refine ⟨hmain k, fun hle => ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (hmain k hlt).1.le.trans (Nat.le_succ _)
  · cases hk : 2 ^ u.length with
    | zero => exact absurd hk (Nat.pos_iff_ne_zero.mp (by positivity))
    | succ m =>
      have hm : m < 2 ^ u.length := by omega
      have hstep : addrOf u (m + 1) = nextAddr (addrOf u m) :=
        Function.iterate_succ_apply' nextAddr m u
      rw [hstep]
      have h1 := (nextAddr_spec (addrOf u m)).1
      rw [(hmain m hm).1] at h1
      exact h1

def word (u : List Bool) (counter : ℕ) (code : List Bool) : List Bool :=
  StreamingPayload.encode (u, addrOf u counter, code)

noncomputable def referenceAddress (n k : ℕ) : List Bool :=
  if hk : k < 2^n then Classical.choose (address_exists_unique n k hk) else []

theorem reference_spec (n k : ℕ) (inside : k < 2^n) :
    (referenceAddress n k).length = n ∧ index (referenceAddress n k) = k := by
  simp only [referenceAddress, dif_pos inside]
  exact (Classical.choose_spec (address_exists_unique n k inside)).1

theorem reference_unique (n : ℕ) (addr : List Bool) (length : addr.length = n) :
    referenceAddress n (index addr) = addr := by
  have inside : index addr < 2^n := length ▸ address_bound addr
  rw [referenceAddress, dif_pos inside]
  exact ((Classical.choose_spec (address_exists_unique n _ inside)).2 addr ⟨length,rfl⟩).symm

noncomputable def readAt (eval : Evaluator) (n : ℕ) (code : List Bool) (k : ℕ) : Bool :=
  eval (code, referenceAddress n k)

theorem readAt_address (eval : Evaluator) (n : ℕ) (code addr : List Bool)
    (length : addr.length = n) :
    readAt eval n code (index addr) = eval (code, addr) := by
  simp only [readAt, reference_unique n addr length]

def small (u code : List Bool) : Prop := code.length ≤ (u.length+1)^4

theorem word_bound (u code : List Bool) (h0 : index u = 0) (k : ℕ)
    (within : k ≤ 2^u.length) (fits : small u code) :
    (word u k code).length ≤ (u.length+1)^12+12 := by
  unfold word
  rw [StreamingPayload.encode_length]
  have count := (addrOf_spec u h0 k).2 within
  have accepted : code.length ≤ (u.length+1)^4 := fits
  let m := u.length+1
  change 3*u.length + 3*(addrOf u k).length + 3*code.length + 2 ≤ m^12+12
  change code.length ≤ m^4 at accepted
  by_cases zero : u.length = 0
  · have hm : m = 1 := by simp [m, zero]
    rw [hm] at accepted ⊢
    norm_num at accepted ⊢
    omega
  · have hm2 : 2 ≤ m := by dsimp [m]; omega
    have mp4 : m ≤ m^4 := Nat.le_pow (by decide : 0 < 4)
    have h13 : 13 ≤ m^8 := (by decide : 13 ≤ 2^8).trans (Nat.pow_le_pow_left hm2 8)
    have hpow : 13*m^4 ≤ m^12 := by
      rw [show 12 = 8+4 by decide, pow_add]
      exact Nat.mul_le_mul_right (m^4) h13
    have hm : m = u.length+1 := rfl
    omega

private def serialize (u : List Bool) (state : ℕ × Option (List Bool)) : List Bool :=
  state.2.elim [] (word u state.1)

private def typedStep (extend : List Bool → ℕ → Bool → Option (List Bool))
    (s : ℕ × Option (List Bool)) (bit : Bool) : ℕ × Option (List Bool) :=
  (s.1+1, s.2.bind (fun c => extend c s.1 bit))

theorem outputs_fit (eval : Evaluator) (u xs code : List Bool) (length : xs.length = 2^u.length) :
    fits (readAt eval u.length) xs code ↔
      ∀ addr : List Bool, addr.length = u.length →
        eval (code,addr) = (xs[index addr]?).getD false := by
  constructor
  · intro matched addr alen
    have hi : index addr < xs.length := by rw [length, ← alen]; exact address_bound addr
    rw [matched _ hi, readAt_address eval _ code addr alen]
    rfl
  · intro outputs i hi
    have hi' : i < 2^u.length := length ▸ hi
    let a := referenceAddress u.length i
    have address := reference_spec u.length i hi'
    have hi'' : index a = i := address.2
    have hv := outputs a address.1
    rw [hi''] at hv
    have defined : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    rw [defined, Option.getD_some] at hv
    change xs[i]? = some (eval (code,a))
    rw [defined, hv]

theorem certify_stream (eval : Evaluator)
    (init : List Bool → List Bool) (step : (List Bool × Bool) → List Bool)
    (result : List Bool → Bool)
    (extend : List Bool → List Bool → ℕ → Bool → Option (List Bool))
    (init_spec : ∀ u, init u = word u 0 [])
    (dead_step : ∀ bit, step ([],bit) = [])
    (live_step : ∀ u code k bit, step (word u k code,bit) =
      (extend u code k bit).elim [] (word u (k+1)))
    (dead_result : result [] = false)
    (live_result : ∀ u k c, result (word u k c) = true)
    (extend_spec : ∀ u, index u = 0 → ∀ c k bit, k < 2^u.length →
      (∀ d, extend u c k bit = some d →
        small u d ∧
        (∀ i < k, readAt eval u.length d i = readAt eval u.length c i) ∧
        readAt eval u.length d k = bit) ∧
      ((∃ d, small u d ∧
        (∀ i < k, readAt eval u.length d i = readAt eval u.length c i) ∧
        readAt eval u.length d k = bit) → (extend u c k bit).isSome)) :
    ∀ u : List Bool, index u = 0 → ∀ xs : List Bool, xs.length ≤ 2^u.length →
      (xs.foldl (fun s b => step (s,b)) (init u)).length ≤ (u.length+1)^12+12 ∧
      (xs.length = 2^u.length →
        (result (xs.foldl (fun s b => step (s,b)) (init u)) = true ↔
          ∃ c, small u c ∧ ∀ addr : List Bool, addr.length = u.length →
            eval (c,addr) = (xs[index addr]?).getD false)) := by
  intro u h0 xs length
  let model := fun xs : List Bool => xs.foldl (typedStep (extend u)) (0,some [])
  have representation : ∀ ys : List Bool,
      ys.foldl (fun s b => step (s,b)) (init u) = serialize u (model ys) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil => exact init_spec u
    | append_singleton ys b ih =>
      have hmodel : model (ys ++ [b]) = typedStep (extend u) (model ys) b := by
        simp [model, List.foldl_append]
      rw [hmodel, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih]
      generalize model ys = s
      rcases s with ⟨k, flag⟩
      cases flag with
      | none => simpa [serialize, typedStep] using dead_step b
      | some c => simpa [serialize, typedStep] using live_step u c k b
  have valid := streaming_correct (readAt eval u.length) (small u) []
    (by simp [small]) (extend u) (2^u.length) (extend_spec u h0) xs length
  change (model xs).1 = xs.length ∧ _ at valid
  obtain ⟨steps, sound, complete⟩ := valid
  change (∃ c, small u c ∧ fits (readAt eval u.length) xs c) ↔
    (model xs).2.isSome at complete
  rw [representation]
  constructor
  · cases flag : (model xs).2 with
    | none => simp [serialize, flag]
    | some c =>
      simp only [serialize, flag, Option.elim_some]
      exact word_bound u c h0 _ (steps.symm ▸ length) (sound c flag).1
  · intro full
    have live : result (serialize u (model xs)) = true ↔ (model xs).2.isSome := by
      cases flag : (model xs).2 with
      | none => simp [serialize, flag, dead_result]
      | some c => simp [serialize, flag, live_result]
    rw [live, ← complete]
    exact exists_congr (fun c => and_congr_right (fun _ => outputs_fit eval u xs c full))

end StreamingCore


namespace StreamingMachine

open ComplexityTheory BitstringEncoding
open StreamingAddresses StreamingCore StreamingPayload StreamingQueries

abbrev Searcher := Program Input (List Bool)

def Correct (test : Input → Bool) (find : Input → List Bool) : Prop :=
  ∀ x budget : List Bool,
    (find (x,budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ test (x,w) = true) ∧
    (find (x,budget) ≠ [] → ∃ w : List Bool, w.length ≤ budget.length ∧
      test (x,w) = true ∧ find (x,budget) = true :: w)

def nextQuery : Program (List Bool × Bool) Input :=
  let state : Program (List Bool × Bool) (List Bool) := Program.first
  let info := decodeP.map state
  let arity := out1 info
  let marker := tag.map (Program.second : Program (List Bool × Bool) Bool)
  let detail := pack (out3 info) marker (Program.constant [])
  (pack arity (out2 info) detail).zip (reserve.map arity)

private def nextCode (findCode : Searcher) : Program (List Bool × Bool) (List Bool) :=
  findCode.map nextQuery

def init : Program (List Bool) (List Bool) :=
  pack Program.identity Program.identity (Program.constant [])

def update (findCode : Searcher) : Program (List Bool × Bool) (List Bool) :=
  let state : Program (List Bool × Bool) (List Bool) := Program.first
  let info := decodeP.map state
  let candidate := nextCode findCode
  let saved := pack (out1 info) (increment.map (out2 info)) (tailP.map candidate)
  Program.select (nonempty.map state)
    (Program.select (nonempty.map candidate) saved (Program.constant [])) (Program.constant [])

def extend (findCode : Searcher)
    (u code : List Bool) (k : ℕ) (b : Bool) : Option (List Bool) :=
  let result := (nextCode findCode).run (word u k code, b)
  if result.isEmpty then none else some result.tail

private theorem word_nonempty (u c : List Bool) (k : ℕ) : (word u k c).isEmpty = false := by
  have positive : 0 < (word u k c).length := by
    unfold word
    rw [encode_length]
    omega
  cases hw : word u k c with
  | nil => simp [hw] at positive
  | cons _ _ => rfl

private theorem init_word (u : List Bool) : init.run u = word u 0 [] := rfl

private theorem update_dead (findCode : Searcher) (b : Bool) :
    (update findCode).run ([], b) = [] := rfl

set_option maxHeartbeats 900000 in
private theorem update_word (findCode : Searcher) (u code : List Bool) (k : ℕ) (b : Bool) :
    (update findCode).run (word u k code, b) =
      (extend findCode u code k b).elim [] (word u (k + 1)) := by
  let s := word u k code
  let found := (nextCode findCode).run (s, b)
  change (if !s.isEmpty then
    if !found.isEmpty then encode ((decode s).1, nextAddr (decode s).2.1, found.tail) else []
    else []) = (if found.isEmpty then none else some found.tail).elim [] (word u (k + 1))
  have hs : s.isEmpty = false := word_nonempty u code k
  have parse : decode s = (u, addrOf u k, code) := decode_encode _ _ _
  have hnext : nextAddr (addrOf u k) = addrOf u (k + 1) :=
    (Function.iterate_succ_apply' nextAddr k u).symm
  simp only [hs, Bool.not_false, if_true, parse, hnext]
  cases found <;> rfl

private theorem result_word (u : List Bool) (k : ℕ) (c : List Bool) :
    nonempty.run (word u k c) = true := by
  change (!(word u k c).isEmpty) = true
  simp only [word_nonempty, Bool.not_false]

set_option maxHeartbeats 900000 in
private theorem nextCode_word (findCode : Searcher) (u code : List Bool) (k : ℕ) (b : Bool) :
    (nextCode findCode).run (word u k code, b) =
      findCode.run (mergeQuery u (addrOf u k) code b, budget u) := by
  let s := word u k code
  change findCode.run (encode ((decode s).1, (decode s).2.1, encode ((decode s).2.2,
      if b then [true] else [], [])), budget (decode s).1) = _
  have parse : decode s = (u, addrOf u k, code) := decode_encode _ _ _
  rw [parse]
  rfl

private theorem extend_word (eval : Program Input Bool)
    (findBad findCode : Searcher)
    (hBad : Correct (badTest eval).run findBad.run)
    (hCode : Correct (mergeTest eval findBad).run findCode.run)
    (u : List Bool) (h0 : index u = 0) (c : List Bool) (k : ℕ) (bit : Bool)
    (range : k < 2^u.length) :
    let valid := fun d => small u d ∧
      (∀ i < k, readAt eval.run u.length d i = readAt eval.run u.length c i) ∧
      readAt eval.run u.length d k = bit
    (∀ d, extend findCode u c k bit = some d → valid d) ∧
      ((∃ d, valid d) → (extend findCode u c k bit).isSome) := by
  let a := addrOf u k
  obtain ⟨len, index_a⟩ := (addrOf_spec u h0 k).1 range
  let q := mergeQuery u a c bit
  let found := findCode.run (q, budget u)
  have test (d : List Bool) :
      (mergeTest eval findBad).run (q, d) = true ↔
        (∀ i < k, readAt eval.run u.length d i = readAt eval.run u.length c i) ∧
        readAt eval.run u.length d k = bit := by
    let bad := badQuery u a c d
    have failed : findBad.run (bad, u) = [] ↔ ¬ ∃ i < k,
        readAt eval.run u.length c i ≠ readAt eval.run u.length d i := by
      rw [(hBad bad u).1,
        earlier_disagreement_iff u.length k range.le
          (fun x => eval.run (c, x)) (fun x => eval.run (d, x))
          (readAt eval.run u.length c) (readAt eval.run u.length d)
          (readAt_address eval.run u.length c) (readAt_address eval.run u.length d)]
      apply not_congr
      constructor
      · rintro ⟨addr, _, hacc⟩
        obtain ⟨⟨halen, halt⟩, hne⟩ := (badTest_query eval u a c d addr).mp hacc
        exact ⟨addr, halen.trans len, index_a ▸ halt, hne⟩
      · rintro ⟨addr, halen, halt, hne⟩
        refine ⟨addr, halen.le, (badTest_query eval u a c d addr).mpr ?_⟩
        exact ⟨⟨halen.trans len.symm, index_a.symm ▸ halt⟩, hne⟩
    rw [mergeTest_query eval findBad u a c d bit, failed,
      ← readAt_address eval.run u.length d a len, index_a]
    simp only [not_exists, not_and, not_not]
    exact ⟨fun ⟨ag, hb⟩ => ⟨fun i hi => (ag i hi).symm, hb⟩,
      fun ⟨ag, hb⟩ => ⟨fun i hi => (ag i hi).symm, hb⟩⟩
  have eq : extend findCode u c k bit =
      if found.isEmpty then none else some found.tail := by
    unfold extend
    rw [nextCode_word]
  dsimp only
  constructor
  · intro d hd
    have nonzero : found ≠ [] := by
      intro empty
      rw [eq, empty] at hd
      simp at hd
    obtain ⟨w, size, accept, output⟩ := (hCode q (budget u)).2 nonzero
    have exactOut : found = true :: w := output
    rw [eq, exactOut] at hd
    have equal : w = d := Option.some.inj hd
    subst d
    rw [budget_length] at size
    exact ⟨size, (test w).mp accept⟩
  · rintro ⟨d, hd, good⟩
    have existsGood : ∃ w : List Bool, w.length ≤ (budget u).length ∧
        (mergeTest eval findBad).run (q, w) = true :=
      ⟨d, by simpa only [budget_length, small] using hd, (test d).2 good⟩
    have nonzero : found ≠ [] := fun zero => ((hCode q (budget u)).1.mp zero) existsGood
    obtain ⟨w, _, _, output⟩ := (hCode q (budget u)).2 nonzero
    rw [eq]
    have exactOut : found = true :: w := output
    rw [exactOut]
    rfl

theorem h2
    (search : ∀ test : Input → Bool, IsPolyTime test →
      ∃ f : Input → List Bool, IsPolyTime f ∧ Correct test f)
    (eval : Input → Bool) (evalTime : IsPolyTime eval) :
    ∃ (startProc : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime startProc ∧ IsPolyTime step ∧ IsPolyTime out ∧
      (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
        (initialBits.foldl (fun s b => step (s,b)) (startProc (List.replicate n false))).length ≤
          (n+1)^k+k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s,b)) (startProc (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n+1)^4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code,addr) = (table[index addr]?).getD false) := by
  let ev : Program Input Bool := ⟨eval, evalTime⟩
  obtain ⟨findB, tB, cB⟩ := search (badTest ev).run (badTest ev).time
  let b : Searcher := ⟨findB, tB⟩
  obtain ⟨findC, tC, cC⟩ := search (mergeTest ev b).run (mergeTest ev b).time
  let c : Searcher := ⟨findC, tC⟩
  let step := update c
  have correct := certify_stream eval init.run step.run nonempty.run (extend c)
    init_word (update_dead c) (update_word c) rfl result_word (extend_word ev b c cB cC)
  refine ⟨init.run, step.run, nonempty.run, 12, init.time, step.time, nonempty.time, ?_, ?_⟩
  · intro n bits h
    have h' : bits.length ≤ 2^(List.replicate n false).length := by simpa using h
    simpa only [List.length_replicate] using
      (correct (List.replicate n false) (index_replicate_false n) bits h').1
  · intro n table h
    have full : table.length = 2^(List.replicate n false).length := by simpa using h
    simpa only [small, List.length_replicate] using
      (correct (List.replicate n false) (index_replicate_false n) table full.le).2 full

end StreamingMachine

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2.H2 := by
  exact StreamingMachine.h2
