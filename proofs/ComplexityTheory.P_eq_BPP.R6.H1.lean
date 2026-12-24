import OMAReductions.R_ComplexityTheory_P_eq_BPP_R6
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of `OMA.R_ComplexityTheory_P_eq_BPP_R6.H1`

Andreev–Clementi–Rolim (1998) / Lautemann double-HSG derandomization proving
`ComplexityTheory.P = ComplexityTheory.BPP` from one-sided polynomial-time hitting set generators.
-/

namespace OMA.PolyTimeLib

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
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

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
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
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
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    let := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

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
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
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
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (Function.update S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (Function.update S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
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

lemma exec_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma exec_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : Function.Semiconj (Option.map (liftCfg2 M1 M2)) (flip bind M2.step)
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
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
    Option.getD_some]
  rw [show mkStk M1 M2 (Function.update S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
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
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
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
        some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : Function.update S1 M1.k₁ [] = S1 := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · exact Function.update_idem _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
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
    (⟨some M2.main, M2.initialState, Function.update (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    Function.update (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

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
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := List.map h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := List.map h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := List.map h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := List.map h2.outputAlphabet.invFun (ec (g (f a))) with hout2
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
    exact exec_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.map_map, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := exec_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (Option.map (liftCfg2 M1 M2)) hn2).trans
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
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_comp, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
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
    Function.update (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (Function.update S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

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


lemma exec_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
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
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgP]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgP]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_2, cfgP]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgP]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_2, pmrStk_update_inr, cfgP]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_2, liftCfgP]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_1]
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
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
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
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> (simp [pmrStk, pmrTM]; try rfl)
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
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
  let T : Polynomial ℕ := 3 * Polynomial.X + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact List.map_id _
  set sB : List (M.Γ M.k₀) := List.map H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    List.map H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : Function.update (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        Function.update (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, List.map_reverse]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, exec_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [Function.update_idem, Function.update_self] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = List.map H.outputAlphabet.invFun (delimit A ++ _)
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
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_reverse, List.length_nil]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (List.map H.outputAlphabet.invFun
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

lemma exec_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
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
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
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
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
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
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : Function.update S M.k₁ [] = S := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (Function.update S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact Function.update_idem _ _ _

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
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> (simp [pmrStk, itTM]; try rfl)
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> (simp [pmrStk, itTM]; try rfl)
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
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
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
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [Nat.mul_succ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, exec_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
      H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
      Polynomial.C (1 + c) * Polynomial.X + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
          H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
          Polynomial.C (1 + c) * Polynomial.X + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
            H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
            Polynomial.C (1 + c) * Polynomial.X + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing in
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
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have exec_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change List.map id target = target; simp
  have hb : s.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (exec_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing in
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
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have exec_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change List.map id (delimit s ++ t) = _
    simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change List.map id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (Polynomial.X : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (exec_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing in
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
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * Polynomial.X + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change List.map id a = a; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change List.map id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * Polynomial.X + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * Polynomial.X + 3 : Polynomial ℕ).eval a.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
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

open Turing in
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
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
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
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change List.map id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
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

open Turing in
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
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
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
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change List.map id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change List.map id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change List.map id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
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

open Turing in
theorem isPolyTime_natSucc : IsPolyTime Nat.succ := by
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
        Computability.encodeNat (Nat.succ n) := by
    unfold Computability.encodeNat
    have hsucc : ((Nat.succ n : ℕ) : Num) = Num.succ (n : Num) := by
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
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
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
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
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
          simp [isPolyTime_natSucc_incBits, List.reverse_cons, List.append_assoc]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (Nat.succ n)) = isPolyTime_natSucc_incBits s := by
    change List.map id (Computability.encodeNat (Nat.succ n)) = _
    rw [List.map_id, incBits_encodeNat]
  have hrun := run0 s []
  simp only [List.length_nil, List.reverse_nil, List.nil_append, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval s.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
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

open Turing in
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
  have exec_bits (s : List Bool) :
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
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (2 * n)) = isPolyTime_natDouble_bits s := by
    change List.map id (Computability.encodeNat (2 * n)) = _
    rw [List.map_id, encodeNat_double n]
  have hb : 1 ≤ (1 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono (exec_bits s) hb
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

open Turing in
theorem isPolyTime_unaryLen :
    IsPolyTime (fun x : List Bool => List.replicate x.length false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryLen_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryLen_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryLen_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryLen_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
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
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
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
        (some (cfg (some 0) (bitEncode x) (List.replicate k false))) =
        some (cfg (some 1) [] (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) [] _)) = _
      simpa using rIn_single (step0_nil (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (bitEncode (b :: xs)) (List.replicate k false)) =
          some (cfg (some 0) (bitEncode xs) (List.replicate (k + 1) false)) :=
        step0_cons true b false (bitEncode xs) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryLen_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step1_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 false (List.replicate k false)))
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
            time := Polynomial.X + 2
            outputsFun := fun x => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode x) = bitEncode x := by
    change List.map id (bitEncode x) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate x.length false)) =
      isPolyTime_unaryLen_uEnc x.length := by
    change List.map id (bitEncode (List.replicate x.length false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (x.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (bitEncode x) [])) =
        some (cfg none (isPolyTime_unaryLen_uEnc x.length) []) := by
    have h0 := run0 x 0
    have h1 := run1 [] x.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1
    exact rIn_trans h0 h1
  have hb : (x.length + 1) + (x.length + 1) ≤
      (Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := List Bool)).encode x).length := by
    change _ ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode x).length
    rw [bitEncode_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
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

open Turing in
theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length + p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryAdd_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryAdd_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryAdd_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryAdd_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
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
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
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
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false))) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _)) = _
      simpa using rIn_single (step0_false rest (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false)) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest) (List.replicate (k + 1) false)) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate k false))) =
        some (cfg (some 2) [] (List.replicate (y.length + k) false)) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _)) = _
      simpa using rIn_single (step1_nil (List.replicate k false))
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys)) (List.replicate k false)) =
          some (cfg (some 1) (bitEncode ys) (List.replicate (k + 1) false)) :=
        step1_cons true b false (bitEncode ys) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run2 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryAdd_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step2_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 false (List.replicate k false)))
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
            time := Polynomial.X + 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length + y.length) false)) =
      isPolyTime_unaryAdd_uEnc (x.length + y.length) := by
    change List.map id (bitEncode (List.replicate (x.length + y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) + (x.length + y.length + 1),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [])) =
        some (cfg none (isPolyTime_unaryAdd_uEnc (x.length + y.length)) []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length
    have h2 := run2 [] (x.length + y.length)
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    rw [Nat.add_comm y.length x.length] at h1
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) + (x.length + y.length + 1) ≤
      (Polynomial.X + 3 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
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

open Turing in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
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
      Function.update (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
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
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false) [] [])) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (List.replicate k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (List.replicate (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (List.replicate k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate m false) (List.replicate k false) [])) =
        some (cfg (some 2) [] (List.replicate m false) (List.replicate (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (List.replicate m false) (List.replicate k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (List.replicate m false) (List.replicate k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (List.replicate m false) (List.replicate (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (List.replicate m false) (List.replicate k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (List.replicate r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (List.replicate r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (List.replicate (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [List.replicate_zero, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      exact rIn_single (step3_nil s0 s1 (List.replicate t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (List.replicate r false)
            (List.replicate (t + 1) false)) :=
        step3_cons s0 s1 false (List.replicate r false) (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 2) s0 s1 (List.replicate (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [List.replicate_zero, zero_add]
      exact rIn_single (step4_nil s0 s1 (List.replicate r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (List.replicate r false)
            (List.replicate (t + 1) false)) =
          some (cfg (some 4) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) :=
        step4_cons s0 s1 (List.replicate r false) false (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate m false) (List.replicate r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [List.replicate_zero, zero_mul, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (List.replicate r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (List.replicate m false)
        (List.replicate r false) [])
      have h3 := run3 s0 (List.replicate m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (List.replicate m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [List.replicate_zero, add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← List.append_assoc, uEnc_add, Nat.add_mul, one_mul]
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
            time := 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change List.map id (bitEncode (List.replicate (x.length * y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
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

open Turing in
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
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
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
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [Nat.add_comm] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [Nat.add_comm] using h
  have exec_cmp (sa sb : List Bool) (acc : Bool) :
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
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change List.map id [decide (m < n)] = _
    rw [List.map_id, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := exec_cmp a b false
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) := by
  convert isPolyTime_comp (isPolyTime_swap (α := α) (β := β)) isPolyTime_snd; rfl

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
    IsPolyTime (fun x : List Bool => List.replicate (q.eval x.length) false) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    simpa using isPolyTime_comp' isPolyTime_unaryAdd (isPolyTime_pair hp hr)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    induction k with
    | zero => simpa using isPolyTime_const (α := List Bool) (List.replicate a false)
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

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_list_bool_cons' (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

lemma bitEncode_list_bool_length (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bitEncode_list_bool_cons']; simp [ih]; omega

theorem isPolyTime_listIsEmpty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
  let prog : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool Bool := fun q =>
    if q = false then
      .pop () (fun _ o => o.isSome)
        (.branch id (.goto fun _ => true)
          (.push () (fun _ => true) (.load (fun _ => false) .halt)))
    else
      .pop () (fun _ o => o.isSome)
        (.branch id (.goto fun _ => true)
          (.push () (fun _ => false) (.load (fun _ => false) .halt)))
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := prog }
  let cfg (l : Option Bool) (s : List Bool) : N.Cfg := ⟨l, false, fun _ => s⟩
  have step_drain_cons (b : Bool) (c : Bool) (xs : List Bool) :
      N.step ⟨some true, b, fun _ => c :: xs⟩ = some ⟨some true, true, fun _ => xs⟩ := by
    show some (TM2.stepAux (prog true) b (fun _ => c :: xs)) = _
    simp [prog, TM2.stepAux]; rfl
  have step_drain_nil (b : Bool) :
      N.step ⟨some true, b, fun _ => []⟩ = some (cfg none [false]) := by
    show some (TM2.stepAux (prog true) b (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have exec_drain (xs : List Bool) (b : Bool) :
      ∃ n ≤ xs.length + 1, (flip bind N.step)^[n] (some ⟨some true, b, fun _ => xs⟩) =
        some (cfg none [false]) := by
    induction xs generalizing b with
    | nil => exact rIn_single (step_drain_nil b)
    | cons c xs ih =>
      have h := rIn_trans (rIn_single (step_drain_cons b c xs)) (ih true)
      exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some false) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 1, outputsFun := fun l => ?_ }⟩
  change TM2OutputsInTime N (List.map (Equiv.refl Bool).invFun (bitEncode l))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty)))
    ((Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode l).length)
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode l) = bitEncode l := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty) = [l.isEmpty] :=
    List.map_id _
  rw [hin, hout]
  cases l with
  | nil =>
    have hs : N.step (cfg (some false) []) = some (cfg none [true]) := by
      show some (TM2.stepAux (prog false) false (fun _ => [])) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    have hb : 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode ([] : List Bool)).length := by
      simp
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono (rIn_single hs) hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | cons b xs =>
    have hs : N.step (cfg (some false) (bitEncode (b :: xs))) =
        some ⟨some true, true, fun _ => b :: false :: bitEncode xs⟩ := by
      rw [bitEncode_list_bool_cons']
      show some (TM2.stepAux (prog false) false (fun _ => true :: b :: false :: bitEncode xs)) = _
      simp [prog, TM2.stepAux]; rfl
    have hrun := rIn_trans (rIn_single hs) (exec_drain (b :: false :: bitEncode xs) true)
    have hb : 1 + ((b :: false :: bitEncode xs).length + 1) ≤
        (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode (b :: xs)).length := by
      rw [bitEncode_list_bool_cons']
      simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_listHeadD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let prog : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool (Bool × Bool) := fun q =>
    if q = false then
      .pop () (fun _ o => (o.isSome, false))
        (.branch Prod.fst
          (.pop () (fun _ o => (false, o.getD false)) (.goto fun _ => true))
          (.push () (fun _ => false) (.load (fun _ => (false, false)) .halt)))
    else
      .pop () (fun s o => (o.isSome, s.2))
        (.branch Prod.fst (.goto fun _ => true)
          (.push () Prod.snd (.load (fun _ => (false, false)) .halt)))
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Bool, main := false,
      σ := Bool × Bool, initialState := (false, false), m := prog }
  let cfg (l : Option Bool) (s : List Bool) : N.Cfg := ⟨l, (false, false), fun _ => s⟩
  have step_drain_cons (f b : Bool) (c : Bool) (xs : List Bool) :
      N.step ⟨some true, (f, b), fun _ => c :: xs⟩ = some ⟨some true, (true, b), fun _ => xs⟩ := by
    show some (TM2.stepAux (prog true) (f, b) (fun _ => c :: xs)) = _
    simp [prog, TM2.stepAux]; rfl
  have step_drain_nil (f b : Bool) :
      N.step ⟨some true, (f, b), fun _ => []⟩ = some (cfg none [b]) := by
    show some (TM2.stepAux (prog true) (f, b) (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have exec_drain (xs : List Bool) (f b : Bool) :
      ∃ n ≤ xs.length + 1, (flip bind N.step)^[n] (some ⟨some true, (f, b), fun _ => xs⟩) =
        some (cfg none [b]) := by
    induction xs generalizing f with
    | nil => exact rIn_single (step_drain_nil f b)
    | cons c xs ih =>
      have h := rIn_trans (rIn_single (step_drain_cons f b c xs)) (ih true)
      exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some false) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 1, outputsFun := fun l => ?_ }⟩
  change TM2OutputsInTime N (List.map (Equiv.refl Bool).invFun (bitEncode l))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false))))
    ((Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode l).length)
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode l) = bitEncode l := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false)) = [l.headD false] :=
    List.map_id _
  rw [hin, hout]
  cases l with
  | nil =>
    have hs : N.step (cfg (some false) []) = some (cfg none [false]) := by
      show some (TM2.stepAux (prog false) (false, false) (fun _ => [])) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    have hb : 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode ([] : List Bool)).length := by
      simp
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono (rIn_single hs) hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | cons b xs =>
    have hs : N.step (cfg (some false) (bitEncode (b :: xs))) =
        some ⟨some true, (false, b), fun _ => false :: bitEncode xs⟩ := by
      rw [bitEncode_list_bool_cons']
      show some (TM2.stepAux (prog false) (false, false)
        (fun _ => true :: b :: false :: bitEncode xs)) = _
      simp [prog, TM2.stepAux]; rfl
    have hrun := rIn_trans (rIn_single hs) (exec_drain (false :: bitEncode xs) false b)
    have hb : 1 + ((false :: bitEncode xs).length + 1) ≤
        (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode (b :: xs)).length := by
      rw [bitEncode_list_bool_cons']
      simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_listTail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (),
      m := fun _ => .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 1, outputsFun := fun l => ?_ }⟩
  change TM2OutputsInTime N (List.map (Equiv.refl Bool).invFun (bitEncode l))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode l.tail)))
    ((1 : Polynomial ℕ).eval (bitEncode l).length)
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode l) = bitEncode l := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode l.tail) = bitEncode l.tail :=
    List.map_id _
  rw [hin, hout]
  have hs : N.step (initList N (bitEncode l)) = some (haltList N (bitEncode l.tail)) := by
    cases l with
    | nil =>
      show some (TM2.stepAux (N.m ()) () (fun _ => [])) = _
      simp [N, TM2.stepAux, haltList]; rfl
    | cons b xs =>
      rw [bitEncode_list_bool_cons']
      show some (TM2.stepAux (N.m ()) () (fun _ => true :: b :: false :: bitEncode xs)) = _
      simp [N, TM2.stepAux, haltList]; rfl
  exact Classical.choice ⟨⟨⟨1, hs⟩, by simp⟩⟩

theorem isPolyTime_listCons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (), m := fun _ => .halt }
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 1, outputsFun := fun p => ?_ }⟩
  change TM2OutputsInTime N (List.map (Equiv.refl Bool).invFun ((toEncoding (α := Bool × List Bool)).encode p))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 :: p.2))))
    ((1 : Polynomial ℕ).eval ((toEncoding (α := Bool × List Bool)).encode p).length)
  have henc : (toEncoding (α := Bool × List Bool)).encode p = bitEncode (p.1 :: p.2) := by
    rcases p with ⟨b, xs⟩
    rfl
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := Bool × List Bool)).encode p) =
      bitEncode (p.1 :: p.2) := by
    rw [henc]; exact List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode (p.1 :: p.2)) = bitEncode (p.1 :: p.2) :=
    List.map_id _
  rw [hin, hout]
  have hs : N.step (initList N (bitEncode (p.1 :: p.2))) =
      some (haltList N (bitEncode (p.1 :: p.2))) := by
    show some (TM2.stepAux (N.m ()) () _) = _
    simp [N, TM2.stepAux, haltList]; rfl
  exact Classical.choice ⟨⟨⟨1, hs⟩, by simp⟩⟩

theorem isPolyTime_listReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  let prog : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) := fun _ =>
    .pop false (fun _ o => o)
      (.branch Option.isSome
        (.pop false (fun _ o => o)
          (.pop false (fun s _ => s)
            (.push true (fun _ => false)
              (.push true (fun s => s.getD false)
                (.push true (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => ())))))))
        (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none, m := prog }
  let mk (s0 s1 : List Bool) : Bool → List Bool
    | false => s0
    | true => s1
  have upd0 (s0 s0' s1 : List Bool) : Function.update (mk s0 s1) false s0' = mk s0' s1 := by
    funext k; cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) : Function.update (mk s0 s1) true s1' = mk s0 s1' := by
    funext k; cases k <;> rfl
  let cfg (l : Option Unit) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step_cons (b : Bool) (xs acc : List Bool) :
      N.step (cfg (some ()) (bitEncode (b :: xs)) (bitEncode acc)) =
        some (cfg (some ()) (bitEncode xs) (bitEncode (b :: acc))) := by
    rw [bitEncode_list_bool_cons', bitEncode_list_bool_cons']
    show some (TM2.stepAux (prog ()) none (mk (true :: b :: false :: bitEncode xs) (bitEncode acc))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step_nil (acc : List Bool) :
      N.step (cfg (some ()) [] acc) = some (cfg none [] acc) := by
    show some (TM2.stepAux (prog ()) none (mk [] acc)) = _
    simp [prog, TM2.stepAux, mk, cfg]; rfl
  have run (xs acc : List Bool) :
      ∃ n ≤ xs.length + 1, (flip bind N.step)^[n]
        (some (cfg (some ()) (bitEncode xs) (bitEncode acc))) =
        some (cfg none [] (bitEncode (xs.reverse ++ acc))) := by
    induction xs generalizing acc with
    | nil => exact rIn_single (step_nil (bitEncode acc))
    | cons b xs ih =>
      have h := rIn_trans (rIn_single (step_cons b xs acc)) (ih (b :: acc))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l [] := by
    simp only [initList, cfg]; congr 1; funext k; cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none [] l := by
    simp only [haltList, cfg]; congr 1; funext k; cases k <;> rfl
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 1, outputsFun := fun xs => ?_ }⟩
  change TM2OutputsInTime N (List.map (Equiv.refl Bool).invFun (bitEncode xs))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode xs.reverse)))
    ((Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode xs).length)
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode xs) = bitEncode xs := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode xs.reverse) = bitEncode xs.reverse :=
    List.map_id _
  rw [hin, hout]
  have hrun := run xs []
  simp only [List.append_nil, bitEncode_list_bool_nil] at hrun
  have hb : xs.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode xs).length := by
    rw [bitEncode_list_bool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)



section ExtraCombinators

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_boolNot : IsPolyTime Bool.not := by
  have h : (fun b : Bool => if b then false else true) = Bool.not := by
    funext b; cases b <;> rfl
  rw [← h]
  exact isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)

theorem isPolyTime_boolOr : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p => p.1 || p.2) := by
    funext p; cases p.1 <;> rfl
  rw [← h]
  exact isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd

theorem isPolyTime_boolAnd : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p => p.1 && p.2) := by
    funext p; cases p.1 <;> rfl
  rw [← h]
  exact isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)

theorem isPolyTime_boolXor : IsPolyTime (fun p : Bool × Bool => xor p.1 p.2) := by
  have h : (fun p : Bool × Bool => if p.1 then !(p.2) else p.2) = (fun p => xor p.1 p.2) := by
    funext p; cases p.1 <;> cases p.2 <;> rfl
  rw [← h]
  exact isPolyTime_ite isPolyTime_fst (isPolyTime_comp' isPolyTime_boolNot isPolyTime_snd) isPolyTime_snd

private lemma nat_succ_iterate_zero (k : ℕ) : Nat.succ^[k] 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]

theorem isPolyTime_listLength : IsPolyTime (List.length : List Bool → ℕ) := by
  have hiter := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 (fun n => by
    change (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1
    exact length_encodeNat_succ n)
  have h := isPolyTime_comp' hiter (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  convert h using 1
  funext x
  exact (nat_succ_iterate_zero x.length).symm

private lemma list_tail_iterate (k : ℕ) (l : List Bool) : List.tail^[k] l = l.drop k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih => cases l <;> simp [Function.iterate_succ_apply, ih]

theorem isPolyTime_dropList : IsPolyTime (fun p : List Bool × List Bool => p.1.drop p.2.length) := by
  have hiter := isPolyTime_iterate List.tail isPolyTime_listTail 0 (fun l => by
    cases l with
    | nil => simp
    | cons b xs =>
      rw [bitEncode_list_bool_cons']
      simp only [List.length_cons, List.tail_cons]
      omega)
  convert hiter using 1
  funext p
  exact (list_tail_iterate p.2.length p.1).symm

private def takeStep (st : List Bool × List Bool) : List Bool × List Bool :=
  (if st.2.isEmpty then st.1 else st.2.headD false :: st.1, st.2.tail)

private lemma takeStep_iterate (k : ℕ) (acc rem : List Bool) :
    (takeStep^[k] (acc, rem)).1 = (rem.take k).reverse ++ acc := by
  induction k generalizing acc rem with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil => simp [takeStep, ih]
    | cons b rs => simp [takeStep, ih, List.reverse_cons, List.append_assoc]

theorem isPolyTime_takeList : IsPolyTime (fun p : List Bool × List Bool => p.1.take p.2.length) := by
  have hstep : IsPolyTime takeStep :=
    isPolyTime_pair
      (isPolyTime_ite (isPolyTime_comp' isPolyTime_listIsEmpty isPolyTime_snd) isPolyTime_fst
        (isPolyTime_comp' isPolyTime_listCons
          (isPolyTime_pair (isPolyTime_comp' isPolyTime_listHeadD isPolyTime_snd) isPolyTime_fst)))
      (isPolyTime_comp' isPolyTime_listTail isPolyTime_snd)
  have hsz : ∀ st : List Bool × List Bool,
      (bitEncode (takeStep st)).length ≤ (bitEncode st).length + 3 := by
    rintro ⟨acc, rem⟩
    cases rem with
    | nil => simp [takeStep]
    | cons b rs =>
      change (delimit (bitEncode (b :: acc)) ++ bitEncode rs).length ≤
        (delimit (bitEncode acc) ++ bitEncode (b :: rs)).length + 3
      simp only [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_cons]
      omega
  have hiter := isPolyTime_iterate takeStep hstep 3 hsz
  have hall := isPolyTime_comp' isPolyTime_listReverse
    (isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' hiter (isPolyTime_pair (isPolyTime_pair (isPolyTime_const []) isPolyTime_fst) isPolyTime_snd)))
  convert hall using 1
  funext p
  simp [takeStep_iterate]

private def xorStep (st : List Bool × (List Bool × List Bool)) : List Bool × (List Bool × List Bool) :=
  (if st.2.1.isEmpty || st.2.2.isEmpty then st.1 else xor (st.2.1.headD false) (st.2.2.headD false) :: st.1,
    (st.2.1.tail, st.2.2.tail))

private lemma xorStep_iterate (a acc b : List Bool) :
    (xorStep^[a.length] (acc, (a, b))).1 = (List.zipWith Bool.xor a b).reverse ++ acc := by
  induction a generalizing acc b with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases b with
    | nil =>
      dsimp only [xorStep]
      simp [ih]
    | cons y ys =>
      dsimp only [xorStep]
      simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons]
      rw [ih (xor x y :: acc) ys]
      simp [List.reverse_cons, List.append_assoc]

theorem isPolyTime_xorBits :
    IsPolyTime (fun p : List Bool × List Bool => List.zipWith Bool.xor p.1 p.2) := by
  have hstep : IsPolyTime xorStep := by
    refine isPolyTime_pair ?_ ?_
    · refine isPolyTime_ite
        (isPolyTime_comp' isPolyTime_boolOr
          (isPolyTime_pair
            (isPolyTime_comp' isPolyTime_listIsEmpty (isPolyTime_comp' isPolyTime_fst isPolyTime_snd))
            (isPolyTime_comp' isPolyTime_listIsEmpty (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))))
        isPolyTime_fst ?_
      exact isPolyTime_comp' isPolyTime_listCons
        (isPolyTime_pair
          (isPolyTime_comp' isPolyTime_boolXor
            (isPolyTime_pair
              (isPolyTime_comp' isPolyTime_listHeadD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd))
              (isPolyTime_comp' isPolyTime_listHeadD (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))))
          isPolyTime_fst)
    · exact isPolyTime_pair
        (isPolyTime_comp' isPolyTime_listTail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd))
        (isPolyTime_comp' isPolyTime_listTail (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hsz : ∀ st : List Bool × (List Bool × List Bool),
      (bitEncode (xorStep st)).length ≤ (bitEncode st).length + 0 := by
    rintro ⟨acc, a, b⟩
    cases a with
    | nil =>
      cases b with
      | nil => simp [xorStep]
      | cons y ys =>
        change (delimit (bitEncode acc) ++ (delimit (bitEncode ([] : List Bool)) ++ bitEncode ys)).length ≤
          (delimit (bitEncode acc) ++ (delimit (bitEncode ([] : List Bool)) ++ bitEncode (y :: ys))).length + 0
        simp only [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_cons]
        omega
    | cons x xs =>
      cases b with
      | nil =>
        change (delimit (bitEncode acc) ++ (delimit (bitEncode xs) ++ bitEncode ([] : List Bool))).length ≤
          (delimit (bitEncode acc) ++ (delimit (bitEncode (x :: xs)) ++ bitEncode ([] : List Bool))).length + 0
        simp only [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_cons]
        omega
      | cons y ys =>
        change (delimit (bitEncode (xor x y :: acc)) ++ (delimit (bitEncode xs) ++ bitEncode ys)).length ≤
          (delimit (bitEncode acc) ++ (delimit (bitEncode (x :: xs)) ++ bitEncode (y :: ys))).length + 0
        simp only [List.length_append, length_delimit, bitEncode_list_bool_length, List.length_cons]
        omega
  have hiter := isPolyTime_iterate xorStep hstep 0 hsz
  have hall := isPolyTime_comp' isPolyTime_listReverse
    (isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' hiter
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const []) isPolyTime_id) isPolyTime_fst)))
  convert hall using 1
  funext ⟨a, b⟩
  simp [xorStep_iterate]

private def undelStep (st : (Bool × Bool) × (List Bool × List Bool)) :
    (Bool × Bool) × (List Bool × List Bool) :=
  if st.1.1 then st
  else if st.2.2.isEmpty then ((true, false), ([], []))
  else if !(st.2.2.headD false) then ((true, true), (st.2.1, st.2.2.tail))
  else if st.2.2.tail.isEmpty then ((true, false), ([], []))
  else ((false, false), (st.2.2.tail.headD false :: st.2.1, st.2.2.tail.tail))

private lemma undelStep_done (n : ℕ) (ok : Bool) (xRev rest : List Bool) :
    undelStep^[n] ((true, ok), (xRev, rest)) = ((true, ok), (xRev, rest)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma undelStep_correct :
    ∀ (n : ℕ) (z xRev : List Bool), z.length ≤ n →
      let res := undelStep^[n] ((false, false), (xRev, z))
      match BitstringEncoding.undelimit z with
      | none => res.1.2 = false
      | some (x, s) => res = ((true, true), (x.reverse ++ xRev, s))
  | 0, z, xRev, hz => by
    cases z with
    | nil => simp [BitstringEncoding.undelimit]
    | cons _ _ => simp at hz
  | n + 1, z, xRev, hz => by
    rw [Function.iterate_succ_apply]
    cases z with
    | nil =>
      have hstep : undelStep ((false, false), (xRev, [])) = ((true, false), ([], [])) := by
        simp [undelStep]
      dsimp only
      rw [hstep, undelStep_done]
      simp [BitstringEncoding.undelimit]
    | cons b0 r1 =>
      cases b0 with
      | false =>
        have hstep : undelStep ((false, false), (xRev, false :: r1)) = ((true, true), (xRev, r1)) := by
          simp [undelStep]
        dsimp only
        rw [hstep, undelStep_done]
        simp [BitstringEncoding.undelimit]
      | true =>
        cases r1 with
        | nil =>
          have hstep : undelStep ((false, false), (xRev, [true])) = ((true, false), ([], [])) := by
            simp [undelStep]
          dsimp only
          rw [hstep, undelStep_done]
          simp [BitstringEncoding.undelimit]
        | cons b1 r2 =>
          have hstep : undelStep ((false, false), (xRev, true :: b1 :: r2)) =
              ((false, false), (b1 :: xRev, r2)) := by
            simp [undelStep]
          dsimp only
          rw [hstep]
          have ih := undelStep_correct n r2 (b1 :: xRev) (by simp at hz; omega)
          dsimp only at ih
          cases hu : BitstringEncoding.undelimit r2 with
          | none =>
            rw [hu] at ih
            simp [BitstringEncoding.undelimit, hu, ih]
          | some p =>
            rcases p with ⟨x', s'⟩
            rw [hu] at ih
            simp only [BitstringEncoding.undelimit, hu, Option.map_some]
            simpa [List.reverse_cons, List.append_assoc] using ih

theorem isPolyTime_undelimitDecode :
    IsPolyTime (fun z : List Bool =>
      match BitstringEncoding.undelimit z with
      | none => (false, ([], []))
      | some p => (true, p)) := by
  let stDone : IsPolyTime (fun st : (Bool × Bool) × (List Bool × List Bool) => st.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  let stXRev : IsPolyTime (fun st : (Bool × Bool) × (List Bool × List Bool) => st.2.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  let stRest : IsPolyTime (fun st : (Bool × Bool) × (List Bool × List Bool) => st.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  let stRestTail : IsPolyTime (fun st : (Bool × Bool) × (List Bool × List Bool) => st.2.2.tail) :=
    isPolyTime_comp' isPolyTime_listTail stRest
  have hstep : IsPolyTime undelStep := by
    refine isPolyTime_ite stDone isPolyTime_id ?_
    refine isPolyTime_ite (isPolyTime_comp' isPolyTime_listIsEmpty stRest) (isPolyTime_const ((true, false), ([], []))) ?_
    refine isPolyTime_ite (isPolyTime_comp' isPolyTime_boolNot (isPolyTime_comp' isPolyTime_listHeadD stRest))
      (isPolyTime_pair (isPolyTime_const (true, true)) (isPolyTime_pair stXRev stRestTail)) ?_
    refine isPolyTime_ite (isPolyTime_comp' isPolyTime_listIsEmpty stRestTail) (isPolyTime_const ((true, false), ([], []))) ?_
    exact isPolyTime_pair (isPolyTime_const (false, false))
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_listCons (isPolyTime_pair (isPolyTime_comp' isPolyTime_listHeadD stRestTail) stXRev))
        (isPolyTime_comp' isPolyTime_listTail stRestTail))
  have hsz : ∀ st : (Bool × Bool) × (List Bool × List Bool),
      (bitEncode (undelStep st)).length ≤ (bitEncode st).length + 0 := by
    rintro ⟨⟨d, ok⟩, xRev, rest⟩
    have len_pair : ∀ (a b : Bool) (xs ys : List Bool),
        (bitEncode ((a, b), (xs, ys))).length = 10 + 6 * xs.length + 3 * ys.length := by
      intro a b xs ys
      change (delimit (delimit [a] ++ [b]) ++ (delimit (bitEncode xs) ++ bitEncode ys)).length = _
      simp only [List.length_append, length_delimit, List.length_singleton, bitEncode_list_bool_length]
      omega
    cases d
    · cases rest with
      | nil => simp [undelStep, len_pair]
      | cons b0 r1 =>
        cases b0
        · simp [undelStep, len_pair]
        · cases r1 with
          | nil => simp [undelStep, len_pair]; omega
          | cons b1 r2 => simp [undelStep, len_pair]; omega
    · simp [undelStep]
  have hiter := isPolyTime_iterate undelStep hstep 0 hsz
  have hpost : IsPolyTime (fun res : (Bool × Bool) × (List Bool × List Bool) =>
      if res.1.2 then (true, (res.2.1.reverse, res.2.2)) else (false, ([], []))) :=
    isPolyTime_ite (isPolyTime_comp' isPolyTime_snd isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_listReverse (isPolyTime_comp' isPolyTime_fst isPolyTime_snd))
          (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)))
      (isPolyTime_const (false, ([], [])))
  have hall := isPolyTime_comp' hpost
    (isPolyTime_comp' hiter
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)) isPolyTime_id))
  convert hall using 1
  funext z
  have hc := undelStep_correct z.length z [] le_rfl
  dsimp only at hc ⊢
  cases hu : BitstringEncoding.undelimit z with
  | none =>
    rw [hu] at hc
    simp [hc]
  | some p =>
    rcases p with ⟨x, s⟩
    rw [hu] at hc
    simp [hc]

end ExtraCombinators

end OMA.PolyTimeLib

namespace PSubsetBPP

open Turing Computability ComplexityTheory
open Function (update update_idem)
open BitstringEncoding (delimit bitEncode toEncoding length_delimit)
open Polynomial (X eval_add eval_X eval_ofNat)
open TM2 (stepAux)
open List (reverse_cons append_assoc append_nil map_reverse reverse_reverse length_reverse)

abbrev LB := List Bool
abbrev OB := Option Bool

def RIn {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁; let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

lemma ev_le (q : Polynomial ℕ) {a b} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

inductive Ph | p | r | m deriving DecidableEq

instance : Fintype Ph := ⟨{.p, .r, .m}, by rintro (_ | _ | _) <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev St := ∀ k, List (M.Γ k)

def lS : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

def prg : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)
  | .inl l => lS M (M.m l)
  | .inr .p =>
    .pop (.inl false) (fun v o => (v.1, o)) <| .branch (·.2 == some true)
      (.pop (.inl false) (fun v o => (v.1, o)) <|
        .push (.inl true) (·.2.getD false) <| .goto fun _ => .inr .p)
      (.goto fun _ => .inr .r)
  | .inr .r =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr .r) (.goto fun _ => .inr .m)
  | .inr .m =>
    .pop (.inl true) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) <| .goto fun _ => .inr .m)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  let := M.kFin; let := M.ΛFin; let := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr .p, σ := M.σ × OB, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prg M e }

def mk (i a : LB) (S : St M) : ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i | .inl true => a | .inr k => S k

variable {M e}

lemma u0 (i a : LB) (i' : List (G M (.inl false))) (S : St M) :
    update (mk M i a S) (.inl false) i' = mk M i' a S := by
  funext k; rcases k with (_ | _) | _ <;> simp [update, mk]

lemma u1 (i a : LB) (a' : List (G M (.inl true))) (S : St M) :
    update (mk M i a S) (.inl true) a' = mk M i a' S := by
  funext k; rcases k with (_ | _) | _ <;> simp [update, mk]

lemma ur (i a : LB) (S : St M) (k : M.K) (v : List (G M (.inr k))) :
    update (mk M i a S) (.inr k) v = mk M i a (update S k v) := by
  funext k'
  rcases k' with (_ | _) | k' <;> simp [update, mk]
  split <;> subst_vars <;> rfl

def lC (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] [] c.stk⟩
def cf (l : Ph) (o : OB) (i a : LB) (S : St M) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState, o), mk M i a S⟩

lemma sA (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : St M) :
    stepAux (lS M q) (v, none) (mk M [] [] S) = lC (e := e) (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, ur]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma it_l (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC := by
  refine ((Function.Semiconj.iterate_right ?_ n) o).symm
  rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (M.m l) v S).symm]

lemma st1 (l : Ph) (o : OB) (i a : LB) (S : St M) {d : (N M e).Cfg}
    (h : stepAux (prg M e (.inr l)) (M.initialState, o) (mk M i a S) = d) :
    RIn (N M e).step (cf l o i a S) (some d) 1 := ⟨1, le_rfl, congrArg some h⟩

lemma p_run (s r a : LB) (o : OB) (S : St M) :
    RIn (N M e).step (cf .p o (delimit s ++ r) a S)
      (some (cf .r (some false) r (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st1 .p o _ a S (by simp [prg, stepAux, mk, cf, u0]; rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .p o _ a S (by simp [prg, stepAux, mk, cf, u0, u1]; rfl)).tr (ih (c :: a) (some c))

lemma r_run (t a : LB) (o : OB) (S : St M) :
    RIn (N M e).step (cf .r o t a S) (some (cf .m none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact st1 .r o [] a S (by simp [prg, stepAux, mk, cf, u0]; rfl)
  | cons b t ih =>
    simpa [Nat.add_comm] using (st1 .r o (b :: t) a S (by simp [prg, stepAux, mk, cf, u0]; rfl)).tr (ih (some b))

lemma m_run (a : LB) (o : OB) (S : St M) :
    RIn (N M e).step (cf .m o [] a S)
      (some (lC ⟨some M.main, M.initialState, update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil => simpa using st1 .m o [] [] S (by simp [prg, stepAux, mk, lC, u1]; rfl)
  | cons c a ih =>
    have := (st1 .m o [] (c :: a) S (by simp [prg, stepAux, mk, cf, u1, ur]; rfl)).tr (ih (some c) _)
    simpa [update_idem, reverse_cons, append_assoc, Nat.add_comm] using this

lemma hhl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC, haltList]; congr 1; funext k
  rcases k with (_ | _) | k <;> [rfl; rfl; skip]
  simp only [mk]
  split <;> split <;> subst_vars <;> first | rfl | simp_all [N]
  rename_i h e
  exact (h (Sum.inr_injective e)).elim

lemma p_subset_bpp : ComplexityTheory.P ⊆ ComplexityTheory.BPP := by
  intro L ⟨M⟩
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N M.tm M.inputAlphabet, inputAlphabet := Equiv.refl Bool,
    outputAlphabet := M.outputAlphabet, time := X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1
  let t := bitEncode p.2
  let E := (toEncoding (α := LB × LB)).encode p
  have he : E = delimit s ++ t := rfl
  have hi : initList (N M.tm M.inputAlphabet) (delimit s ++ t) =
      cf .p none (delimit s ++ t) [] (fun _ => []) := by
    simp only [initList, cf]; congr 1; funext k; rcases k with (_ | _) | _ <;> rfl
  have hM : update (fun _ => []) M.tm.k₀ (s.map M.inputAlphabet.symm) =
      (initList M.tm (s.map M.inputAlphabet.invFun)).stk := by
    funext k
    simp only [initList]
    split <;> subst_vars <;> simp [update, *]
  have h4 : RIn (N M.tm M.inputAlphabet).step
      (lC (initList M.tm (s.map M.inputAlphabet.invFun)))
      (some (haltList (N M.tm M.inputAlphabet)
        ((toEncoding (α := Bool)).encode (L p.1) |>.map M.outputAlphabet.invFun)))
      (M.time.eval s.length) := by
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
    refine ⟨k, hkl, ?_⟩
    have := it_l (M := M.tm) (e := M.inputAlphabet) k (some (initList M.tm (s.map M.inputAlphabet.invFun)))
    change (flip bind (N M.tm M.inputAlphabet).step)^[k] (Option.map lC (some _)) = _
    rw [this]; exact (congrArg (Option.map lC) hk).trans (congrArg some (hhl _))
  have h1 := p_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
  have h2 := r_run (M := M.tm) (e := M.inputAlphabet) t s.reverse (some false) (fun _ => [])
  have h3 := m_run (M := M.tm) (e := M.inputAlphabet) s.reverse none (fun _ => [])
  simp only [append_nil, map_reverse, reverse_reverse, length_reverse] at h1 h2 h3
  rw [hM] at h3
  have hrun := hi ▸ ((h1.tr h2).tr h3).tr h4
  have hn : E.length = 2 * s.length + 1 + t.length := by rw [he]; simp [length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (X + 2 + M.time).eval E.length := by
    rw [hn]; simp only [eval_add, eval_X, eval_ofNat]
    have := ev_le M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega); omega
  change TM2OutputsInTime (N M.tm M.inputAlphabet) (List.map id E) _ _
  erw [List.map_id, he]
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)

end PSubsetBPP

namespace OMA.ACRComb

open ComplexityTheory

def vecXor {m : ℕ} (u v : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (u i) (v i)

lemma vecXor_comm {m : ℕ} (u v : Fin m → Bool) : vecXor u v = vecXor v u := by
  funext i; simp [vecXor, Bool.xor_comm]

lemma vecXor_left_involutive {m : ℕ} (u v : Fin m → Bool) : vecXor u (vecXor u v) = v := by
  funext i; simp only [vecXor]; cases u i <;> cases v i <;> rfl

lemma card_filter_vecXor_left_mem {m : ℕ} (A : Finset (Fin m → Bool)) (r : Fin m → Bool) :
    (Finset.univ.filter fun t => vecXor r t ∈ A).card = A.card := by
  refine Finset.card_bij (fun t _ => vecXor r t) ?_ ?_ ?_
  · intro t ht; exact (Finset.mem_filter.mp ht).2
  · intro t₁ _ t₂ _ h
    have := congrArg (vecXor r) h
    simpa [vecXor_left_involutive] using this
  · intro a ha
    refine ⟨vecXor r a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [vecXor_left_involutive] using ha⟩, vecXor_left_involutive r a⟩

lemma card_filter_vecXor_left_not_mem {m : ℕ} (A : Finset (Fin m → Bool)) (r : Fin m → Bool) :
    (Finset.univ.filter fun t => vecXor r t ∉ A).card = 2 ^ m - A.card := by
  have hCompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Bool))) (p := fun t => vecXor r t ∈ A)
  rw [card_filter_vecXor_left_mem, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hCompl
  omega

lemma lautemann_cover_half {m t : ℕ} (A : Finset (Fin m → Bool))
    (h : 2 * (2 ^ m * (2 ^ m - A.card) ^ t) < (2 ^ m) ^ t) :
    (2 ^ m) ^ t ≤ 2 * (Finset.univ.filter fun s : Fin t → (Fin m → Bool) =>
      ∀ u : Fin m → Bool, ∃ j : Fin t, vecXor (s j) u ∈ A).card := by
  let badFor : (Fin m → Bool) → Finset (Fin t → (Fin m → Bool)) :=
    fun u => Fintype.piFinset (fun _ : Fin t => Finset.univ.filter fun w => vecXor w u ∉ A)
  let bad : Finset (Fin t → (Fin m → Bool)) := Finset.univ.biUnion badFor
  have hBadCard : bad.card ≤ 2 ^ m * (2 ^ m - A.card) ^ t := by
    calc bad.card
        ≤ ∑ u : Fin m → Bool, (badFor u).card := Finset.card_biUnion_le
      _ = ∑ u : Fin m → Bool, (2 ^ m - A.card) ^ t := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hfilter : (Finset.univ.filter fun w : Fin m → Bool => vecXor w u ∉ A) =
              (Finset.univ.filter fun w : Fin m → Bool => vecXor u w ∉ A) := by
            ext w; simp [vecXor_comm]
          simp only [badFor, Fintype.card_piFinset, hfilter, card_filter_vecXor_left_not_mem,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ m * (2 ^ m - A.card) ^ t := by
          simp [Fintype.card_bool, Fintype.card_fin]
  have hUnivCard : (Finset.univ : Finset (Fin t → (Fin m → Bool))).card = (2 ^ m) ^ t := by
    simp [Fintype.card_bool, Fintype.card_fin]
  let good : Finset (Fin t → (Fin m → Bool)) :=
    Finset.univ.filter fun s => ∀ u : Fin m → Bool, ∃ j : Fin t, vecXor (s j) u ∈ A
  have hSub : Finset.univ \ bad ⊆ good := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    refine Finset.mem_filter.mpr ⟨hs.1, fun u => ?_⟩
    by_contra hNone
    push Not at hNone
    apply hs.2
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
    simp only [badFor, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hNone
  have hCardSub : (Finset.univ \ bad).card ≤ good.card := Finset.card_le_card hSub
  have hSdiff : (Finset.univ \ bad).card + bad.card = (2 ^ m) ^ t := by
    have hbu := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin t → (Fin m → Bool))) bad
    simp only [Finset.univ_inter, hUnivCard] at hbu
    exact hbu
  change (2 ^ m) ^ t ≤ 2 * good.card
  omega

lemma lautemann_sparse_uncovered {m t : ℕ} (bad : Finset (Fin m → Bool))
    (h : 2 * (t * bad.card) ≤ 2 ^ m) (s : Fin t → (Fin m → Bool)) :
    2 ^ m ≤ 2 * (Finset.univ.filter fun u : Fin m → Bool =>
      ∀ j : Fin t, vecXor (s j) u ∉ bad).card := by
  let covered : Finset (Fin m → Bool) :=
    Finset.univ.biUnion fun j : Fin t => Finset.univ.filter fun u => vecXor (s j) u ∈ bad
  have hCovCard : covered.card ≤ t * bad.card := by
    calc covered.card
        ≤ ∑ j : Fin t, (Finset.univ.filter fun u => vecXor (s j) u ∈ bad).card :=
          Finset.card_biUnion_le
      _ = ∑ _j : Fin t, bad.card := by
          refine Finset.sum_congr rfl fun j _ => card_filter_vecXor_left_mem bad (s j)
      _ = t * bad.card := by simp
  let uncovered : Finset (Fin m → Bool) :=
    Finset.univ.filter fun u => ∀ j : Fin t, vecXor (s j) u ∉ bad
  have hSub : Finset.univ \ covered ⊆ uncovered := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    refine Finset.mem_filter.mpr ⟨hu.1, fun j hj => hu.2 ?_⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hj⟩⟩
  have hCardSub : (Finset.univ \ covered).card ≤ uncovered.card := Finset.card_le_card hSub
  have hSdiff : (Finset.univ \ covered).card + covered.card = 2 ^ m := by
    have hbu := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m → Bool)) covered
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hbu
    exact hbu
  change 2 ^ m ≤ 2 * uncovered.card
  omega

def projPrefix (m lenZ : ℕ) (hm : m ≤ lenZ) (u : Fin lenZ → Bool) : Fin m → Bool :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

def splitPrefixEquiv (m lenZ : ℕ) (hm : m ≤ lenZ) :
    (Fin lenZ → Bool) ≃ (Fin m → Bool) × (Fin (lenZ - m) → Bool) where
  toFun u := (projPrefix m lenZ hm u, fun j => u ⟨m + j.1, by omega⟩)
  invFun p k :=
    if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, by omega⟩
  left_inv u := by
    funext k
    by_cases hk : k.1 < m
    · simp [projPrefix, hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext x
    · simp [projPrefix, x.2]
    · simp [show ¬(m + x.1 < m) by omega]

lemma card_filter_projPrefix (m lenZ : ℕ) (hm : m ≤ lenZ)
    (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin lenZ → Bool => P (projPrefix m lenZ hm u)).card =
      (Finset.univ.filter fun u1 : Fin m → Bool => P u1).card * 2 ^ (lenZ - m) := by
  let e := splitPrefixEquiv m lenZ hm
  have h1 : (Finset.univ.filter fun u : Fin lenZ → Bool => P (projPrefix m lenZ hm u)).card =
      (Finset.univ.filter fun q : (Fin m → Bool) × (Fin (lenZ - m) → Bool) => P q.1).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro u1 _ u2 _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply q⟩
      change P (e (e.symm q)).1
      rw [e.apply_symm_apply]
      exact hq
  rw [h1]
  have hprod :
      (Finset.univ.filter fun q : (Fin m → Bool) × (Fin (lenZ - m) → Bool) => P q.1) =
        (Finset.univ.filter fun u1 : Fin m → Bool => P u1) ×ˢ
          (Finset.univ : Finset (Fin (lenZ - m) → Bool)) := by
    ext ⟨a, b⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

lemma take_ofFn_eq_ofFn_projPrefix {m lenZ : ℕ} (hm : m ≤ lenZ) (u : Fin lenZ → Bool) :
    (List.ofFn u).take m = List.ofFn (projPrefix m lenZ hm u) := by
  apply List.ext_getElem
  · simp [hm]
  · intro i hi1 hi2
    simp [projPrefix]

def badMajSet {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) (t : ℕ) :
    Finset (Fin (2 * t + 1) → α) :=
  Finset.univ.filter fun f => t < (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card

private lemma prod_ite_two_one {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i : ι, if p i then (2 : ℕ) else 1) = 2 ^ (Finset.univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_ite_two_one {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) :
    (∑ x : α, if x ∈ bad then (2 : ℕ) else 1) = bad.card + Fintype.card α := by
  have hEq : ∀ x : α, (if x ∈ bad then (2 : ℕ) else 1) = (if x ∈ bad then 1 else 0) + 1 := by
    intro x; split_ifs <;> rfl
  simp_rw [hEq, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ]
  have hFilter : (Finset.univ.filter fun x : α => x ∈ bad) = bad := by
    ext x; simp
  rw [hFilter]

theorem majority_amplification_sharp {α : Type*} [Fintype α] [DecidableEq α]
    (bad : Finset α) (t : ℕ) (hbad : 3 * bad.card ≤ Fintype.card α) :
    3 * 9 ^ t * (badMajSet bad t).card ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  let w : (Fin (2 * t + 1) → α) → ℕ := fun f =>
    ∏ i : Fin (2 * t + 1), if f i ∈ bad then 2 else 1
  have hWeightStep : 2 ^ (t + 1) * (badMajSet bad t).card ≤
      (bad.card + Fintype.card α) ^ (2 * t + 1) := by
    calc 2 ^ (t + 1) * (badMajSet bad t).card
        = ∑ _f ∈ badMajSet bad t, 2 ^ (t + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ badMajSet bad t, w f := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hCard : t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card :=
              (Finset.mem_filter.mp hf).2
            dsimp only [w]
            rw [prod_ite_two_one]
            exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hCard
      _ ≤ ∑ f : Fin (2 * t + 1) → α, w f := by
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∏ _i : Fin (2 * t + 1), ∑ x : α, (if x ∈ bad then (2 : ℕ) else 1) := by
            symm
            exact Fintype.prod_sum (fun (_ : Fin (2 * t + 1)) (x : α) =>
              if x ∈ bad then (2 : ℕ) else 1)
      _ = (bad.card + Fintype.card α) ^ (2 * t + 1) := by
            simp [sum_ite_two_one]
  have hLin : 3 * (bad.card + Fintype.card α) ≤ 4 * Fintype.card α := by omega
  have hPow : 3 ^ (2 * t + 1) * (bad.card + Fintype.card α) ^ (2 * t + 1) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hLin (2 * t + 1)
  have hCombined :
      3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) :=
    le_trans (Nat.mul_le_mul_left _ hWeightStep) hPow
  have hLHS : 3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) =
      2 ^ (t + 1) * (3 * 9 ^ t * (badMajSet bad t).card) := by
    have h3 : (3 : ℕ) ^ (2 * t + 1) = 3 * 9 ^ t := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h3]; ring
  have hRHS : 4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) =
      2 ^ (t + 1) * (2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    have h4 : (4 : ℕ) ^ (2 * t + 1) = 2 ^ (t + 1) * (2 * 8 ^ t) := by
      have : (4 : ℕ) ^ (2 * t + 1) = 4 * 16 ^ t := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h16 : (16 : ℕ) ^ t = 2 ^ t * 8 ^ t := by rw [← mul_pow]; rfl
      rw [this, h16, pow_succ]; ring
    rw [h4]; ring
  rw [hLHS, hRHS] at hCombined
  exact Nat.le_of_mul_le_mul_left hCombined (by positivity)

theorem majority_amplification {α : Type*} [Fintype α] [DecidableEq α]
    (bad : Finset α) (t : ℕ) (hbad : 3 * bad.card ≤ Fintype.card α) :
    9 ^ t * (badMajSet bad t).card ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  have h := majority_amplification_sharp bad t hbad
  have h2 : 2 * (9 ^ t * (badMajSet bad t).card) ≤
      2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    calc 2 * (9 ^ t * (badMajSet bad t).card)
        ≤ 3 * (9 ^ t * (badMajSet bad t).card) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 * 9 ^ t * (badMajSet bad t).card := by ring
      _ ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := h
      _ = 2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

theorem majority_amplification_pred {r : ℕ} (R : (Fin r → Bool) → Bool) (target : Bool) (t : ℕ)
    (hgood : 2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun u : Fin r → Bool => R u = target).card) :
    9 ^ t *
      (Finset.univ.filter fun fs : Fin (2 * t + 1) → (Fin r → Bool) =>
        t < (Finset.univ.filter fun i : Fin (2 * t + 1) => R (fs i) ≠ target).card).card ≤
    8 ^ t * (2 ^ r) ^ (2 * t + 1) := by
  let bad : Finset (Fin r → Bool) := Finset.univ.filter fun u => R u ≠ target
  have hCompl : (Finset.univ.filter fun u : Fin r → Bool => R u = target).card + bad.card =
      2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r → Bool))) (p := fun u => R u = target)
    have hUniv : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hUniv] at h
    exact h
  have hbad : 3 * bad.card ≤ Fintype.card (Fin r → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hAmp := majority_amplification bad t hbad
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hAmp
  have hSetEq :
      (Finset.univ.filter fun fs : Fin (2 * t + 1) → (Fin r → Bool) =>
        t < (Finset.univ.filter fun i : Fin (2 * t + 1) => R (fs i) ≠ target).card) =
      badMajSet bad t := by
    ext fs; simp [badMajSet, bad]
  rw [hSetEq]
  exact hAmp

def vecCast {a b : ℕ} (h : a = b) (v : Fin a → Bool) : Fin b → Bool :=
  fun i => v (Fin.cast h.symm i)

lemma vecCast_injective {a b : ℕ} (h : a = b) : Function.Injective (vecCast h) := by
  intro v1 v2 heq
  funext i
  have := congrFun heq (Fin.cast h i)
  simpa [vecCast] using this

lemma list_ofFn_vecCast {a b : ℕ} (h : a = b) (v : Fin a → Bool) :
    List.ofFn (vecCast h v) = List.ofFn v := by
  apply List.ext_getElem <;> simp [vecCast, h]

lemma vecCast_symm_apply {a b : ℕ} (h : a = b) (v : Fin b → Bool) :
    vecCast h (vecCast h.symm v) = v := by
  funext i; rfl

def flattenVecEquiv (k m : ℕ) : (Fin k → Fin m → Bool) ≃ (Fin (k * m) → Bool) where
  toFun fs idx :=
    if hm : 0 < m then
      fs ⟨idx.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm k m))⟩
         ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    else
      False.elim (by have := idx.2; simp [Nat.eq_zero_of_not_pos hm] at this)
  invFun v j a := v ⟨j.1 * m + a.1, by
    have hj : j.1 + 1 ≤ k := j.2
    calc j.1 * m + a.1 < j.1 * m + m := Nat.add_lt_add_left a.2 _
      _ = (j.1 + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right m hj⟩
  left_inv fs := by
    funext j a
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a)
    simp only [dif_pos hm]
    have hDiv : (j.1 * m + a.1) / m = j.1 := by
      rw [mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt a.2, add_zero]
    have hMod : (j.1 * m + a.1) % m = a.1 := by
      rw [mul_comm j.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
    congr 1 <;> apply Fin.ext <;> assumption
  right_inv v := by
    funext idx
    have hm : 0 < m := by
      by_contra h
      have h0 : m = 0 := Nat.eq_zero_of_not_pos h
      have := idx.2
      simp [h0] at this
    simp only [dif_pos hm]
    congr 1
    apply Fin.ext
    have hEq := Nat.div_add_mod idx.1 m
    linarith [mul_comm m (idx.1 / m)]

lemma drop_take_ofFn {k m : ℕ} (v : Fin (k * m) → Bool) (j : Fin k) :
    ((List.ofFn v).drop (j.1 * m)).take m = List.ofFn ((flattenVecEquiv k m).symm v j) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hj : (j.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.2
    rw [Nat.succ_mul] at hj
    omega
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi2
    have hm : 0 < m := by omega
    simp [List.getElem_take, List.getElem_drop, flattenVecEquiv]

lemma zipWith_xor_ofFn {m : ℕ} (a b : Fin m → Bool) :
    List.zipWith Bool.xor (List.ofFn a) (List.ofFn b) = List.ofFn (vecXor a b) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [vecXor]

lemma take_eq_ofFn_listToVec {m : ℕ} (l : List Bool) (hl : m ≤ l.length) :
    l.take m = List.ofFn (fun i : Fin m => l[i.1]'(Nat.lt_of_lt_of_le i.2 hl)) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i _ _
    simp

/- ### Andreev–Clementi–Rolim Parameter Bounds and Construction -/

noncomputable def kPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 16 * (p + Polynomial.X + Polynomial.C 10)

noncomputable def numRepsPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * kPoly p + Polynomial.C 1

noncomputable def mPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  numRepsPoly p * p

noncomputable def tPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  mPoly p + Polynomial.C 1

noncomputable def lenZPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + tPoly p * mPoly p

lemma eval_kPoly (p : Polynomial ℕ) (n : ℕ) :
    (kPoly p).eval n = 16 * (p.eval n + n + 10) := by
  simp [kPoly]

lemma eval_numRepsPoly (p : Polynomial ℕ) (n : ℕ) :
    (numRepsPoly p).eval n = 2 * (kPoly p).eval n + 1 := by
  simp [numRepsPoly]

lemma eval_mPoly (p : Polynomial ℕ) (n : ℕ) :
    (mPoly p).eval n = (numRepsPoly p).eval n * p.eval n := by
  simp [mPoly]

lemma eval_tPoly (p : Polynomial ℕ) (n : ℕ) :
    (tPoly p).eval n = (mPoly p).eval n + 1 := by
  simp [tPoly]

lemma eval_lenZPoly (p : Polynomial ℕ) (n : ℕ) :
    (lenZPoly p).eval n = 2 * n + 1 + (tPoly p).eval n * (mPoly p).eval n := by
  simp [lenZPoly]

lemma poly_bound_arith (s : ℕ) (hs : 10 ≤ s) :
    2 * (32 * s ^ 2 + s + 1) < 2 ^ (2 * s) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction u with
  | zero => norm_num
  | succ u ih =>
    have hu : 10 + u ≥ 3 := by omega
    have hstep : 2 * (32 * (10 + (u + 1)) ^ 2 + (10 + (u + 1)) + 1) ≤
        4 * (2 * (32 * (10 + u) ^ 2 + (10 + u) + 1)) := by
      nlinarith
    have hpow : 2 ^ (2 * (10 + (u + 1))) = 4 * 2 ^ (2 * (10 + u)) := by
      rw [show 2 * (10 + (u + 1)) = 2 * (10 + u) + 2 by omega, pow_add]
      ring
    linarith

lemma acr_eight_nine_bound (r0 n : ℕ) :
    let s := r0 + n + 10
    let k := 16 * s
    let t := (2 * k + 1) * r0 + 1
    2 * t * 8 ^ k < 9 ^ k := by
  intro s k t
  have hs10 : 10 ≤ s := by omega
  have ht_le : t ≤ 32 * s ^ 2 + s + 1 := by
    dsimp only [t, k]
    have hr0 : r0 ≤ s := by omega
    nlinarith
  have h2t : 2 * t < 2 ^ (2 * s) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 ht_le) (poly_bound_arith s hs10)
  have hbase : 2 * 8 ^ 6 < 9 ^ 6 := by norm_num
  have hpow : (2 * 8 ^ 6) ^ (2 * s) < (9 ^ 6) ^ (2 * s) :=
    Nat.pow_lt_pow_left hbase (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hk_eq : k = 6 * (2 * s) + 4 * s := by dsimp [k]; omega
  have h84 : 8 ^ (4 * s) ≤ 9 ^ (4 * s) := Nat.pow_le_pow_left (by decide : 8 ≤ 9) (4 * s)
  have hpos8 : 0 < 8 ^ k := by positivity
  have hpos84 : 0 < 8 ^ (4 * s) := by positivity
  calc 2 * t * 8 ^ k
      < 2 ^ (2 * s) * 8 ^ k := Nat.mul_lt_mul_of_pos_right h2t hpos8
    _ = (2 ^ (2 * s) * 8 ^ (6 * (2 * s))) * 8 ^ (4 * s) := by
        rw [hk_eq, pow_add]; ring
    _ < 9 ^ (6 * (2 * s)) * 8 ^ (4 * s) := Nat.mul_lt_mul_of_pos_right hpow hpos84
    _ ≤ 9 ^ (6 * (2 * s)) * 9 ^ (4 * s) := Nat.mul_le_mul_left _ h84
    _ = 9 ^ k := by rw [← pow_add, ← hk_eq]

lemma four_eight_lt_nine (k : ℕ) (hk : 12 ≤ k) : 4 * 8 ^ k < 9 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h12 : 4 * 8 ^ 12 < 9 ^ 12 := by norm_num
  have hd : 8 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
  have hpos : 0 < 8 ^ d := by positivity
  calc 4 * 8 ^ (12 + d)
      = (4 * 8 ^ 12) * 8 ^ d := by rw [pow_add]; ring
    _ < 9 ^ 12 * 8 ^ d := Nat.mul_lt_mul_of_pos_right h12 hpos
    _ ≤ 9 ^ 12 * 9 ^ d := Nat.mul_le_mul_left _ hd
    _ = 9 ^ (12 + d) := by rw [← pow_add]

noncomputable def rAmp (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) :
    (List Bool × List Bool) → Bool :=
  fun (x, r) =>
    let r0 := p.eval x.length
    let k := (kPoly p).eval x.length
    let reps := (numRepsPoly p).eval x.length
    let cnt := ((Finset.range reps).filter fun j =>
      R (x, (r.drop (j * r0)).take r0) = true).card
    decide (k < cnt)

noncomputable def checkCover (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (x s u : List Bool) : Bool :=
  let m := (mPoly p).eval x.length
  let t := (tPoly p).eval x.length
  decide (∃ j < t,
    rAmp p R (x, List.zipWith Bool.xor ((s.drop (j * m)).take m) (u.take m)) = true)

noncomputable def tIn (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) :
    (List Bool × List Bool) → Bool :=
  fun (z, u) =>
    match BitstringEncoding.undelimit z with
    | none => false
    | some (x, s) => !(checkCover p R x s u)

noncomputable def tOut (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (q_in : Polynomial ℕ) (H_in : (List Bool × ℕ) → List Bool) :
    (List Bool × List Bool) → Bool :=
  fun (x, s) =>
    let lenZ := (lenZPoly p).eval x.length
    decide (∀ i < q_in.eval lenZ,
      checkCover p R x s (H_in (List.replicate lenZ false, i)) = true)

noncomputable def decider (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (q_in : Polynomial ℕ) (H_in : (List Bool × ℕ) → List Bool)
    (q_out : Polynomial ℕ) (H_out : (List Bool × ℕ) → List Bool) :
    List Bool → Bool :=
  fun x =>
    decide (∃ ℓ < q_out.eval x.length,
      tOut p R q_in H_in (x, H_out (List.replicate x.length false, ℓ)) = true)

lemma rAmp_bad_card_bound {L : DecisionProblem} {p : Polynomial ℕ}
    {R : (List Bool × List Bool) → Bool}
    (hprob : ∀ x : List Bool, (2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length)
    (x : List Bool) :
    let k := (kPoly p).eval x.length
    let m := (mPoly p).eval x.length
    let bad := Finset.univ.filter fun v : Fin m → Bool => rAmp p R (x, List.ofFn v) ≠ L x
    9 ^ k * bad.card ≤ 8 ^ k * 2 ^ m := by
  intro k m bad
  let r0 := p.eval x.length
  have hprobNat : 2 * 2 ^ r0 ≤ 3 * (Finset.univ.filter fun r : Fin r0 → Bool =>
      R (x, List.ofFn r) = L x).card := by
    have hqRat := hprob x
    have hpos : (0 : ℚ) < (2 : ℚ) ^ r0 := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpos] at hqRat
    have hnat : 2 * 2 ^ r0 ≤
        (Finset.univ.filter fun r : Fin r0 → Bool => R (x, List.ofFn r) = L x).card * 3 := by
      exact_mod_cast hqRat
    omega
  have hAmp := majority_amplification_pred (fun r : Fin r0 → Bool => R (x, List.ofFn r))
    (L x) k hprobNat
  have hm_eq : m = (2 * k + 1) * r0 := by
    dsimp [m, r0, k]
    rw [eval_mPoly, eval_numRepsPoly]
  have hPowM : (2 ^ r0) ^ (2 * k + 1) = 2 ^ m := by
    rw [← pow_mul, mul_comm, ← hm_eq]
  rw [hPowM] at hAmp
  let e := flattenVecEquiv (2 * k + 1) r0
  have hBadEq : bad.card = (Finset.univ.filter fun fs : Fin (2 * k + 1) → (Fin r0 → Bool) =>
      k < (Finset.univ.filter fun j : Fin (2 * k + 1) =>
        R (x, List.ofFn (fs j)) ≠ L x).card).card := by
    refine Finset.card_bij
      (fun v _ => e.symm (vecCast hm_eq v)) ?_ ?_ ?_
    · intro v hv
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hcnt :
          ((Finset.range ((numRepsPoly p).eval x.length)).filter fun j =>
            R (x, ((List.ofFn v).drop (j * r0)).take r0) = true).card =
          (Finset.univ.filter fun j : Fin (2 * k + 1) =>
            R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) = true).card := by
        have hreps : (numRepsPoly p).eval x.length = 2 * k + 1 := eval_numRepsPoly p x.length
        rw [hreps]
        refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
          ?_ ?_ ?_
        · intro j hj
          have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hmem := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdt := drop_take_ofFn (vecCast hm_eq v) ⟨j, hj_lt⟩
          rw [list_ofFn_vecCast] at hdt
          rw [← hdt]
          exact hmem
        · intro j1 _ j2 _ h
          exact congrArg Fin.val h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, rfl⟩
          have hdt := drop_take_ofFn (vecCast hm_eq v) j
          rw [list_ofFn_vecCast] at hdt
          rw [hdt]
          exact hj
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k + 1))))
        (p := fun j => R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) = true)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      cases hL : L x
      · rw [hL] at hv
        have hr : rAmp p R (x, List.ofFn v) = true := by
          cases h : rAmp p R (x, List.ofFn v) <;> simp_all
        dsimp only [rAmp] at hr
        rw [decide_eq_true_eq, hcnt] at hr
        have hsub : (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) = true) ⊆
            (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) ≠ false) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simp [hj]
        exact lt_of_lt_of_le hr (Finset.card_le_card hsub)
      · rw [hL] at hv
        have hr : rAmp p R (x, List.ofFn v) = false := by
          cases h : rAmp p R (x, List.ofFn v) <;> simp_all
        dsimp only [rAmp] at hr
        rw [decide_eq_false_iff_not, hcnt, not_lt] at hr
        have hsub : (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              ¬ R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) = true) =
            (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              R (x, List.ofFn (e.symm (vecCast hm_eq v) j)) ≠ true) := by
          ext j; simp
        rw [← hsub]
        omega
    · intro v1 _ v2 _ h
      exact vecCast_injective hm_eq (e.symm.injective h)
    · intro fs hfs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfs
      let v : Fin m → Bool := vecCast hm_eq.symm (e fs)
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfs_eq : e.symm (vecCast hm_eq v) = fs := by
          dsimp [v]
          rw [vecCast_symm_apply, e.symm_apply_apply]
        have hcnt :
            ((Finset.range ((numRepsPoly p).eval x.length)).filter fun j =>
              R (x, ((List.ofFn v).drop (j * r0)).take r0) = true).card =
            (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              R (x, List.ofFn (fs j)) = true).card := by
          have hreps : (numRepsPoly p).eval x.length = 2 * k + 1 := eval_numRepsPoly p x.length
          rw [hreps]
          refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
            ?_ ?_ ?_
          · intro j hj
            have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hmem := (Finset.mem_filter.mp hj).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hdt := drop_take_ofFn (vecCast hm_eq v) ⟨j, hj_lt⟩
            rw [list_ofFn_vecCast, hfs_eq] at hdt
            rw [← hdt]
            exact hmem
          · intro j1 _ j2 _ h
            exact congrArg Fin.val h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, rfl⟩
            have hdt := drop_take_ofFn (vecCast hm_eq v) j
            rw [list_ofFn_vecCast, hfs_eq] at hdt
            rw [hdt]
            exact hj
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * k + 1))))
          (p := fun j => R (x, List.ofFn (fs j)) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        cases hL : L x
        · rw [hL] at hfs
          have hsub : (Finset.univ.filter fun j : Fin (2 * k + 1) =>
                R (x, List.ofFn (fs j)) ≠ false) =
              (Finset.univ.filter fun j : Fin (2 * k + 1) =>
                R (x, List.ofFn (fs j)) = true) := by
            ext j; cases R (x, List.ofFn (fs j)) <;> simp
          rw [hsub] at hfs
          dsimp only [rAmp]
          rw [ne_eq, decide_eq_false_iff_not, not_not, hcnt]
          omega
        · rw [hL] at hfs
          have hsub : (Finset.univ.filter fun j : Fin (2 * k + 1) =>
                ¬ R (x, List.ofFn (fs j)) = true) =
              (Finset.univ.filter fun j : Fin (2 * k + 1) =>
                R (x, List.ofFn (fs j)) ≠ true) := by
            ext j; simp
          rw [← hsub] at hfs
          dsimp only [rAmp]
          rw [ne_eq, decide_eq_true_eq, hcnt]
          omega
      · dsimp [v]
        rw [vecCast_symm_apply, e.symm_apply_apply]
  rw [hBadEq]
  exact hAmp

theorem acr_correctness {L : DecisionProblem} {p : Polynomial ℕ}
    {R : (List Bool × List Bool) → Bool}
    (hprob : ∀ x : List Bool, (2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length)
    (q_in : Polynomial ℕ) (H_in : (List Bool × ℕ) → List Bool)
    (hH_in : ∀ z : List Bool,
      (∀ i < q_in.eval z.length, (H_in (List.replicate z.length false, i)).length = z.length) ∧
      (2 ^ z.length ≤ 2 * (Finset.univ.filter fun r : Fin z.length → Bool =>
        tIn p R (z, List.ofFn r) = true).card →
        ∃ i < q_in.eval z.length, tIn p R (z, H_in (List.replicate z.length false, i)) = true))
    (q_out : Polynomial ℕ) (H_out : (List Bool × ℕ) → List Bool)
    (hH_out : ∀ x : List Bool,
      (∀ ℓ < q_out.eval x.length,
        (H_out (List.replicate x.length false, ℓ)).length = (tPoly p * mPoly p).eval x.length) ∧
      (2 ^ (tPoly p * mPoly p).eval x.length ≤
        2 * (Finset.univ.filter fun s : Fin ((tPoly p * mPoly p).eval x.length) → Bool =>
          tOut p R q_in H_in (x, List.ofFn s) = true).card →
        ∃ ℓ < q_out.eval x.length,
          tOut p R q_in H_in (x, H_out (List.replicate x.length false, ℓ)) = true)) :
    ∀ x : List Bool, decider p R q_in H_in q_out H_out x = L x := by
  intro x
  let r0 := p.eval x.length
  let k := (kPoly p).eval x.length
  let m := (mPoly p).eval x.length
  let t := (tPoly p).eval x.length
  let lenZ := (lenZPoly p).eval x.length
  have ht_eq : t = m + 1 := eval_tPoly p x.length
  have hlenZ_eq : lenZ = 2 * x.length + 1 + t * m := eval_lenZPoly p x.length
  have hm_le_lenZ : m ≤ lenZ := by
    have ht1 : 1 ≤ t := by omega
    have hm_le_tm : m ≤ t * m := Nat.le_mul_of_pos_left m ht1
    omega
  have hbad := rAmp_bad_card_bound hprob x
  change 9 ^ k * (Finset.univ.filter fun v : Fin m → Bool =>
    rAmp p R (x, List.ofFn v) ≠ L x).card ≤ 8 ^ k * 2 ^ m at hbad
  cases hLx : L x
  · -- Case L x = false
    rw [hLx] at hbad
    let bad := Finset.univ.filter fun v : Fin m → Bool => rAmp p R (x, List.ofFn v) ≠ false
    have h2t : 2 * t * 8 ^ k < 9 ^ k := by
      have hk_eq : k = 16 * (r0 + x.length + 10) := eval_kPoly p x.length
      have ht_eq' : t = (2 * k + 1) * r0 + 1 := by
        rw [ht_eq]
        dsimp [m, r0]
        rw [eval_mPoly, eval_numRepsPoly]
      rw [ht_eq', hk_eq]
      exact acr_eight_nine_bound r0 x.length
    have hsparse : 2 * (t * bad.card) ≤ 2 ^ m := by
      have hpos9 : 0 < 9 ^ k := by positivity
      have hmul : 9 ^ k * (2 * (t * bad.card)) < 9 ^ k * 2 ^ m := by
        calc 9 ^ k * (2 * (t * bad.card))
            = 2 * t * (9 ^ k * bad.card) := by ring
          _ ≤ 2 * t * (8 ^ k * 2 ^ m) := Nat.mul_le_mul_left _ hbad
          _ = (2 * t * 8 ^ k) * 2 ^ m := by ring
          _ < 9 ^ k * 2 ^ m := Nat.mul_lt_mul_of_pos_right h2t (by positivity)
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
    have hAllFalse : ∀ ℓ < q_out.eval x.length,
        tOut p R q_in H_in (x, H_out (List.replicate x.length false, ℓ)) = false := by
      intro ℓ hℓ
      set s := H_out (List.replicate x.length false, ℓ)
      have hs_len : s.length = t * m := by
        have := (hH_out x).1 ℓ hℓ
        simpa [Polynomial.eval_mul, t, m] using this
      let sCast : Fin (t * m) → Bool := vecCast hs_len (fun i : Fin s.length => s[i.1])
      let sVec : Fin t → (Fin m → Bool) := (flattenVecEquiv t m).symm sCast
      have hs_eq : s = List.ofFn sCast := by
        dsimp [sCast]
        rw [list_ofFn_vecCast]
        apply List.ext_getElem <;> simp
      have hUncov := lautemann_sparse_uncovered bad hsparse sVec
      let z := BitstringEncoding.delimit x ++ s
      have hz_len : z.length = lenZ := by
        dsimp [z]
        rw [List.length_append, BitstringEncoding.length_delimit, hs_len, hlenZ_eq]
      have hz_hit : 2 ^ z.length ≤ 2 * (Finset.univ.filter fun u : Fin z.length → Bool =>
          tIn p R (z, List.ofFn u) = true).card := by
        have hm_le_z : m ≤ z.length := by omega
        have hproj := card_filter_projPrefix m z.length hm_le_z
          (fun u1 : Fin m → Bool => ∀ j : Fin t, vecXor (sVec j) u1 ∉ bad)
        have hsub :
            (Finset.univ.filter fun u : Fin z.length → Bool =>
              ∀ j : Fin t, vecXor (sVec j) (projPrefix m z.length hm_le_z u) ∉ bad) ⊆
            (Finset.univ.filter fun u : Fin z.length → Bool =>
              tIn p R (z, List.ofFn u) = true) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          dsimp only [tIn, z]
          rw [BitstringEncoding.undelimit_delimit]
          dsimp only
          rw [Bool.not_eq_true', checkCover, decide_eq_false_iff_not, not_exists]
          intro j ⟨hj, hr⟩
          have hu_j := hu ⟨j, hj⟩
          have hdt := drop_take_ofFn sCast ⟨j, hj⟩
          rw [← hs_eq] at hdt
          change ((s.drop (j * m)).take m) = List.ofFn (sVec ⟨j, hj⟩) at hdt
          have htake := take_ofFn_eq_ofFn_projPrefix hm_le_z u
          rw [hdt, htake, zipWith_xor_ofFn] at hr
          apply hu_j
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          rw [hr]
          decide
        have hcard := Finset.card_le_card hsub
        have hpow_z : 2 ^ z.length = 2 ^ m * 2 ^ (z.length - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_le_z]
        rw [hpow_z]
        calc 2 ^ m * 2 ^ (z.length - m)
            ≤ (2 * (Finset.univ.filter fun u1 : Fin m → Bool =>
                ∀ j : Fin t, vecXor (sVec j) u1 ∉ bad).card) * 2 ^ (z.length - m) :=
              Nat.mul_le_mul_right _ hUncov
          _ = 2 * ((Finset.univ.filter fun u1 : Fin m → Bool =>
                ∀ j : Fin t, vecXor (sVec j) u1 ∉ bad).card * 2 ^ (z.length - m)) := by ring
          _ = 2 * (Finset.univ.filter fun u : Fin z.length → Bool =>
                ∀ j : Fin t, vecXor (sVec j) (projPrefix m z.length hm_le_z u) ∉ bad).card := by
              rw [hproj]
          _ ≤ 2 * (Finset.univ.filter fun u : Fin z.length → Bool =>
                tIn p R (z, List.ofFn u) = true).card := Nat.mul_le_mul_left 2 hcard
      obtain ⟨i, hi_lt, hi_true⟩ := (hH_in z).2 hz_hit
      have hi_lt' : i < q_in.eval lenZ := by rwa [← hz_len]
      have htIn_true : tIn p R (z, H_in (List.replicate lenZ false, i)) = true := by
        simpa [hz_len] using hi_true
      dsimp only [tIn, z] at htIn_true
      rw [BitstringEncoding.undelimit_delimit] at htIn_true
      dsimp only at htIn_true
      rw [Bool.not_eq_true'] at htIn_true
      dsimp only [tOut]
      rw [decide_eq_false_iff_not, not_forall]
      refine ⟨i, fun h => ?_⟩
      have hcov := h hi_lt'
      change checkCover p R x s (H_in (List.replicate lenZ false, i)) = true at hcov
      rw [htIn_true] at hcov
      exact Bool.noConfusion hcov
    dsimp only [decider]
    rw [decide_eq_false_iff_not, not_exists]
    intro ℓ ⟨hℓ_lt, hℓ_true⟩
    have hf := hAllFalse ℓ hℓ_lt
    rw [hf] at hℓ_true
    exact Bool.noConfusion hℓ_true
  · -- Case L x = true
    rw [hLx] at hbad
    let A := Finset.univ.filter fun v : Fin m → Bool => rAmp p R (x, List.ofFn v) = true
    let bad := Finset.univ.filter fun v : Fin m → Bool => rAmp p R (x, List.ofFn v) ≠ true
    have hCompl : A.card + bad.card = 2 ^ m := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m → Bool))) (p := fun v => rAmp p R (x, List.ofFn v) = true)
      have hUniv : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hUniv] at h
      exact h
    have hDiffEq : 2 ^ m - A.card = bad.card := by omega
    have hk12 : 12 ≤ k := by
      have := eval_kPoly p x.length
      omega
    have h4bad : 4 * bad.card ≤ 2 ^ m := by
      have h48 := four_eight_lt_nine k hk12
      have hmul : 9 ^ k * (4 * bad.card) < 9 ^ k * 2 ^ m := by
        calc 9 ^ k * (4 * bad.card)
            = 4 * (9 ^ k * bad.card) := by ring
          _ ≤ 4 * (8 ^ k * 2 ^ m) := Nat.mul_le_mul_left 4 hbad
          _ = (4 * 8 ^ k) * 2 ^ m := by ring
          _ < 9 ^ k * 2 ^ m := Nat.mul_lt_mul_of_pos_right h48 (by positivity)
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
    have hDense : 2 * (2 ^ m * (2 ^ m - A.card) ^ t) < (2 ^ m) ^ t := by
      rw [hDiffEq]
      have hpow4 : (4 * bad.card) ^ t ≤ (2 ^ m) ^ t := Nat.pow_le_pow_left h4bad t
      have h2m_lt : 2 * 2 ^ m < 4 ^ t := by
        rw [ht_eq, pow_succ]
        have h24 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide : 2 ≤ 4) m
        have hpos2 : 0 < 2 ^ m := by positivity
        omega
      have hmul : 4 ^ t * (2 * (2 ^ m * bad.card ^ t)) < 4 ^ t * (2 ^ m) ^ t := by
        calc 4 ^ t * (2 * (2 ^ m * bad.card ^ t))
            = (2 * 2 ^ m) * (4 * bad.card) ^ t := by rw [mul_pow]; ring
          _ ≤ (2 * 2 ^ m) * (2 ^ m) ^ t := Nat.mul_le_mul_left _ hpow4
          _ < 4 ^ t * (2 ^ m) ^ t := Nat.mul_lt_mul_of_pos_right h2m_lt (by positivity)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hCov := lautemann_cover_half A hDense
    have htm_eq : (tPoly p * mPoly p).eval x.length = t * m := by
      simp [t, m]
    have hOutHit : 2 ^ (tPoly p * mPoly p).eval x.length ≤
        2 * (Finset.univ.filter fun s : Fin ((tPoly p * mPoly p).eval x.length) → Bool =>
          tOut p R q_in H_in (x, List.ofFn s) = true).card := by
      let e := flattenVecEquiv t m
      have hPowTM : 2 ^ (tPoly p * mPoly p).eval x.length = (2 ^ m) ^ t := by
        rw [htm_eq, mul_comm, pow_mul]
      rw [hPowTM]
      have hcard_bij :
          (Finset.univ.filter fun s : Fin t → (Fin m → Bool) =>
            ∀ u : Fin m → Bool, ∃ j : Fin t, vecXor (s j) u ∈ A).card ≤
          (Finset.univ.filter fun s : Fin ((tPoly p * mPoly p).eval x.length) → Bool =>
            tOut p R q_in H_in (x, List.ofFn s) = true).card := by
        refine Finset.card_le_card_of_injOn (fun s => vecCast htm_eq.symm (e s)) ?_ ?_
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          dsimp only [tOut]
          rw [decide_eq_true_eq]
          intro i hi
          set ui := H_in (List.replicate lenZ false, i)
          have hui_len : ui.length = lenZ := by
            have h1 := (hH_in (List.replicate lenZ false)).1 i (by
              simpa [List.length_replicate] using hi)
            simpa [List.length_replicate] using h1
          have hm_le_ui : m ≤ ui.length := by rw [hui_len]; exact hm_le_lenZ
          let u : Fin m → Bool := fun a => ui[a.1]'(Nat.lt_of_lt_of_le a.2 hm_le_ui)
          obtain ⟨j, hj⟩ := hs u
          dsimp only [checkCover]
          rw [decide_eq_true_eq]
          refine ⟨j.1, j.2, ?_⟩
          rw [list_ofFn_vecCast]
          have hdt := drop_take_ofFn (e s) j
          rw [e.symm_apply_apply] at hdt
          have hut : ui.take m = List.ofFn u := take_eq_ofFn_listToVec ui hm_le_ui
          change rAmp p R (x, List.zipWith Bool.xor
            (((List.ofFn (e s)).drop (j.1 * m)).take m) (ui.take m)) = true
          rw [hdt, hut, zipWith_xor_ofFn]
          exact (Finset.mem_filter.mp hj).2
        · intro s1 _ s2 _ h
          exact e.injective (vecCast_injective htm_eq.symm h)
      exact le_trans hCov (Nat.mul_le_mul_left 2 hcard_bij)
    obtain ⟨ℓ, hℓ_lt, hℓ_true⟩ := (hH_out x).2 hOutHit
    dsimp only [decider]
    rw [decide_eq_true_eq]
    exact ⟨ℓ, hℓ_lt, hℓ_true⟩

end OMA.ACRComb


namespace OMA.ACRPoly

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.ACRComb

private lemma decide_exists_lt_succ (P : ℕ → Bool) (j : ℕ) :
    decide (∃ i < j + 1, P i = true) = (decide (∃ i < j, P i = true) || P j) := by
  by_cases h1 : ∃ i < j, P i = true
  · have h2 : ∃ i < j + 1, P i = true := let ⟨i, hi, hp⟩ := h1; ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    rw [decide_eq_true h2, decide_eq_true h1, Bool.true_or]
  · cases hp : P j
    · have h2 : ¬ ∃ i < j + 1, P i = true := by
        rintro ⟨i, hi, hpi⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hij | rfl
        · exact h1 ⟨i, hij, hpi⟩
        · rw [hp] at hpi; exact Bool.noConfusion hpi
      rw [decide_eq_false h2, decide_eq_false h1, Bool.false_or]
    · have h2 : ∃ i < j + 1, P i = true := ⟨j, Nat.lt_succ_self j, hp⟩
      rw [decide_eq_true h2, decide_eq_false h1, Bool.false_or]

private lemma decide_forall_lt_succ (P : ℕ → Bool) (j : ℕ) :
    decide (∀ i < j + 1, P i = true) = (decide (∀ i < j, P i = true) && P j) := by
  by_cases h1 : ∀ i < j, P i = true
  · cases hp : P j
    · have h2 : ¬ ∀ i < j + 1, P i = true := fun h => by
        have := h j (Nat.lt_succ_self j); rw [hp] at this; exact Bool.noConfusion this
      rw [decide_eq_false h2, decide_eq_true h1, Bool.true_and]
    · have h2 : ∀ i < j + 1, P i = true := fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hij | rfl
        · exact h1 i hij
        · exact hp
      rw [decide_eq_true h2, decide_eq_true h1, Bool.true_and]
  · have h2 : ¬ ∀ i < j + 1, P i = true := fun h =>
      h1 (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [decide_eq_false h2, decide_eq_false h1, Bool.false_and]

lemma isPolyTime_rAmp (p : Polynomial ℕ) {R : (List Bool × List Bool) → Bool} (hR : IsPolyTime R) :
    IsPolyTime (rAmp p R) := by
  let step : (List Bool × List Bool) × (List Bool × ℕ) → (List Bool × List Bool) × (List Bool × ℕ) :=
    fun st =>
      let x := st.1.1
      let r0_u := st.1.2
      let r_rem := st.2.1
      let cnt := st.2.2
      let blk := r_rem.take r0_u.length
      ((x, r0_u), (r_rem.drop r0_u.length, if R (x, blk) then cnt + 1 else cnt))
  have hstep : IsPolyTime step := by
    let getX : IsPolyTime (fun st : (List Bool × List Bool) × (List Bool × ℕ) => st.1.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_fst
    let getR0 : IsPolyTime (fun st : (List Bool × List Bool) × (List Bool × ℕ) => st.1.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_fst
    let getRem : IsPolyTime (fun st : (List Bool × List Bool) × (List Bool × ℕ) => st.2.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_snd
    let getCnt : IsPolyTime (fun st : (List Bool × List Bool) × (List Bool × ℕ) => st.2.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_snd
    let getBlk := isPolyTime_comp' isPolyTime_takeList (isPolyTime_pair getRem getR0)
    refine isPolyTime_pair (isPolyTime_pair getX getR0) (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_dropList (isPolyTime_pair getRem getR0))
      (isPolyTime_ite (isPolyTime_comp' hR (isPolyTime_pair getX getBlk))
        (isPolyTime_comp' isPolyTime_natSucc getCnt) getCnt))
  have hsz : ∀ st : (List Bool × List Bool) × (List Bool × ℕ),
      (bitEncode (step st)).length ≤ (bitEncode st).length + 1 := by
    rintro ⟨⟨x, r0_u⟩, r_rem, cnt⟩
    have hc := length_encodeNat_succ cnt
    have hd : (r_rem.drop r0_u.length).length ≤ r_rem.length := by
      simp only [List.length_drop]; omega
    change (delimit (bitEncode (x, r0_u)) ++
        (delimit (bitEncode (r_rem.drop r0_u.length)) ++
          Computability.encodeNat (if R (x, r_rem.take r0_u.length) then cnt + 1 else cnt))).length ≤
      (delimit (bitEncode (x, r0_u)) ++
        (delimit (bitEncode r_rem) ++ Computability.encodeNat cnt)).length + 1
    have hbl : ∀ l₁ l₂ : List Bool, l₁.length ≤ l₂.length →
        (bitEncode l₁).length ≤ (bitEncode l₂).length := by
      intro l₁ l₂ h
      have e1 : (bitEncode l₁).length = 3 * l₁.length := bitEncode_list_bool_length l₁
      have e2 : (bitEncode l₂).length = 3 * l₂.length := bitEncode_list_bool_length l₂
      omega
    have hdl := hbl _ _ hd
    split <;> simp only [List.length_append, length_delimit] <;> omega
  have hiter := isPolyTime_iterate step hstep 1 hsz
  have hrun : ∀ (x r0_u r : List Bool) (j : ℕ),
      step^[j] ((x, r0_u), (r, 0)) =
        ((x, r0_u), (r.drop (j * r0_u.length),
          ((Finset.range j).filter fun i =>
            R (x, (r.drop (i * r0_u.length)).take r0_u.length) = true).card)) := by
    intro x r0_u r j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Finset.range_add_one, Finset.filter_insert]
      dsimp only [step]
      have hdrop : (r.drop (j * r0_u.length)).drop r0_u.length = r.drop ((j + 1) * r0_u.length) := by
        rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      rw [hdrop]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
  have hinit : IsPolyTime (fun p0 : List Bool × List Bool =>
      (((p0.1, List.replicate (p.eval p0.1.length) false), (p0.2, (0 : ℕ))),
        List.replicate ((numRepsPoly p).eval p0.1.length) false)) :=
    isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair isPolyTime_fst (isPolyTime_comp' (isPolyTime_unaryPoly p) isPolyTime_fst))
        (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)))
      (isPolyTime_comp' (isPolyTime_unaryPoly (numRepsPoly p)) isPolyTime_fst)
  have hk : IsPolyTime (fun p0 : List Bool × List Bool => (kPoly p).eval p0.1.length) := by
    simpa only [List.length_replicate] using
      isPolyTime_comp' isPolyTime_listLength (isPolyTime_comp' (isPolyTime_unaryPoly (kPoly p)) isPolyTime_fst)
  have hcnt : IsPolyTime (fun p0 : List Bool × List Bool =>
      ((step^[((numRepsPoly p).eval p0.1.length)] ((p0.1, List.replicate (p.eval p0.1.length) false), (p0.2, 0))).2.2)) := by
    have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' hiter hinit))
    simpa [List.length_replicate] using h
  have hall := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair hk hcnt)
  convert hall using 1
  funext ⟨x, r⟩
  simp [hrun, rAmp]

lemma isPolyTime_checkCoverPair (p : Polynomial ℕ) {R : (List Bool × List Bool) → Bool}
    (hR : IsPolyTime R) :
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool => checkCover p R q.1.1 q.1.2 q.2) := by
  have hrAmp := isPolyTime_rAmp p hR
  let step : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) →
      (List Bool × (List Bool × List Bool)) × (List Bool × Bool) :=
    fun st =>
      let x := st.1.1
      let u_pref := st.1.2.1
      let m_u := st.1.2.2
      let s_rem := st.2.1
      let acc := st.2.2
      let blk := s_rem.take m_u.length
      let xored := List.zipWith Bool.xor blk u_pref
      ((x, (u_pref, m_u)), (s_rem.drop m_u.length, acc || rAmp p R (x, xored)))
  have hstep : IsPolyTime step := by
    let getX : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.1.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_fst
    let getUM : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.1.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_fst
    let getUPref : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.1.2.1) :=
      isPolyTime_comp' isPolyTime_fst getUM
    let getMU : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.1.2.2) :=
      isPolyTime_comp' isPolyTime_snd getUM
    let getSRem : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.2.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_snd
    let getAcc : IsPolyTime (fun st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool) => st.2.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_snd
    let getBlk := isPolyTime_comp' isPolyTime_takeList (isPolyTime_pair getSRem getMU)
    let getXored := isPolyTime_comp' isPolyTime_xorBits (isPolyTime_pair getBlk getUPref)
    refine isPolyTime_pair (isPolyTime_pair getX getUM) (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_dropList (isPolyTime_pair getSRem getMU))
      (isPolyTime_comp' isPolyTime_boolOr
        (isPolyTime_pair getAcc (isPolyTime_comp' hrAmp (isPolyTime_pair getX getXored)))))
  have hsz : ∀ st : (List Bool × (List Bool × List Bool)) × (List Bool × Bool),
      (bitEncode (step st)).length ≤ (bitEncode st).length + 0 := by
    rintro ⟨⟨x, u_pref, m_u⟩, s_rem, acc⟩
    change (delimit (bitEncode (x, (u_pref, m_u))) ++
        (delimit (bitEncode (s_rem.drop m_u.length)) ++ [acc || _])).length ≤
      (delimit (bitEncode (x, (u_pref, m_u))) ++
        (delimit (bitEncode s_rem) ++ [acc])).length + 0
    have hdl : (bitEncode (s_rem.drop m_u.length)).length ≤ (bitEncode s_rem).length := by
      have e1 := bitEncode_list_bool_length (s_rem.drop m_u.length)
      have e2 := bitEncode_list_bool_length s_rem
      simp only [List.length_drop] at e1
      omega
    simp only [List.length_append, length_delimit, List.length_singleton]
    omega
  have hiter := isPolyTime_iterate step hstep 0 hsz
  have hrun : ∀ (x u_pref m_u s : List Bool) (j : ℕ),
      step^[j] ((x, (u_pref, m_u)), (s, false)) =
        ((x, (u_pref, m_u)), (s.drop (j * m_u.length),
          decide (∃ i < j, rAmp p R (x, List.zipWith Bool.xor
            ((s.drop (i * m_u.length)).take m_u.length) u_pref) = true))) := by
    intro x u_pref m_u s j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      have hdrop : (s.drop (j * m_u.length)).drop m_u.length = s.drop ((j + 1) * m_u.length) := by
        rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      rw [hdrop, decide_exists_lt_succ]
  have hX : IsPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have hS : IsPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have hU : IsPolyTime (fun q : (List Bool × List Bool) × List Bool => q.2) :=
    isPolyTime_snd
  have hmU := isPolyTime_comp' (isPolyTime_unaryPoly (mPoly p)) hX
  have huPref := isPolyTime_comp' isPolyTime_takeList (isPolyTime_pair hU hmU)
  have hinit := isPolyTime_pair
    (isPolyTime_pair (isPolyTime_pair hX (isPolyTime_pair huPref hmU)) (isPolyTime_pair hS (isPolyTime_const false)))
    (isPolyTime_comp' (isPolyTime_unaryPoly (tPoly p)) hX)
  have hall := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' hiter hinit))
  convert hall using 1
  funext ⟨⟨x, s⟩, u⟩
  simp [hrun, checkCover]

lemma isPolyTime_tIn (p : Polynomial ℕ) {R : (List Bool × List Bool) → Bool} (hR : IsPolyTime R) :
    IsPolyTime (tIn p R) := by
  have hcc := isPolyTime_checkCoverPair p hR
  have hdec : IsPolyTime (fun q : List Bool × List Bool =>
      match BitstringEncoding.undelimit q.1 with
      | none => (false, ([], []))
      | some p0 => (true, p0)) :=
    isPolyTime_comp' isPolyTime_undelimitDecode (isPolyTime_fst (α := List Bool) (β := List Bool))
  have hcond := isPolyTime_ite (isPolyTime_comp' isPolyTime_fst hdec)
    (isPolyTime_comp' isPolyTime_boolNot
      (isPolyTime_comp' hcc (isPolyTime_pair (isPolyTime_comp' isPolyTime_snd hdec) isPolyTime_snd)))
    (isPolyTime_const false)
  convert hcond using 1
  funext ⟨z, u⟩
  dsimp only [tIn]
  cases BitstringEncoding.undelimit z <;> rfl

lemma isPolyTime_tOut (p : Polynomial ℕ) {R : (List Bool × List Bool) → Bool} (hR : IsPolyTime R)
    (q_in : Polynomial ℕ) {H_in : (List Bool × ℕ) → List Bool} (hH_in : IsPolyTime H_in) :
    IsPolyTime (tOut p R q_in H_in) := by
  have hcc := isPolyTime_checkCoverPair p hR
  let step : ((List Bool × List Bool) × List Bool) × (ℕ × Bool) →
      ((List Bool × List Bool) × List Bool) × (ℕ × Bool) :=
    fun st =>
      let xs := st.1.1
      let lenZ_u := st.1.2
      let i := st.2.1
      let acc := st.2.2
      ((xs, lenZ_u), (i + 1, acc && checkCover p R xs.1 xs.2 (H_in (lenZ_u, i))))
  have hstep : IsPolyTime step := by
    let getXS : IsPolyTime (fun st : ((List Bool × List Bool) × List Bool) × (ℕ × Bool) => st.1.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_fst
    let getLenZ : IsPolyTime (fun st : ((List Bool × List Bool) × List Bool) × (ℕ × Bool) => st.1.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_fst
    let getI : IsPolyTime (fun st : ((List Bool × List Bool) × List Bool) × (ℕ × Bool) => st.2.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_snd
    let getAcc : IsPolyTime (fun st : ((List Bool × List Bool) × List Bool) × (ℕ × Bool) => st.2.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_snd
    let getU := isPolyTime_comp' hH_in (isPolyTime_pair getLenZ getI)
    refine isPolyTime_pair (isPolyTime_pair getXS getLenZ) (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_natSucc getI)
      (isPolyTime_comp' isPolyTime_boolAnd
        (isPolyTime_pair getAcc (isPolyTime_comp' hcc (isPolyTime_pair getXS getU)))))
  have hsz : ∀ st : ((List Bool × List Bool) × List Bool) × (ℕ × Bool),
      (bitEncode (step st)).length ≤ (bitEncode st).length + 2 := by
    rintro ⟨⟨xs, lenZ_u⟩, i, acc⟩
    have hi := length_encodeNat_succ i
    change (delimit (bitEncode (xs, lenZ_u)) ++
        (delimit (Computability.encodeNat (i + 1)) ++ [acc && _])).length ≤
      (delimit (bitEncode (xs, lenZ_u)) ++
        (delimit (Computability.encodeNat i) ++ [acc])).length + 2
    simp only [List.length_append, length_delimit, List.length_singleton]
    omega
  have hiter := isPolyTime_iterate step hstep 2 hsz
  have hrun : ∀ (x s lenZ_u : List Bool) (j : ℕ),
      step^[j] (((x, s), lenZ_u), (0, true)) =
        (((x, s), lenZ_u), (j,
          decide (∀ i < j, checkCover p R x s (H_in (lenZ_u, i)) = true))) := by
    intro x s lenZ_u j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      rw [decide_forall_lt_succ]
  have hinit : IsPolyTime (fun xs : List Bool × List Bool =>
      (((xs, List.replicate ((lenZPoly p).eval xs.1.length) false), (0, true)),
        List.replicate ((q_in.comp (lenZPoly p)).eval xs.1.length) false)) :=
    isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair isPolyTime_id (isPolyTime_comp' (isPolyTime_unaryPoly (lenZPoly p)) isPolyTime_fst))
        (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_const true)))
      (isPolyTime_comp' (isPolyTime_unaryPoly (q_in.comp (lenZPoly p))) isPolyTime_fst)
  have hall := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' hiter hinit))
  convert hall using 1
  funext ⟨x, s⟩
  simp [hrun, tOut, Polynomial.eval_comp]

lemma isPolyTime_decider (p : Polynomial ℕ) {R : (List Bool × List Bool) → Bool} (hR : IsPolyTime R)
    (q_in : Polynomial ℕ) {H_in : (List Bool × ℕ) → List Bool} (hH_in : IsPolyTime H_in)
    (q_out : Polynomial ℕ) {H_out : (List Bool × ℕ) → List Bool} (hH_out : IsPolyTime H_out) :
    IsPolyTime (decider p R q_in H_in q_out H_out) := by
  have htOut := isPolyTime_tOut p hR q_in hH_in
  let step : (List Bool × List Bool) × (ℕ × Bool) → (List Bool × List Bool) × (ℕ × Bool) :=
    fun st =>
      let x := st.1.1
      let repX := st.1.2
      let ℓ := st.2.1
      let acc := st.2.2
      ((x, repX), (ℓ + 1, acc || tOut p R q_in H_in (x, H_out (repX, ℓ))))
  have hstep : IsPolyTime step := by
    let getX : IsPolyTime (fun st : (List Bool × List Bool) × (ℕ × Bool) => st.1.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_fst
    let getRepX : IsPolyTime (fun st : (List Bool × List Bool) × (ℕ × Bool) => st.1.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_fst
    let getL : IsPolyTime (fun st : (List Bool × List Bool) × (ℕ × Bool) => st.2.1) :=
      isPolyTime_comp' isPolyTime_fst isPolyTime_snd
    let getAcc : IsPolyTime (fun st : (List Bool × List Bool) × (ℕ × Bool) => st.2.2) :=
      isPolyTime_comp' isPolyTime_snd isPolyTime_snd
    let getS := isPolyTime_comp' hH_out (isPolyTime_pair getRepX getL)
    refine isPolyTime_pair (isPolyTime_pair getX getRepX) (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_natSucc getL)
      (isPolyTime_comp' isPolyTime_boolOr
        (isPolyTime_pair getAcc (isPolyTime_comp' htOut (isPolyTime_pair getX getS)))))
  have hsz : ∀ st : (List Bool × List Bool) × (ℕ × Bool),
      (bitEncode (step st)).length ≤ (bitEncode st).length + 2 := by
    rintro ⟨⟨x, repX⟩, ℓ, acc⟩
    have hℓ := length_encodeNat_succ ℓ
    change (delimit (bitEncode (x, repX)) ++
        (delimit (Computability.encodeNat (ℓ + 1)) ++ [acc || _])).length ≤
      (delimit (bitEncode (x, repX)) ++
        (delimit (Computability.encodeNat ℓ) ++ [acc])).length + 2
    simp only [List.length_append, length_delimit, List.length_singleton]
    omega
  have hiter := isPolyTime_iterate step hstep 2 hsz
  have hrun : ∀ (x repX : List Bool) (j : ℕ),
      step^[j] ((x, repX), (0, false)) =
        ((x, repX), (j, decide (∃ ℓ < j, tOut p R q_in H_in (x, H_out (repX, ℓ)) = true))) := by
    intro x repX j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      rw [decide_exists_lt_succ]
  have hinit := isPolyTime_pair
    (isPolyTime_pair
      (isPolyTime_pair isPolyTime_id (isPolyTime_unaryPoly Polynomial.X))
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_const false)))
    (isPolyTime_unaryPoly q_out)
  have hall := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' hiter hinit))
  convert hall using 1
  funext x
  simp [hrun, decider]

theorem h1_proof : OMA.R_ComplexityTheory_P_eq_BPP_R6.H1 := by
  intro hsg
  refine Set.Subset.antisymm PSubsetBPP.p_subset_bpp ?_
  intro L hL
  rcases hL with ⟨p, R, hR, hprob⟩
  obtain ⟨q_in, H_in, hH_in_poly, hH_in_spec⟩ := hsg Polynomial.X (tIn p R) (isPolyTime_tIn p hR)
  have hH_in' : ∀ z : List Bool,
      (∀ i < q_in.eval z.length, (H_in (List.replicate z.length false, i)).length = z.length) ∧
      (2 ^ z.length ≤ 2 * (Finset.univ.filter fun r : Fin z.length → Bool =>
        tIn p R (z, List.ofFn r) = true).card →
        ∃ i < q_in.eval z.length, tIn p R (z, H_in (List.replicate z.length false, i)) = true) := by
    intro z
    have hz : Polynomial.X.eval z.length = z.length := Polynomial.eval_X
    refine ⟨fun i hi => by rw [(hH_in_spec z).1 i hi, hz], fun hle => (hH_in_spec z).2 ?_⟩
    refine le_trans (by rw [hz]; exact hle) (Nat.mul_le_mul_left 2 ?_)
    refine Finset.card_le_card_of_injOn (fun r => vecCast hz.symm r) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [list_ofFn_vecCast]
    · intro r1 _ r2 _ h
      exact vecCast_injective hz.symm h
  obtain ⟨q_out, H_out, hH_out_poly, hH_out_spec⟩ :=
    hsg (tPoly p * mPoly p) (tOut p R q_in H_in) (isPolyTime_tOut p hR q_in hH_in_poly)
  have hdec_poly : IsPolyTime (decider p R q_in H_in q_out H_out) :=
    isPolyTime_decider p hR q_in hH_in_poly q_out hH_out_poly
  have hdec_eq : decider p R q_in H_in q_out H_out = L :=
    funext (acr_correctness hprob q_in H_in hH_in' q_out H_out hH_out_spec)
  change IsPolyTime L
  rwa [← hdec_eq]

end OMA.ACRPoly

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R6.H1 := OMA.ACRPoly.h1_proof
