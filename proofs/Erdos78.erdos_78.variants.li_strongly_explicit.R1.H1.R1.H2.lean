import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1
import Mathlib.Data.Nat.Size
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.FinCases

/-!
A linear-time input transducer for the binary length padding used in Erdős 78.
The original-machine simulation is adapted from nijv's Apache-2.0 proof of
Erdos78.erdos_78.variants.li_strongly_explicit.R1.H2
(https://github.com/lefttosolve2/open-math-agents/pull/33695).
-/

namespace Erdos78LengthPadding

open Computability Turing Turing.TM2 StateTransition ComplexityTheory BitstringEncoding

private theorem length_encodePosNum (p : PosNum) :
    (encodePosNum p).length = p.natSize := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [encodePosNum, PosNum.natSize, ih]
  | bit1 p ih => simp [encodePosNum, PosNum.natSize, ih]

private theorem length_encodeNat (n : ℕ) :
    (encodeNat n).length = Nat.size n := by
  calc
    (encodeNat n).length = (n : Num).natSize := by
      unfold encodeNat
      cases (n : Num) with
      | zero => rfl
      | pos p => exact length_encodePosNum p
    _ = Nat.size n := by rw [Num.natSize_to_nat, Num.to_of_nat]

private def binaryPower : ℕ → PosNum
  | 0 => .one
  | k + 1 => .bit0 (binaryPower k)

private theorem cast_binaryPower (k : ℕ) : (binaryPower k : ℕ) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binaryPower, PosNum.cast_bit0, ih, pow_succ]
    omega

private theorem encodeNat_power (k : ℕ) :
    encodeNat (2 ^ k) = List.replicate k false ++ [true] := by
  conv_lhs => rw [← cast_binaryPower k]
  unfold encodeNat
  rw [PosNum.of_to_nat]
  change encodePosNum (binaryPower k) = _
  induction k with
  | zero => rfl
  | succ k ih => simp [binaryPower, encodePosNum, List.replicate_succ, ih]

private inductive PreK where
  | inp
  | bak
  deriving DecidableEq

private def preKEquiv : PreK ≃ Fin 2 where
  toFun
    | .inp => 0
    | .bak => 1
  invFun
    | ⟨0, _⟩ => .inp
    | ⟨1, _⟩ => .bak
  left_inv k := by cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private instance : Fintype PreK := Fintype.ofEquiv (Fin 2) preKEquiv.symm

private inductive PreΛ where
  | pad
  | copyRest
  | feedM
  deriving DecidableEq

private def preΛEquiv : PreΛ ≃ Fin 3 where
  toFun
    | .pad => 0
    | .copyRest => 1
    | .feedM => 2
  invFun
    | ⟨0, _⟩ => .pad
    | ⟨1, _⟩ => .copyRest
    | ⟨2, _⟩ => .feedM
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PreΛ := Fintype.ofEquiv (Fin 3) preΛEquiv.symm

private abbrev Preσ := Option Bool

private def preσInit : Preσ := none



section Wrapper

variable {f : ℕ × ℕ × ℕ → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode f)

private abbrev WK : Type := Sum PreK M.tm.K

private abbrev WΓ : WK M → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.tm.Γ k

private abbrev WΛ : Type := Sum PreΛ M.tm.Λ
private abbrev Wσ : Type := Preσ × M.tm.σ

private def liftStmt :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .push k g q => .push (Sum.inr k) (fun v => g v.2) (liftStmt q)
  | .peek k g q => .peek (Sum.inr k) (fun v o => (v.1, g v.2 o)) (liftStmt q)
  | .pop k g q => .pop (Sum.inr k) (fun v o => (v.1, g v.2 o)) (liftStmt q)
  | .load g q => .load (fun v => (v.1, g v.2)) (liftStmt q)
  | .branch g q₁ q₂ => .branch (fun v => g v.2) (liftStmt q₁) (liftStmt q₂)
  | .goto g => .goto (fun v => Sum.inr (g v.2))
  | .halt => .halt

private def preProg : PreΛ → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .pad =>
      .pop (Sum.inl .inp) (fun v o => (o, v.2)) <|
      .branch (fun v => decide (v.1 = some true))
        (.pop (Sum.inl .inp) (fun v _ => v) <|
         .push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => false) <|
         .goto (fun _ => Sum.inl .pad))
        (.push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => true) <|
         .push (Sum.inl .bak) (fun _ => false) <|
         .goto (fun _ => Sum.inl .copyRest))
  | .copyRest =>
      .pop (Sum.inl .inp) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (Sum.inl .bak) (fun v => v.1.getD false) <|
         .goto (fun _ => Sum.inl .copyRest))
        (.goto (fun _ => Sum.inl .feedM))
  | .feedM =>
      .pop (Sum.inl .bak) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (Sum.inr M.tm.k₀) (fun v => M.inputAlphabet.symm (v.1.getD false)) <|
         .goto (fun _ => Sum.inl .feedM))
        (.load (fun v => (preσInit, v.2)) <|
         .goto (fun _ => Sum.inr M.tm.main))



private def wrapProg : WΛ M → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | Sum.inl l => preProg M l
  | Sum.inr l => liftStmt M (M.tm.m l)

private abbrev wrapTM : FinTM2 where
  K := WK M
  kDecidableEq := inferInstance
  kFin := @instFintypeSum PreK M.tm.K _ M.tm.kFin
  k₀ := Sum.inl .inp
  k₁ := Sum.inr M.tm.k₁
  Γ := WΓ M
  Λ := WΛ M
  main := Sum.inl .pad
  ΛFin := @instFintypeSum PreΛ M.tm.Λ _ M.tm.ΛFin
  σ := Wσ M
  initialState := (preσInit, M.tm.initialState)
  σFin := @instFintypeProd Preσ M.tm.σ _ M.tm.σFin
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := wrapProg M

/- ### Section 3: Helper Stack Builder and Step/Simulation Lemmas -/

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hvar : c₁.var = c₂.var) (hstk : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hl; cases hvar; cases hstk; rfl

private def mkPreStk (inp bak : List Bool) (rhs : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : WK M, List (WΓ M k)
  | Sum.inl .inp => inp
  | Sum.inl .bak => bak
  | Sum.inr k => rhs k

private def emptyRhs : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkInitRhs (s : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => @dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
    (fun h => by rw [h]; exact s) (fun _ => [])

private lemma update_mkPreStk_inp (inp' inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkPreStk M inp bak rhs) (Sum.inl .inp) inp' =
      mkPreStk M inp' bak rhs := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, mkPreStk]
  | inr rk => simp [Function.update, mkPreStk]

private lemma update_mkPreStk_bak (bak' inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkPreStk M inp bak rhs) (Sum.inl .bak) bak' =
      mkPreStk M inp bak' rhs := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, mkPreStk]
  | inr rk => simp [Function.update, mkPreStk]

private lemma update_mkPreStk_inr (k₀ : M.tm.K) (v : List (M.tm.Γ k₀))
    (inp bak : List Bool) (rhs : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkPreStk M inp bak rhs) (Sum.inr k₀) v =
      mkPreStk M inp bak (Function.update rhs k₀ v) := by
  funext k; cases k with
  | inl pk => cases pk <;> simp [Function.update, mkPreStk]
  | inr rk =>
    by_cases h : rk = k₀
    · subst h; simp [Function.update, mkPreStk]
    · simp [Function.update, mkPreStk, h]

private def evalsStep {α : Type*} (step : α → Option α) {a b : α} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 where
  steps := 1
  evals_in_steps := by simpa [Function.iterate_one, flip] using h
  steps_le_m := le_refl 1

private def evalsTrans {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime step a (some b) m₁) (h₂ : EvalsToInTime step b c m₂) :
    EvalsToInTime step a c (m₂ + m₁) :=
  EvalsToInTime.trans step m₁ m₂ a b c h₁ h₂

private def evalsMono {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime step a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime step a b m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := h.steps_le_m.trans hle

private def liftCfg (c : M.tm.Cfg) : (wrapTM M).Cfg where
  l := c.l.map Sum.inr
  var := (preσInit, c.var)
  stk := mkPreStk M [] [] c.stk

private lemma stepAux_liftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    TM2.stepAux (liftStmt M q) (preσInit, v) (mkPreStk M [] [] S) =
      liftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkPreStk]
    rw [update_mkPreStk_inr]
    exact ih v (Function.update S k (g v :: S k))
  | peek k g q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkPreStk]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkPreStk]
    rw [update_mkPreStk_inr]
    exact ih (g v (S k).head?) (Function.update S k (S k).tail)
  | load g q ih =>
    dsimp only [liftStmt, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => rfl
  | halt => rfl

private lemma step_liftCfg (c : M.tm.Cfg) :
    (wrapTM M).step (liftCfg M c) = (M.tm.step c).map (liftCfg M) := by
  rcases c with ⟨l, var, stk⟩
  cases l with
  | none => rfl
  | some l =>
    exact congrArg some (stepAux_liftStmt M (M.tm.m l) var stk)

private lemma iterate_step_liftCfg (n : ℕ) (c : M.tm.Cfg) :
    (flip Option.bind (wrapTM M).step)^[n] (some (liftCfg M c)) =
      ((flip Option.bind M.tm.step)^[n] (some c)).map (liftCfg M) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [flip, Option.bind_some, step_liftCfg]
    cases h : M.tm.step c with
    | none =>
      simp only [Option.map_none]
      clear ih h c
      induction n with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        simp only [flip, Option.bind_none]
        exact ihk
    | some c' =>
      simp only [Option.map_some]
      exact ih c'

private lemma liftCfg_initList (s : List (M.tm.Γ M.tm.k₀)) :
    liftCfg M (initList M.tm s) =
      ⟨some (Sum.inr M.tm.main), (preσInit, M.tm.initialState),
        mkPreStk M [] [] (mkInitRhs M s)⟩ := by
  rfl

private lemma liftCfg_haltList (s : List (M.tm.Γ M.tm.k₁)) :
    liftCfg M (haltList M.tm s) = haltList (wrapTM M) s := by
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl pk => cases pk <;> simp [liftCfg, haltList, mkPreStk]
    | inr rk =>
      simp only [liftCfg, haltList, mkPreStk]
      by_cases hrk : rk = M.tm.k₁
      · subst hrk; simp
      · simp [hrk]

private def simulateM {s : List (M.tm.Γ M.tm.k₀)} {out : List (M.tm.Γ M.tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime M.tm s (some out) m) :
    EvalsToInTime (wrapTM M).step
      ⟨some (Sum.inr M.tm.main), (preσInit, M.tm.initialState),
        mkPreStk M [] [] (mkInitRhs M s)⟩
      (some (haltList (wrapTM M) out)) m where
  steps := h.steps
  evals_in_steps := by
    rw [← liftCfg_initList]
    have hstep := iterate_step_liftCfg M h.steps (initList M.tm s)
    change (flip Option.bind (wrapTM M).step)^[h.steps] (some (liftCfg M (initList M.tm s))) = _
    rw [hstep]
    have hev := h.evals_in_steps
    change (flip Option.bind M.tm.step)^[h.steps] (some (initList M.tm s)) =
      some (haltList M.tm out) at hev
    rw [hev, Option.map_some, liftCfg_haltList]
  steps_le_m := h.steps_le_m

private def paddedField (k : ℕ) : List Bool :=
  delimit (List.replicate k false ++ [true])

private def runRewrite (a rest bak : List Bool) (p : Preσ) :
    EvalsToInTime (wrapTM M).step
      ⟨some (Sum.inl .pad), (p, M.tm.initialState),
        mkPreStk M (delimit a ++ rest) bak (emptyRhs M)⟩
      (some ⟨some (Sum.inl .copyRest), (some false, M.tm.initialState),
        mkPreStk M rest ((paddedField a.length).reverse ++ bak) (emptyRhs M)⟩)
      (a.length + 1) := by
  induction a generalizing bak p with
  | nil =>
    refine evalsStep (wrapTM M).step ?_
    simp [FinTM2.step, wrapProg, preProg, delimit, TM2.step, TM2.stepAux, mkPreStk,
      update_mkPreStk_inp, update_mkPreStk_bak, paddedField] <;> rfl
  | cons b a ih =>
    have hstep : (wrapTM M).step
        ⟨some (Sum.inl .pad), (p, M.tm.initialState),
          mkPreStk M (delimit (b :: a) ++ rest) bak (emptyRhs M)⟩ =
        some ⟨some (Sum.inl .pad), (some true, M.tm.initialState),
          mkPreStk M (delimit a ++ rest) (false :: true :: bak) (emptyRhs M)⟩ := by
      simp [FinTM2.step, wrapProg, preProg, delimit, TM2.step, TM2.stepAux, mkPreStk,
        update_mkPreStk_inp, update_mkPreStk_bak] <;> rfl
    have hrest := ih (false :: true :: bak) (some true)
    have hcat : (paddedField a.length).reverse ++ (false :: true :: bak) =
        (paddedField (b :: a).length).reverse ++ bak := by
      simp [paddedField, List.replicate_succ, delimit, List.append_assoc]
    rw [hcat] at hrest
    exact evalsMono (evalsTrans (evalsStep _ hstep) hrest) (by simp)

private def runCopyRest (rest bak : List Bool) (p : Preσ) :
    EvalsToInTime (wrapTM M).step
      ⟨some (Sum.inl .copyRest), (p, M.tm.initialState), mkPreStk M rest bak (emptyRhs M)⟩
      (some ⟨some (Sum.inl .feedM), (none, M.tm.initialState),
        mkPreStk M [] (rest.reverse ++ bak) (emptyRhs M)⟩)
      (rest.length + 1) := by
  induction rest generalizing bak p with
  | nil =>
    refine evalsStep (wrapTM M).step ?_
    simp [FinTM2.step, wrapProg, preProg, TM2.step, TM2.stepAux, mkPreStk,
      update_mkPreStk_inp] <;> rfl
  | cons b rest ih =>
    have hstep : (wrapTM M).step
        ⟨some (Sum.inl .copyRest), (p, M.tm.initialState),
          mkPreStk M (b :: rest) bak (emptyRhs M)⟩ =
        some ⟨some (Sum.inl .copyRest), (some b, M.tm.initialState),
          mkPreStk M rest (b :: bak) (emptyRhs M)⟩ := by
      simp [FinTM2.step, wrapProg, preProg, TM2.step, TM2.stepAux, mkPreStk,
        update_mkPreStk_inp, update_mkPreStk_bak] <;> rfl
    have hrest := ih (b :: bak) (some b)
    have hcat : rest.reverse ++ (b :: bak) = (b :: rest).reverse ++ bak := by
      simp [List.append_assoc]
    rw [hcat] at hrest
    exact evalsMono (evalsTrans (evalsStep _ hstep) hrest) (by simp)



private lemma update_mkInitRhs (a : M.tm.Γ M.tm.k₀) (acc : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkInitRhs M acc) M.tm.k₀ (a :: acc) = mkInitRhs M (a :: acc) := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkInitRhs]
  · simp [Function.update, mkInitRhs, h]

private def runFeedM (bak : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) (p : Preσ) :
    EvalsToInTime (wrapTM M).step
      ⟨some (Sum.inl .feedM), (p, M.tm.initialState),
        mkPreStk M [] bak (mkInitRhs M acc)⟩
      (some ⟨some (Sum.inr M.tm.main), (preσInit, M.tm.initialState),
        mkPreStk M [] [] (mkInitRhs M (List.map M.inputAlphabet.symm bak.reverse ++ acc))⟩)
      (bak.length + 1) := by
  induction bak generalizing acc p with
  | nil =>
    refine evalsStep (wrapTM M).step ?_
    simp [FinTM2.step, wrapProg, preProg, TM2.step, TM2.stepAux, mkPreStk,
      update_mkPreStk_bak]; rfl
  | cons b s ih =>
    have h1 : (wrapTM M).step
        ⟨some (Sum.inl .feedM), (p, M.tm.initialState),
          mkPreStk M [] (b :: s) (mkInitRhs M acc)⟩ =
        some ⟨some (Sum.inl .feedM), ((some b), M.tm.initialState),
          mkPreStk M [] s (mkInitRhs M (M.inputAlphabet.symm b :: acc))⟩ := by
      simp only [FinTM2.step, wrapProg, preProg, TM2.step, TM2.stepAux, mkPreStk,
        update_mkPreStk_bak, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [update_mkPreStk_inr]
      have hmk : mkInitRhs M acc M.tm.k₀ = acc := by simp [mkInitRhs]
      rw [hmk, update_mkInitRhs]; rfl
    have h2 := ih (M.inputAlphabet.symm b :: acc) (some b)
    have hcat : List.map M.inputAlphabet.symm s.reverse ++ (M.inputAlphabet.symm b :: acc) =
        List.map M.inputAlphabet.symm (b :: s).reverse ++ acc := by
      simp [List.append_assoc]
    rw [hcat] at h2
    exact evalsMono (evalsTrans (evalsStep _ h1) h2) (by simp)

private lemma emptyRhs_eq_mkInitRhs_nil : emptyRhs M = mkInitRhs M [] := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [emptyRhs, mkInitRhs]
  · simp [emptyRhs, mkInitRhs, h]

private lemma initList_wrapTM (L : List Bool) :
    initList (wrapTM M) L =
      ⟨some (Sum.inl .pad), (preσInit, M.tm.initialState),
        mkPreStk M L [] (emptyRhs M)⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl pk => cases pk <;> simp [initList, mkPreStk]
    | inr rk => simp [initList, mkPreStk, emptyRhs]

private noncomputable def wrapComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2)) where
  tm := wrapTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := M.outputAlphabet
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 5 +
    M.time.comp (Polynomial.X + Polynomial.C 2)
  outputsFun x := by
    rcases x with ⟨n, u, v⟩
    let en := encodeNat n
    let rest := delimit (encodeNat u) ++ encodeNat v
    let L := delimit en ++ rest
    let L' := paddedField en.length ++ rest
    have henc : (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
        (2 ^ Nat.size n, u, v) = L' := by
      change delimit (encodeNat (2 ^ Nat.size n)) ++ rest = L'
      rw [encodeNat_power, ← length_encodeNat n] <;> rfl
    have hL : L.length = 2 * en.length + 1 + rest.length := by
      simp [L]
    have hL' : L'.length = L.length + 2 := by
      simp [L', paddedField, hL] <;> omega
    have h1 := runRewrite M en rest [] preσInit
    rw [List.append_nil] at h1
    have h2 := runCopyRest M rest (paddedField en.length).reverse (some false)
    have hrev : rest.reverse ++ (paddedField en.length).reverse = L'.reverse := by
      simp [L']
    rw [hrev] at h2
    have h3 := runFeedM M L'.reverse [] none
    rw [List.reverse_reverse, List.append_nil, ← emptyRhs_eq_mkInitRhs_nil] at h3
    have hpre := evalsTrans (evalsTrans h1 h2) h3
    have hM : TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun L')
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := Bool)).encode
            (f (2 ^ Nat.size n, u, v))))) (M.time.eval L'.length) := by
      simpa only [henc] using M.outputsFun (2 ^ Nat.size n, u, v)
    have hfull := evalsTrans hpre (simulateM M hM)
    change TM2OutputsInTime (wrapTM M) (List.map id L)
      (some (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := Bool)).encode (f (2 ^ Nat.size n, u, v)))))
      ((Polynomial.C 2 * Polynomial.X + Polynomial.C 5 +
        M.time.comp (Polynomial.X + Polynomial.C 2)).eval L.length)
    rw [List.map_id]
    unfold TM2OutputsInTime
    rw [initList_wrapTM]
    apply evalsMono hfull
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, hL', List.length_reverse] <;> omega

end Wrapper

end Erdos78LengthPadding

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.H2 := by
  intro f hf
  rcases hf with ⟨M⟩
  exact ⟨Erdos78LengthPadding.wrapComputable M⟩
