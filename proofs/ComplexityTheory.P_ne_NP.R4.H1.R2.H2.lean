import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2
import Mathlib

-- Credit: @NotoriousPyro

/-! Amplify weak inversion hardness to strong inversion hardness at all sufficiently large lengths.
The FinTM2 combinators reuse the Apache-2.0 Left to Solve proofs by stochastic-parrot-ftw
and contributors in ComplexityTheory.P_eq_BPP.R1 and ComplexityTheory.P_eq_BPP.R1.H2
at 656751016ccd101f2101b6c4e7a788b754f8814c. -/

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
      Function.update (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      Function.update (mk i a S) (Sum.inr k) v = mk i a (Function.update S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [Function.update, mk]
    · simp [Function.update, mk]
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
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
    have hs : Function.Semiconj (Option.map liftCfg) (flip bind tm.step) (flip bind N.step) := by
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
          (Function.update S tm.k₀ (e.symm c :: S tm.k₀))) := by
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
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [Nat.add_comm] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState,
          Function.update S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [Function.update_self, Function.update_idem] at this
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [Function.update_of_ne h, dif_neg h]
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
    change (flip bind N.step)^[n] (Option.map liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (Option.map liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : ∃ n ≤ (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length,
      (flip bind N.step)^[n] (some (initList N (BitstringEncoding.delimit s ++ t))) =
        some (haltList N (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))) := by
    rw [initList_N]
    have h1 := parse_run s t [] none (fun _ => [])
    have h2 := erase_run t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M (M.outputsFun p.1)
    have hcfg : (List.map e.symm (s.reverse ++ [])).reverse ++ [] =
        List.map e.invFun s := by
      simp [List.map_reverse, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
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
    letI := tm.ΛFin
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

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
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

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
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
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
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
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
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


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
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
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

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
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]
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
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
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
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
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

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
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
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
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
  have run_all (s : List Bool) :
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
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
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
    have h2 := run_cmp a b false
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

private theorem iterate_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => Nat.succ^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness


/- A linear-time machine for appending two lists in the pinned encoding. -/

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
      .branch Option.isSome
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch Option.isSome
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
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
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
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [List.reverse_cons, encode_append, encode_cons, List.append_assoc]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [List.append_nil] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (List.map id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (List.map id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.reverse_append, List.reverse_reverse, List.append_nil] using path
  · change n ≤ (Polynomial.X + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [List.length_append, List.length_reverse] at hn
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
      .branch Option.isSome
        (.pop 0 (fun _ v => v) <|
          .pop 0 (fun old _ => old) <|
          .branch (· == some true)
            (.pop 0 (fun _ v => v) <|
              .branch Option.isSome
                (.pop 0 (fun _ v => v) <|
                  .pop 0 (fun old _ => old) <|
                  .pop 0 (fun old _ => old) <|
                  skipTwo (.push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0)))
                separator)
            separator)
        separator
  else
    .pop 1 (fun _ v => v) <|
      .branch Option.isSome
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
    Function.update (stateLists input buffer) 0 next = stateLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_one (input buffer next : List Bool) :
    Function.update (stateLists input buffer) 1 next = stateLists input next := by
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
    simp only [splitField, List.reverse_cons, List.append_assoc, List.singleton_append]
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
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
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
            time := Polynomial.X + 2, outputsFun := fun raw => ?_ }⟩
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
    change (flip bind fieldMachine.step)^[n] (some (initList fieldMachine (List.map id (bitEncode raw)))) =
      some (haltList fieldMachine (List.map id (delimit (bitEncode (splitField raw).1) ++ bitEncode (splitField raw).2)))
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.append_nil, List.reverse_reverse] using path
  · change n ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode raw).length
    simp only [List.append_nil, List.length_reverse] at hn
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
      .branch Option.isSome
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
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      bitEncode_append, List.append_assoc]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (List.map id (bitEncode input))
    (some (List.map id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [List.map_id]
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
    simpa only [List.append_nil] using blockRun expand input [] none
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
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
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ih]
      simp only [block, if_true, List.reverse_cons, List.append_assoc, List.singleton_append]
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
    simp only [List.foldl_cons, List.length_cons, index, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih, pow_succ]
    ring

theorem index_cons (b : Bool) (addr : List Bool) :
    index (b::addr) = 2^addr.length * cond b 1 0 + index addr := by
  simpa only [index, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using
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
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (digit n b)).trans ?_
    rw [encode_digit]
    split <;> simp <;> omega

/-- The binary encoding needs at most one bit per input address bit. -/
theorem index_encodedLength_le (input : List Bool) :
    (encodeNat (StreamingAddresses.index input)).length ≤ input.length := by
  change (encodeNat (input.foldl digit 0)).length ≤ input.length
  have hz : (encodeNat 0).length = 0 := rfl
  simpa only [hz, Nat.add_zero] using encode_fold_bound input 0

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
    rw [List.length_cons, iterate_succ_apply]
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
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (encodeNat (input.foldl digit 0)))) _
  simp only [List.map_id]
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
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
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
      .branch Option.isSome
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
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (b :: rest) output)) = _
    rw [step_bit, ih, List.reverse_cons, encode_snoc, List.append_assoc]
    rfl

/-- Convert a canonical natural to its minimal big-endian bit list. -/
theorem isPolyTime_reverse_bitEncode_nat :
    IsPolyTime (fun k : ℕ => (bitEncode k).reverse) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (bitEncode (bitEncode input).reverse))) _
  simp only [List.map_id]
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
    simpa only [List.append_nil] using run (bitEncode input) [] none
  · change (bitEncode input).length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl]

private theorem index_snoc (xs : List Bool) (b : Bool) :
    StreamingAddresses.index (xs ++ [b]) = 2 * StreamingAddresses.index xs + cond b 1 0 := by
  simp [StreamingAddresses.index, List.foldl_append]

private theorem index_pos (p : PosNum) :
    StreamingAddresses.index (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_false, Nat.add_zero,
      PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_true, PosNum.cast_bit1,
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
    let addr := List.replicate (width - (bitEncode k).length) false ++ (bitEncode k).reverse
    addr.length = width ∧ StreamingAddresses.index addr = k := by
  have hPad (n : ℕ) (xs : List Bool) :
      StreamingAddresses.index (List.replicate n false ++ xs) = StreamingAddresses.index xs := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, StreamingAddresses.index_cons, ih]
  dsimp only
  constructor
  · simp only [List.length_append, List.length_replicate, List.length_reverse]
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
theorem isPolyTime_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (List.map id (bitEncode input))
    (some (List.map id (bitEncode input.tail))) _
  simp only [List.map_id, Polynomial.eval_one]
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
  simp only [List.append_assoc, List.singleton_append]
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
    simp only [List.length_cons, ih]
    omega

theorem encode_length (a b c : List Bool) :
    (encode (a,b,c)).length = 3*a.length + 3*b.length + 3*c.length + 2 := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, bitEncode_length]
  omega

theorem isPolyTime_bitEncode : IsPolyTime (bitEncode : List Bool → List Bool) := by
  simpa only [List.reverse_reverse, Function.comp_apply] using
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
  simpa only [encode, List.append_assoc] using h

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

theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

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

/- From R1RawEncodingMachine. -/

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
    .pop 1 (fun _ b => b) (.branch Option.isSome (emit (!framedInput)) (.load (fun _ => none) .halt))
  else
    .pop 0 (fun _ b => b) (.branch Option.isSome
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
    Function.update (stackData a b c) 0 x = stackData x b c := by
  funext k
  fin_cases k <;> rfl

private theorem upd1 (a b c x : List Bool) :
    Function.update (stackData a b c) 1 x = stackData a x c := by
  funext k
  fin_cases k <;> rfl

private theorem upd2 (a b c x : List Bool) :
    Function.update (stackData a b c) 2 x = stackData a b x := by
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
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_read_end framed scratch output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output)) = _
    rw [step_read, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem write_run (framed : Bool) (xs output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some true) [] xs output)) =
      some (cfg framed none [] [] (repr (!framed) xs.reverse ++ output)) := by
  induction xs generalizing output with
  | nil =>
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_write_end framed output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some true) [] (b::xs) output)) = _
    rw [step_write, ih, List.reverse_cons, repr_append, List.append_assoc]

private theorem repr_length (framed : Bool) (xs : List Bool) : xs.length ≤ (repr framed xs).length := by
  cases framed
  · rfl
  · induction xs with
    | nil => decide
    | cons b xs ih =>
      change (b::xs).length ≤ (true::b::false::bitEncode xs).length
      change xs.length ≤ (bitEncode xs).length at ih
      simp only [List.length_cons] at *
      omega

noncomputable def reframe (framed : Bool) : TM2ComputableInPolyTime (repr framed) (repr (!framed)) (id : List Bool → List Bool) where
  tm := machine framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+2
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
    change TM2OutputsInTime (machine framed) (List.map id (repr framed xs))
      (some (List.map id (repr (!framed) xs))) _
    simp only [List.map_id]
    refine ⟨⟨(xs.length+1)+(xs.length+1), ?_⟩, ?_⟩
    · change (flip bind (machine framed).step)^[(xs.length+1)+(xs.length+1)]
        (some (initList (machine framed) (repr framed xs))) =
        some (haltList (machine framed) (repr (!framed) xs))
      rw [hi, ho, Function.iterate_add_apply, read_run, List.append_nil]
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        write_run framed xs.reverse []
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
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
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (bitEncode (f a))))
    (raw.time.eval (bitEncode a).length)
  have h := raw.outputsFun a
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (transform (bitEncode a))))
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
  exact (List.append_nil _).symm

end OMA.R1RawEncodingMachine

/- From R4InverterEncoding. -/

/- The exact R4 inverter encoding and its remaining input adapter boundary. -/
namespace OMA.R4InverterEncoding
open ComplexityTheory Turing BitstringEncoding OMA.PolyTimeLib OMA.R1RawEncodingMachine

abbrev ExactInput := ℕ × List Bool × List Bool
abbrev TypedInput := List Bool × List Bool × List Bool

def enc (p : ExactInput) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def unary (p : ExactInput) : TypedInput := (List.replicate p.1 true,p.2)

def canonicalInverter (g : TypedInput → List Bool) (p : ExactInput) : List Bool := g (unary p)

/-- The only missing front end is a timed converter from the exact ternary input
    to the standard typed Bool encoding. Output unframing is already available. -/
theorem typed_to_exact_of_adapter (g : TypedInput → List Bool) (hg : IsPolyTime g)
    (adapter : Nonempty (TM2ComputableInPolyTime enc bitEncode unary)) :
    Nonempty (TM2ComputableInPolyTime enc id (canonicalInverter g)) := by
  obtain ⟨A⟩ := adapter
  obtain ⟨G⟩ := hg
  obtain ⟨ag⟩ := tm2_comp A G
  have framed : TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) id id := by
    exact reframe true
  obtain ⟨all⟩ := tm2_comp ag framed
  exact ⟨all⟩

end OMA.R4InverterEncoding

/- From R1CanonicalSplitMachine. -/

/- Strict parsing of a `BitstringEncoding.delimit` field. -/

namespace R1CanonicalSplitMachine
open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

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
    .pop 0 (fun _ v => v) <| .branch Option.isSome
      (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
       .branch (· == some true)
         (.pop 0 (fun _ v => v) <| .branch Option.isSome
           (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
            .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
           error)
         separator)
      error
  else if label = 1 then
    .pop 1 (fun _ v => v) <| .branch Option.isSome
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) <| .goto (fun _ => 1))
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) .halt)
  else
    .pop 1 (fun _ v => v) <| .branch Option.isSome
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
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k; fin_cases k <;> rfl
private theorem update_one (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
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
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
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
    simp only [undelimit, List.append_nil, List.length_cons]
    simpa using h
  | [true] =>
    have run := rIn_trans (rIn_single (step_short buffer)) (run_discard buffer)
    simp only [undelimit, List.length_cons, List.length_nil]
    exact rIn_mono run (by omega)
  | true :: b :: rest =>
    have run := rIn_trans (rIn_single (step_next b rest buffer)) (run_from rest (b::buffer))
    cases hu : undelimit rest with
    | none =>
      simp only [undelimit, hu, Option.map_none, List.length_cons] at *
      exact rIn_mono run (by omega)
    | some p =>
      rcases p with ⟨payload,suffix⟩
      simp only [undelimit, hu, Option.map_some, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] at *
      exact rIn_mono run (by omega)
termination_by raw.length

/-- Strict delimiter splitting is linear-time in the canonical encoding of
the raw Boolean input. -/
theorem isPolyTime_split : IsPolyTime split := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X+3
            outputsFun := fun raw => ?_ }⟩
  exact Classical.choice (by
    have h := run_from raw []
    obtain ⟨t, ht, run⟩ := h
    refine ⟨⟨⟨t, ?_⟩, ?_⟩⟩
    · have hi (l : List Bool) : initList machine l = cfg (some 0) l [] := by
        simp only [initList, cfg, machine]; rfl
      have ho (l : List Bool) : haltList machine l = cfg none l [] := by
        simp only [haltList, cfg, machine]; rfl
      change (flip bind machine.step)^[t] (some (initList machine (List.map id (bitEncode raw)))) =
        some (haltList machine (List.map id (bitEncode (split raw))))
      rw [List.map_id, List.map_id, hi, ho]
      cases hu : undelimit raw with
      | none => simpa [split, hu, bitEncode, BitstringEncoding.toEncoding, delimit] using run
      | some p =>
        rcases p with ⟨payload,rest⟩
        simpa [split, hu, bitEncode, BitstringEncoding.toEncoding] using run
    · change t ≤ (Polynomial.X+3 : Polynomial ℕ).eval (bitEncode raw).length
      have size : ∀ xs : List Bool, xs.length ≤ (bitEncode xs).length := by
        intro xs
        induction xs with
        | nil => simp [bitEncode, BitstringEncoding.toEncoding]
        | cons b xs ih => simp only [encode_cons, List.length_cons]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      simp only [List.length_nil, Nat.add_zero] at ht
      have hsize := size raw
      omega)


end R1CanonicalSplitMachine

/- From R1BoundedIteration. -/

/- A finite-state TM2 loop with a polynomial bound on every intermediate encoding.
The machine and its simulation lemmas come from the Apache-2.0 Left to Solve
proofs for ComplexityTheory.P_eq_BPP.R1.H2.
-/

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
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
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
      · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add,
          List.length_reverse, Function.iterate_zero_apply] at hn size ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hsa : ∀ i ≤ u.length, (bitEncode (s^[i] (s a))).length ≤ Lb := by
        intro i hi
        simpa only [Function.iterate_succ_apply] using hL (i+1) (by simpa using hi)
      have ha' : (bitEncode a).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hL 0 (Nat.zero_le _)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hsa 0 (Nat.zero_le _)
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
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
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
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
      H.time.comp bound) +
      bound + 2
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
    set Lb := bound.eval n with hLb
    have hL : ∀ i ≤ p.2.length, (bitEncode (s^[i] p.1)).length ≤ Lb := sizes p
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
          H.time.comp bound) +
          bound + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
            H.time.comp bound) +
            bound + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.R1BoundedIteration

/- From R1TypedLists. -/

/- TM2 operations on lists of arbitrary canonically encoded elements. -/

namespace OMA.R1TypedLists

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1RawEncodingMachine OMA.R1BoundedIteration
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem code_cons (a : α) (xs : List α) :
    bitEncode (a::xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

theorem code_nil : bitEncode ([] : List α) = [] := rfl

theorem code_append (xs ys : List α) : bitEncode (xs++ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, code_cons, ih, List.append_assoc]

theorem length_le_code (xs : List α) : xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [code_cons, List.length_cons, List.length_append, length_delimit]; omega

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
    | nil => rw [Function.iterate_succ_apply]; simp [foldStep, ih]
    | cons a xs => rw [Function.iterate_succ_apply]; simp [foldStep, ih]

theorem foldl_bound_from_prefix (f : β × α → β) (hf : IsPolyTime f) (default : α)
    (bound : Polynomial ℕ) (sizes : ∀ p : β × List α, ∀ i : ℕ,
      (bitEncode ((p.2.take i).foldl (fun b a => f (b,a)) p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : β × List α => p.2.foldl (fun b a => f (b,a)) p.1) := by
  let shape : Polynomial ℕ := 2*bound+1+Polynomial.X
  have iterated := isPolyTime_iterate_bounded (foldStep f) (time_foldStep f hf default) shape (by
    intro p n _
    rw [foldStep_iterate]
    let a := (p.1.2.take n).foldl (fun b x => f (b,x)) p.1.1
    let xs := p.1.2
    let k := (bitEncode p).length
    have hsize : (bitEncode p.1).length ≤ k := by
      change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have acc : (bitEncode a).length ≤ bound.eval k := (sizes p.1 n).trans (eval_mono _ hsize)
    have tail : (bitEncode (xs.drop n)).length ≤ k := by
      have e := code_append (xs.take n) (xs.drop n)
      rw [List.take_append_drop] at e
      change (bitEncode (xs.drop n)).length ≤ k
      have hh : (bitEncode xs).length ≤ (bitEncode p.1).length := by
        change _ ≤ (delimit (bitEncode p.1.1) ++ bitEncode xs).length
        simp
      simp only [e, List.length_append] at hh
      omega
    change (delimit (bitEncode a) ++ bitEncode (xs.drop n)).length ≤ shape.eval k
    simp only [List.length_append, length_delimit, shape, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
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

/- From R1ListMapTime. -/

/- Polynomial-time maps on canonically encoded lists. -/

namespace OMA.R1ListMapTime

open ComplexityTheory BitstringEncoding Turing
open OMA.PolyTimeLib OMA.R1TypedLists
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem encoded_output_bound (g : α → β) (ht : IsPolyTime g) :
    ∃ bound : Polynomial ℕ, ∀ x, (bitEncode (g x)).length ≤ bound.eval (bitEncode x).length := by
  obtain ⟨m⟩ := ht
  refine ⟨Polynomial.X + Polynomial.C (maxPushes m.tm)*m.time, ?_⟩
  intro x
  have h := output_length_le m.tm (m.outputsFun x)
  simpa only [List.length_map, bitEncode, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] using h

theorem code_mem_le (xs : List α) (x : α) (hx : x ∈ xs) :
    (bitEncode x).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [code_cons, List.length_append, length_delimit]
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
    have one := h x List.mem_cons_self
    have more := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def pushMap (g : α → β) (p : List β × α) : List β := p.1 ++ [g p.2]

private theorem fold_map (g : α → β) (base : List β) (xs : List α) :
    xs.foldl (fun acc a => pushMap g (acc,a)) base = base ++ xs.map g := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [pushMap, List.map_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_map (g : α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (List.map g) := by
  have mapped : IsPolyTime (fun p : List β × α => g p.2) := isPolyTime_comp' time isPolyTime_snd
  have singleton : IsPolyTime (fun p : List β × α => [g p.2]) :=
    isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair mapped (isPolyTime_const []))
  have first : IsPolyTime (fun p : List β × α => p.1) := isPolyTime_fst
  have push : IsPolyTime (pushMap g) := by
    unfold pushMap
    exact isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair first singleton)
  obtain ⟨r,hr⟩ := encoded_output_bound g time
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*r+1)
  have fold := foldl_bound_from_prefix (pushMap g) push default bound (by
    intro p i
    rw [fold_map, code_append, List.length_append]
    let n := (bitEncode p).length
    have accLen : (bitEncode p.1).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have inLen : (bitEncode p.2).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    have count : (p.2.take i).length ≤ n := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans ((length_le_code p.2).trans inLen)
    have hl : ∀ x ∈ p.2.take i, (bitEncode (g x)).length ≤ r.eval n := by
      intro x hx
      exact (hr x).trans (eval_mono _ ((code_mem_le p.2 x (List.mem_of_mem_take hx)).trans inLen))
    have out := (map_bound g _ _ hl).trans (Nat.mul_le_mul_right (2*r.eval n+1) count)
    change _ ≤ bound.eval n
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have h := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert h using 1
  funext xs
  simpa using (fold_map g [] xs).symm

end OMA.R1ListMapTime

/- From R4TypedAttackMachine. -/

/- Ternary composition for exact inverter machines. The composition construction and simulation
adapt the Apache-2.0 Left to Solve polynomial-time library to its ternary intermediate tape. -/
namespace OMA.R4TypedAttackMachine

open BitstringEncoding Turing Computability StateTransition ComplexityTheory Function
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)
open OMA.PolyTimeLib (maxPushes output_length_le haltList_stk_k₁ iterate_none)

private abbrev Symbol := Option Bool

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one ternary buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Symbol))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered symbol. -/
abbrev compσ := M1.σ × M2.σ × Option Symbol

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

variable (e1 : M1.Γ M1.k₁ → Symbol) (e2 : Symbol → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD none) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD none)) <|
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
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Symbol) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Symbol) (e2 : Symbol → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Symbol)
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

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Symbol)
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

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Symbol) :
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

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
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

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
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

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Symbol) (e2 : Symbol → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Symbol) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Symbol) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Symbol) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Symbol) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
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

lemma step_copy0_nil (o : Option Symbol) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Symbol) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Symbol) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Symbol) (a : List Symbol) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Symbol) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Symbol) (S1 : ∀ k, List (M1.Γ k)) (a : List Symbol), S1 M1.k₁ = out →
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

lemma copy1_run (a : List Symbol) :
    ∀ (o : Option Symbol) (S2 : ∀ k, List (M2.Γ k)),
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


/-- Composition of polynomial-time machines whose intermediate alphabet is `Option Bool`. -/
theorem tm2_comp_ternary {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Symbol}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Symbol := h1.outputAlphabet
  let e2 : Symbol → M2.Γ M2.k₀ := h2.inputAlphabet.symm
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
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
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
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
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


namespace Decoder

open R4InverterEncoding

private def tag : Symbol → List Bool
  | none => [false]
  | some b => [true,b,false]

private def wire (xs : List Symbol) : List Bool := xs.flatMap tag

private abbrev alphabet : Bool → Type
  | false => Bool
  | true => Symbol

private abbrev Command := TM2.Stmt alphabet Unit (Option Bool)

private def program : Command :=
  let next : Command := .load (fun _ => none) (.goto (fun _ => ()))
  .pop false (fun _ b => b) (.branch Option.isSome
    (.branch (·.getD false)
      (.pop false (fun _ b => b) (.pop false (fun b _ => b) (.push true id next)))
      (.push true (fun _ => none) next))
    (.load (fun _ => none) .halt))

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => program

private def stackData (input : List Bool) (output : List Symbol) : (b : Bool) → List (alphabet b)
  | false => input
  | true => output

private def cfg (label : Option Unit) (input : List Bool) (output : List Symbol) : machine.Cfg :=
  ⟨label,none,stackData input output⟩

private theorem cfg_ext {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  cases a with
  | mk la va sa =>
    cases b with
    | mk lb vb sb =>
      change la = lb at hl
      change va = vb at hv
      have eq : sa = sb := funext hs
      cases hl
      cases hv
      cases eq
      rfl

private theorem step_symbol (s : Symbol) (xs : List Symbol) (out : List Symbol) :
    machine.step (cfg (some ()) (wire (s::xs)) out) = some (cfg (some ()) (wire xs) (s::out)) := by
  change some (TM2.stepAux program none (stackData _ _)) = _
  cases s <;> apply congrArg some <;> apply cfg_ext <;> try rfl
  all_goals intro k; cases k <;> rfl

private theorem step_end (out : List Symbol) :
    machine.step (cfg (some ()) [] out) = some (cfg none [] out) := by
  change some (TM2.stepAux program none (stackData _ _)) = _
  apply congrArg some
  apply cfg_ext <;> try rfl
  intro k
  cases k <;> rfl

private theorem run (xs out : List Symbol) :
    (flip bind machine.step)^[xs.length+1] (some (cfg (some ()) (wire xs) out)) =
      some (cfg none [] (xs.reverse++out)) := by
  induction xs generalizing out with
  | nil => exact step_end out
  | cons s xs ih =>
    rw [List.length_cons,iterate_succ_apply]
    change (flip bind machine.step)^[xs.length+1]
      (machine.step (cfg (some ()) (wire (s::xs)) out)) = _
    rw [step_symbol,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem wire_length (xs : List Symbol) : xs.length ≤ (wire xs).length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change _ ≤ (tag s ++ wire xs).length
    cases s <;> simp only [tag,List.length_append,List.length_cons,List.length_nil] <;> omega

private noncomputable def decode :
    TM2ComputableInPolyTime (fun p : ExactInput => wire (enc p).reverse) enc id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Symbol
  time := Polynomial.X+1
  outputsFun := fun p => by
    let xs := (enc p).reverse
    have hi : initList machine (wire xs) = cfg (some ()) (wire xs) [] := by
      unfold initList cfg
      congr 1
      funext k
      cases k <;> rfl
    have ho : haltList machine (enc p) = cfg none [] (enc p) := by
      unfold haltList cfg
      congr 1
      funext k
      cases k <;> rfl
    change TM2OutputsInTime machine (List.map (@id Bool) (wire xs))
      (some (List.map (@id Symbol) (enc p))) _
    rw [List.map_id (wire xs),List.map_id (enc p)]
    refine ⟨⟨xs.length+1,?_⟩,?_⟩
    · change (flip bind machine.step)^[xs.length+1] (some (initList machine (wire xs))) =
        some (haltList machine (enc p))
      rw [hi,ho,run]
      simp [xs]
    · simpa only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using
        Nat.add_le_add_right (wire_length xs) 1

private theorem wire_some (xs : List Bool) : wire (xs.map some) = bitEncode xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (fun tail => true::b::false::tail) ih

private def exactInput (p : TypedInput) : ExactInput := (p.1.length,p.2)

private theorem prepare_eq (p : TypedInput) :
    wire (enc (exactInput p)).reverse =
      ((bitEncode p.2.2.reverse ++ [false]) ++ bitEncode p.2.1.reverse) ++ [false] ++
        bitEncode (List.replicate p.1.length true) := by
  simp only [exactInput,enc,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_replicate,List.append_assoc,← List.map_reverse]
  rw [show List.replicate p.1.length (some true) = (List.replicate p.1.length true).map some by simp]
  have flat (v : List Bool) : (v.map some).flatMap tag = bitEncode v := wire_some v
  simp only [wire,List.flatMap_append,List.flatMap_cons,tag,List.singleton_append,flat]

open PolyTimeLib

private theorem prepare_time :
    IsPolyTime (fun p : TypedInput => wire (enc (exactInput p)).reverse) := by
  have one : IsPolyTime (fun p : TypedInput => p.1) := isPolyTime_fst
  have two : IsPolyTime (fun p : TypedInput => p.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have three : IsPolyTime (fun p : TypedInput => p.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have re : IsPolyTime (fun a : List Bool => bitEncode a.reverse) :=
    isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode _) WitnessMachinePrimitives.isPolyTime_reverse
  have mask : IsPolyTime (fun a : List Bool => List.replicate a.length true) := by
    convert R1ListMapTime.isPolyTime_map (fun _ : Bool => true) (isPolyTime_const true) false using 1
    funext a
    simp
  have unary := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode _) (isPolyTime_comp' mask one)
  have ap {f g : TypedInput → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun p => f p ++ g p) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair hf hg)
  have sep : IsPolyTime (fun _ : TypedInput => [false]) := isPolyTime_const [false]
  have rev3 := isPolyTime_comp' re three
  have rev2 := isPolyTime_comp' re two
  have combo := ap (ap (ap (ap rev3 sep) rev2) sep) unary
  convert combo using 1
  funext p
  exact prepare_eq p

theorem typed_attack (attack : ExactInput → List Bool)
    (timed : Nonempty (TM2ComputableInPolyTime enc id attack)) :
    IsPolyTime (fun p : TypedInput => attack (p.1.length,p.2)) := by
  obtain ⟨prep⟩ := prepare_time
  obtain ⟨raw⟩ := PolyTimeLib.tm2_comp prep (R1RawEncodingMachine.reframe true)
  let front : TM2ComputableInPolyTime bitEncode (fun p : ExactInput => wire (enc p).reverse) exactInput :=
    { tm := raw.tm, inputAlphabet := raw.inputAlphabet, outputAlphabet := raw.outputAlphabet,
      time := raw.time, outputsFun := raw.outputsFun }
  obtain ⟨ternary⟩ := PolyTimeLib.tm2_comp front decode
  obtain ⟨machine⟩ := timed
  obtain ⟨result⟩ := tm2_comp_ternary ternary machine
  obtain ⟨framed⟩ := PolyTimeLib.tm2_comp result (R1RawEncodingMachine.reframe false)
  exact ⟨framed⟩

end Decoder
end OMA.R4TypedAttackMachine

/- From R4TernaryInputMachine. -/

/- Exact streaming expansion from the R4 ternary input to typed Boolean encoding. -/
namespace OMA.R4TernaryInputMachine
open BitstringEncoding

abbrev ExactInput := ℕ × List Bool × List Bool
abbrev TypedInput := List Bool × List Bool × List Bool

def enc (p : ExactInput) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def unary (p : ExactInput) : TypedInput := (List.replicate p.1 true,p.2)

def emit (stage : Fin 3) (b : Bool) : List Bool :=
  if stage = 2 then [true,b,false] else [true,true,true,b,true,false]

def next (stage : Fin 3) : Fin 3 := if stage = 0 then 1 else 2

def scan : Fin 3 → List (Option Bool) → List Bool
  | _, [] => []
  | stage, some b :: rest => emit stage b ++ scan stage rest
  | stage, none :: rest => false :: scan (next stage) rest

theorem scan_final (xs : List Bool) : scan 2 (xs.map some) = bitEncode xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change true :: b :: false :: scan 2 (xs.map some) = true :: b :: false :: bitEncode xs
    rw [ih]

theorem scan_middle (xs tail : List Bool) :
    scan 1 (xs.map some ++ none :: tail.map some) = delimit (bitEncode xs) ++ bitEncode tail := by
  induction xs with
  | nil =>
    change false :: scan 2 (tail.map some) = false :: bitEncode tail
    rw [scan_final]
  | cons b xs ih =>
    change true :: true :: true :: b :: true :: false :: scan 1 (xs.map some ++ none :: tail.map some) =
      true :: true :: true :: b :: true :: false :: (delimit (bitEncode xs) ++ bitEncode tail)
    rw [ih]

theorem scan_first (n : ℕ) (xs tail : List Bool) :
    scan 0 (List.replicate n (some true) ++ none :: xs.map some ++ none :: tail.map some) =
      delimit (bitEncode (List.replicate n true)) ++ delimit (bitEncode xs) ++ bitEncode tail := by
  induction n with
  | zero =>
    change false :: scan 1 (xs.map some ++ none :: tail.map some) = false :: (delimit (bitEncode xs) ++ bitEncode tail)
    rw [scan_middle]
  | succ n ih =>
    change true :: true :: true :: true :: true :: false :: scan 0 (List.replicate n (some true) ++ none :: xs.map some ++ none :: tail.map some) =
      true :: true :: true :: true :: true :: false :: (delimit (bitEncode (List.replicate n true)) ++ delimit (bitEncode xs) ++ bitEncode tail)
    rw [ih]

theorem scan_enc (p : ExactInput) : scan 0 (enc p) = bitEncode (unary p) := by
  rcases p with ⟨n,xs,tail⟩
  have h := scan_first n xs tail
  change scan 0 (enc (n,xs,tail)) = delimit (bitEncode (List.replicate n true)) ++ (delimit (bitEncode xs) ++ bitEncode tail)
  simpa [enc, List.append_assoc] using h

theorem scan_length_le (stage : Fin 3) (input : List (Option Bool)) :
    (scan stage input).length ≤ 6 * input.length := by
  induction input generalizing stage with
  | nil => simp [scan]
  | cons token rest ih =>
    cases token with
    | none =>
      simp only [scan, List.length_cons, Nat.mul_succ]
      have h := ih (next stage)
      omega
    | some b =>
      simp only [scan, List.length_append, List.length_cons, Nat.mul_succ]
      have h := ih stage
      have size : (emit stage b).length ≤ 6 := by
        unfold emit
        split <;> simp
      omega
open Turing Function

private inductive Tape | input | rev | out deriving DecidableEq
private instance : Fintype Tape := ⟨{.input,.rev,.out}, by rintro (_|_|_) <;> simp⟩
private abbrev Alphabet : Tape → Type | .input => Option Bool | .rev | .out => Bool
private abbrev Stage := Fin 3
private def transition (q : Stage) (a : Option Bool) : Stage × List Bool :=
  match a with | none => (next q,[false]) | some b => (q,emit q b)
private abbrev Stmt := TM2.Stmt Alphabet (Option Stage) (Option (Option Bool))
private def pushBits (bits : List Bool) (cont : Stmt) : Stmt :=
  bits.foldr (fun b k => .push .rev (fun _ => b) k) cont
private def act (q : Stage) (a : Option Bool) : Stmt :=
  pushBits (transition q a).2 (.goto fun _ => some (transition q a).1)
private def prog : Option Stage → Stmt
  | some q => .pop .input (fun _ v => v) <| .branch Option.isSome
      (.branch (fun v => v.join.isSome)
        (.branch (fun v => v.join.getD false) (act q (some true)) (act q (some false)))
        (act q none))
      (.goto fun _ => none)
  | none => .pop .rev (fun _ o => o.map some) <| .branch Option.isSome
      (.push .out (fun o => o.join.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)
private def tm : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := Alphabet
  Λ := Option Stage
  main := some 0
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := prog
private def mem (i : List (Option Bool)) (r o : List Bool) : (k : Tape) → List (Alphabet k)
  | .input => i | .rev => r | .out => o
@[simp] private theorem read_i (i : List (Option Bool)) (r o : List Bool) : mem i r o .input = i := rfl
@[simp] private theorem read_r (i : List (Option Bool)) (r o : List Bool) : mem i r o .rev = r := rfl
@[simp] private theorem read_o (i : List (Option Bool)) (r o : List Bool) : mem i r o .out = o := rfl
@[simp] private theorem put_i (i j : List (Option Bool)) (r o : List Bool) :
    Function.update (mem i r o) .input j = mem j r o := by funext k; cases k <;> rfl
@[simp] private theorem put_r (i : List (Option Bool)) (r o r' : List Bool) :
    Function.update (mem i r o) .rev r' = mem i r' o := by funext k; cases k <;> rfl
@[simp] private theorem put_o (i : List (Option Bool)) (r o o' : List Bool) :
    Function.update (mem i r o) .out o' = mem i r o' := by funext k; cases k <;> rfl
private def cfg (q : Option (Option Stage)) (v : Option (Option Bool)) (i : List (Option Bool))
    (r o : List Bool) : tm.Cfg := ⟨q,v,mem i r o⟩
private def Run {α : Type} (step : α → Option α) (a b : α) (bound : ℕ) : Prop :=
  ∃ t ≤ bound, (flip bind step)^[t] (some a) = some b
private theorem Run.one {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) : Run f a b 1 :=
  ⟨1,le_rfl,h⟩
private theorem Run.trans {α : Type} {f : α → Option α} {a b c : α} {i j : ℕ}
    (h : Run f a b i) (g : Run f b c j) : Run f a c (i+j) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hg⟩ := g
  exact ⟨l+k, by omega, by rw [Function.iterate_add_apply,he,hg]⟩
private theorem emit_eval (w : List Bool) (cont : Stmt) (v : Option (Option Bool))
    (i : List (Option Bool)) (r o : List Bool) :
    TM2.stepAux (pushBits w cont) v (mem i r o) = TM2.stepAux cont v (mem i (w.reverse ++ r) o) := by
  induction w generalizing r with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push .rev (fun _ => b) (pushBits t cont)) _ _ = _
    simp [TM2.stepAux, ih, List.reverse_cons, List.append_assoc]
private theorem scan_transition (q : Stage) (a : Option Bool) (t : List (Option Bool)) :
    scan q (a::t) = (transition q a).2 ++ scan (transition q a).1 t := by
  cases a <;> rfl
private theorem read_run (q : Stage) (i : List (Option Bool)) (a : List Bool) (v : Option (Option Bool)) :
    Run tm.step (cfg (some (some q)) v i a []) (cfg (some none) none [] ((scan q i).reverse ++ a) [])
      (i.length+1) := by
  induction i generalizing q a v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog (some q)) v (mem [] a [])) = _
    simp [prog, TM2.stepAux, scan, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some (some q)) v (b::t) a [])
        (cfg (some (some (transition q b).1)) (some b) t ((transition q b).2.reverse ++ a) []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog (some q)) v (mem (b::t) a [])) = _
      cases b with
      | none => simp [prog, act, TM2.stepAux, emit_eval, cfg]; rfl
      | some b => cases b <;> simp [prog, act, TM2.stepAux, emit_eval, cfg] <;> rfl
    have rest := ih (transition q b).1 ((transition q b).2.reverse ++ a) (some b)
    simpa [scan_transition, List.reverse_append, List.append_assoc, Nat.add_comm] using one.trans rest
private theorem move_run (a o : List Bool) (v : Option (Option Bool)) :
    Run tm.step (cfg (some none) v [] a o) (cfg none none [] [] (a.reverse ++ o)) (a.length+1) := by
  induction a generalizing o v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog none) v (mem [] [] o)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some none) v [] (b::t) o)
        (cfg (some none) (some (some b)) [] t (b::o)) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog none) v (mem [] (b::t) o)) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using one.trans (ih (b::o) (some (some b)))

noncomputable def convert : TM2ComputableInPolyTime enc bitEncode unary where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 7*Polynomial.X + 2
  outputsFun p := by
    apply Classical.choice
    have init : initList tm (enc p) = cfg (some (some 0)) none (enc p) [] [] := by
      apply congrArg (TM2.Cfg.mk (some (some (0 : Stage))) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have halt (o : List Bool) : haltList tm o = cfg none none [] [] o := by
      apply congrArg (TM2.Cfg.mk (none : Option (Option Stage)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have h₁ := read_run 0 (enc p) [] none
    simp only [List.append_nil] at h₁
    have h₂ := move_run (scan 0 (enc p)).reverse [] none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
    obtain ⟨k,hk,he⟩ := h₁.trans h₂
    refine ⟨⟨⟨k,?_⟩,?_⟩⟩
    · change (flip Bind.bind tm.step)^[k] (some (initList tm ((enc p).map id))) =
        some (haltList tm ((bitEncode (unary p)).map id))
      erw [List.map_id, List.map_id, init, halt, ← scan_enc p]
      exact he
    · have hlen := scan_length_le 0 (enc p)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega

theorem typed_to_exact (g : R4InverterEncoding.TypedInput → List Bool)
    (hg : ComplexityTheory.IsPolyTime g) :
    Nonempty (TM2ComputableInPolyTime R4InverterEncoding.enc id
      (R4InverterEncoding.canonicalInverter g)) := by
  apply R4InverterEncoding.typed_to_exact_of_adapter g hg
  exact ⟨convert⟩

end OMA.R4TernaryInputMachine

/- From GapLocalCompiler. -/

namespace OMA.GapLocalCompiler
def rank (bits : List Bool) : ℕ := bits.foldl (fun j bit => 2*j + cond bit 1 0) 0

private theorem rank_snoc (bits : List Bool) (bit : Bool) :
    rank (bits ++ [bit]) = 2 * rank bits + cond bit 1 0 := by
  simp [rank, List.foldl_append]

theorem rank_lt (bits : List Bool) : rank bits < 2^bits.length := by
  induction bits using List.reverseRecOn with
  | nil => decide
  | append_singleton bits bit ih =>
    rw [rank_snoc, List.length_append, List.length_singleton, pow_succ]
    cases bit <;> simp <;> omega

theorem rank_inj {a b : List Bool} (hlen : a.length = b.length)
    (hrank : rank a = rank b) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a bit ih =>
    induction b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b bit' _ =>
      have hlen' : a.length = b.length := by simpa using hlen
      rw [rank_snoc, rank_snoc] at hrank
      have h : rank a = rank b ∧ bit = bit' := by
        cases bit <;> cases bit' <;> simp at hrank ⊢ <;> omega
      rw [ih hlen' h.1, h.2]

end OMA.GapLocalCompiler

/- From R4BinaryRankTime. -/

/- The existing linear-time address decoder computes the compiler's exact binary rank. -/
namespace OMA.R4BinaryRankTime

open ComplexityTheory

theorem rank_eq_index : OMA.GapLocalCompiler.rank = StreamingAddresses.index := rfl

theorem isPolyTime_rank : IsPolyTime OMA.GapLocalCompiler.rank := by
  rw [rank_eq_index]
  exact AddressMachine.isPolyTime_index

end OMA.R4BinaryRankTime

/- From R1ListEnumerate. -/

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
    tick^[rounds] (n,xs) = (n+rounds,xs++List.range' n rounds) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih, tick, List.range'_1_concat, List.append_assoc, Nat.add_succ]
    simp [Nat.add_assoc]

private theorem nat_size_add (n k : ℕ) : (bitEncode (n+k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n+k)
    change (bitEncode (n+k+1)).length ≤ (bitEncode (n+k)).length+1 at h
    rw [← Nat.add_assoc]
    omega

private theorem code_list_bound (xs : List ℕ) (bound : ℕ)
    (sizes : ∀ x ∈ xs, (bitEncode x).length ≤ bound) :
    (bitEncode xs).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have h := sizes x List.mem_cons_self
    have ht := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    simp only [code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem tick_bound (p : (ℕ × List ℕ) × List Bool) (i : ℕ) (hi : i ≤ p.2.length) :
    (bitEncode (tick^[i] p.1)).length ≤
      (Polynomial.X*(4*Polynomial.X+1)+5*Polynomial.X+1 : Polynomial ℕ).eval (bitEncode p).length := by
  rcases p with ⟨⟨n,xs⟩,fuel⟩
  change i ≤ fuel.length at hi
  let N := (bitEncode ((n,xs),fuel)).length
  have hN : N = 2*(2*(bitEncode n).length+1+(bitEncode xs).length)+1+(bitEncode fuel).length := by
    change (delimit (delimit (bitEncode n) ++ bitEncode xs) ++ bitEncode fuel).length = _
    simp only [List.length_append, length_delimit]
  have hf := length_le_code fuel
  have hiN : i ≤ N := by omega
  have ha : (bitEncode (n+i)).length ≤ 2*N := by
    have h := nat_size_add n i
    omega
  have hall : ∀ v ∈ List.range' n i, (bitEncode v).length ≤ 2*N := by
    intro v hv
    have ⟨lower,upper⟩ := List.mem_range'_1.mp hv
    have h := nat_size_add n (v-n)
    rw [Nat.add_sub_cancel' lower] at h
    omega
  have hlen := code_list_bound (List.range' n i) (2*N) hall
  simp only [List.length_range'] at hlen
  rw [show 2*(2*N) = 4*N by omega] at hlen
  have hb := Nat.mul_le_mul_right (4*N+1) hiN
  rw [tick_iterate]
  change (delimit (bitEncode (n+i)) ++ bitEncode (xs ++ List.range' n i)).length ≤ _
  simp only [code_append, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  change 2*(bitEncode (n+i)).length+1+((bitEncode xs).length+(bitEncode (List.range' n i)).length) ≤
    N*(4*N+1)+5*N+1
  omega

private theorem range_zero (i : ℕ) : List.range' 0 i = List.range i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.range'_1_concat, List.range_succ, ih, Nat.zero_add]

theorem isPolyTime_range_of_length : IsPolyTime (fun fuel : List Bool => List.range fuel.length) := by
  have loop := isPolyTime_iterate_bounded tick tick_time _ tick_bound
  have start : IsPolyTime (fun fuel : List Bool => (((0 : ℕ), ([] : List ℕ)),fuel)) :=
    isPolyTime_pair (isPolyTime_const (0,[])) isPolyTime_id
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd loop) start
  convert h using 1
  funext fuel
  change List.range fuel.length = ((tick^[fuel.length]) (0,[])).2
  rw [tick_iterate, List.nil_append, range_zero]

theorem isPolyTime_range_of_typed_length {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have mask := OMA.R1ListMapTime.isPolyTime_map (fun _ : α => false) (isPolyTime_const false) default
  have result := isPolyTime_comp' isPolyTime_range_of_length mask
  simpa only [List.length_map] using result

end OMA.R1ListEnumerate

/- From R1ListFilterTime. -/

/- A polynomial-time list filter with a shared read-only parameter. -/

namespace OMA.R1ListFilterTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists

variable {α κ : Type} [BitstringEncoding α] [BitstringEncoding κ]

theorem code_filter_le (test : α → Bool) (xs : List α) :
    (bitEncode (xs.filter test)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases yes : test x = true
    · simp only [yes, if_true, code_cons, List.length_append]
      exact Nat.add_le_add_left ih _
    · rw [if_neg yes, code_cons, List.length_append]
      omega

private theorem code_take_le (xs : List α) (i : ℕ) :
    (bitEncode (xs.take i)).length ≤ (bitEncode xs).length := by
  have h := code_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  simp only [h, List.length_append]
  omega

def keep (test : κ × α → Bool) (p : (κ × List α) × α) : κ × List α :=
  if test (p.1.1,p.2) then (p.1.1,p.1.2++[p.2]) else p.1

private theorem fold_keep (test : κ × α → Bool) (k : κ) (base xs : List α) :
    xs.foldl (fun acc x => keep test (acc,x)) (k,base) =
      (k,base ++ xs.filter (fun x => test (k,x))) := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : test (k,x) = true
    · have hk : keep test ((k,base),x) = (k,base++[x]) := if_pos h
      rw [hk, ih, if_pos h, List.append_assoc, List.singleton_append]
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
  have fold := foldl_bound_from_prefix (keep test) step default Polynomial.X (by
    rintro ⟨⟨k,base⟩,xs⟩ i
    rw [fold_keep]
    change (delimit (bitEncode k) ++ bitEncode (base ++ (xs.take i).filter (fun x => test (k,x)))).length ≤
      Polynomial.X.eval (delimit (delimit (bitEncode k) ++ bitEncode base) ++ bitEncode xs).length
    have hl := (code_filter_le (fun x => test (k,x)) (xs.take i)).trans (code_take_le xs i)
    simp only [Polynomial.eval_X, code_append, List.length_append, length_delimit]
    omega)
  have start : IsPolyTime (fun p : κ × List α => ((p.1,([] : List α)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd fold) start
  convert run using 1
  funext p
  change _ = (List.foldl (fun acc x => keep test (acc,x)) (p.1,[]) p.2).2
  rw [fold_keep, List.nil_append]

end OMA.R1ListFilterTime

/- From R1BoundedUnary. -/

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
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]

private theorem fill_size (p : ℕ × List Bool) : (bitEncode (fill p)).length ≤ (bitEncode p).length+3 := by
  unfold fill
  split
  · simp only [code_pair_length, List.length_append, List.length_singleton]
    omega
  · omega

theorem fill_run (n rounds : ℕ) : fill^[rounds] (n,[]) = (n,List.replicate (min n rounds) true) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : rounds < n
    · simp [fill, min_eq_right h.le, h, List.replicate_succ']
    · have hle : n ≤ rounds := by omega
      simp [fill, min_eq_left hle, min_eq_left (show n ≤ rounds+1 by omega)]

/-- Produce the unary index, clipped to a supplied list length on every input. -/
def writeUnary (p : ℕ × List Bool) : List Bool := List.replicate (min p.1 p.2.length) true

theorem isPolyTime_writeUnary : IsPolyTime writeUnary := by
  have start : IsPolyTime (fun p : ℕ × List Bool => ((p.1, ([] : List Bool)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_iterate fill fill_time 3 fill_size) start
  have result := isPolyTime_comp' isPolyTime_snd run
  convert result using 1
  funext p
  exact (congrArg Prod.snd (fill_run p.1 p.2.length)).symm

theorem writeUnary_exact (i : ℕ) (budget : List Bool) (covers : i ≤ budget.length) :
    writeUnary (i,budget) = List.replicate i true := by simp [writeUnary, min_eq_left covers]

end OMA.R1BoundedUnary

/- From R1ListLookupTime. -/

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

private theorem tail_iterate (xs : List α) (i : ℕ) : (List.tail^[i]) xs = xs.drop i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    cases xs <;> simp

theorem isPolyTime_drop (default : α) : IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_headTail default)
  have tail : IsPolyTime (List.tail : List α → List α) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have loop := isPolyTime_iterate _ tail 0 (by intro xs; simpa only [Nat.add_zero] using tailCode xs)
  have code : IsPolyTime (fun p : ℕ × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have fuel := isPolyTime_comp' isPolyTime_writeUnary (isPolyTime_pair isPolyTime_fst code)
  have applied := isPolyTime_comp' loop (isPolyTime_pair isPolyTime_snd fuel)
  convert applied using 1
  funext p
  change p.2.drop p.1 = (List.tail^[(writeUnary (p.1,bitEncode p.2)).length]) p.2
  rw [tail_iterate, writeUnary, List.length_replicate]
  by_cases h : p.1 ≤ (bitEncode p.2).length
  · rw [min_eq_left h]
  · have e1 : p.2.drop p.1 = [] := List.drop_eq_nil_of_le ((length_le_code p.2).trans (by omega))
    have e2 : p.2.drop (min p.1 (bitEncode p.2).length) = [] :=
      List.drop_eq_nil_of_le (le_min ((length_le_code p.2).trans (by omega)) (length_le_code p.2))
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

/- From R1ListMapWithTime. -/

/- A polynomial-time map with one shared input parameter. -/

namespace OMA.R1ListMapWithTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β κ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding κ]

def appendMapped (g : κ × α → β) (u : (κ × List β) × α) : κ × List β :=
  (u.1.1,u.1.2 ++ [g (u.1.1,u.2)])

private theorem fold_mapWith (g : κ × α → β) (key : κ) (out : List β) (xs : List α) :
    xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out) = (key,out++xs.map (fun a => g (key,a))) := by
  induction xs generalizing out with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    change xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out++[g (key,a)]) = _
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, List.map_cons]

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
  let q : Polynomial ℕ := r.comp (3*Polynomial.X+1)
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*q+1)
  have timed := foldl_bound_from_prefix (appendMapped g) (stepTime g time) default bound (by
    rintro ⟨⟨key,out⟩,xs⟩ i
    rw [fold_mapWith]
    let k := (bitEncode ((key,out),xs)).length
    have input : k = 2*(2*(bitEncode key).length+1+(bitEncode out).length)+1+(bitEncode xs).length := by
      change (delimit (delimit (bitEncode key) ++ bitEncode out) ++ bitEncode xs).length = _
      simp only [List.length_append, length_delimit]
    have values : ∀ a ∈ xs.take i, (bitEncode (g (key,a))).length ≤ r.eval (3*k+1) := by
      intro a ha
      have he := code_mem_le xs a (List.mem_of_mem_take ha)
      have size : (bitEncode (key,a)).length ≤ 3*k+1 := by
        change (delimit (bitEncode key) ++ bitEncode a).length ≤ _
        simp only [List.length_append, length_delimit]
        omega
      exact (hr (key,a)).trans (eval_mono _ size)
    have part := map_bound (fun a => g (key,a)) (r.eval (3*k+1)) (xs.take i) values
    have count := length_le_code xs
    have hk : (xs.take i).length ≤ k := by rw [List.length_take]; omega
    have most := part.trans (Nat.mul_le_mul_right (2*r.eval (3*k+1)+1) hk)
    change (delimit (bitEncode key) ++ bitEncode (out ++ (xs.take i).map (fun a => g (key,a)))).length ≤ bound.eval k
    simp only [code_append, List.length_append, length_delimit, bound, q, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have setup : IsPolyTime (fun p : κ × List α => ((p.1,([] : List β)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd timed) setup
  convert run using 1
  funext p
  change _ = (p.2.foldl (fun acc a => appendMapped g (acc,a)) (p.1,[])).2
  rw [fold_mapWith, List.nil_append]

end OMA.R1ListMapWithTime

/- From GapListTakeTime. -/

/- A prefix bounded by the input list, even when the requested length is binary. -/

namespace OMA.GapListTakeTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

private theorem filter_range_lt (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_right (by omega : n+1 ≤ k),
        List.range_succ]
      simp [h]
    · rw [Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left (by omega : k ≤ n+1)]
      simp [h]

private theorem take_as_lookup {α : Type} (default : α) (xs : List α) (k : ℕ) :
    ((List.range (min k xs.length)).map (fun i => xs[i]?.getD default)) = xs.take k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.length_take] at hj
    have hxs : i < xs.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem?_eq_getElem hxs, Option.getD_some]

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
  change ((List.range p.2.length).filter (fun i => decide (i < p.1))).map
    (fun i => p.2[i]?.getD default) = p.2.take p.1
  rw [filter_range_lt]
  exact take_as_lookup default p.2 p.1

end OMA.GapListTakeTime

/- From R4CoinPartTime. -/

/- The timed inverter can split finite coin tapes and insert a challenge at a typed index. -/
namespace OMA.R4CoinPartTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open OMA.R1TypedLists (isPolyTime_cons isPolyTime_append)

def splitAt {α : Type} (input : ℕ × List α) : List α × List α :=
  (input.2.take input.1,input.2.drop input.1)

theorem splitAt_time {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (splitAt (α := α)) :=
  isPolyTime_pair (GapListTakeTime.isPolyTime_take default) (R1ListLookupTime.isPolyTime_drop default)

def insertAt {α : Type} (input : ℕ × (α × List α)) : List α :=
  input.2.2.take input.1 ++ [input.2.1] ++ input.2.2.drop input.1

theorem insertAt_time {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (insertAt (α := α)) := by
  have suffix : IsPolyTime (fun u : ℕ × (α × List α) => u.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have challenge : IsPolyTime (fun u : ℕ × (α × List α) => u.2.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have pieces : IsPolyTime (fun u : ℕ × (α × List α) => splitAt (u.1,u.2.2)) :=
    isPolyTime_comp' (splitAt_time default) (isPolyTime_pair isPolyTime_fst suffix)
  have left := isPolyTime_comp' isPolyTime_fst pieces
  have right := isPolyTime_comp' isPolyTime_snd pieces
  have middle : IsPolyTime (fun u : ℕ × (α × List α) => [u.2.1]) :=
    isPolyTime_comp' (isPolyTime_cons (α := α)) (isPolyTime_pair challenge (isPolyTime_const []))
  have leftMiddle := isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair left middle)
  have result := isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair leftMiddle right)
  exact result

theorem insertAt_ofFn {α : Type} {t : ℕ} (i : Fin (t+1)) (challenge : α) (others : Fin t → α) :
    insertAt (i.val,(challenge,List.ofFn others)) =
      List.ofFn (Fin.insertNth (α := fun _ : Fin (t+1) => α) i challenge others) := by
  induction t with
  | zero =>
    have index : i = 0 := by
      apply Fin.ext
      have bound := i.isLt
      omega
    subst i
    simp [insertAt,Fin.insertNth_zero']
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [insertAt,Fin.insertNth_zero']
    · let rest := fun k : Fin t => others k.succ
      have unpacked : others = Fin.cons (others 0) rest := by
        funext k
        cases k using Fin.cases <;> simp [rest]
      rw [unpacked,Fin.insertNth_succ_cons,List.ofFn_cons,List.ofFn_cons]
      exact congrArg (List.cons (others 0)) (ih j rest)

end OMA.R4CoinPartTime

/- From R4CoinBlocks. -/

/- Split raw coins into consecutive fixed-width blocks using unary fuel. -/
namespace OMA.R4CoinBlocks

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists
open R4CoinPartTime (splitAt splitAt_time)

abbrev State := ℕ × (List Bool × List (List Bool))

def step (input : State × Bool) : State :=
  let width := input.1.1
  let chunks := splitAt (width,input.1.2.1)
  (width,(chunks.2,input.1.2.2 ++ [chunks.1]))

theorem step_time : IsPolyTime step := by
  have state := isPolyTime_fst (α := State) (β := Bool)
  have width := isPolyTime_comp' isPolyTime_fst state
  have bits := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd state)
  have saved := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd state)
  have chunks := isPolyTime_comp' (splitAt_time false) (isPolyTime_pair width bits)
  have chunk := isPolyTime_comp' isPolyTime_fst chunks
  have leftover := isPolyTime_comp' isPolyTime_snd chunks
  have one := isPolyTime_comp' (isPolyTime_cons (α := List Bool))
    (isPolyTime_pair chunk (isPolyTime_const []))
  have collected := isPolyTime_comp' (isPolyTime_append (α := List Bool)) (isPolyTime_pair saved one)
  exact isPolyTime_pair width (isPolyTime_pair leftover collected)

private theorem step_bound (p : State × Bool) :
    (bitEncode (step p)).length ≤ (bitEncode p.1).length+1 := by
  rcases p with ⟨⟨width,bits,saved⟩,coin⟩
  change (delimit (bitEncode width) ++
    (delimit (bitEncode (bits.drop width)) ++ bitEncode (saved ++ [bits.take width]))).length ≤
      (delimit (bitEncode width) ++ (delimit (bitEncode bits) ++ bitEncode saved)).length+1
  simp only [code_append,code_cons,code_nil,
    List.length_append,length_delimit,StreamingPayload.bitEncode_length,List.length_nil,Nat.add_zero]
  simp only [List.length_take,List.length_drop]
  omega

private theorem fold_bound (fuel : List Bool) (state : State) :
    (bitEncode (fuel.foldl (fun s coin => step (s,coin)) state)).length ≤
      (bitEncode state).length+fuel.length := by
  induction fuel generalizing state with
  | nil => simp
  | cons bit rest ih =>
    simp only [List.foldl_cons,List.length_cons]
    have next : (bitEncode (step (state,bit))).length ≤ (bitEncode state).length+1 :=
      step_bound (state,bit)
    have tail := ih (step (state,bit))
    omega

def chunks (input : ℕ × (List Bool × List Bool)) : List Bool × List (List Bool) :=
  (input.2.2.foldl (fun s coin => step (s,coin)) (input.1,(input.2.1,[]))).2

theorem chunks_time : IsPolyTime chunks := by
  have loop := foldl_bound_from_prefix step step_time false Polynomial.X (by
    rintro ⟨state,fuel⟩ count
    have bounded := fold_bound (fuel.take count) state
    refine bounded.trans ?_
    change (bitEncode state).length+(fuel.take count).length ≤
      Polynomial.X.eval (delimit (bitEncode state) ++ bitEncode fuel).length
    simp only [Polynomial.eval_X,List.length_append,length_delimit]
    have fuelBound := length_le_code fuel
    have prefixBound : (fuel.take count).length ≤ fuel.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    omega)
  have width := isPolyTime_fst (α := ℕ) (β := List Bool × List Bool)
  have pair := isPolyTime_snd (α := ℕ) (β := List Bool × List Bool)
  have raw := isPolyTime_comp' isPolyTime_fst pair
  have fuel := isPolyTime_comp' isPolyTime_snd pair
  have setup := isPolyTime_pair (isPolyTime_pair width (isPolyTime_pair raw (isPolyTime_const ([] : List (List Bool))))) fuel
  have run := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' loop setup)
  exact run

private theorem fold_flatten (width : ℕ) (blocks : List (List Bool))
    (sizes : ∀ b ∈ blocks, b.length = width) (fuel raw : List Bool)
    (enough : fuel.length = blocks.length) (saved : List (List Bool)) :
    fuel.foldl (fun s bit => step (s,bit)) (width,(blocks.flatten++raw,saved)) =
      (width,(raw,saved++blocks)) := by
  induction blocks generalizing fuel saved with
  | nil =>
    have h : fuel = [] := List.length_eq_zero_iff.mp (by simpa using enough)
    simp [h]
  | cons head tail ih =>
    cases fuel with
    | nil => simp at enough
    | cons bit rest =>
      have len := sizes head List.mem_cons_self
      have left : (head++(tail.flatten++raw)).take width = head := by
        rw [← len,List.take_left]
      have right : (head++(tail.flatten++raw)).drop width = tail.flatten++raw := by
        rw [← len,List.drop_left]
      have lengths : rest.length = tail.length := by simpa using enough
      simpa only [List.foldl_cons,step,splitAt,List.flatten_cons,List.append_assoc,left,right,
        List.singleton_append] using ih (fun b hb => sizes b (List.mem_cons_of_mem _ hb)) rest lengths (saved++[head])

theorem chunks_flatten (width : ℕ) (blocks : List (List Bool))
    (sizes : ∀ b ∈ blocks, b.length = width) (fuel remainder : List Bool)
    (enough : fuel.length = blocks.length) :
    chunks (width,(blocks.flatten++remainder,fuel)) = (remainder,blocks) := by
  have replay := congrArg Prod.snd (fold_flatten width blocks sizes fuel remainder enough [])
  simpa [chunks] using replay

end OMA.R4CoinBlocks

/- From GapGreedyFrame. -/

namespace OMA.GapGreedyFrame
open OMA.GapLocalCompiler
def addressRank (n : ℕ) (v : Fin n → Bool) : Fin (2^n) :=
  ⟨rank (List.ofFn v),by simpa using rank_lt (List.ofFn v)⟩

theorem addressRank_bijective (n : ℕ) : Function.Bijective (addressRank n) := by
  have inj : Function.Injective (addressRank n) := by
    intro v w h
    have e := rank_inj (by simp : (List.ofFn v).length = (List.ofFn w).length) (congrArg Fin.val h)
    exact List.ofFn_injective e
  have card : Fintype.card (Fin n → Bool) = Fintype.card (Fin (2^n)) := by simp
  exact ⟨inj,(Fintype.bijective_iff_injective_and_card _).2 ⟨inj,card⟩ |>.2⟩

end OMA.GapGreedyFrame

/- From R4IndependentCoins. -/

/- Exact uniformity of a binary index read from the first part of a coin tape. -/

namespace R4IndependentCoins

noncomputable def splitCoins (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

noncomputable def indexCoins (a : ℕ) : (Fin a → Bool) ≃ Fin (2 ^ a) :=
  Equiv.ofBijective (OMA.GapGreedyFrame.addressRank a) (OMA.GapGreedyFrame.addressRank_bijective a)

noncomputable def selectAndResidual (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ Fin (2 ^ a) × (Fin b → Bool) :=
  (splitCoins a b).trans (Equiv.prodCongr (indexCoins a) (Equiv.refl _))

def selectConcrete (a b : ℕ) (coins : Fin (a+b) → Bool) : Fin (2^a) × (Fin b → Bool) :=
  (OMA.GapGreedyFrame.addressRank a (fun i => coins (Fin.castAdd b i)),
    fun i => coins (Fin.natAdd a i))

theorem selectConcrete_eq (a b : ℕ) (coins : Fin (a+b) → Bool) :
    selectConcrete a b coins = selectAndResidual a b coins := rfl

noncomputable def selectFiber (a b : ℕ) (j : Fin (2 ^ a)) :
    {x : Fin (a + b) → Bool // (selectAndResidual a b x).1 = j} ≃ (Fin b → Bool) where
  toFun x := (selectAndResidual a b x.1).2
  invFun y := ⟨(selectAndResidual a b).symm (j, y), by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply (selectAndResidual a b).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv y := by simp

theorem select_fiber_card (a b : ℕ) (j : Fin (2 ^ a)) :
    Fintype.card {x : Fin (a + b) → Bool // (selectAndResidual a b x).1 = j} = 2 ^ b := by
  classical
  rw [Fintype.card_congr (selectFiber a b j)]
  simp

theorem concrete_fiber_card (a b : ℕ) (j : Fin (2 ^ a)) :
    Fintype.card {x : Fin (a + b) → Bool // (selectConcrete a b x).1 = j} = 2 ^ b := by
  exact select_fiber_card a b j

end R4IndependentCoins

/- From R4UniformBlocks. -/

/- Boolean tapes partition into a product of independent fixed-width blocks. -/
namespace OMA.R4UniformBlocks

def blockIndex (width count : ℕ) : Fin count × Fin width ≃ Fin (width * count) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm count width))

def splitBlocks (width count : ℕ) :
    (Fin (width * count) → Bool) ≃ (Fin count → Fin width → Bool) :=
  ((blockIndex width count).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

@[simp] theorem splitBlocks_apply (width count : ℕ) (raw : Fin (width * count) → Bool)
    (i : Fin count) (j : Fin width) :
    splitBlocks width count raw i j = raw (blockIndex width count (i, j)) := rfl

@[simp] theorem blockIndex_val (width count : ℕ) (i : Fin count) (j : Fin width) :
    (blockIndex width count (i, j)).val = width * i.val + j.val := by
  change j.val + width * i.val = width * i.val + j.val
  exact Nat.add_comm _ _

theorem ofFn_splitBlocks (width count : ℕ) (raw : Fin (width * count) → Bool) :
    List.ofFn raw = (List.ofFn fun i => List.ofFn (splitBlocks width count raw i)).flatten := by
  rw [List.ofFn_mul']
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [splitBlocks_apply]
  apply congrArg raw
  apply Fin.ext
  exact (blockIndex_val width count i j).symm

theorem take_drop_splitBlocks (width count : ℕ) (raw : Fin (width * count) → Bool) (i : Fin count) :
    ((List.ofFn raw).drop (width * i.val)).take width = List.ofFn (splitBlocks width count raw i) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have room : width * i.val + width ≤ width * count := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left width i.isLt
    omega
  · intro j left right
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, splitBlocks_apply]
    apply congrArg raw
    apply Fin.ext
    simp only [blockIndex_val]

theorem splitBlocks_event_card (width count : ℕ) (event : (Fin count → Fin width → Bool) → Prop)
    [DecidablePred event] :
    Fintype.card {raw : Fin (width * count) → Bool // event (splitBlocks width count raw)} =
      Fintype.card {blocks : Fin count → Fin width → Bool // event blocks} := by
  classical
  exact Fintype.card_congr (Equiv.subtypeEquiv (splitBlocks width count) (fun _ => Iff.rfl))

def splitWithResidual (width count residual : ℕ) :
    (Fin (width * count + residual) → Bool) ≃ (Fin count → Fin width → Bool) × (Fin residual → Bool) :=
  ((finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (splitBlocks width count) (Equiv.refl _))

theorem ofFn_splitWithResidual (width count residual : ℕ) (raw : Fin (width * count + residual) → Bool) :
    List.ofFn raw =
      (List.ofFn fun i => List.ofFn ((splitWithResidual width count residual raw).1 i)).flatten ++
        List.ofFn (splitWithResidual width count residual raw).2 := by
  rw [List.ofFn_add, ofFn_splitBlocks]
  rfl

theorem splitWithResidual_event_card (width count residual : ℕ)
    (event : (Fin count → Fin width → Bool) → Prop) [DecidablePred event] :
    Fintype.card {raw : Fin (width * count + residual) → Bool //
      event (splitWithResidual width count residual raw).1} =
        Fintype.card {blocks : Fin count → Fin width → Bool // event blocks} * 2 ^ residual := by
  classical
  let group := splitWithResidual width count residual
  let separate : {p : (Fin count → Fin width → Bool) × (Fin residual → Bool) // event p.1} ≃
      {blocks : Fin count → Fin width → Bool // event blocks} × (Fin residual → Bool) :=
    { toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
      invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr ((Equiv.subtypeEquiv group (fun _ => Iff.rfl)).trans separate)]
  simp


end OMA.R4UniformBlocks

/- From R4TrialCoinsTime. -/

/- Parse the challenge index and the replacement blocks from a raw coin tape. -/
namespace OMA.R4TrialCoinsTime

open ComplexityTheory OMA.PolyTimeLib
open R4CoinPartTime (splitAt splitAt_time)
open R4CoinBlocks (chunks chunks_flatten chunks_time)

abbrev Input := ℕ × (ℕ × (List Bool × List Bool))

def parse (input : Input) : ℕ × (List (List Bool) × List Bool) :=
  let indexAndRest := splitAt (input.1,input.2.2.2)
  let restAndBlocks := chunks (input.2.1,(indexAndRest.2,input.2.2.1))
  (GapLocalCompiler.rank indexAndRest.1,(restAndBlocks.2,restAndBlocks.1))

theorem parse_time : IsPolyTime parse := by
  have indexWidth := isPolyTime_fst (α := ℕ) (β := ℕ × (List Bool × List Bool))
  have blockInput := isPolyTime_snd (α := ℕ) (β := ℕ × (List Bool × List Bool))
  have blockWidth := isPolyTime_comp' isPolyTime_fst blockInput
  have tapes := isPolyTime_comp' isPolyTime_snd blockInput
  have fuel := isPolyTime_comp' isPolyTime_fst tapes
  have raw := isPolyTime_comp' isPolyTime_snd tapes
  have indexAndRest := isPolyTime_comp' (splitAt_time false) (isPolyTime_pair indexWidth raw)
  have index := isPolyTime_comp' R4BinaryRankTime.isPolyTime_rank
    (isPolyTime_comp' isPolyTime_fst indexAndRest)
  have rest := isPolyTime_comp' isPolyTime_snd indexAndRest
  have restAndBlocks := isPolyTime_comp' chunks_time
    (isPolyTime_pair blockWidth (isPolyTime_pair rest fuel))
  exact isPolyTime_pair index (isPolyTime_pair
    (isPolyTime_comp' isPolyTime_snd restAndBlocks) (isPolyTime_comp' isPolyTime_fst restAndBlocks))

theorem parse_replay (indexBits : List Bool) (width : ℕ) (blocks : List (List Bool))
    (sizes : ∀ block ∈ blocks, block.length = width) (fuel residual : List Bool)
    (enough : fuel.length = blocks.length) :
    parse (indexBits.length,(width,(fuel,indexBits ++ (blocks.flatten ++ residual)))) =
      (GapLocalCompiler.rank indexBits,(blocks,residual)) := by
  have split : splitAt (indexBits.length,indexBits ++ (blocks.flatten ++ residual)) =
      (indexBits,blocks.flatten ++ residual) := by
    exact Prod.ext List.take_left List.drop_left
  simp only [parse, split, chunks_flatten width blocks sizes fuel residual enough]

abbrev Sample (a width count residual : ℕ) :=
  Fin (2 ^ a) × ((Fin count → Fin width → Bool) × (Fin residual → Bool))

noncomputable def uniformSample (a width count residual : ℕ) :
    (Fin (a + (width * count + residual)) → Bool) ≃ Sample a width count residual :=
  (R4IndependentCoins.selectAndResidual a (width * count + residual)).trans
    (Equiv.prodCongr (Equiv.refl _) (R4UniformBlocks.splitWithResidual width count residual))

theorem parse_uniformSample (a width count residual : ℕ)
    (raw : Fin (a + (width * count + residual)) → Bool) (fuel : List Bool)
    (enough : fuel.length = count) :
    let sample := uniformSample a width count residual raw
    parse (a,(width,(fuel,List.ofFn raw))) =
      (sample.1.val,(List.ofFn fun i => List.ofFn (sample.2.1 i),List.ofFn sample.2.2)) := by
  let indexBits := List.ofFn fun i : Fin a => raw (Fin.castAdd (width * count + residual) i)
  let suffix := fun i : Fin (width * count + residual) => raw (Fin.natAdd a i)
  let group := R4UniformBlocks.splitWithResidual width count residual suffix
  let blocks := List.ofFn fun i => List.ofFn (group.1 i)
  have prefixLength : indexBits.length = a := List.length_ofFn
  have blockCount : blocks.length = count := List.length_ofFn
  have sizes : ∀ block ∈ blocks, block.length = width := by
    intro block member
    change block ∈ List.ofFn (fun i => List.ofFn (group.1 i)) at member
    rw [List.mem_ofFn] at member
    obtain ⟨i, rfl⟩ := member
    exact List.length_ofFn
  have rawEq : List.ofFn raw = indexBits ++ (blocks.flatten ++ List.ofFn group.2) := by
    calc
      List.ofFn raw = indexBits ++ List.ofFn suffix := List.ofFn_add
      _ = _ := congrArg (indexBits ++ ·)
        (R4UniformBlocks.ofFn_splitWithResidual width count residual suffix)
  change parse (a,(width,(fuel,List.ofFn raw))) =
    (GapLocalCompiler.rank indexBits,(blocks,List.ofFn group.2))
  rw [rawEq, ← prefixLength]
  exact parse_replay indexBits width blocks sizes fuel (List.ofFn group.2) (enough.trans blockCount.symm)

theorem uniformSample_event_card (a width count residual : ℕ)
    (event : Sample a width count residual → Prop) [DecidablePred event] :
    Fintype.card {raw // event (uniformSample a width count residual raw)} =
      Fintype.card {sample // event sample} :=
  Fintype.card_congr (Equiv.subtypeEquiv (uniformSample a width count residual) (fun _ => Iff.rfl))

end OMA.R4TrialCoinsTime

/- From R4ProductFrame. -/

/- The direct product can frame variable-length images without losing any component. -/
namespace OMA.R4ProductFrame

open BitstringEncoding (bitEncode)
open PnpFrames (splitField split_encoded)

def pack : List (List Bool) → List Bool
  | [] => []
  | head :: rest => bitEncode head ++ false :: pack rest

def unpack : ℕ → List Bool → Option (List (List Bool))
  | 0, bits => if bits.isEmpty then some [] else none
  | count+1, bits =>
    let (head, rest) := splitField bits
    (unpack count rest).map (head :: ·)

theorem unpack_pack (blocks : List (List Bool)) : unpack blocks.length (pack blocks) = some blocks := by
  induction blocks with
  | nil => rfl
  | cons head rest ih =>
    simp only [pack,List.length_cons,unpack,split_encoded,ih,Option.map_some]

theorem length_of_unpack {count : ℕ} {bits : List Bool} {blocks : List (List Bool)}
    (parsed : unpack count bits = some blocks) : blocks.length = count := by
  induction count generalizing bits blocks with
  | zero =>
    cases bits <;> simp_all [unpack]
  | succ count ih =>
    cases pair : splitField bits with
    | mk head tail =>
      cases result : unpack count tail with
      | none => simp [unpack,pair,result] at parsed
      | some decoded =>
        have equal : head :: decoded = blocks := by simpa [unpack,pair,result] using parsed
        rw [← equal,List.length_cons,ih result]

def unpackChecked (count : ℕ) (bits : List Bool) : Option (List (List Bool)) := do
  let blocks ← unpack count bits
  if pack blocks = bits then some blocks else none

theorem unpackChecked_iff (count : ℕ) (bits : List Bool) (blocks : List (List Bool)) :
    unpackChecked count bits = some blocks ↔ blocks.length = count ∧ pack blocks = bits := by
  constructor
  · intro accepted
    cases parsed : unpack count bits with
    | none => simp [unpackChecked,parsed] at accepted
    | some decoded =>
      by_cases canonical : pack decoded = bits
      · have equal : decoded = blocks := by simpa [unpackChecked,parsed,canonical] using accepted
        subst blocks
        exact ⟨length_of_unpack parsed,canonical⟩
      · simp [unpackChecked,parsed,canonical] at accepted
  · rintro ⟨rfl,rfl⟩
    simp [unpackChecked,unpack_pack]

theorem pack_injective : Function.Injective pack := by
  intro a
  induction a with
  | nil =>
    intro b equal
    cases b with
    | nil => rfl
    | cons head rest =>
      simp [pack] at equal
  | cons head rest ih =>
    intro b equal
    cases b with
    | nil => simp [pack] at equal
    | cons other tail =>
      have parts := congrArg splitField equal
      simp only [pack,split_encoded,Prod.mk.injEq] at parts
      exact congrArg₂ List.cons parts.1 (ih parts.2)

def image (f : List Bool → List Bool) (blocks : List (List Bool)) : List Bool :=
  pack (blocks.map f)

theorem image_preimage (f : List Bool → List Bool) (blocks candidate : List (List Bool))
    (same : image f candidate = image f blocks) :
    candidate.length = blocks.length ∧
      ∀ i (h : i < blocks.length), f (candidate[i]?.getD []) = f blocks[i] := by
  have equal : candidate.map f = blocks.map f := pack_injective same
  have lengths : candidate.length = blocks.length := by
    simpa only [List.length_map] using congrArg List.length equal
  refine ⟨lengths, fun i hi => ?_⟩
  have inside : i < candidate.length := hi.trans_le lengths.symm.le
  have atIndex := congrArg (fun xs : List (List Bool) => xs[i]?) equal
  simpa [List.getElem?_eq_getElem inside,List.getElem?_eq_getElem hi] using atIndex

def fixedProduct (f : List Bool → List Bool) (count : ℕ) (bits : List Bool) : List Bool :=
  match unpackChecked count bits with
  | none => [false]
  | some blocks => true :: image f blocks

theorem fixedProduct_pack (f : List Bool → List Bool) (blocks : List (List Bool)) :
    fixedProduct f blocks.length (pack blocks) = true :: image f blocks := by
  have valid := (unpackChecked_iff blocks.length (pack blocks) blocks).mpr ⟨rfl,rfl⟩
  simp [fixedProduct,valid]

/-- An arbitrary raw preimage of a valid framed image yields each component preimage. -/
theorem fixedProduct_preimage (f : List Bool → List Bool) (blocks : List (List Bool))
    (candidate : List Bool)
    (same : fixedProduct f blocks.length candidate = fixedProduct f blocks.length (pack blocks)) :
    ∃ decoded : List (List Bool), pack decoded = candidate ∧ decoded.length = blocks.length ∧
      ∀ i (hi : i < blocks.length), f (decoded[i]?.getD []) = f blocks[i] := by
  rw [fixedProduct_pack] at same
  cases valid : unpackChecked blocks.length candidate with
  | none => simp [fixedProduct,valid] at same
  | some decoded =>
    have images : image f decoded = image f blocks := by simpa [fixedProduct,valid] using same
    obtain ⟨length,replay⟩ := image_preimage f blocks decoded images
    exact ⟨decoded,((unpackChecked_iff _ _ _).mp valid).2,length,replay⟩

end OMA.R4ProductFrame

/- From R4UnpackTime. -/

/- A polynomial-time decoder with one unary fuel cell per product field. -/
namespace OMA.R4UnpackTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists
open PnpFrames (splitField isPolyTime_splitField)

abbrev State := List Bool × List (List Bool)

def step (p : State × Bool) : State :=
  let field := splitField p.1.1
  (field.2, p.1.2 ++ [field.1])

theorem isPolyTime_step : IsPolyTime step := by
  have raw : IsPolyTime (fun p : State × Bool => p.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have fields := isPolyTime_comp' isPolyTime_splitField raw
  have head := isPolyTime_comp' isPolyTime_fst fields
  have rest := isPolyTime_comp' isPolyTime_snd fields
  have saved : IsPolyTime (fun p : State × Bool => p.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have one := isPolyTime_comp' (isPolyTime_cons (α := List Bool))
    (isPolyTime_pair head (isPolyTime_const []))
  exact isPolyTime_pair rest
    (isPolyTime_comp' (isPolyTime_append (α := List Bool)) (isPolyTime_pair saved one))

theorem split_length_bound (bits : List Bool) :
    (splitField bits).1.length + (splitField bits).2.length ≤ bits.length := by
  fun_induction splitField bits <;> simp_all
  all_goals omega

private theorem step_code_bound (p : State × Bool) :
    (bitEncode (step p)).length ≤ (bitEncode p.1).length + 1 := by
  rcases p with ⟨⟨bits, saved⟩, _⟩
  change (delimit (bitEncode (splitField bits).2) ++ bitEncode (saved ++ [(splitField bits).1])).length ≤
    (delimit (bitEncode bits) ++ bitEncode saved).length + 1
  simp only [code_append, code_cons, code_nil, List.length_append, length_delimit,
    StreamingPayload.bitEncode_length, List.length_nil, Nat.add_zero]
  have bound := split_length_bound bits
  omega

private theorem fold_code_bound (fuel : List Bool) (state : State) :
    (bitEncode (fuel.foldl (fun state bit => step (state, bit)) state)).length ≤
      (bitEncode state).length + fuel.length := by
  induction fuel generalizing state with
  | nil => simp
  | cons bit fuel ih =>
    simp only [List.foldl_cons, List.length_cons]
    have next := step_code_bound (state, bit)
    dsimp only [Prod.fst] at next
    have rest := ih (step (state, bit))
    omega

/-- Return the remaining bits and the extracted fields, in input order. -/
def decode (p : List Bool × List Bool) : State :=
  p.2.foldl (fun state bit => step (state, bit)) (p.1, [])

theorem isPolyTime_decode : IsPolyTime decode := by
  have loop := foldl_bound_from_prefix step isPolyTime_step false Polynomial.X (by
    rintro ⟨state, fuel⟩ i
    have bound := fold_code_bound (fuel.take i) state
    refine bound.trans ?_
    change (bitEncode state).length + (fuel.take i).length ≤
      Polynomial.X.eval (delimit (bitEncode state) ++ bitEncode fuel).length
    simp only [Polynomial.eval_X, List.length_append, length_delimit]
    have fuel_size := length_le_code fuel
    have prefix_size : (fuel.take i).length ≤ fuel.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    omega)
  have start : IsPolyTime (fun p : List Bool × List Bool => ((p.1, ([] : List (List Bool))), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  unfold decode
  exact isPolyTime_comp' loop start

private def splitMany : ℕ → List Bool → State
  | 0, bits => (bits, [])
  | count + 1, bits =>
    let field := splitField bits
    let rest := splitMany count field.2
    (rest.1, field.1 :: rest.2)

private theorem run_splitMany (fuel bits : List Bool) (saved : List (List Bool)) :
    fuel.foldl (fun state bit => step (state, bit)) (bits, saved) =
      ((splitMany fuel.length bits).1, saved ++ (splitMany fuel.length bits).2) := by
  induction fuel generalizing bits saved with
  | nil => simp [splitMany]
  | cons bit fuel ih =>
    rw [List.foldl_cons, step, ih]
    simp [splitMany, List.append_assoc]

private theorem unpack_splitMany (count : ℕ) (bits : List Bool) :
    R4ProductFrame.unpack count bits =
      if (splitMany count bits).1.isEmpty then some (splitMany count bits).2 else none := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih =>
    simp only [R4ProductFrame.unpack, splitMany, ih]
    split <;> simp_all

theorem unpack_eq_decode (bits fuel : List Bool) :
    R4ProductFrame.unpack fuel.length bits =
      if (decode (bits, fuel)).1.isEmpty then some (decode (bits, fuel)).2 else none := by
  simpa [decode, run_splitMany] using unpack_splitMany fuel.length bits

theorem decode_pack (blocks : List (List Bool)) (fuel : List Bool) (exactLength : fuel.length = blocks.length) :
    decode (R4ProductFrame.pack blocks, fuel) = ([], blocks) := by
  have parsed := unpack_eq_decode (R4ProductFrame.pack blocks) fuel
  rw [exactLength, R4ProductFrame.unpack_pack] at parsed
  cases result : decode (R4ProductFrame.pack blocks, fuel) with
  | mk remaining output =>
    rw [result] at parsed
    cases remaining with
    | nil => exact congrArg (fun fields => (([] : List Bool), fields)) (Option.some.inj parsed).symm
    | cons bit rest =>
      change some blocks = none at parsed
      cases parsed


end OMA.R4UnpackTime

/- From R4PackTime. -/

/- Polynomial time for the exact product frame. -/
namespace OMA.R4PackTime
open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R4ProductFrame OMA.R1RawEncodingMachine

def step (p : List Bool × List Bool) : List Bool := p.1 ++ bitEncode p.2 ++ [false]

theorem step_time : IsPolyTime step := by
  have e : IsPolyTime (fun p : List Bool × List Bool => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List Bool)) isPolyTime_snd
  have ap : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ bitEncode p.2) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair isPolyTime_fst e)
  change IsPolyTime (fun p : List Bool × List Bool => (p.1 ++ bitEncode p.2) ++ [false])
  exact isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair ap (isPolyTime_const [false]))

theorem pack_append (xs ys : List (List Bool)) : pack (xs ++ ys) = pack xs ++ pack ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pack, ih, List.append_assoc]

theorem fold_pack (xs : List (List Bool)) (acc : List Bool) :
    xs.foldl (fun b a => step (b,a)) acc = acc ++ pack xs := by
  induction xs generalizing acc with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [step, pack, List.append_assoc]

theorem pack_length_le_code (xs : List (List Bool)) :
    (pack xs).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [pack, code_nil]
  | cons x xs ih =>
    simp only [pack, List.length_append, List.length_cons, code_cons, length_delimit]
    omega

theorem fold_size (p : List Bool × List (List Bool)) (i : ℕ) :
    (bitEncode ((p.2.take i).foldl (fun b a => step (b,a)) p.1)).length ≤
      (3 * Polynomial.X : Polynomial ℕ).eval (bitEncode p).length := by
  rw [fold_pack, StreamingPayload.bitEncode_length]
  have h := pack_length_le_code (p.2.take i)
  have ht : (bitEncode (p.2.take i)).length ≤ (bitEncode p.2).length := by
    have hcode := code_append (p.2.take i) (p.2.drop i)
    rw [List.take_append_drop] at hcode
    rw [hcode, List.length_append]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  change 3 * (p.1 ++ pack (p.2.take i)).length ≤ _
  change 3 * (p.1 ++ pack (p.2.take i)).length ≤
    3 * (delimit (bitEncode p.1) ++ bitEncode p.2).length
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]
  omega

theorem isPolyTime_pack : IsPolyTime pack := by
  have h := foldl_bound_from_prefix step step_time ([] : List Bool)
    (3 * Polynomial.X) fold_size
  have composed := isPolyTime_comp' h (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)
  convert composed using 1
  funext xs
  simp [fold_pack]

end OMA.R4PackTime

/- From R1GraphBitEquality. -/

/- Exact equality of raw bitstrings in polynomial time. -/

/- Polynomial-time equality of Boolean lists. -/

namespace OMA.R1GraphBitEquality
open ComplexityTheory OMA.PolyTimeLib OMA.R1TypedLists
open OMA.R1ListEnumerate OMA.R1ListLookupTime OMA.R1ListMapWithTime

abbrev Input := List Bool × List Bool

def bitEq (p : Input × ℕ) : Bool := p.1.1[p.2]?.getD false == p.1.2[p.2]?.getD false

def test (p : Input) : Bool :=
  decide (p.1.length = p.2.length) && ((List.range p.1.length).map (fun i => bitEq (p,i))).all id

private theorem bitEq_time : IsPolyTime bitEq := by
  have x := isPolyTime_comp' isPolyTime_fst (isPolyTime_fst (α := Input) (β := ℕ))
  have y := isPolyTime_comp' isPolyTime_snd (isPolyTime_fst (α := Input) (β := ℕ))
  have a := isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair isPolyTime_snd x)
  have b := isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair isPolyTime_snd y)
  change IsPolyTime (fun p : Input × ℕ => p.1.1[p.2]?.getD false == p.1.2[p.2]?.getD false)
  exact isPolyTime_comp' StreamingNumbers.time_bool_eq (isPolyTime_pair a b)

private theorem fold_all (xs : List Bool) (b : Bool) :
    xs.foldl (fun a b => a && b) b = (b && xs.all id) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem all_time : IsPolyTime (fun xs : List Bool => xs.all id) := by
  have fold := foldl_bound_from_prefix (fun p : Bool × Bool => p.1 && p.2)
    StreamingNumbers.time_and false (Polynomial.C 1) (by
      intro p i
      generalize (p.2.take i).foldl (fun b a => b && a) p.1 = value
      cases value <;> simp <;> decide)
  have h := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)
  convert h using 1
  funext xs
  simpa using (fold_all xs true).symm

private theorem test_time : IsPolyTime test := by
  have len1 := isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_fst (α := List Bool) (β := List Bool))
  have len2 := isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_snd (α := List Bool) (β := List Bool))
  have lenEq := isPolyTime_comp' StreamingNumbers.time_nat_eq (isPolyTime_pair len1 len2)
  have rng := isPolyTime_comp' (isPolyTime_range_of_typed_length false) (isPolyTime_fst (α := List Bool) (β := List Bool))
  have mapped := isPolyTime_comp' (isPolyTime_mapWith bitEq bitEq_time 0) (isPolyTime_pair isPolyTime_id rng)
  change IsPolyTime (fun p : Input => decide (p.1.length = p.2.length) && ((List.range p.1.length).map (fun i => bitEq (p,i))).all id)
  exact isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair lenEq (isPolyTime_comp' all_time mapped))

private theorem test_eq (p : Input) : test p = decide (p.1 = p.2) := by
  rcases p with ⟨xs, ys⟩
  apply Bool.eq_iff_iff.mpr
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_range, id_eq, bitEq]
  constructor
  · rintro ⟨hlen, hall⟩
    apply List.ext_getElem hlen
    intro i h1 h2
    have h := hall _ ⟨i, h1, rfl⟩
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h
  · intro h
    subst ys
    constructor
    · rfl
    · intro b hb
      rcases hb with ⟨i, hi, rfl⟩
      simp

theorem equality_time : IsPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2)) := by
  convert test_time using 1
  funext p
  exact (test_eq p).symm

end OMA.R1GraphBitEquality

/- From R4CanonicalTime. -/

/- Check a decoded tuple by re-encoding its blocks and comparing the original bytes. -/
namespace OMA.R4CanonicalTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open R4ProductFrame (pack unpackChecked unpackChecked_iff)

def check (input : List Bool × List (List Bool)) : Bool × List (List Bool) :=
  (decide (pack input.2 = input.1),input.2)

theorem check_eq (raw : List Bool) (blocks : List (List Bool)) :
    (check (raw,blocks)).1 = true ↔ unpackChecked blocks.length raw = some blocks := by
  rw [unpackChecked_iff]
  simp [check]

theorem check_time (pack_time : IsPolyTime pack) : IsPolyTime check := by
  have blocks := isPolyTime_snd (α := List Bool) (β := List (List Bool))
  have raw := isPolyTime_fst (α := List Bool) (β := List (List Bool))
  have encoded := isPolyTime_comp' pack_time blocks
  have equal := isPolyTime_comp' R1GraphBitEquality.equality_time (isPolyTime_pair encoded raw)
  have result := isPolyTime_pair equal blocks
  exact result

theorem pack_length_ge_count (blocks : List (List Bool)) : blocks.length ≤ (pack blocks).length := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    simp only [pack,List.length_cons,List.length_append]
    omega

theorem reject_if_count_gt_length (count : ℕ) (raw : List Bool) (tooMany : raw.length < count) :
    unpackChecked count raw = none := by
  cases parsed : unpackChecked count raw with
  | none => rfl
  | some blocks =>
    obtain ⟨size,canonical⟩ := (unpackChecked_iff _ _ _).mp parsed
    have bound := pack_length_ge_count blocks
    rw [size,canonical] at bound
    omega

end OMA.R4CanonicalTime

/- From R4TaggedProductTime. -/

/- A timed tagged product agrees with the exact canonical bit-level function. -/
namespace OMA.R4TaggedProductTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open R1TypedLists (isPolyTime_cons)
open R4UnpackTime (decode isPolyTime_decode unpack_eq_decode)
open R4PackTime (isPolyTime_pack)
open R4ProductFrame (pack unpackChecked image fixedProduct)

abbrev Input := List Bool × List Bool

def decoded (input : Input) : Bool × List (List Bool) :=
  let state := decode input
  let checked := R4CanonicalTime.check (input.1,state.2)
  (state.1.isEmpty && checked.1,checked.2)

theorem decoded_eq (input : Input) :
    unpackChecked input.2.length input.1 =
      if (decoded input).1 then some (decoded input).2 else none := by
  unfold unpackChecked
  rw [unpack_eq_decode]
  cases empty : (decode input).1.isEmpty <;>
    by_cases canonical : pack (decode input).2 = input.1 <;>
    simp [decoded,R4CanonicalTime.check,empty,canonical]

theorem decoded_time : IsPolyTime decoded := by
  have remaining := isPolyTime_comp' isPolyTime_fst isPolyTime_decode
  have blocks := isPolyTime_comp' isPolyTime_snd isPolyTime_decode
  have empty := isPolyTime_comp' StreamingNumbers.time_not
    (isPolyTime_comp' StreamingPayload.isPolyTime_nonempty remaining)
  have checked := isPolyTime_comp' (R4CanonicalTime.check_time isPolyTime_pack)
    (isPolyTime_pair (isPolyTime_fst (α := List Bool) (β := List Bool)) blocks)
  have canonical := isPolyTime_comp' isPolyTime_fst checked
  have accepted := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair empty canonical)
  have result := isPolyTime_pair accepted (isPolyTime_comp' isPolyTime_snd checked)
  convert result using 1
  funext input
  simp [decoded]

def product (f : List Bool → List Bool) (input : Input) : List Bool :=
  if (decoded input).1 then true :: pack ((decoded input).2.map f) else [false]

theorem product_eq (f : List Bool → List Bool) (input : Input) :
    product f input = fixedProduct f input.2.length input.1 := by
  unfold fixedProduct
  rw [decoded_eq]
  cases valid : (decoded input).1 <;> simp [product,image,valid]

theorem product_time (f : List Bool → List Bool) (time : IsPolyTime f) : IsPolyTime (product f) := by
  have accepted := isPolyTime_comp' isPolyTime_fst decoded_time
  have blocks := isPolyTime_comp' isPolyTime_snd decoded_time
  have images := isPolyTime_comp' (R1ListMapTime.isPolyTime_map f time []) blocks
  have encoded := isPolyTime_comp' isPolyTime_pack images
  have tagged := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair (isPolyTime_const true) encoded)
  have result := isPolyTime_ite accepted tagged (isPolyTime_const [false])
  exact result

end OMA.R4TaggedProductTime

/- From R4ProjectedInverter. -/

/- Embed a challenge image and project an arbitrary valid product preimage. -/
namespace OMA.R4ProjectedInverter

open R4ProductFrame (pack unpackChecked unpackChecked_iff image fixedProduct fixedProduct_pack fixedProduct_preimage)

def productChallenge (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (imageBlock : List Bool) (others : Fin t → List Bool) : List Bool :=
  true :: pack (List.ofFn (Fin.insertNth i imageBlock (f ∘ others)))

theorem challenge_eq (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (secret : List Bool) (others : Fin t → List Bool) :
    productChallenge f i (f secret) others =
      fixedProduct f (t+1) (pack (List.ofFn (Fin.insertNth i secret others))) := by
  let blocks := List.ofFn (Fin.insertNth i secret others)
  have length : blocks.length = t+1 := List.length_ofFn
  have replay := fixedProduct_pack f blocks
  rw [length] at replay
  change productChallenge f i (f secret) others = fixedProduct f (t+1) (pack blocks)
  rw [replay]
  have images : List.ofFn (Fin.insertNth i (f secret) (f ∘ others)) = blocks.map f := by
    rw [show blocks = List.ofFn (Fin.insertNth i secret others) from rfl,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp
    · simp
  simp only [productChallenge,image,images]

def project (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (imageBlock response : List Bool) : Option (List Bool) := do
  let blocks ← unpackChecked (t+1) response
  let candidate := blocks[i.val]?.getD []
  if f candidate = imageBlock then some candidate else none

theorem project_sound (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (imageBlock response candidate : List Bool) (ok : project f i imageBlock response = some candidate) :
    f candidate = imageBlock := by
  cases parsed : unpackChecked (t+1) response with
  | none => simp [project,parsed] at ok
  | some blocks =>
    by_cases verified : f (blocks[i.val]?.getD []) = imageBlock
    · have equal : blocks[i.val]?.getD [] = candidate := by simpa [project,parsed,verified] using ok
      exact equal ▸ verified
    · simp [project,parsed,verified] at ok

theorem project_complete (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (secret response : List Bool) (others : Fin t → List Bool)
    (matchesChallenge : fixedProduct f (t+1) response = productChallenge f i (f secret) others) :
    ∃ candidate, project f i (f secret) response = some candidate ∧ f candidate = f secret := by
  let blocks := List.ofFn (Fin.insertNth i secret others)
  have length : blocks.length = t+1 := List.length_ofFn
  rw [challenge_eq] at matchesChallenge
  have replay : fixedProduct f blocks.length response = fixedProduct f blocks.length (pack blocks) := by
    simpa only [length] using matchesChallenge
  obtain ⟨decoded,canonical,count,component⟩ := fixedProduct_preimage f blocks response replay
  have parsed : unpackChecked (t+1) response = some decoded :=
    (unpackChecked_iff _ _ _).mpr ⟨count.trans length,canonical⟩
  have inside : i.val < blocks.length := i.isLt.trans_le length.symm.le
  have verified := component i.val inside
  have atIndex : blocks[i.val] = secret := by
    change (List.ofFn (Fin.insertNth i secret others))[i.val] = secret
    rw [List.getElem_ofFn]
    change Fin.insertNth (α := fun _ : Fin (t+1) => List Bool) i secret others i = secret
    simp
  rw [atIndex] at verified
  exact ⟨_,by simp [project,parsed,verified],verified⟩

end OMA.R4ProjectedInverter

/- From R4VerifiedScanTime. -/

/- Try a list of encoded inputs and select a candidate whose image is verified. -/
namespace OMA.R4VerifiedScanTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

def passes {κ : Type} (f : List Bool → List Bool) (challenge : κ → List Bool)
    (candidate : κ × List Bool) : Bool :=
  decide (f candidate.2 = challenge candidate.1)

def verified {κ α : Type} (f : List Bool → List Bool) (challenge : κ → List Bool)
    (tryOne : κ × α → List Bool) (input : κ × List α) : List (List Bool) :=
  (input.2.map (fun x => tryOne (input.1,x))).filter (fun y => passes f challenge (input.1,y))

def search {κ α : Type} (f : List Bool → List Bool) (challenge : κ → List Bool)
    (tryOne : κ × α → List Bool) (input : κ × List α) : List Bool :=
  (verified f challenge tryOne input)[0]?.getD []

theorem search_correct {κ α : Type} (f : List Bool → List Bool) (challenge : κ → List Bool)
    (tryOne : κ × α → List Bool) (input : κ × List α)
    (found : ∃ x ∈ input.2, f (tryOne (input.1,x)) = challenge input.1) :
    f (search f challenge tryOne input) = challenge input.1 := by
  obtain ⟨x,hx,ok⟩ := found
  have inList : tryOne (input.1,x) ∈ verified f challenge tryOne input := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨x,hx,rfl⟩, by simp [passes,ok]⟩
  cases result : verified f challenge tryOne input with
  | nil => simp [result] at inList
  | cons head rest =>
    have headIn : head ∈ verified f challenge tryOne input := by simp [result]
    have accept := (List.mem_filter.mp headIn).2
    simpa [search,result,passes] using accept

theorem passes_time {κ : Type} [BitstringEncoding κ] (f : List Bool → List Bool)
    (challenge : κ → List Bool) (hf : IsPolyTime f) (hc : IsPolyTime challenge) :
    IsPolyTime (passes f challenge) := by
  have image := isPolyTime_comp' hf (isPolyTime_snd (α := κ) (β := List Bool))
  have target := isPolyTime_comp' hc (isPolyTime_fst (α := κ) (β := List Bool))
  have check := isPolyTime_comp' R1GraphBitEquality.equality_time (isPolyTime_pair image target)
  exact check

theorem search_time {κ α : Type} [BitstringEncoding κ] [BitstringEncoding α] (default : α)
    (f : List Bool → List Bool) (challenge : κ → List Bool) (tryOne : κ × α → List Bool)
    (hf : IsPolyTime f) (hc : IsPolyTime challenge) (ht : IsPolyTime tryOne) :
    IsPolyTime (search f challenge tryOne) := by
  have mapped := R1ListMapWithTime.isPolyTime_mapWith tryOne ht default
  have checking := R1ListFilterTime.isPolyTime_filterWith (passes f challenge) (passes_time f challenge hf hc) []
  have accepted := isPolyTime_comp' checking (isPolyTime_pair isPolyTime_fst mapped)
  have result := isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD ([] : List Bool))
    (isPolyTime_pair (isPolyTime_const 0) accepted)
  exact result

end OMA.R4VerifiedScanTime

/- From R4ProjectionTime. -/

/- Read and verify the embedded response block using polynomial-time list operations. -/
namespace OMA.R4ProjectionTime

open ComplexityTheory OMA.PolyTimeLib
open R4TaggedProductTime (decoded decoded_eq decoded_time)

abbrev Input := List Bool × (ℕ × (List Bool × List Bool))

def readCandidate (input : Input) : List Bool :=
  (decoded input.2.2).2[input.2.1]?.getD []

def projectOrEmpty (f : List Bool → List Bool) (input : Input) : List Bool :=
  if (decoded input.2.2).1 && decide (f (readCandidate input) = input.1) then
    readCandidate input else []

theorem projection_eq (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (challenge response fuel : List Bool) (fuelLength : fuel.length = t+1) :
    projectOrEmpty f (challenge,(i.val,(response,fuel))) =
      (R4ProjectedInverter.project f i challenge response).getD [] := by
  have parsed := decoded_eq (response,fuel)
  simp only [fuelLength] at parsed
  unfold R4ProjectedInverter.project
  rw [parsed]
  cases valid : (decoded (response,fuel)).1 <;>
    by_cases checks : f ((decoded (response,fuel)).2[i.val]?.getD []) = challenge <;>
    simp [projectOrEmpty,readCandidate,valid,checks]

theorem projectOrEmpty_time (f : List Bool → List Bool) (hf : IsPolyTime f) :
    IsPolyTime (projectOrEmpty f) := by
  have fields := isPolyTime_snd (α := List Bool) (β := ℕ × (List Bool × List Bool))
  have index := isPolyTime_comp' isPolyTime_fst fields
  have raw := isPolyTime_comp' isPolyTime_snd fields
  have result := isPolyTime_comp' decoded_time raw
  have valid := isPolyTime_comp' isPolyTime_fst result
  have blocks := isPolyTime_comp' isPolyTime_snd result
  have candidate := isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD ([] : List Bool))
    (isPolyTime_pair index blocks)
  have verify := isPolyTime_comp' (R4VerifiedScanTime.passes_time f id hf isPolyTime_id)
    (isPolyTime_pair (isPolyTime_fst (α := List Bool) (β := ℕ × (List Bool × List Bool))) candidate)
  have accept := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair valid verify)
  have run := isPolyTime_ite accept candidate (isPolyTime_const [])
  exact run

end OMA.R4ProjectionTime

/- From R4TrialTime. -/

/- The single trial runs in polynomial time on typed blocks, a block index and raw inverter coins. -/
namespace OMA.R4TrialTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open R1TypedLists (isPolyTime_cons)
open R4CoinPartTime (insertAt insertAt_time insertAt_ofFn)
open R4PackTime (isPolyTime_pack)
open R4ProductFrame (pack)

abbrev ChallengeInput := List Bool × (ℕ × List (List Bool))

def challengeBits (f : List Bool → List Bool) (input : ChallengeInput) : List Bool :=
  true :: pack (insertAt (input.2.1,(input.1,input.2.2.map f)))

theorem challengeBits_eq (f : List Bool → List Bool) {t : ℕ} (i : Fin (t+1))
    (target : List Bool) (others : Fin t → List Bool) :
    challengeBits f (target,(i.val,List.ofFn others)) =
      R4ProjectedInverter.productChallenge f i target others := by
  simp only [challengeBits,List.map_ofFn,insertAt_ofFn,R4ProjectedInverter.productChallenge]

theorem challengeBits_time (f : List Bool → List Bool) (hf : IsPolyTime f) :
    IsPolyTime (challengeBits f) := by
  have target := isPolyTime_fst (α := List Bool) (β := ℕ × List (List Bool))
  have fields := isPolyTime_snd (α := List Bool) (β := ℕ × List (List Bool))
  have index := isPolyTime_comp' isPolyTime_fst fields
  have others := isPolyTime_comp' isPolyTime_snd fields
  have images := isPolyTime_comp' (R1ListMapTime.isPolyTime_map f hf []) others
  have inserted := isPolyTime_comp' (insertAt_time ([] : List Bool))
    (isPolyTime_pair index (isPolyTime_pair target images))
  have encoded := isPolyTime_comp' isPolyTime_pack inserted
  have result := isPolyTime_comp' (isPolyTime_cons (α := Bool))
    (isPolyTime_pair (isPolyTime_const true) encoded)
  exact result

abbrev TrialInput (ρ : Type) := ChallengeInput × (List Bool × ρ)

def trial {ρ : Type} (f : List Bool → List Bool) (invert : List Bool × ρ → List Bool)
    (input : TrialInput ρ) : List Bool :=
  let response := invert (challengeBits f input.1,input.2.2)
  R4ProjectionTime.projectOrEmpty f (input.1.1,(input.1.2.1,(response,input.2.1)))

theorem trial_eq {ρ : Type} (f : List Bool → List Bool) (invert : List Bool × ρ → List Bool)
    {t : ℕ} (i : Fin (t+1)) (target fuel : List Bool) (others : Fin t → List Bool) (coins : ρ)
    (fuelLength : fuel.length = t+1) :
    trial f invert ((target,(i.val,List.ofFn others)),(fuel,coins)) =
      (R4ProjectedInverter.project f i target
        (invert (R4ProjectedInverter.productChallenge f i target others,coins))).getD [] := by
  simp only [trial,challengeBits_eq]
  exact R4ProjectionTime.projection_eq f i target _ fuel fuelLength

theorem trial_time {ρ : Type} [BitstringEncoding ρ] (f : List Bool → List Bool)
    (invert : List Bool × ρ → List Bool) (hf : IsPolyTime f) (hi : IsPolyTime invert) :
    IsPolyTime (trial f invert) := by
  have challenge := isPolyTime_fst (α := ChallengeInput) (β := List Bool × ρ)
  have fuelCoins := isPolyTime_snd (α := ChallengeInput) (β := List Bool × ρ)
  have target := isPolyTime_comp' isPolyTime_fst challenge
  have index := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd challenge)
  have fuel := isPolyTime_comp' isPolyTime_fst fuelCoins
  have coins := isPolyTime_comp' isPolyTime_snd fuelCoins
  have queries := isPolyTime_comp' (challengeBits_time f hf) challenge
  have response := isPolyTime_comp' hi (isPolyTime_pair queries coins)
  have result := isPolyTime_comp' (R4ProjectionTime.projectOrEmpty_time f hf)
    (isPolyTime_pair target (isPolyTime_pair index (isPolyTime_pair response fuel)))
  exact result

end OMA.R4TrialTime

/- From R4IndependentEmbedding. -/

/- Sampling the other blocks is a bijection onto each fixed-coordinate section. -/
namespace R4IndependentEmbedding

variable {α ρ : Type} [Fintype α] [Fintype ρ] [DecidableEq α] [DecidableEq ρ]

noncomputable def sectionEquiv (t : ℕ) (fixed : α) (success : Finset ((Fin (t + 1) → α) × ρ))
    (i : Fin (t + 1)) :
    {x : (Fin t → α) × ρ // (i.insertNth fixed x.1, x.2) ∈ success} ≃
      {z : (Fin (t + 1) → α) × ρ // z ∈ success ∧ z.1 i = fixed} where
  toFun x := ⟨(i.insertNth fixed x.1.1, x.1.2), x.2, by simp⟩
  invFun z := ⟨(i.removeNth z.1.1, z.1.2), by
    rw [Fin.insertNth_removeNth, Function.update_eq_self_iff.mpr z.2.2.symm]
    exact z.2.1⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    change (i.insertNth fixed (i.removeNth z.1.1), z.1.2) = z.1
    rw [Fin.insertNth_removeNth, Function.update_eq_self_iff.mpr z.2.2.symm]

theorem embedded_success_count (t : ℕ) (fixed : α)
    (success : Finset ((Fin (t + 1) → α) × ρ)) :
    Fintype.card (Σ i : Fin (t + 1),
      {x : (Fin t → α) × ρ // (i.insertNth fixed x.1, x.2) ∈ success}) =
      ∑ i : Fin (t + 1), (success.filter fun z => z.1 i = fixed).card := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_congr (sectionEquiv t fixed success i)]
  rw [Fintype.card_subtype]
  congr 1
  ext z
  simp

end R4IndependentEmbedding

/- From R4IndependentDirectProduct. -/

open scoped BigOperators

namespace R4Independent

/-- Independent trials use one coin value per trial. All trials fail precisely when
the tuple of coin values lies in the power of the one-trial failure set. -/
theorem card_all_fail {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (trials : ℕ) (fails : Finset ρ) :
    (Finset.univ.filter (fun coins : Fin trials → ρ => ∀ i, coins i ∈ fails)).card =
      fails.card ^ trials := by
  classical
  let e : {coins : Fin trials → ρ // coins ∈ Finset.univ.filter
        (fun coins : Fin trials → ρ => ∀ i, coins i ∈ fails)} ≃
        (Fin trials → {r // r ∈ fails}) :=
    { toFun := fun coins i => ⟨coins.1 i, (Finset.mem_filter.mp coins.2).2 i⟩
      invFun := fun coins => ⟨fun i => (coins i).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => (coins i).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e

/-- A successful product run either uses no hard input or belongs to a successful
section with one hard input fixed. The section cap for each input is summed over
all coordinate choices, as in a random-coordinate embedding. -/
theorem card_success_le {α ρ : Type*} [Fintype α] [Fintype ρ] [DecidableEq α] [DecidableEq ρ]
    (t : ℕ) (hard : Finset α) (success : Finset ((Fin t → α) × ρ))
    (cap : α → ℕ)
    (hcap : ∀ a ∈ hard, (∑ i : Fin t, (success.filter fun z => z.1 i = a).card) ≤ cap a) :
    success.card ≤ (Fintype.card α - hard.card) ^ t * Fintype.card ρ +
      ∑ a ∈ hard, cap a := by
  classical
  let good : Finset α := Finset.univ \ hard
  let outside : Finset ((Fin t → α) × ρ) :=
    (Finset.univ.filter fun x : Fin t → α => ∀ i, x i ∈ good) ×ˢ Finset.univ
  let hit (i : Fin t) : Finset ((Fin t → α) × ρ) :=
    hard.biUnion fun a => success.filter fun z => z.1 i = a
  have hsubset : success ⊆ outside ∪ Finset.univ.biUnion hit := by
    intro z hz
    by_cases hg : ∀ i, z.1 i ∈ good
    · exact Finset.mem_union_left _ (by simp [outside, hg])
    · push Not at hg
      obtain ⟨i, hi⟩ := hg
      have hh : z.1 i ∈ hard := by simpa [good] using hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨z.1 i, hh, by simp [hz]⟩⟩)
  have hgood : good.card = Fintype.card α - hard.card := by
    simp [good, Finset.card_sdiff]
  have houtside : outside.card = good.card ^ t * Fintype.card ρ := by
    rw [Finset.card_product, Finset.card_univ, card_all_fail]
  calc
    success.card ≤ (outside ∪ Finset.univ.biUnion hit).card := Finset.card_le_card hsubset
    _ ≤ outside.card + (Finset.univ.biUnion hit).card := Finset.card_union_le _ _
    _ ≤ outside.card + ∑ i, (hit i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ outside.card + ∑ i : Fin t, ∑ a ∈ hard, (success.filter fun z => z.1 i = a).card :=
      Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le) _
    _ = outside.card + ∑ a ∈ hard, ∑ i : Fin t, (success.filter fun z => z.1 i = a).card := by
      rw [Finset.sum_comm]
    _ ≤ outside.card + ∑ a ∈ hard, cap a := Nat.add_le_add_left (Finset.sum_le_sum hcap) _
    _ = _ := by rw [houtside, hgood]


/-- If a hard input fixed at a uniformly chosen coordinate gives conditional
success at most `δ`, the product success probability is at most the probability
of avoiding all hard inputs plus `t * δ` times the density of hard inputs. -/
theorem success_probability_le {α ρ : Type*} [Fintype α] [Fintype ρ] [Nonempty α] [Nonempty ρ]
    [DecidableEq α] [DecidableEq ρ] (t : ℕ) (ht : 0 < t)
    (hard : Finset α) (success : Finset ((Fin t → α) × ρ)) (δ : ℚ)
    (hcap : ∀ a ∈ hard,
      ((∑ i : Fin t, (success.filter fun z => z.1 i = a).card : ℕ) : ℚ) /
        ((t : ℚ) * (Fintype.card α : ℚ) ^ (t - 1) * (Fintype.card ρ : ℚ)) ≤ δ) :
    (success.card : ℚ) / ((Fintype.card α : ℚ) ^ t * (Fintype.card ρ : ℚ)) ≤
      (1 - (hard.card : ℚ) / (Fintype.card α : ℚ)) ^ t +
        (hard.card : ℚ) / (Fintype.card α : ℚ) * t * δ := by
  classical
  let cap (a : α) := ∑ i : Fin t, (success.filter fun z => z.1 i = a).card
  have ha : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  have hρ : 0 < (Fintype.card ρ : ℚ) := by exact_mod_cast Fintype.card_pos
  have htq : 0 < (t : ℚ) := by exact_mod_cast ht
  have hbase := card_success_le t hard success cap (fun _ _ => le_rfl)
  have hsize : hard.card ≤ Fintype.card α := Finset.card_le_univ hard
  have hbaseq : (success.card : ℚ) ≤
      ((Fintype.card α : ℚ) - hard.card) ^ t * Fintype.card ρ +
        ∑ a ∈ hard, (cap a : ℚ) := by
    exact_mod_cast hbase
  have hsum : (∑ a ∈ hard, (cap a : ℚ)) ≤
      (hard.card : ℚ) * (δ * ((t : ℚ) * (Fintype.card α : ℚ) ^ (t - 1) * Fintype.card ρ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun a haMem => (div_le_iff₀ (by positivity)).mp (hcap a haMem))
  apply (div_le_iff₀ (by positivity)).mpr
  refine hbaseq.trans ((add_le_add_right hsum _).trans_eq ?_)
  have hp : (Fintype.card α : ℚ) ^ t =
      (Fintype.card α : ℚ) ^ (t - 1) * Fintype.card α := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  rw [add_mul]
  congr 1
  · rw [sub_div' (ne_of_gt ha), one_mul, div_pow]
    field_simp
  · rw [hp]
    field_simp


/-- A high overall product success rate forces a high embedding success rate on
some input in any candidate hard set large enough that the displayed bound fails. -/
theorem exists_hard_input_with_high_embedding_success {α ρ : Type*}
    [Fintype α] [Fintype ρ] [Nonempty α] [Nonempty ρ] [DecidableEq α] [DecidableEq ρ]
    (t : ℕ) (ht : 0 < t) (hard : Finset α) (success : Finset ((Fin t → α) × ρ)) (δ : ℚ)
    (hlarge : (1 - (hard.card : ℚ) / (Fintype.card α : ℚ)) ^ t +
        (hard.card : ℚ) / (Fintype.card α : ℚ) * t * δ <
      (success.card : ℚ) / ((Fintype.card α : ℚ) ^ t * (Fintype.card ρ : ℚ))) :
    ∃ a ∈ hard, δ < ((∑ i : Fin t, (success.filter fun z => z.1 i = a).card : ℕ) : ℚ) /
      ((t : ℚ) * (Fintype.card α : ℚ) ^ (t - 1) * (Fintype.card ρ : ℚ)) := by
  by_contra h
  push Not at h
  exact (not_lt_of_ge (success_probability_le t ht hard success δ h)) hlarge


end R4Independent

/- From R4EmbeddingSuccess. -/

/- A successful product inversion makes the projected single-block trial succeed. -/
namespace OMA.R4EmbeddingSuccess

open Finset
open R4ProductFrame (pack fixedProduct)
open R4ProjectedInverter (productChallenge challenge_eq project project_complete project_sound)

variable {α ρ : Type} [Fintype α] [Fintype ρ] [DecidableEq α] [DecidableEq ρ]

def productAt (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (blocks : Fin (t+1) → α) : List Bool :=
  fixedProduct f (t+1) (pack (List.ofFn (encode ∘ blocks)))

noncomputable def productSuccess (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (invert : List Bool → ρ → List Bool) : Finset ((Fin (t+1) → α) × ρ) := by
  classical
  exact univ.filter fun z => fixedProduct f (t+1) (invert (productAt t encode f z.1) z.2) =
    productAt t encode f z.1

def projectedTrial (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (invert : List Bool → ρ → List Bool) (imageBlock : List Bool)
    (z : Fin (t+1) × ((Fin t → α) × ρ)) : Option (List Bool) :=
  let image := productChallenge f z.1 imageBlock (encode ∘ z.2.1)
  project f z.1 imageBlock (invert image z.2.2)

noncomputable def projectedSuccess (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (invert : List Bool → ρ → List Bool) (imageBlock : List Bool) :
    Finset (Fin (t+1) × ((Fin t → α) × ρ)) := by
  classical
  exact univ.filter fun z => (projectedTrial t encode f invert imageBlock z).isSome

omit [Fintype α] [Fintype ρ] [DecidableEq α] [DecidableEq ρ] in
theorem candidate_sound (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (invert : List Bool → ρ → List Bool) (imageBlock candidate : List Bool)
    (z : Fin (t+1) × ((Fin t → α) × ρ))
    (accepted : projectedTrial t encode f invert imageBlock z = some candidate) :
    f candidate = imageBlock := by
  exact project_sound f z.1 imageBlock _ candidate accepted

theorem sectional_count_le_projected (t : ℕ) (encode : α → List Bool) (f : List Bool → List Bool)
    (invert : List Bool → ρ → List Bool) (fixed : α) :
    (∑ i : Fin (t+1), ((productSuccess t encode f invert).filter fun z => z.1 i = fixed).card) ≤
      (projectedSuccess t encode f invert (f (encode fixed))).card := by
  classical
  let success := productSuccess t encode f invert
  let good := projectedSuccess t encode f invert (f (encode fixed))
  have embedding := R4IndependentEmbedding.embedded_success_count t fixed success
  change (∑ i : Fin (t+1), (success.filter fun z => z.1 i = fixed).card) ≤ good.card
  rw [← embedding, ← Fintype.card_coe good]
  let toGood : (Σ i : Fin (t+1), {x : (Fin t → α) × ρ // (i.insertNth fixed x.1,x.2) ∈ success}) →
      ↥good := fun x => ⟨(x.1,x.2.val),by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have commute : encode ∘ (x.1.insertNth fixed x.2.val.1) =
        x.1.insertNth (encode fixed) (encode ∘ x.2.val.1) := by
      funext j
      refine Fin.succAboveCases x.1 ?_ (fun k => ?_) j <;> simp
    have imageEq : productChallenge f x.1 (f (encode fixed)) (encode ∘ x.2.val.1) =
        productAt t encode f (x.1.insertNth fixed x.2.val.1) := by
      rw [challenge_eq,productAt,commute]
    have done := (mem_filter.mp x.2.property).2
    change fixedProduct f (t+1) (invert (productAt t encode f (x.1.insertNth fixed x.2.val.1)) x.2.val.2) =
      productAt t encode f (x.1.insertNth fixed x.2.val.1) at done
    rw [← imageEq] at done
    obtain ⟨candidate,ok,_⟩ := project_complete f x.1 (encode fixed)
      (invert (productChallenge f x.1 (f (encode fixed)) (encode ∘ x.2.val.1)) x.2.val.2)
      (encode ∘ x.2.val.1) done
    change (project f x.1 (f (encode fixed)) _).isSome = true
    simp [ok]⟩
  apply Fintype.card_le_of_injective toGood
  rintro ⟨i,x⟩ ⟨j,y⟩ same
  have eq : (i,x.val) = (j,y.val) := congrArg Subtype.val same
  obtain ⟨rfl, rest⟩ := Prod.mk.inj eq
  have eqXY : x = y := Subtype.ext rest
  cases eqXY
  rfl

theorem high_product_success_forces_trial [Nonempty α] [Nonempty ρ] (t : ℕ)
    (encode : α → List Bool) (f : List Bool → List Bool) (invert : List Bool → ρ → List Bool)
    (hard : Finset α) (δ : ℚ)
    (high : (1-(hard.card : ℚ)/Fintype.card α)^(t+1) +
        (hard.card : ℚ)/Fintype.card α * (t+1) * δ <
      ((productSuccess t encode f invert).card : ℚ) /
        ((Fintype.card α : ℚ)^(t+1)*Fintype.card ρ)) :
    ∃ a ∈ hard, δ < ((projectedSuccess t encode f invert (f (encode a))).card : ℚ) /
      ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) := by
  obtain ⟨a,mem,large⟩ := R4Independent.exists_hard_input_with_high_embedding_success
    (t+1) (by omega) hard (productSuccess t encode f invert) δ (by simpa using high)
  have lower : δ < ((∑ i : Fin (t+1),
      ((productSuccess t encode f invert).filter fun z => z.1 i = a).card : ℕ) : ℚ) /
      ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) := by simpa using large
  have count := sectional_count_le_projected t encode f invert a
  have asRat : ((∑ i : Fin (t+1),
      ((productSuccess t encode f invert).filter fun z => z.1 i = a).card : ℕ) : ℚ) ≤
      ((projectedSuccess t encode f invert (f (encode a))).card : ℚ) := by exact_mod_cast count
  exact ⟨a,mem,lower.trans_le (div_le_div_of_nonneg_right asRat (by positivity))⟩

theorem few_low_success_inputs [Nonempty α] [Nonempty ρ] (t : ℕ)
    (encode : α → List Bool) (f : List Bool → List Bool) (invert : List Bool → ρ → List Bool)
    (density δ : ℚ) (delta_nonneg : 0 ≤ δ)
    (high : (1-density)^(t+1)+(t+1)*δ < ((productSuccess t encode f invert).card : ℚ) /
      ((Fintype.card α : ℚ)^(t+1)*Fintype.card ρ)) :
    let low := univ.filter fun a : α =>
      ((projectedSuccess t encode f invert (f (encode a))).card : ℚ) /
        ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) ≤ δ
    (low.card : ℚ)/Fintype.card α < density := by
  classical
  let low := univ.filter fun a : α =>
    ((projectedSuccess t encode f invert (f (encode a))).card : ℚ) /
      ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) ≤ δ
  let badDensity := (low.card : ℚ)/Fintype.card α
  change badDensity < density
  have total : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  have badBound : badDensity ≤ 1 := (div_le_one (by positivity)).mpr (by
    exact_mod_cast card_le_univ low)
  by_contra! many
  have power : (1-badDensity)^(t+1) ≤ (1-density)^(t+1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr badBound) (by linarith) _
  have error : badDensity*(t+1)*δ ≤ (t+1)*δ := by
    calc
      _ ≤ 1*(t+1)*δ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right badBound (by positivity)) delta_nonneg
      _ = _ := by ring
  have strong := (add_le_add power error).trans_lt high
  obtain ⟨a,ha,success⟩ := high_product_success_forces_trial t encode f invert low δ strong
  exact (not_lt_of_ge (mem_filter.mp ha).2) success

end OMA.R4EmbeddingSuccess

/- From R4RawTrialTime. -/

/- Run a single embedded inversion trial directly on its raw tape. -/
namespace OMA.R4RawTrialTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

abbrev Input := (List Bool × List Bool) × R4TrialCoinsTime.Input

def run (f : List Bool → List Bool) (invert : List Bool × List Bool → List Bool)
    (input : Input) : List Bool :=
  let parsed := R4TrialCoinsTime.parse input.2
  R4TrialTime.trial f invert
    ((input.1.1,(parsed.1,parsed.2.1)),(input.1.2,parsed.2.2))

theorem run_time (f : List Bool → List Bool) (invert : List Bool × List Bool → List Bool)
    (hf : IsPolyTime f) (hi : IsPolyTime invert) : IsPolyTime (run f invert) := by
  have inputs := isPolyTime_fst (α := List Bool × List Bool) (β := R4TrialCoinsTime.Input)
  have target := isPolyTime_comp' isPolyTime_fst inputs
  have projectionFuel := isPolyTime_comp' isPolyTime_snd inputs
  have parsed := isPolyTime_comp' R4TrialCoinsTime.parse_time
    (isPolyTime_snd (α := List Bool × List Bool) (β := R4TrialCoinsTime.Input))
  have index := isPolyTime_comp' isPolyTime_fst parsed
  have blocksAndCoins := isPolyTime_comp' isPolyTime_snd parsed
  have blocks := isPolyTime_comp' isPolyTime_fst blocksAndCoins
  have coins := isPolyTime_comp' isPolyTime_snd blocksAndCoins
  have result := isPolyTime_comp' (R4TrialTime.trial_time f invert hf hi)
    (isPolyTime_pair (isPolyTime_pair target (isPolyTime_pair index blocks))
      (isPolyTime_pair projectionFuel coins))
  exact result

noncomputable def trialSample (a width count coins : ℕ) (power : 2 ^ a = count + 1) :
    (Fin (a + (width * count + coins)) → Bool) ≃
      Fin (count + 1) × ((Fin count → Fin width → Bool) × (Fin coins → Bool)) :=
  (R4TrialCoinsTime.uniformSample a width count coins).trans
    (Equiv.prodCongr (finCongr power) (Equiv.refl _))

theorem run_eq (f : List Bool → List Bool) (invert : List Bool × List Bool → List Bool)
    (a width count coins : ℕ) (power : 2 ^ a = count + 1)
    (raw : Fin (a + (width * count + coins)) → Bool)
    (target projectionFuel blockFuel : List Bool) (enough : blockFuel.length = count)
    (projectionLength : projectionFuel.length = count + 1) :
    run f invert ((target,projectionFuel),(a,(width,(blockFuel,List.ofFn raw)))) =
      (R4EmbeddingSuccess.projectedTrial count List.ofFn f
        (fun image tape => invert (image,List.ofFn tape)) target
        (trialSample a width count coins power raw)).getD [] := by
  dsimp only [run]
  rw [R4TrialCoinsTime.parse_uniformSample a width count coins raw blockFuel enough]
  exact R4TrialTime.trial_eq f invert (Fin.cast power _) target projectionFuel _ _ projectionLength

theorem run_succeeds_of_projectedTrial (f : List Bool → List Bool)
    (invert : List Bool × List Bool → List Bool)
    (a width count coins : ℕ) (power : 2 ^ a = count + 1)
    (raw : Fin (a + (width * count + coins)) → Bool)
    (target projectionFuel blockFuel answer : List Bool) (enough : blockFuel.length = count)
    (projectionLength : projectionFuel.length = count + 1)
    (success : R4EmbeddingSuccess.projectedTrial count List.ofFn f
      (fun image tape => invert (image,List.ofFn tape)) target
      (trialSample a width count coins power raw) = some answer) :
    f (run f invert ((target,projectionFuel),(a,(width,(blockFuel,List.ofFn raw))))) = target := by
  rw [run_eq f invert a width count coins power raw target projectionFuel blockFuel enough
    projectionLength, success]
  exact R4EmbeddingSuccess.candidate_sound count List.ofFn f _ target answer _ success

def runWith {σ : Type} (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool) (input : σ × Input) : List Bool :=
  let parsed := R4TrialCoinsTime.parse input.2.2
  R4TrialTime.trial f invert
    ((input.2.1.1,(parsed.1,parsed.2.1)),(input.2.1.2,(input.1,parsed.2.2)))

theorem runWith_eq {σ : Type} (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool) (context : σ) (input : Input) :
    runWith f invert (context,input) =
      run f (fun p => invert (p.1,(context,p.2))) input := rfl

theorem runWith_time {σ : Type} [BitstringEncoding σ] (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool)
    (hf : IsPolyTime f) (hi : IsPolyTime invert) : IsPolyTime (runWith f invert) := by
  have context := isPolyTime_fst (α := σ) (β := Input)
  have input := isPolyTime_snd (α := σ) (β := Input)
  have fields := isPolyTime_comp' isPolyTime_fst input
  have target := isPolyTime_comp' isPolyTime_fst fields
  have projectionFuel := isPolyTime_comp' isPolyTime_snd fields
  have parsed := isPolyTime_comp' R4TrialCoinsTime.parse_time (isPolyTime_comp' isPolyTime_snd input)
  have index := isPolyTime_comp' isPolyTime_fst parsed
  have blocksAndCoins := isPolyTime_comp' isPolyTime_snd parsed
  have blocks := isPolyTime_comp' isPolyTime_fst blocksAndCoins
  have coins := isPolyTime_comp' isPolyTime_snd blocksAndCoins
  have result := isPolyTime_comp' (R4TrialTime.trial_time f invert hf hi)
    (isPolyTime_pair (isPolyTime_pair target (isPolyTime_pair index blocks))
      (isPolyTime_pair projectionFuel (isPolyTime_pair context coins)))
  exact result

end OMA.R4RawTrialTime

/- From R4RepeatedTrialTime. -/

/- Ordered verified retries on consecutive fixed-width raw coin blocks. -/
namespace OMA.R4RepeatedTrialTime

open ComplexityTheory OMA.PolyTimeLib

def run (f : List Bool → List Bool) (attempt : List Bool × List Bool → List Bool)
    (input : List Bool × (ℕ × (List Bool × List Bool))) : List Bool :=
  R4VerifiedScanTime.search f id attempt
    (input.1, (R4CoinBlocks.chunks input.2).2)

theorem run_time (f : List Bool → List Bool) (attempt : List Bool × List Bool → List Bool)
    (hf : IsPolyTime f) (ha : IsPolyTime attempt) : IsPolyTime (run f attempt) := by
  have chunks := isPolyTime_comp' R4CoinBlocks.chunks_time
    (isPolyTime_snd (α := List Bool) (β := ℕ × (List Bool × List Bool)))
  have blocks := isPolyTime_comp' isPolyTime_snd chunks
  have input := isPolyTime_pair isPolyTime_fst blocks
  unfold run
  exact isPolyTime_comp' (R4VerifiedScanTime.search_time [] f id attempt hf isPolyTime_id ha) input

theorem replay (f : List Bool → List Bool) (attempt : List Bool × List Bool → List Bool)
    (target : List Bool) (width : ℕ) (blocks : List (List Bool))
    (sizes : ∀ block ∈ blocks, block.length = width)
    (fuel remainder : List Bool) (enough : fuel.length = blocks.length) :
    run f attempt (target,(width,(blocks.flatten ++ remainder,fuel))) =
      R4VerifiedScanTime.search f id attempt (target,blocks) := by
  simp only [run, R4CoinBlocks.chunks_flatten width blocks sizes fuel remainder enough]

theorem replay_first (f : List Bool → List Bool) (attempt : List Bool × List Bool → List Bool)
    (target : List Bool) (width : ℕ) (before after : List (List Bool)) (chosen : List Bool)
    (sizes : ∀ block ∈ before ++ chosen :: after, block.length = width)
    (fuel remainder : List Bool) (enough : fuel.length = (before ++ chosen :: after).length)
    (earlierFail : ∀ block ∈ before, f (attempt (target,block)) ≠ target)
    (chosenPass : f (attempt (target,chosen)) = target) :
    run f attempt (target,(width,((before ++ chosen :: after).flatten ++ remainder,fuel))) =
      attempt (target,chosen) := by
  rw [replay f attempt target width (before ++ chosen :: after) sizes fuel remainder enough]
  have empty : (before.map (fun block => attempt (target,block))).filter
      (fun y => R4VerifiedScanTime.passes f id (target,y)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    obtain ⟨block,hb,rfl⟩ := List.mem_map.mp hy
    simp [R4VerifiedScanTime.passes, earlierFail block hb]
  simp only [R4VerifiedScanTime.passes, id] at empty
  simp [R4VerifiedScanTime.search, R4VerifiedScanTime.verified, List.map_append,
    List.filter_append, empty, R4VerifiedScanTime.passes, chosenPass]
theorem replay_correct (f : List Bool → List Bool) (attempt : List Bool × List Bool → List Bool)
    (target : List Bool) (width : ℕ) (blocks : List (List Bool))
    (sizes : ∀ block ∈ blocks, block.length = width)
    (fuel remainder : List Bool) (enough : fuel.length = blocks.length)
    (found : ∃ block ∈ blocks, f (attempt (target,block)) = target) :
    f (run f attempt (target,(width,(blocks.flatten ++ remainder,fuel)))) = target := by
  rw [replay f attempt target width blocks sizes fuel remainder enough]
  exact R4VerifiedScanTime.search_correct f id attempt (target,blocks) found

/-- Carry one shared context through every retry of the uniform machine. -/
def runWith {σ : Type} (f : List Bool → List Bool)
    (attempt : σ × (List Bool × List Bool) → List Bool)
    (input : σ × (List Bool × (ℕ × (List Bool × List Bool)))) : List Bool :=
  R4VerifiedScanTime.search f Prod.snd (fun p : (σ × List Bool) × List Bool =>
    attempt (p.1.1,(p.1.2,p.2)))
    ((input.1,input.2.1), (R4CoinBlocks.chunks input.2.2).2)

theorem runWith_eq {σ : Type} (f : List Bool → List Bool)
    (attempt : σ × (List Bool × List Bool) → List Bool) (context : σ)
    (input : List Bool × (ℕ × (List Bool × List Bool))) :
    runWith f attempt (context,input) = run f (fun p => attempt (context,p)) input := by
  rfl

theorem runWith_time {σ : Type} [BitstringEncoding σ]
    (f : List Bool → List Bool) (attempt : σ × (List Bool × List Bool) → List Bool)
    (hf : IsPolyTime f) (ha : IsPolyTime attempt) : IsPolyTime (runWith f attempt) := by
  have c := isPolyTime_fst (α := σ) (β := List Bool × (ℕ × (List Bool × List Bool)))
  have rest := isPolyTime_snd (α := σ) (β := List Bool × (ℕ × (List Bool × List Bool)))
  have target := isPolyTime_comp' isPolyTime_fst rest
  have raw := isPolyTime_comp' isPolyTime_snd rest
  have blocks := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' R4CoinBlocks.chunks_time raw)
  have setup := isPolyTime_pair (isPolyTime_pair c target) blocks
  have first := isPolyTime_fst (α := σ × List Bool) (β := List Bool)
  have ctx := isPolyTime_comp' isPolyTime_fst first
  have challenge := isPolyTime_comp' isPolyTime_snd first
  have tape := isPolyTime_snd (α := σ × List Bool) (β := List Bool)
  have attemptTime := isPolyTime_comp' ha (isPolyTime_pair ctx (isPolyTime_pair challenge tape))
  unfold runWith
  exact isPolyTime_comp' (R4VerifiedScanTime.search_time [] f Prod.snd _ hf isPolyTime_snd attemptTime) setup

end OMA.R4RepeatedTrialTime

/- From R4RawRetryTime. -/

/- A uniform repeated inverter with trial dimensions and product input length in its context. -/
namespace OMA.R4RawRetryTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

abbrev Settings (σ : Type) := σ × (List Bool × (ℕ × (ℕ × List Bool)))
abbrev Input (σ : Type) := Settings σ × (List Bool × (ℕ × (List Bool × List Bool)))

private def attempt {σ : Type} (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool)
    (input : Settings σ × (List Bool × List Bool)) : List Bool :=
  let (context, projectionFuel, indexWidth, blockWidth, blockFuel) := input.1
  let (target, raw) := input.2
  R4RawTrialTime.runWith f invert (context,((target,projectionFuel),
    (indexWidth,(blockWidth,(blockFuel,raw)))))

private theorem attempt_time {σ : Type} [BitstringEncoding σ] (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool)
    (hf : IsPolyTime f) (hi : IsPolyTime invert) : IsPolyTime (attempt f invert) := by
  have settings := isPolyTime_fst (α := Settings σ) (β := List Bool × List Bool)
  have context := isPolyTime_comp' isPolyTime_fst settings
  have dimensions := isPolyTime_comp' isPolyTime_snd settings
  have projectionFuel := isPolyTime_comp' isPolyTime_fst dimensions
  have parser := isPolyTime_comp' isPolyTime_snd dimensions
  have indexWidth := isPolyTime_comp' isPolyTime_fst parser
  have block := isPolyTime_comp' isPolyTime_snd parser
  have blockWidth := isPolyTime_comp' isPolyTime_fst block
  have blockFuel := isPolyTime_comp' isPolyTime_snd block
  have targetAndRaw := isPolyTime_snd (α := Settings σ) (β := List Bool × List Bool)
  have target := isPolyTime_comp' isPolyTime_fst targetAndRaw
  have raw := isPolyTime_comp' isPolyTime_snd targetAndRaw
  have result := isPolyTime_comp' (R4RawTrialTime.runWith_time f invert hf hi)
    (isPolyTime_pair context (isPolyTime_pair (isPolyTime_pair target projectionFuel)
      (isPolyTime_pair indexWidth (isPolyTime_pair blockWidth (isPolyTime_pair blockFuel raw)))))
  exact result

def run {σ : Type} (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool) (input : Input σ) : List Bool :=
  R4RepeatedTrialTime.runWith f (attempt f invert) input

theorem run_time {σ : Type} [BitstringEncoding σ] (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool)
    (hf : IsPolyTime f) (hi : IsPolyTime invert) : IsPolyTime (run f invert) :=
  R4RepeatedTrialTime.runWith_time f (attempt f invert) hf (attempt_time f invert hf hi)

theorem run_eq {σ : Type} (f : List Bool → List Bool)
    (invert : List Bool × (σ × List Bool) → List Bool) (context : σ) (target : List Bool)
    (projectionFuel : List Bool) (indexWidth blockWidth tapeWidth : ℕ)
    (blockFuel raw retryFuel : List Bool) :
    run f invert ((context,projectionFuel,indexWidth,blockWidth,blockFuel),
      (target,(tapeWidth,(raw,retryFuel)))) =
      R4RepeatedTrialTime.run f (fun p => R4RawTrialTime.run f
        (fun q => invert (q.1,(context,q.2))) ((p.1,projectionFuel),(indexWidth,(blockWidth,(blockFuel,p.2)))))
        (target,(tapeWidth,(raw,retryFuel))) := rfl

end OMA.R4RawRetryTime

/- From R4LengthSchedule. -/

/- Dyadic block lengths and block counts for an all-length direct product. -/
namespace OMA.R4LengthSchedule

def exponent (d N : ℕ) : ℕ := Nat.log 2 N / (d + 1)

def blockLength (d N : ℕ) : ℕ := 2 ^ exponent d N

def blockCount (d N : ℕ) : ℕ := 2 ^ (d * exponent d N)

theorem blockCount_eq_pow (d N : ℕ) : blockCount d N = blockLength d N ^ d := by
  rw [blockCount, blockLength, ← Nat.pow_mul, Nat.mul_comm d]

theorem usedLength_eq_pow (d N : ℕ) :
    blockLength d N * blockCount d N = blockLength d N ^ (d + 1) := by
  rw [blockCount_eq_pow, Nat.pow_succ, Nat.mul_comm]

theorem usedLength_le {d N : ℕ} (positive : 0 < N) :
    blockLength d N * blockCount d N ≤ N := by
  rw [usedLength_eq_pow, blockLength, ← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 positive.ne')

theorem length_lt_next (d N : ℕ) : N < (2 * blockLength d N) ^ (d + 1) := by
  have bound : Nat.log 2 N < (exponent d N + 1) * (d + 1) := by
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp (Nat.lt_succ_self _)
  rw [blockLength, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt bound))

theorem threshold_le_blockLength {d N m : ℕ} (large : (2 * m) ^ (d + 1) ≤ N) :
    m ≤ blockLength d N := by
  apply Nat.le_of_not_gt
  intro small
  have smaller : 2 * blockLength d N ≤ 2 * m := Nat.mul_le_mul_left 2 small.le
  exact (length_lt_next d N).not_ge (large.trans' (Nat.pow_le_pow_left smaller _))

theorem exponent_eq_iff {d N k : ℕ} (positive : 0 < N) :
    exponent d N = k ↔
      (2 ^ k : ℕ) ^ (d + 1) ≤ N ∧ N < (2 * (2 ^ k : ℕ)) ^ (d + 1) := by
  have base : 1 < (2 : ℕ) := by decide
  rw [← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_mul]
  rw [← Nat.le_log_iff_pow_le base positive.ne',
    ← Nat.log_lt_iff_lt_pow base positive.ne']
  rw [exponent, ← Nat.le_div_iff_mul_le (Nat.succ_pos d),
    ← Nat.div_lt_iff_lt_mul (Nat.succ_pos d), Nat.lt_succ_iff]
  exact ⟨fun equal => ⟨equal.ge, equal.le⟩, fun ⟨lower, upper⟩ => Nat.le_antisymm upper lower⟩


end OMA.R4LengthSchedule

/- From R4RetrySetupTime. -/

/- Build the direct-product fuel and its index width from a unary length token. -/
namespace OMA.R4RetrySetupTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open OMA.R1RawEncodingMachine (isPolyTime_encode)

def blockFuelPair (d : ℕ) (u : List Bool) : List Bool × List Bool :=
  let all := List.replicate (u.length ^ d) false
  (all, all.tail)

theorem blockFuelPair_eq (d : ℕ) (u : List Bool) :
    blockFuelPair d u = (List.replicate (u.length ^ d) false, List.replicate (u.length ^ d - 1) false) := by
  simp [blockFuelPair]

theorem isPolyTime_blockFuelPair (d : ℕ) : IsPolyTime (blockFuelPair d) := by
  have fuel : IsPolyTime (fun u : List Bool => List.replicate (u.length ^ d) false) := by
    simpa using isPolyTime_unaryPoly (Polynomial.X ^ d)
  exact isPolyTime_pair fuel (isPolyTime_comp' CounterMachine.isPolyTime_tail fuel)

def indexWidth (d : ℕ) (u : List Bool) : ℕ := d * (bitEncode u.length).tail.length

theorem isPolyTime_indexWidth (d : ℕ) : IsPolyTime (indexWidth d) := by
  have bits := isPolyTime_comp' (isPolyTime_encode ℕ) StreamingNumbers.time_length
  have shortened := isPolyTime_comp' CounterMachine.isPolyTime_tail bits
  have scaled := isPolyTime_unaryPoly (Polynomial.C d * Polynomial.X)
  have width := isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_comp' scaled shortened)
  unfold indexWidth
  simpa only [List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using width

private theorem encodeNat_double {n : ℕ} (positive : 0 < n) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  unfold Computability.encodeNat
  cases repr : (n : Num) with
  | zero =>
    have zero : n = 0 := by simpa using congrArg ((↑) : Num → ℕ) repr
    omega
  | pos p =>
    have value : n = (p : ℕ) := by simpa using congrArg ((↑) : Num → ℕ) repr
    have doubled : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      apply Num.to_nat_inj.1
      simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, value]
      omega
    rw [doubled]
    rfl

private theorem encodeNat_two_pow_length (j : ℕ) : (Computability.encodeNat (2 ^ j)).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Nat.mul_comm, encodeNat_double (by positivity), List.length_cons, ih]

theorem indexWidth_dyadic (d j : ℕ) (u : List Bool) (length_eq : u.length = 2 ^ j) :
    indexWidth d u = d * j := by
  rw [indexWidth, length_eq, List.length_tail]
  change d * ((Computability.encodeNat (2 ^ j)).length - 1) = d * j
  rw [encodeNat_two_pow_length, Nat.add_sub_cancel]

theorem two_pow_indexWidth_dyadic (d j : ℕ) (u : List Bool) (length_eq : u.length = 2 ^ j) :
    2 ^ indexWidth d u = u.length ^ d := by
  rw [indexWidth_dyadic d j u length_eq, length_eq, ← pow_mul, Nat.mul_comm d]


end OMA.R4RetrySetupTime

/- From R4TrialWidthTime. -/

/- Assemble the index, replacement blocks, and attacker coins for a single trial. -/
namespace OMA.R4TrialWidthTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open OMA.R1RawEncodingMachine (isPolyTime_encode)
open R4RetrySetupTime (indexWidth)

abbrev Input := List Bool × ℕ

/-- Clip a binary nominal length to the polynomial bound in the unary block length. -/
def lengthToken (d : ℕ) (p : Input) : List Bool :=
  (List.replicate ((2 * p.1.length) ^ (d + 1)) false).take p.2

theorem isPolyTime_lengthToken (d : ℕ) : IsPolyTime (lengthToken d) := by
  have bound : IsPolyTime (fun u : List Bool => List.replicate ((2 * u.length) ^ (d + 1)) false) := by
    convert isPolyTime_unaryPoly ((2 * Polynomial.X) ^ (d + 1)) using 1
    funext u
    simp
  have fuel := isPolyTime_comp' bound (isPolyTime_fst (α := List Bool) (β := ℕ))
  unfold lengthToken
  exact isPolyTime_comp' (GapListTakeTime.isPolyTime_take false) (isPolyTime_pair isPolyTime_snd fuel)

theorem lengthToken_length (d : ℕ) (p : Input) :
    (lengthToken d p).length = min p.2 ((2 * p.1.length) ^ (d + 1)) := by
  simp [lengthToken]

theorem lengthToken_exact (d : ℕ) (p : Input) (inRange : p.2 ≤ (2 * p.1.length) ^ (d + 1)) :
    lengthToken d p = List.replicate p.2 false := by
  simp [lengthToken, Nat.min_eq_left inRange]

theorem lengthToken_exact_of_scheduled (d N : ℕ) (u : List Bool)
    (scheduled : u.length = R4LengthSchedule.blockLength d N) :
    lengthToken d (u, N) = List.replicate N false :=
  lengthToken_exact d (u, N) (by simpa only [Prod.fst, Prod.snd, scheduled] using
    (R4LengthSchedule.length_lt_next d N).le)

private def indexToken (d : ℕ) (u : List Bool) : List Bool := List.replicate (indexWidth d u) false

private theorem isPolyTime_indexToken (d : ℕ) : IsPolyTime (indexToken d) := by
  have bits := isPolyTime_comp' (isPolyTime_encode ℕ) StreamingNumbers.time_length
  have remainder := isPolyTime_comp' CounterMachine.isPolyTime_tail bits
  have timed := isPolyTime_comp' (isPolyTime_unaryPoly (Polynomial.C d * Polynomial.X)) remainder
  unfold indexToken indexWidth
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using timed

private def replacementToken (d : ℕ) (u : List Bool) : List Bool :=
  (List.replicate (u.length ^ (d + 1)) false).drop u.length

private theorem isPolyTime_replacementToken (d : ℕ) : IsPolyTime (replacementToken d) := by
  have full : IsPolyTime (fun u : List Bool => List.replicate (u.length ^ (d + 1)) false) := by
    simpa using isPolyTime_unaryPoly (Polynomial.X ^ (d + 1))
  unfold replacementToken
  exact isPolyTime_comp' (R1ListLookupTime.isPolyTime_drop false)
    (isPolyTime_pair StreamingNumbers.time_length full)

private theorem replacementToken_length (d : ℕ) (u : List Bool) :
    (replacementToken d u).length = u.length * (u.length ^ d - 1) := by
  simp only [replacementToken, List.length_drop, List.length_replicate, pow_succ', Nat.mul_sub_left_distrib,
    Nat.mul_one]

/-- A unary list with the width of a full repeated-trial tape segment. -/
def trialToken (d : ℕ) (q : Polynomial ℕ) (p : Input) : List Bool :=
  indexToken d p.1 ++ replacementToken d p.1 ++ List.replicate (q.eval (lengthToken d p).length) false

theorem isPolyTime_trialToken (d : ℕ) (q : Polynomial ℕ) : IsPolyTime (trialToken d q) := by
  have u := isPolyTime_fst (α := List Bool) (β := ℕ)
  have index := isPolyTime_comp' (isPolyTime_indexToken d) u
  have replacements := isPolyTime_comp' (isPolyTime_replacementToken d) u
  have attacker := isPolyTime_comp' (isPolyTime_unaryPoly q) (isPolyTime_lengthToken d)
  have append := OMA.R1TypedLists.isPolyTime_append (α := Bool)
  have prefixToken := isPolyTime_comp' append (isPolyTime_pair index replacements)
  unfold trialToken
  exact isPolyTime_comp' append (isPolyTime_pair prefixToken attacker)

def trialWidth (d : ℕ) (q : Polynomial ℕ) (p : Input) : ℕ := (trialToken d q p).length

theorem isPolyTime_trialWidth (d : ℕ) (q : Polynomial ℕ) : IsPolyTime (trialWidth d q) := by
  unfold trialWidth
  exact isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_trialToken d q)

theorem trialWidth_clipped (d : ℕ) (q : Polynomial ℕ) (p : Input) :
    trialWidth d q p = indexWidth d p.1 + p.1.length * (p.1.length ^ d - 1) +
      q.eval (min p.2 ((2 * p.1.length) ^ (d + 1))) := by
  simp only [trialWidth, trialToken, List.length_append, indexToken, List.length_replicate,
    replacementToken_length, lengthToken_length]

theorem trialWidth_exact (d : ℕ) (q : Polynomial ℕ) (u : List Bool) (N : ℕ)
    (inRange : N ≤ (2 * u.length) ^ (d + 1)) :
    trialWidth d q (u, N) = indexWidth d u + u.length * (u.length ^ d - 1) + q.eval N := by
  simpa only [Prod.fst, Prod.snd, Nat.min_eq_left inRange] using trialWidth_clipped d q (u, N)

theorem trialWidth_exact_of_scheduled (d : ℕ) (q : Polynomial ℕ) (u : List Bool) (N : ℕ)
    (scheduled : u.length = R4LengthSchedule.blockLength d N) :
    trialWidth d q (u, N) = indexWidth d u + u.length * (u.length ^ d - 1) + q.eval N :=
  trialWidth_exact d q u N (by rw [scheduled]; exact (R4LengthSchedule.length_lt_next d N).le)


end OMA.R4TrialWidthTime

/- From R4RepeatedCoinReplay. -/

/- Exact replay of the independent trial tapes produced by the timed chunker. -/
namespace OMA.R4RepeatedCoinReplay

open R4CoinBlocks (chunks chunks_flatten)
open R4UniformBlocks (ofFn_splitBlocks ofFn_splitWithResidual splitBlocks splitWithResidual)

private theorem chunks_ofFn_flatten {width trials : ℕ} (blocks : Fin trials → Fin width → Bool)
    (fuel residual : List Bool) (fuelLength : fuel.length = trials) :
    chunks (width, ((List.ofFn fun i => List.ofFn (blocks i)).flatten ++ residual, fuel)) =
      (residual, List.ofFn fun i => List.ofFn (blocks i)) := by
  apply chunks_flatten
  · intro block member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.length_ofFn
  · simpa only [List.length_ofFn] using fuelLength

theorem chunks_replay (width trials : ℕ) (raw : Fin (width * trials) → Bool)
    (fuel : List Bool) (fuelLength : fuel.length = trials) :
    chunks (width, (List.ofFn raw, fuel)) =
      ([], List.ofFn fun i => List.ofFn (splitBlocks width trials raw i)) := by
  simpa only [List.append_nil, ← ofFn_splitBlocks] using
    chunks_ofFn_flatten (splitBlocks width trials raw) fuel [] fuelLength

theorem chunks_replay_with_residual (width trials residual : ℕ) (raw : Fin (width * trials + residual) → Bool)
    (fuel : List Bool) (fuelLength : fuel.length = trials) :
    chunks (width, (List.ofFn raw, fuel)) =
      (List.ofFn (splitWithResidual width trials residual raw).2,
        List.ofFn fun i => List.ofFn ((splitWithResidual width trials residual raw).1 i)) := by
  rw [ofFn_splitWithResidual]
  exact chunks_ofFn_flatten (splitWithResidual width trials residual raw).1 fuel _ fuelLength

theorem chunks_event_card (width trials : ℕ) (fuel : List Bool) (fuelLength : fuel.length = trials)
    (event : List (List Bool) → Prop) [DecidablePred event] :
    Fintype.card {raw : Fin (width * trials) → Bool // event (chunks (width, (List.ofFn raw, fuel))).2} =
      Fintype.card {blocks : Fin trials → Fin width → Bool // event (List.ofFn fun i => List.ofFn (blocks i))} := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (splitBlocks width trials) (fun raw => ?_))
  rw [chunks_replay width trials raw fuel fuelLength]


end OMA.R4RepeatedCoinReplay

/- From R4ScheduledProduct. -/

/- The length-tagged scheduled product and its response conversion. -/
namespace OMA.R4ScheduledProduct

open R4LengthSchedule (blockLength blockCount)
open R4ProductFrame (pack pack_injective fixedProduct fixedProduct_pack image)

def tag (lengthToken payload : List Bool) : List Bool := pack [lengthToken,payload]

theorem tag_inj {lengthToken otherToken payload otherPayload : List Bool}
    (same : tag lengthToken payload = tag otherToken otherPayload) :
    lengthToken = otherToken ∧ payload = otherPayload := by
  have frames := pack_injective same
  simpa only [List.cons.injEq, and_true] using frames

private theorem fold_count (fuel : List Bool) (state : R4CoinBlocks.State) :
    (fuel.foldl (fun s bit => R4CoinBlocks.step (s,bit)) state).2.2.length =
      state.2.2.length + fuel.length := by
  induction fuel generalizing state with
  | nil => simp
  | cons bit rest ih =>
    rw [List.foldl_cons, ih]
    simp [R4CoinBlocks.step]
    omega

def blocks (d : ℕ) (raw : List Bool) : List (List Bool) :=
  (R4CoinBlocks.chunks (blockLength d raw.length,
    (raw,List.replicate (blockCount d raw.length) false))).2

theorem blocks_length (d : ℕ) (raw : List Bool) : (blocks d raw).length = blockCount d raw.length := by
  unfold blocks R4CoinBlocks.chunks
  rw [fold_count]
  simp

theorem blocks_ofFn (d N width count residual : ℕ) (raw : Fin (width * count + residual) → Bool)
    (lengthEq : width * count + residual = N)
    (widthEq : blockLength d N = width) (countEq : blockCount d N = count) :
    blocks d (List.ofFn raw) =
      List.ofFn fun i => List.ofFn ((R4UniformBlocks.splitWithResidual width count residual raw).1 i) := by
  unfold blocks
  have size : (List.ofFn raw).length = N := List.length_ofFn.trans lengthEq
  rw [size, widthEq, countEq, R4RepeatedCoinReplay.chunks_replay_with_residual
    width count residual raw _ (by simp)]

def product (f : List Bool → List Bool) (d : ℕ) (raw : List Bool) : List Bool :=
  tag (List.replicate raw.length false) (true :: image f (blocks d raw))

theorem response {f : List Bool → List Bool} {d N : ℕ} {candidate payload : List Bool}
    (same : product f d candidate = tag (List.replicate N false) payload) :
    candidate.length = N ∧ fixedProduct f (blockCount d N) (pack (blocks d candidate)) = payload := by
  obtain ⟨tokens, images⟩ := tag_inj same
  have lengths : candidate.length = N := by
    simpa only [List.length_replicate] using congrArg List.length tokens
  refine ⟨lengths, ?_⟩
  rw [← lengths, ← blocks_length d candidate, fixedProduct_pack]
  exact images

end OMA.R4ScheduledProduct

/- From R4LengthCandidates. -/

/- Polynomial-time enumeration of the product lengths for a unary block length. -/
namespace OMA.R4LengthCandidates

open ComplexityTheory OMA.PolyTimeLib

def candidates (d : ℕ) (blocks : List Bool) : List ℕ :=
  (List.range ((2 * blocks.length) ^ (d + 1))).drop (blocks.length ^ (d + 1))

theorem candidates_eq_range' (d : ℕ) (blocks : List Bool) :
    candidates d blocks =
      List.range' (blocks.length ^ (d + 1))
        ((2 * blocks.length) ^ (d + 1) - blocks.length ^ (d + 1)) := by
  simp [candidates, List.range_eq_range', List.drop_range']

theorem mem_candidates {d N : ℕ} {blocks : List Bool} :
    N ∈ candidates d blocks ↔
      blocks.length ^ (d + 1) ≤ N ∧ N < (2 * blocks.length) ^ (d + 1) := by
  rw [candidates_eq_range', List.mem_range'_1]
  omega

theorem mem_candidates_iff_exponent {d N k : ℕ} {blocks : List Bool}
    (dyadic : blocks.length = 2 ^ k) (positive : 0 < N) :
    N ∈ candidates d blocks ↔ R4LengthSchedule.exponent d N = k := by
  rw [mem_candidates, dyadic, R4LengthSchedule.exponent_eq_iff positive]

theorem mem_candidates_iff_blockLength {d N k : ℕ} {blocks : List Bool}
    (dyadic : blocks.length = 2 ^ k) :
    N ∈ candidates d blocks ↔ 0 < N ∧ R4LengthSchedule.blockLength d N = blocks.length := by
  have blockLength_eq : R4LengthSchedule.blockLength d N = blocks.length ↔
      R4LengthSchedule.exponent d N = k := by
    rw [R4LengthSchedule.blockLength, dyadic, Nat.pow_right_inj (by decide : 1 < (2 : ℕ))]
  constructor
  · intro member
    have positiveLength : 0 < blocks.length := dyadic ▸ Nat.pow_pos (by decide : 0 < (2 : ℕ))
    have positive : 0 < N := (Nat.pow_pos positiveLength).trans_le (mem_candidates.mp member).1
    exact ⟨positive, blockLength_eq.mpr ((mem_candidates_iff_exponent dyadic positive).mp member)⟩
  · rintro ⟨positive, length_eq⟩
    exact (mem_candidates_iff_exponent dyadic positive).mpr (blockLength_eq.mp length_eq)

theorem isPolyTime_candidates (d : ℕ) : IsPolyTime (candidates d) := by
  have lowerFuel : IsPolyTime (fun blocks : List Bool => List.replicate (blocks.length ^ (d + 1)) false) := by
    convert isPolyTime_unaryPoly (Polynomial.X ^ (d + 1)) using 1
    funext blocks
    simp
  have upperFuel : IsPolyTime (fun blocks : List Bool => List.replicate ((2 * blocks.length) ^ (d + 1)) false) := by
    convert isPolyTime_unaryPoly ((2 * Polynomial.X) ^ (d + 1)) using 1
    funext blocks
    simp
  have lower := isPolyTime_comp' StreamingNumbers.time_length lowerFuel
  have range := isPolyTime_comp' R1ListEnumerate.isPolyTime_range_of_length upperFuel
  have run := isPolyTime_comp' (R1ListLookupTime.isPolyTime_drop (0 : ℕ)) (isPolyTime_pair lower range)
  unfold candidates
  simpa only [List.length_replicate] using run


end OMA.R4LengthCandidates

/- From R4ProductScheduleTime. -/

/- Uniform computation of the dyadic width and repetition count on every raw input. -/
namespace OMA.R4ProductScheduleTime

open ComplexityTheory BitstringEncoding Function OMA.PolyTimeLib
open R4LengthSchedule

private abbrev State := List Bool × List Bool

private def advance (d : ℕ) (p : State) : State :=
  if decide (p.1.length < (2*p.2.length)^(d+1)) then p else (p.1,p.2 ++ p.2)

private theorem advance_time (d : ℕ) : IsPolyTime (advance d) := by
  have fuel : IsPolyTime (fun u : List Bool => List.replicate ((2*u.length)^(d+1)) false) := by
    convert isPolyTime_unaryPoly ((2*Polynomial.X)^(d+1)) using 1
    funext u
    simp
  have cap : IsPolyTime (fun p : State => p.1.length) :=
    isPolyTime_comp' StreamingNumbers.time_length isPolyTime_fst
  have next : IsPolyTime (fun p : State => (2*p.2.length)^(d+1)) := by
    simpa only [List.length_replicate] using
      isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_comp' fuel
        (isPolyTime_snd : IsPolyTime (Prod.snd : State → List Bool)))
  have twice : IsPolyTime (fun p : State => p.2 ++ p.2) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair isPolyTime_snd isPolyTime_snd)
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair cap next))
    isPolyTime_id (isPolyTime_pair isPolyTime_fst twice)

private def capacity (p : State) : ℕ := p.1.length + max p.1.length p.2.length

private theorem advance_capacity (d : ℕ) (p : State) : capacity (advance d p) ≤ capacity p := by
  unfold advance
  split
  · exact le_rfl
  · rename_i enough
    have h : (2*p.2.length)^(d+1) ≤ p.1.length := by simpa using enough
    have base : 2*p.2.length ≤ (2*p.2.length)^(d+1) := by
      by_cases zero : p.2.length = 0
      · simp [zero]
      · simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2*p.2.length)
          (show 1 ≤ d+1 by omega)
    simp only [capacity,List.length_append]
    omega

private theorem state_code (p : State) :
    (bitEncode p).length = 6*p.1.length+1+3*p.2.length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp only [List.length_append,length_delimit,StreamingPayload.bitEncode_length]
  omega

private theorem loop_time (d : ℕ) :
    IsPolyTime (fun p : State × List Bool => (advance d)^[p.2.length] p.1) := by
  apply R1BoundedIteration.isPolyTime_iterate_bounded (advance d) (advance_time d) (3*Polynomial.X+1)
  intro p i fuel
  clear fuel
  have cap : capacity ((advance d)^[i] p.1) ≤ capacity p.1 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_capacity d _).trans ih
  have input : (bitEncode p).length = 2*(bitEncode p.1).length+1+(bitEncode p.2).length := by
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
    simp only [List.length_append,length_delimit]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_one,input,state_code]
  unfold capacity at cap
  omega

private theorem next_fits (d N k : ℕ) :
    (2*2^k)^(d+1) ≤ N ↔ k < exponent d N := by
  by_cases zero : N = 0
  · subst N
    simp [exponent]
  · rw [Nat.mul_comm 2,← pow_succ,← Nat.pow_mul,
      ← Nat.le_log_iff_pow_le (by decide : 1 < 2) zero,
      ← Nat.le_div_iff_mul_le (Nat.succ_pos d)]
    rfl

private theorem loop_result (d : ℕ) (raw : List Bool) (i : ℕ) :
    (advance d)^[i] (raw,[false]) =
      (raw,List.replicate (2^(min i (exponent d raw.length))) false) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    let e := exponent d raw.length
    by_cases lower : i < e
    · have room := (next_fits d raw.length i).mpr lower
      have here : min i (exponent d raw.length) = i := min_eq_left lower.le
      have after : min (i+1) (exponent d raw.length) = i+1 := min_eq_left lower
      simp only [advance,here,after,List.length_replicate,decide_eq_false (not_lt_of_ge room),
        Bool.false_eq_true,if_false]
      rw [← List.replicate_add,pow_succ]
      congr 2
      omega
    · have endOf : e ≤ i := by omega
      have full : raw.length < (2*2^e)^(d+1) := lt_of_not_ge (fun h =>
        (lt_irrefl e) ((next_fits d raw.length e).mp h))
      have here : min i (exponent d raw.length) = e := min_eq_right endOf
      have after : min (i+1) (exponent d raw.length) = e := min_eq_right (by omega)
      simp [advance,here,after,full]

def widthToken (d : ℕ) (raw : List Bool) : List Bool :=
  List.replicate (blockLength d raw.length) false

theorem isPolyTime_widthToken (d : ℕ) : IsPolyTime (widthToken d) := by
  have start : IsPolyTime (fun raw : List Bool => ((raw,[false]),raw)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_const [false])) isPolyTime_id
  have timed := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' (loop_time d) start)
  convert timed using 1
  funext raw
  rw [loop_result]
  have bound : exponent d raw.length ≤ raw.length :=
    (Nat.div_le_self _ _).trans (Nat.log_le_self _ _)
  simp [widthToken,blockLength,min_eq_right bound]

theorem isPolyTime_blockLength (d : ℕ) :
    IsPolyTime (fun raw : List Bool => blockLength d raw.length) := by
  simpa only [widthToken,List.length_replicate] using
    isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_widthToken d)

def countToken (d : ℕ) (raw : List Bool) : List Bool :=
  List.replicate (blockCount d raw.length) false

theorem isPolyTime_countToken (d : ℕ) : IsPolyTime (countToken d) := by
  have power : IsPolyTime (fun u : List Bool => List.replicate (u.length^d) false) := by
    simpa using isPolyTime_unaryPoly (Polynomial.X^d)
  unfold countToken
  simpa only [widthToken,blockCount_eq_pow,List.length_replicate] using
    isPolyTime_comp' power (isPolyTime_widthToken d)

theorem isPolyTime_blockCount (d : ℕ) :
    IsPolyTime (fun raw : List Bool => blockCount d raw.length) := by
  simpa only [countToken,List.length_replicate] using
    isPolyTime_comp' StreamingNumbers.time_length (isPolyTime_countToken d)

end OMA.R4ProductScheduleTime

/- From R4ScheduledProductTime. -/

/- Polynomial-time framing for the scheduled product and its inversion adapter. -/
namespace OMA.R4ScheduledProductTime

open ComplexityTheory Turing OMA.PolyTimeLib
open R1TypedLists (isPolyTime_cons)
open R1RawEncodingMachine (reframe)
open R4PackTime (isPolyTime_pack)
open R4ScheduledProduct (tag blocks product response)
open R4ProductFrame (pack fixedProduct)

private theorem lengthToken_time : IsPolyTime (fun xs : List Bool => List.replicate xs.length false) := by
  simpa using isPolyTime_unaryPoly Polynomial.X

theorem tag_time : IsPolyTime (fun p : List Bool × List Bool => tag p.1 p.2) := by
  have tail := isPolyTime_comp' (isPolyTime_cons (α := List Bool))
    (isPolyTime_pair (isPolyTime_snd (α := List Bool) (β := List Bool)) (isPolyTime_const []))
  have fields := isPolyTime_comp' (isPolyTime_cons (α := List Bool))
    (isPolyTime_pair isPolyTime_fst tail)
  have result := isPolyTime_comp' isPolyTime_pack fields
  exact result

theorem blocks_time (d : ℕ) : IsPolyTime (blocks d) := by
  have dimensions := isPolyTime_pair (R4ProductScheduleTime.isPolyTime_blockLength d)
    (isPolyTime_pair isPolyTime_id (R4ProductScheduleTime.isPolyTime_countToken d))
  have chunked := isPolyTime_comp' R4CoinBlocks.chunks_time dimensions
  have result := isPolyTime_comp' isPolyTime_snd chunked
  exact result

theorem product_time (f : List Bool → List Bool) (d : ℕ)
    (hf : IsPolyTime f) : IsPolyTime (product f d) := by
  have images := isPolyTime_comp' (R1ListMapTime.isPolyTime_map f hf []) (blocks_time d)
  have packed := isPolyTime_comp' isPolyTime_pack images
  have payload := isPolyTime_comp' (isPolyTime_cons (α := Bool))
    (isPolyTime_pair (isPolyTime_const true) packed)
  have result := isPolyTime_comp' tag_time (isPolyTime_pair lengthToken_time payload)
  exact result

theorem raw_iff_typed (g : List Bool → List Bool) :
    Nonempty (TM2ComputableInPolyTime id id g) ↔ IsPolyTime g := by
  constructor
  · rintro ⟨raw⟩
    obtain ⟨read⟩ := tm2_comp (reframe true) raw
    obtain ⟨full⟩ := tm2_comp read (reframe false)
    exact ⟨full⟩
  · rintro ⟨typed⟩
    obtain ⟨read⟩ := tm2_comp (reframe false) typed
    obtain ⟨full⟩ := tm2_comp read (reframe true)
    exact ⟨full⟩

abbrev Inverter := List Bool × (List Bool × List Bool) → List Bool

/-- The adapter adds the original input length to the query and frames the raw response. -/
def adapt (d : ℕ) (invert : Inverter) (input : List Bool × (List Bool × List Bool)) : List Bool :=
  let token := input.2.1
  let query := tag (List.replicate token.length false) input.1
  pack (blocks d (invert (token,(query,input.2.2))))

theorem adapt_time (d : ℕ) (invert : Inverter)
    (hinv : IsPolyTime invert) : IsPolyTime (adapt d invert) := by
  have payload := isPolyTime_fst (α := List Bool) (β := List Bool × List Bool)
  have context := isPolyTime_snd (α := List Bool) (β := List Bool × List Bool)
  have token := isPolyTime_comp' isPolyTime_fst context
  have coins := isPolyTime_comp' isPolyTime_snd context
  have query := isPolyTime_comp' tag_time
    (isPolyTime_pair (isPolyTime_comp' lengthToken_time token) payload)
  have raw := isPolyTime_comp' hinv (isPolyTime_pair token (isPolyTime_pair query coins))
  have result := isPolyTime_comp' isPolyTime_pack (isPolyTime_comp' (blocks_time d) raw)
  exact result

theorem adapt_correct (f : List Bool → List Bool) (d : ℕ) (invert : Inverter)
    (token payload coins : List Bool)
    (success : product f d
      (invert (token,(tag (List.replicate token.length false) payload,coins))) =
        tag (List.replicate token.length false) payload) :
    fixedProduct f (R4LengthSchedule.blockCount d token.length)
      (adapt d invert (payload,(token,coins))) = payload :=
  (response success).2

end OMA.R4ScheduledProductTime

/- From R4LengthScan. -/

/- Try every product length that matches the supplied original block length. -/
namespace OMA.R4LengthScan

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open R4LengthSchedule (blockLength usedLength_le usedLength_eq_pow length_lt_next)
open R4LengthCandidates (candidates mem_candidates isPolyTime_candidates)
open R4VerifiedScanTime (search search_correct search_time)

def scan {κ : Type} (d : ℕ) (blockToken challenge : κ → List Bool)
    (f : List Bool → List Bool) (tryLength : κ × ℕ → List Bool) (input : κ) : List Bool :=
  search f challenge tryLength (input,candidates d (blockToken input))

theorem scheduled_length_mem (d N : ℕ) (positive : 0 < N) (token : List Bool)
    (tokenLength : token.length = blockLength d N) : N ∈ candidates d token := by
  apply mem_candidates.mpr
  rw [tokenLength, ← usedLength_eq_pow]
  exact ⟨usedLength_le positive,length_lt_next d N⟩

theorem scan_correct_at_length {κ : Type} (d N : ℕ) (positive : 0 < N)
    (blockToken challenge : κ → List Bool) (f : List Bool → List Bool)
    (tryLength : κ × ℕ → List Bool) (input : κ)
    (tokenLength : (blockToken input).length = blockLength d N)
    (found : f (tryLength (input,N)) = challenge input) :
    f (scan d blockToken challenge f tryLength input) = challenge input := by
  apply search_correct
  exact ⟨N,scheduled_length_mem d N positive (blockToken input) tokenLength,found⟩

/-- Sharing the same coins across lengths preserves the guarantee at each individual length. -/
theorem scan_failures_le {κ ρ : Type} [Fintype ρ] (d N : ℕ) (positive : 0 < N)
    (blockToken challenge : κ → List Bool) (f : List Bool → List Bool)
    (tryLength : κ × ℕ → List Bool) (experiment : ρ → κ)
    (tokenLength : ∀ coins, (blockToken (experiment coins)).length = blockLength d N) :
    let failedScan := Finset.univ.filter fun coins =>
      f (scan d blockToken challenge f tryLength (experiment coins)) ≠ challenge (experiment coins)
    let failedLength := Finset.univ.filter fun coins =>
      f (tryLength (experiment coins,N)) ≠ challenge (experiment coins)
    failedScan.card ≤ failedLength.card := by
  dsimp only
  apply Finset.card_le_card
  intro coins bad
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro valid
  exact (Finset.mem_filter.mp bad).2
    (scan_correct_at_length d N positive blockToken challenge f tryLength
      (experiment coins) (tokenLength coins) valid)

theorem scan_time {κ : Type} [BitstringEncoding κ] (d : ℕ) (blockToken challenge : κ → List Bool)
    (f : List Bool → List Bool) (tryLength : κ × ℕ → List Bool)
    (hn : IsPolyTime blockToken) (hc : IsPolyTime challenge)
    (hf : IsPolyTime f) (ht : IsPolyTime tryLength) :
    IsPolyTime (scan d blockToken challenge f tryLength) := by
  have lengths := isPolyTime_comp' (isPolyTime_candidates d) hn
  have timed := isPolyTime_comp' (search_time 0 f challenge tryLength hf hc ht)
    (isPolyTime_pair isPolyTime_id lengths)
  exact timed

end OMA.R4LengthScan

/- From R4ScheduledRetryTime. -/

/- Run the derived inverter uniformly across all candidate product lengths. -/
namespace OMA.R4ScheduledRetryTime

open ComplexityTheory OMA.PolyTimeLib
open R4ScheduledProductTime (Inverter adapt adapt_time)
open R4TrialWidthTime (lengthToken trialWidth)
open R4RetrySetupTime (blockFuelPair indexWidth)

abbrev Input := List Bool × List Bool × List Bool

def retryFuel (r : ℕ) (token : List Bool) : List Bool := List.replicate (token.length ^ r) false

theorem retryFuel_time (r : ℕ) : IsPolyTime (retryFuel r) := by
  convert isPolyTime_unaryPoly (Polynomial.X ^ r) using 1
  funext token
  simp [retryFuel]

def tryLength (f : List Bool → List Bool) (invert : Inverter) (d r : ℕ) (q : Polynomial ℕ)
    (p : Input × ℕ) : List Bool :=
  let n := p.1.1
  let N := (n,p.2)
  let fuels := blockFuelPair d n
  R4RawRetryTime.run f (adapt d invert)
    ((lengthToken d N,fuels.1,indexWidth d n,n.length,fuels.2),
      (p.1.2.1,trialWidth d q N,p.1.2.2,retryFuel r n))

theorem tryLength_time (f : List Bool → List Bool) (invert : Inverter) (d r : ℕ)
    (q : Polynomial ℕ) (hf : IsPolyTime f) (hi : IsPolyTime invert) :
    IsPolyTime (tryLength f invert d r q) := by
  have fields := isPolyTime_fst (α := Input) (β := ℕ)
  have n := isPolyTime_comp' isPolyTime_fst fields
  have lengthInput := isPolyTime_pair n (isPolyTime_snd (α := Input) (β := ℕ))
  have lengthToken := isPolyTime_comp' (R4TrialWidthTime.isPolyTime_lengthToken d) lengthInput
  have fuel := isPolyTime_comp' (R4RetrySetupTime.isPolyTime_blockFuelPair d) n
  have projectFuel := isPolyTime_comp' isPolyTime_fst fuel
  have blockFuel := isPolyTime_comp' isPolyTime_snd fuel
  have indexWidth := isPolyTime_comp' (R4RetrySetupTime.isPolyTime_indexWidth d) n
  have blockWidth := isPolyTime_comp' StreamingNumbers.time_length n
  have tail := isPolyTime_comp' isPolyTime_snd fields
  have target := isPolyTime_comp' isPolyTime_fst tail
  have raw := isPolyTime_comp' isPolyTime_snd tail
  have width := isPolyTime_comp' (R4TrialWidthTime.isPolyTime_trialWidth d q) lengthInput
  have retries := isPolyTime_comp' (retryFuel_time r) n
  have settings := isPolyTime_pair lengthToken (isPolyTime_pair projectFuel
    (isPolyTime_pair indexWidth (isPolyTime_pair blockWidth blockFuel)))
  have arguments := isPolyTime_pair target (isPolyTime_pair width (isPolyTime_pair raw retries))
  have result := isPolyTime_comp' (R4RawRetryTime.run_time f (adapt d invert) hf (adapt_time d invert hi))
    (isPolyTime_pair settings arguments)
  exact result

def invertWeak (f : List Bool → List Bool) (invert : Inverter) (d r : ℕ) (q : Polynomial ℕ) : Input → List Bool :=
  R4LengthScan.scan d Prod.fst (fun p => p.2.1) f (tryLength f invert d r q)

theorem invertWeak_time (f : List Bool → List Bool) (invert : Inverter) (d r : ℕ)
    (q : Polynomial ℕ) (hf : IsPolyTime f) (hi : IsPolyTime invert) :
    IsPolyTime (invertWeak f invert d r q) := by
  have tail := isPolyTime_snd (α := List Bool) (β := List Bool × List Bool)
  have target := isPolyTime_comp' isPolyTime_fst tail
  have result := R4LengthScan.scan_time d Prod.fst (fun p => p.2.1) f (tryLength f invert d r q)
    isPolyTime_fst target hf (tryLength_time f invert d r q hf hi)
  exact result

end OMA.R4ScheduledRetryTime

/- From R4TrialBound. -/

/- A polynomial number of independent trials amplifies inverse-polynomial success. -/
namespace OMA.R4TrialBound

theorem failure_times_linear (p : ℚ) (one : p ≤ 1) (attempts : ℕ) :
    (1-p)^attempts * (1+attempts*p) ≤ 1 := by
  induction attempts with
  | zero => simp
  | succ attempts ih =>
    have step : (1-p)*(1+((attempts+1 : ℕ) : ℚ)*p) ≤ 1+attempts*p := by
      push_cast
      have square : 0 ≤ ((attempts : ℚ)+1)*p^2 := by positivity
      nlinarith only [square]
    calc
      _ = (1-p)^attempts * ((1-p)*(1+((attempts+1 : ℕ) : ℚ)*p)) := by rw [pow_succ, mul_assoc]
      _ ≤ (1-p)^attempts * (1+attempts*p) := mul_le_mul_of_nonneg_left step (by positivity)
      _ ≤ 1 := ih

theorem inverse_polynomial_failure (base a b : ℕ) (positive : 0 < base)
    (p : ℚ) (lower : 1/(base:ℚ)^a ≤ p) (upper : p ≤ 1) :
    (1-p)^(base^(a+b)) < 1/(base:ℚ)^b := by
  let attempts := base^(a+b)
  have ha : 0 < (base:ℚ)^a := by positivity
  have hb : 0 < (base:ℚ)^b := by positivity
  have bound := failure_times_linear p upper attempts
  have compare : (base:ℚ)^b ≤ (attempts:ℚ)*p := by
    have scaled := (div_le_iff₀ ha).mp lower
    calc
      _ = (base:ℚ)^b * 1 := (mul_one _).symm
      _ ≤ (base:ℚ)^b * (p*(base:ℚ)^a) := mul_le_mul_of_nonneg_left scaled hb.le
      _ = (attempts:ℚ)*p := by
        push_cast [attempts]
        rw [pow_add]
        ring
  change (1-p)^attempts < _
  by_cases all : p = 1
  · simp [all, zero_pow (show attempts ≠ 0 by positivity), hb]
  · have survives : 0 < (1-p)^attempts := pow_pos (sub_pos.mpr (lt_of_le_of_ne upper all)) _
    apply (lt_div_iff₀ hb).mpr
    calc
      _ ≤ (1-p)^attempts * ((attempts:ℚ)*p) := mul_le_mul_of_nonneg_left compare survives.le
      _ < (1-p)^attempts * (1+(attempts:ℚ)*p) := mul_lt_mul_of_pos_left (by linarith) survives
      _ ≤ 1 := bound

end OMA.R4TrialBound

/- From R4VerifiedRetry. -/

/- Repeating a verified trial gives an exact finite failure probability. -/
namespace OMA.R4VerifiedRetry

open Finset

def firstSuccess {ρ result : Type} {attempts : ℕ}
    (trial : ρ → Option result) (draws : Fin attempts → ρ) : Option result :=
  (List.ofFn draws).findSome? trial

theorem firstSuccess_sound {ρ result : Type} {attempts : ℕ}
    (trial : ρ → Option result) (good : result → Prop)
    (sound : ∀ coins output, trial coins = some output → good output)
    (draws : Fin attempts → ρ) (output : result)
    (found : firstSuccess trial draws = some output) : good output := by
  obtain ⟨coins,_,h⟩ := List.exists_of_findSome?_eq_some found
  exact sound coins output h

theorem firstSuccess_none_iff {ρ result : Type} {attempts : ℕ}
    (trial : ρ → Option result) (draws : Fin attempts → ρ) :
    firstSuccess trial draws = none ↔ ∀ i, trial (draws i) = none := by
  simp [firstSuccess,List.mem_ofFn]

noncomputable def hits {ρ result : Type} [Fintype ρ] (trial : ρ → Option result) : Finset ρ := by
  classical
  exact univ.filter fun coins => trial coins ≠ none

noncomputable def allFail {ρ result : Type} [Fintype ρ] (trial : ρ → Option result) (attempts : ℕ) :
    Finset (Fin attempts → ρ) := by
  classical
  exact univ.filter fun draws => firstSuccess trial draws = none

theorem failure_probability {ρ result : Type} [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    (trial : ρ → Option result) (attempts : ℕ) :
    ((allFail trial attempts).card : ℚ) / (Fintype.card ρ : ℚ)^attempts =
      (1 - ((hits trial).card : ℚ) / Fintype.card ρ)^attempts := by
  classical
  let misses : Finset ρ := univ.filter fun coins => trial coins = none
  have product : allFail trial attempts = univ.filter fun draws : Fin attempts → ρ => ∀ i, draws i ∈ misses := by
    ext draws
    simp [allFail,misses,firstSuccess_none_iff]
  have part : (hits trial).card+misses.card = Fintype.card ρ := by
    simpa [hits,misses] using card_filter_add_card_filter_not
      (s := (univ : Finset ρ)) (fun coins => trial coins ≠ none)
  have positive : (Fintype.card ρ : ℚ) ≠ 0 := by positivity
  have partQ : ((hits trial).card : ℚ)+(misses.card : ℚ) = Fintype.card ρ := by exact_mod_cast part
  have quotient : (misses.card : ℚ)/Fintype.card ρ = 1-((hits trial).card : ℚ)/Fintype.card ρ := by
    field_simp
    linarith
  rw [product,R4Independent.card_all_fail, Nat.cast_pow, ← div_pow, quotient]

theorem inverse_polynomial_retry {ρ result : Type} [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    (trial : ρ → Option result) (base a b : ℕ) (positive : 0 < base)
    (often : 1/(base:ℚ)^a ≤ ((hits trial).card : ℚ)/Fintype.card ρ) :
    ((allFail trial (base^(a+b))).card : ℚ) / (Fintype.card ρ : ℚ)^(base^(a+b)) <
      1/(base:ℚ)^b := by
  rw [failure_probability]
  exact R4TrialBound.inverse_polynomial_failure base a b positive _ often
    ((div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ (hits trial)))

end OMA.R4VerifiedRetry

/- From R4FiniteAmplification. -/

/- Combine product inversion, projection, and verified independent retries. -/
namespace OMA.R4FiniteAmplification

open Finset
open R4EmbeddingSuccess (productSuccess projectedSuccess projectedTrial candidate_sound few_low_success_inputs)
open R4VerifiedRetry (firstSuccess firstSuccess_sound hits allFail inverse_polynomial_retry)

abbrev TrialCoins (t : ℕ) (α ρ : Type) := Fin (t+1) × ((Fin t → α) × ρ)

theorem high_product_success_amplifies {α ρ : Type} [Fintype α] [Fintype ρ]
    [Nonempty α] [Nonempty ρ] [DecidableEq α] [DecidableEq ρ] (t : ℕ)
    (encode : α → List Bool) (f : List Bool → List Bool) (invert : List Bool → ρ → List Bool)
    (base a b : ℕ) (positive : 0 < base) (density : ℚ)
    (high : (1-density)^(t+1)+(t+1)*(1/(base:ℚ)^a) <
      ((productSuccess t encode f invert).card : ℚ) / ((Fintype.card α : ℚ)^(t+1)*Fintype.card ρ)) :
    ∃ low : Finset α, (low.card : ℚ)/Fintype.card α < density ∧
      (∀ x ∉ low,
        ((allFail (projectedTrial t encode f invert (f (encode x))) (base^(a+b))).card : ℚ) /
          (Fintype.card (TrialCoins t α ρ) : ℚ)^(base^(a+b)) < 1/(base:ℚ)^b) ∧
      (∀ challenge (coins : Fin (base^(a+b)) → TrialCoins t α ρ) candidate,
        firstSuccess (projectedTrial t encode f invert challenge) coins = some candidate →
        f candidate = challenge) := by
  classical
  let δ : ℚ := 1/(base:ℚ)^a
  let low := univ.filter fun x : α =>
    ((projectedSuccess t encode f invert (f (encode x))).card : ℚ) /
      ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) ≤ δ
  have small : (low.card : ℚ)/Fintype.card α < density :=
    few_low_success_inputs t encode f invert density δ (by positivity) high
  refine ⟨low,small,?_,?_⟩
  · intro x hx
    let trial := projectedTrial t encode f invert (f (encode x))
    have enough : δ ≤ ((projectedSuccess t encode f invert (f (encode x))).card : ℚ) /
        ((t+1)*(Fintype.card α : ℚ)^t*Fintype.card ρ) := by
      by_contra! bad
      exact hx (mem_filter.mpr ⟨mem_univ _,bad.le⟩)
    have same : hits trial = projectedSuccess t encode f invert (f (encode x)) := by
      ext coins
      simp [hits,projectedSuccess,trial,Option.isSome_iff_ne_none]
    have total : Fintype.card (TrialCoins t α ρ) = (t+1)*Fintype.card α^t*Fintype.card ρ := by
      simp [TrialCoins,Fintype.card_prod,Nat.mul_assoc]
    have often : 1/(base:ℚ)^a ≤ ((hits trial).card : ℚ)/Fintype.card (TrialCoins t α ρ) := by
      simpa only [same,total,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using enough
    exact inverse_polynomial_retry trial base a b positive often
  · intro challenge coins candidate verified
    exact firstSuccess_sound _ (fun answer => f answer = challenge)
      (fun draw answer ok => candidate_sound t encode f invert challenge answer draw ok)
      coins candidate verified

end OMA.R4FiniteAmplification

/- From R4RawRetry. -/

/- Relate failures of the executable retry to the independent finite experiment. -/
namespace OMA.R4RawRetry

open R4RawTrialTime (run trialSample run_succeeds_of_projectedTrial)
open R4VerifiedRetry (allFail firstSuccess_none_iff)

theorem failure_card_le (f : List Bool → List Bool) (invert : List Bool × List Bool → List Bool)
    (a width count coins attempts residual : ℕ) (power : 2 ^ a = count + 1)
    (target projectionFuel blockFuel retryFuel : List Bool)
    (blockLength : blockFuel.length = count) (projectionLength : projectionFuel.length = count + 1)
    (retryLength : retryFuel.length = attempts) :
    let tapeWidth := a + (width * count + coins)
    let attempt := fun p : List Bool × List Bool =>
      run f invert ((p.1,projectionFuel),(a,(width,(blockFuel,p.2))))
    let trial := R4EmbeddingSuccess.projectedTrial count (List.ofFn (n := width)) f
      (fun image tape => invert (image,List.ofFn (n := coins) tape)) target
    Fintype.card {raw : Fin (tapeWidth * attempts + residual) → Bool //
      f (R4RepeatedTrialTime.run f attempt (target,(tapeWidth,(List.ofFn raw,retryFuel)))) ≠ target} ≤
      (allFail trial attempts).card * 2 ^ residual := by
  dsimp only
  let tapeWidth := a + (width * count + coins)
  let trial := R4EmbeddingSuccess.projectedTrial count (List.ofFn (n := width)) f
    (fun image tape => invert (image,List.ofFn (n := coins) tape)) target
  let attempt := fun p : List Bool × List Bool =>
    run f invert ((p.1,projectionFuel),(a,(width,(blockFuel,p.2))))
  let grouping := R4UniformBlocks.splitWithResidual tapeWidth attempts residual
  let samples := grouping.trans (Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.refl (Fin attempts)) (trialSample a width count coins power)) (Equiv.refl _))
  have all_failing (raw : Fin (tapeWidth * attempts + residual) → Bool)
      (failure : f (R4RepeatedTrialTime.run f attempt
        (target,(tapeWidth,(List.ofFn raw,retryFuel)))) ≠ target) :
      (samples raw).1 ∈ allFail trial attempts := by
    simp only [allFail, Finset.mem_filter, Finset.mem_univ, true_and, firstSuccess_none_iff]
    intro j
    cases outcome : trial ((samples raw).1 j) with
    | none => rfl
    | some preimage =>
      have passes : f (attempt (target,List.ofFn ((grouping raw).1 j))) = target :=
        run_succeeds_of_projectedTrial f invert a width count coins power ((grouping raw).1 j)
          target projectionFuel blockFuel preimage blockLength projectionLength outcome
      exfalso
      apply failure
      rw [R4RepeatedTrialTime.run,
        R4RepeatedCoinReplay.chunks_replay_with_residual tapeWidth attempts residual raw retryFuel retryLength]
      apply R4VerifiedScanTime.search_correct f id attempt
      exact ⟨List.ofFn ((grouping raw).1 j),List.mem_ofFn.mpr ⟨j,rfl⟩,passes⟩
  let failure := {raw : Fin (tapeWidth * attempts + residual) → Bool //
    f (R4RepeatedTrialTime.run f attempt (target,(tapeWidth,(List.ofFn raw,retryFuel)))) ≠ target}
  let toPair (raw : failure) : (allFail trial attempts) × (Fin residual → Bool) :=
    (⟨(samples raw.val).1, all_failing raw.val raw.property⟩, (samples raw.val).2)
  have injective : Function.Injective toPair := by
    intro x y equal
    apply Subtype.ext
    apply samples.injective
    exact congrArg (fun p : (allFail trial attempts) × (Fin residual → Bool) => (p.1.val,p.2)) equal
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using Fintype.card_le_of_injective toPair injective

theorem failure_probability_le (f : List Bool → List Bool)
    (invert : List Bool × List Bool → List Bool)
    (a width count coins attempts residual : ℕ) (power : 2 ^ a = count + 1)
    (target projectionFuel blockFuel retryFuel : List Bool)
    (blockLength : blockFuel.length = count) (projectionLength : projectionFuel.length = count + 1)
    (retryLength : retryFuel.length = attempts) :
    let tapeWidth := a + (width * count + coins)
    let attempt := fun p : List Bool × List Bool =>
      run f invert ((p.1,projectionFuel),(a,(width,(blockFuel,p.2))))
    let trial := R4EmbeddingSuccess.projectedTrial count (List.ofFn (n := width)) f
      (fun image tape => invert (image,List.ofFn (n := coins) tape)) target
    let Tape := Fin (tapeWidth * attempts + residual) → Bool
    (Fintype.card {raw : Tape //
      f (R4RepeatedTrialTime.run f attempt (target,(tapeWidth,(List.ofFn raw,retryFuel)))) ≠ target} : ℚ) /
      Fintype.card Tape ≤
      ((allFail trial attempts).card : ℚ) /
        (Fintype.card (Fin (count + 1) × ((Fin count → Fin width → Bool) × (Fin coins → Bool))) : ℚ)^attempts := by
  dsimp only
  let tapeWidth := a + (width * count + coins)
  let Sample := Fin (count + 1) × ((Fin count → Fin width → Bool) × (Fin coins → Bool))
  let samples := (R4UniformBlocks.splitWithResidual tapeWidth attempts residual).trans (Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.refl (Fin attempts)) (trialSample a width count coins power)) (Equiv.refl _))
  have total : Fintype.card (Fin (tapeWidth * attempts + residual) → Bool) =
      Fintype.card Sample ^ attempts * 2 ^ residual := by
    simpa only [Sample,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      using Fintype.card_congr samples
  have bound := failure_card_le f invert a width count coins attempts residual power
    target projectionFuel blockFuel retryFuel blockLength projectionLength retryLength
  rw [total, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)).trans_eq ?_
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

end OMA.R4RawRetry

/- From R4AverageFailure. -/

/- Averaging conditional failures outside a finite exceptional set. -/
namespace OMA.R4AverageFailure

open scoped BigOperators

variable {α ρ : Type} [Fintype α] [Fintype ρ] [Nonempty α] [Nonempty ρ]

noncomputable def row (failure : α × ρ → Prop) (x : α) : Finset ρ := by
  classical
  exact (Finset.univ : Finset ρ).filter (fun r => failure (x,r))

noncomputable def allFailures (failure : α × ρ → Prop) : Finset (α × ρ) := by
  classical
  exact (Finset.univ : Finset (α × ρ)).filter failure

omit [Nonempty α] [Nonempty ρ] in
theorem card_rows (failure : α × ρ → Prop) :
    (allFailures failure).card = ∑ x : α, (row failure x).card := by
  classical
  simp only [allFailures, row, Finset.card_filter]
  exact Fintype.sum_prod_type (fun p : α × ρ => if failure p then 1 else 0)

theorem average_failure (failure : α × ρ → Prop) (low : Finset α) (ε : ℚ)
    (he : 0 ≤ ε)
    (h : ∀ x ∉ low, ((row failure x).card : ℚ) / (Fintype.card ρ : ℚ) ≤ ε) :
    ((allFailures failure).card : ℚ) / ((Fintype.card α : ℚ) * (Fintype.card ρ : ℚ)) ≤
      (low.card : ℚ) / (Fintype.card α : ℚ) + ε := by
  classical
  have ha : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hr : 0 < (Fintype.card ρ : ℚ) := by exact_mod_cast Fintype.card_pos (α := ρ)
  have rowbound (x : α) : ((row failure x).card : ℚ) ≤
      (if x ∈ low then (Fintype.card ρ : ℚ) else 0) + ε * (Fintype.card ρ : ℚ) := by
    by_cases hx : x ∈ low
    · have hh : ((row failure x).card : ℚ) ≤ (Fintype.card ρ : ℚ) := by
        have hnat : (row failure x).card ≤ Fintype.card ρ := by
          simpa [row] using Finset.card_filter_le (Finset.univ : Finset ρ) (fun r => failure (x,r))
        exact_mod_cast hnat
      simp only [hx, if_true]
      nlinarith
    · have hh := h x hx
      have hh' := (div_le_iff₀ hr).mp hh
      simp only [hx, if_false, zero_add]
      exact hh'
  have total : ((allFailures failure).card : ℚ) ≤
      (low.card : ℚ) * (Fintype.card ρ : ℚ) +
        (Fintype.card α : ℚ) * (ε * (Fintype.card ρ : ℚ)) := by
    rw [card_rows, Nat.cast_sum]
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun x _ => rowbound x)
    calc
      _ ≤ ∑ x : α, ((if x ∈ low then (Fintype.card ρ : ℚ) else 0) + ε * (Fintype.card ρ : ℚ)) := hb
      _ = _ := by simp [Finset.sum_add_distrib]
  apply (div_le_iff₀ (mul_pos ha hr)).2
  have frac : (low.card : ℚ) / (Fintype.card α : ℚ) *
      ((Fintype.card α : ℚ) * (Fintype.card ρ : ℚ)) =
        (low.card : ℚ) * (Fintype.card ρ : ℚ) := by field_simp
  nlinarith

end OMA.R4AverageFailure

/- From R4QuantitativeBounds. -/

/- Eventual inverse-polynomial estimates for the weak-to-strong direct product. -/
namespace OMA.R4QuantitativeBounds

private theorem failure_power_le (δ : ℚ) (nonneg : 0 ≤ δ) (atMostOne : δ ≤ 1) (m : ℕ) :
    (1 - δ) ^ m ≤ 1 / (1 + (m : ℚ) * δ) := by
  have smaller : 1 - δ ≤ 1 / (1 + δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + δ)).mpr
    nlinarith [sq_nonneg δ]
  calc
    (1 - δ) ^ m ≤ (1 / (1 + δ)) ^ m := pow_le_pow_left₀ (sub_nonneg.mpr atMostOne) smaller _
    _ = 1 / (1 + δ) ^ m := by rw [div_pow, one_pow]
    _ ≤ 1 / (1 + (m : ℚ) * δ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (one_add_mul_le_pow (by linarith) m)

theorem no_hard_le (n c m : ℕ) (positive : 0 < n) (enough : m ≤ n) :
    (1 - 1 / (n : ℚ) ^ c) ^ (n ^ (c + 2)) ≤ 1 / (n : ℚ) ^ m := by
  have n_ge_one : (1 : ℚ) ≤ n := by exact_mod_cast positive
  have n_pos : (0 : ℚ) < n := by exact_mod_cast positive
  have delta_le : 1 / (n : ℚ) ^ c ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using (one_le_pow₀ n_ge_one : (1 : ℚ) ≤ (n : ℚ) ^ c)
  have size : n ^ (c + 1) * m ≤ n ^ (c + 2) := by
    rw [show c + 2 = (c + 1) + 1 by rfl, pow_succ]
    exact Nat.mul_le_mul_left _ enough
  have single : (1 - 1 / (n : ℚ) ^ c) ^ (n ^ (c + 1)) ≤ 1 / (n : ℚ) := by
    apply (failure_power_le _ (by positivity) delta_le _).trans
    apply div_le_div_of_nonneg_left (by positivity) n_pos
    have product : (n : ℚ) ^ (c + 1) * (1 / (n : ℚ) ^ c) = n := by
      rw [pow_succ]
      field_simp
    push_cast
    rw [product]
    linarith
  calc
    (1 - 1 / (n : ℚ) ^ c) ^ (n ^ (c + 2)) ≤
        (1 - 1 / (n : ℚ) ^ c) ^ (n ^ (c + 1) * m) :=
      pow_le_pow_of_le_one (sub_nonneg.mpr delta_le) (sub_le_self _ (by positivity)) size
    _ = ((1 - 1 / (n : ℚ) ^ c) ^ (n ^ (c + 1))) ^ m := pow_mul _ _ _
    _ ≤ (1 / (n : ℚ)) ^ m := pow_le_pow_left₀ (by positivity) single m
    _ = 1 / (n : ℚ) ^ m := by rw [div_pow, one_pow]

theorem retry_failure_lt (n b c : ℕ) (large : 1 < n) (extra : c < b) :
    1 / (n : ℚ) ^ b < 1 / (n : ℚ) ^ c := by
  have base : (1 : ℚ) < n := by exact_mod_cast large
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (pow_lt_pow_right₀ base extra)

theorem combined_failure_lt (n c : ℕ) (large : 2 ≤ n) :
    1 / (n : ℚ) ^ (c + 1) + 1 / (n : ℚ) ^ (c + 2) < 1 / (n : ℚ) ^ c := by
  have base : (2 : ℚ) ≤ n := by exact_mod_cast large
  have positive : (0 : ℚ) < n := by linarith
  have scaled : ((n : ℚ) + 1) / (n : ℚ) ^ 2 < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have product := mul_nonneg (sub_nonneg.mpr base) (show 0 ≤ (n : ℚ) + 1 by positivity)
    nlinarith only [product]
  calc
    1 / (n : ℚ) ^ (c + 1) + 1 / (n : ℚ) ^ (c + 2) =
        (1 / (n : ℚ) ^ c) * (((n : ℚ) + 1) / (n : ℚ) ^ 2) := by
      rw [pow_succ _ c, pow_add _ c 2]
      field_simp
    _ < 1 / (n : ℚ) ^ c := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left scaled (by positivity : 0 < 1 / (n : ℚ) ^ c)

def productDegree (c : ℕ) : ℕ := c + 2

def trialExponent (c k : ℕ) : ℕ := (productDegree c + 1) * k + productDegree c + 2

def minimumBlockLength (c k : ℕ) : ℕ :=
  let p := (productDegree c + 1) * k
  max (p + 2) (2 ^ (p + 1) + 1)

theorem threshold_lt (n N c k : ℕ) (nLarge : minimumBlockLength c k ≤ n) (NPos : 0 < N)
    (NBound : N < (2 * n) ^ (productDegree c + 1)) :
    (1 - 1 / (n : ℚ) ^ c) ^ (n ^ productDegree c) + (n : ℚ) ^ productDegree c / (n : ℚ) ^ trialExponent c k <
      1 / (N : ℚ) ^ k := by
  let d := productDegree c
  let p := (d + 1) * k
  have nLarge : max (p + 2) (2 ^ (p + 1) + 1) ≤ n := nLarge
  have groups : p + 2 ≤ n := (le_max_left _ _).trans nLarge
  have constant : 2 ^ (p + 1) + 1 ≤ n := (le_max_right _ _).trans nLarge
  have nPos : 0 < n := by omega
  have qPos : (0 : ℚ) < n := by exact_mod_cast nPos
  have qOne : (1 : ℚ) ≤ n := by exact_mod_cast nPos
  have first : (1 - 1 / (n : ℚ) ^ c) ^ (n ^ d) ≤ 1 / (n : ℚ) ^ (p + 2) :=
    no_hard_le n c (p + 2) nPos groups
  have second : (n : ℚ) ^ d / (n : ℚ) ^ (p + d + 2) = 1 / (n : ℚ) ^ (p + 2) := by
    rw [show p + d + 2 = d + (p + 2) by omega, pow_add]
    field_simp
  have constant_lt : (2 : ℚ) ^ p * 2 < n := by
    rw [← pow_succ]
    exact_mod_cast (Nat.lt_of_succ_le constant)
  have square_lt : (2 : ℚ) ^ p * 2 < (n : ℚ) ^ 2 := by
    refine constant_lt.trans_le ?_
    nlinarith only [mul_nonneg qPos.le (sub_nonneg.mpr qOne)]
  have compare : 2 / (n : ℚ) ^ (p + 2) < 1 / (2 * (n : ℚ)) ^ p := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_pow, pow_add, one_mul]
    calc
      2 * ((2 : ℚ) ^ p * (n : ℚ) ^ p) = ((2 : ℚ) ^ p * 2) * (n : ℚ) ^ p := by ring
      _ < (n : ℚ) ^ 2 * (n : ℚ) ^ p := mul_lt_mul_of_pos_right square_lt (by positivity)
      _ = (n : ℚ) ^ p * (n : ℚ) ^ 2 := mul_comm _ _
  have NQPos : (0 : ℚ) < N := by exact_mod_cast NPos
  have NQBound : (N : ℚ) ≤ (2 * (n : ℚ)) ^ (d + 1) := by exact_mod_cast NBound.le
  have denominator : (N : ℚ) ^ k ≤ (2 * (n : ℚ)) ^ p := by
    rw [show p = (d + 1) * k from rfl, pow_mul]
    exact pow_le_pow_left₀ NQPos.le NQBound k
  change (1 - 1 / (n : ℚ) ^ c) ^ (n ^ d) + (n : ℚ) ^ d / (n : ℚ) ^ (p + d + 2) < _
  rw [second]
  calc
    (1 - 1 / (n : ℚ) ^ c) ^ (n ^ d) + 1 / (n : ℚ) ^ (p + 2) ≤ 2 / (n : ℚ) ^ (p + 2) := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, add_div]
      exact add_le_add first le_rfl
    _ < 1 / (2 * (n : ℚ)) ^ p := compare
    _ ≤ 1 / (N : ℚ) ^ k := div_le_div_of_nonneg_left (by positivity) (by positivity) denominator

theorem scheduled_eventual_threshold (c k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let n := R4LengthSchedule.blockLength (productDegree c) N
      (1 - 1 / (n : ℚ) ^ c) ^ (n ^ productDegree c) +
        (n : ℚ) ^ productDegree c / (n : ℚ) ^ trialExponent c k < 1 / (N : ℚ) ^ k := by
  refine ⟨(2 * minimumBlockLength c k) ^ (productDegree c + 1) + 1, ?_⟩
  intro N enough
  have large := R4LengthSchedule.threshold_le_blockLength ((Nat.le_succ _).trans enough)
  have positive : 0 < N := by omega
  exact threshold_lt _ N c k large positive (R4LengthSchedule.length_lt_next _ N)


end OMA.R4QuantitativeBounds

/- From R4WeakFailure. -/

/- A successful typed product attack yields a raw inverter with small mean failure. -/
namespace OMA.R4WeakFailure

open R4FiniteAmplification (TrialCoins high_product_success_amplifies)
open R4AverageFailure (row allFailures average_failure)

theorem failure_lt (f : List Bool → List Bool) (invert : List Bool × List Bool → List Bool)
    (a width t coins residual p c : ℕ) (power : 2 ^ a = t+1) (large : 2 ≤ width)
    (projectionFuel blockFuel retryFuel : List Bool) (blockLength : blockFuel.length = t)
    (projectionLength : projectionFuel.length = t+1)
    (retryLength : retryFuel.length = width ^ (p + (c+2)))
    (high : (1 - 1 / (width : ℚ) ^ (c+1)) ^ (t+1) + (t+1) * (1 / (width : ℚ) ^ p) <
      ((R4EmbeddingSuccess.productSuccess t (List.ofFn (n := width)) f
        (fun image tape => invert (image,List.ofFn (n := coins) tape))).card : ℚ) /
        ((Fintype.card (Fin width → Bool) : ℚ) ^ (t+1) * Fintype.card (Fin coins → Bool))) :
    let tapeWidth := a + (width * t + coins)
    let attempts := width ^ (p + (c+2))
    let attempt := fun pair : List Bool × List Bool =>
      R4RawTrialTime.run f invert ((pair.1,projectionFuel),(a,(width,(blockFuel,pair.2))))
    let Tape := Fin (tapeWidth * attempts + residual) → Bool
    let failure := fun z : (Fin width → Bool) × Tape =>
      let target := f (List.ofFn z.1)
      f (R4RepeatedTrialTime.run f attempt (target,(tapeWidth,(List.ofFn z.2,retryFuel)))) ≠ target
    ((allFailures failure).card : ℚ) / ((Fintype.card (Fin width → Bool) : ℚ) * Fintype.card Tape) <
      1 / (width : ℚ) ^ c := by
  classical
  dsimp only
  let tapeWidth := a + (width * t + coins)
  let attempts := width ^ (p + (c+2))
  let attempt := fun pair : List Bool × List Bool =>
    R4RawTrialTime.run f invert ((pair.1,projectionFuel),(a,(width,(blockFuel,pair.2))))
  let Tape := Fin (tapeWidth * attempts + residual) → Bool
  let failure := fun z : (Fin width → Bool) × Tape =>
    let target := f (List.ofFn z.1)
    f (R4RepeatedTrialTime.run f attempt (target,(tapeWidth,(List.ofFn z.2,retryFuel)))) ≠ target
  obtain ⟨low,density,retries,_⟩ := high_product_success_amplifies t (List.ofFn (n := width)) f
    (fun image tape => invert (image,List.ofFn (n := coins) tape)) width p (c+2)
    (by omega) (1 / (width : ℚ) ^ (c+1)) high
  have rows : ∀ x ∉ low, ((row failure x).card : ℚ) / Fintype.card Tape ≤ 1 / (width : ℚ) ^ (c+2) := by
    intro x outside
    have bound := R4RawRetry.failure_probability_le f invert a width t coins attempts residual power
      (f (List.ofFn x)) projectionFuel blockFuel retryFuel blockLength projectionLength retryLength
    have equiv : {tape : Tape // failure (x,tape)} ≃ row failure x :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by simp [row])
    have cardEq := Fintype.card_congr equiv
    rw [Fintype.card_coe] at cardEq
    rw [← cardEq]
    exact bound.trans (retries x outside).le
  have total := average_failure failure low (1 / (width : ℚ) ^ (c+2)) (by positivity) rows
  have compare := add_lt_add_left density (1 / (width : ℚ) ^ (c+2))
  exact total.trans_lt (compare.trans (R4QuantitativeBounds.combined_failure_lt width c large))

end OMA.R4WeakFailure

/- From R4ScheduledContradiction. -/

/- A strong product attack at one length breaks the uniform weak inverter at its block length. -/
namespace OMA.R4ScheduledContradiction

open R4ScheduledProductTime (adapt Inverter)
open R4ScheduledRetryTime (tryLength invertWeak retryFuel)
open R4RetrySetupTime (indexWidth)
open R4AverageFailure (allFailures)

theorem failure_of_high (f : List Bool → List Bool) (invert : Inverter)
    (d N p c residual : ℕ) (q : Polynomial ℕ) (u : List Bool)
    (positive : 0 < N) (large : 2 ≤ u.length)
    (scheduled : u.length = R4LengthSchedule.blockLength d N)
    (high : let t := u.length^d - 1
      (1 - 1 / (u.length : ℚ) ^ (c+1)) ^ (t+1) + (t+1) * (1 / (u.length : ℚ) ^ p) <
      ((R4EmbeddingSuccess.productSuccess t (List.ofFn (n := u.length)) f
        (fun image tape => adapt d invert (image,(List.replicate N false,List.ofFn (n := q.eval N) tape)))).card : ℚ) /
        ((Fintype.card (Fin u.length → Bool) : ℚ) ^ (t+1) * Fintype.card (Fin (q.eval N) → Bool))) :
    let n := u.length
    let width := indexWidth d u + (n * (n^d - 1) + q.eval N)
    let Tape := Fin (width * n ^ (p + (c+2)) + residual) → Bool
    let failure := fun z : (Fin n → Bool) × Tape =>
      let y := f (List.ofFn z.1)
      f (invertWeak f invert d (p+(c+2)) q (u,y,List.ofFn z.2)) ≠ y
    ((allFailures failure).card : ℚ) / ((Fintype.card (Fin n → Bool) : ℚ) * Fintype.card Tape) <
      1 / (n : ℚ) ^ c := by
  classical
  dsimp only
  let n := u.length
  let t := n^d - 1
  let a := indexWidth d u
  let width := a + (n * t + q.eval N)
  let r := p+(c+2)
  let Tape := Fin (width * n ^ r + residual) → Bool
  let fixed := fun z : (Fin n → Bool) × Tape =>
    let y := f (List.ofFn z.1)
    f (tryLength f invert d r q ((u,y,List.ofFn z.2),N)) ≠ y
  let scanned := fun z : (Fin n → Bool) × Tape =>
    let y := f (List.ofFn z.1)
    f (invertWeak f invert d r q (u,y,List.ofFn z.2)) ≠ y
  let taggedInvert := fun pair : List Bool × List Bool =>
    adapt d invert (pair.1,(List.replicate N false,pair.2))
  let attempt := fun pair : List Bool × List Bool =>
    R4RawTrialTime.run f taggedInvert
      ((pair.1,List.replicate (n^d) false),(a,(n,(List.replicate t false,pair.2))))
  have dyadic : u.length = 2 ^ R4LengthSchedule.exponent d N := scheduled
  have blocks : t+1 = n^d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have power : 2 ^ a = t+1 := (R4RetrySetupTime.two_pow_indexWidth_dyadic d _ u dyadic).trans blocks.symm
  have small := R4WeakFailure.failure_lt f taggedInvert a n t (q.eval N) residual p c power large
    (List.replicate (n^d) false) (List.replicate t false) (retryFuel r u)
    (by simp) (by simpa only [List.length_replicate] using blocks.symm) (by simp [retryFuel,r,n]) high
  have execute (z : (Fin n → Bool) × Tape) :
      tryLength f invert d r q ((u,f (List.ofFn z.1),List.ofFn z.2),N) =
        R4RepeatedTrialTime.run f attempt (f (List.ofFn z.1),(width,(List.ofFn z.2,retryFuel r u))) := by
    dsimp only [tryLength]
    rw [R4TrialWidthTime.lengthToken_exact_of_scheduled d N u scheduled,
      R4RetrySetupTime.blockFuelPair_eq d u,
      R4TrialWidthTime.trialWidth_exact_of_scheduled d q u N scheduled, Nat.add_assoc]
    exact R4RawRetryTime.run_eq f (adapt d invert) _ _ _ _ _ _ _ _ _
  have mem_all (test : (Fin n → Bool) × Tape → Prop) (z : (Fin n → Bool) × Tape) :
      z ∈ allFailures test ↔ test z := by
    simp [allFailures]
  have cardScan : (allFailures scanned).card ≤ (allFailures fixed).card := by
    apply Finset.card_le_card
    intro z failed
    have scanFailed := (mem_all scanned z).mp failed
    apply (mem_all fixed z).mpr
    intro found
    exact scanFailed (R4LengthScan.scan_correct_at_length d N positive Prod.fst
      (fun p : R4ScheduledRetryTime.Input => p.2.1) f (tryLength f invert d r q)
      (u,f (List.ofFn z.1),List.ofFn z.2) scheduled found)
  have same : (allFailures fixed).card =
      (allFailures (fun z : (Fin n → Bool) × Tape =>
        f (R4RepeatedTrialTime.run f attempt (f (List.ofFn z.1),
          (width,(List.ofFn z.2,retryFuel r u)))) ≠ f (List.ofFn z.1))).card := by
    apply congrArg (fun test : (Fin n → Bool) × Tape → Prop => (allFailures test).card)
    funext z
    simp only [fixed, execute]
  rw [same] at cardScan
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr cardScan) (by positivity)).trans_lt small

end OMA.R4ScheduledContradiction

/- From R4ScheduledSuccess. -/

/- A raw scheduled-product inversion gives success in the typed product experiment. -/
namespace OMA.R4ScheduledSuccess

open R4ScheduledProduct (tag product blocks_ofFn)
open R4ScheduledProductTime (adapt adapt_correct Inverter)
open R4EmbeddingSuccess (productAt productSuccess)

theorem success_probability_le (f : List Bool → List Bool) (invert : Inverter)
    (d N width t residual coins : ℕ) (token : List Bool) (tokenLength : token.length = N)
    (lengthEq : width * (t + 1) + residual = N)
    (widthEq : R4LengthSchedule.blockLength d N = width)
    (countEq : R4LengthSchedule.blockCount d N = t + 1) :
    let S := (Fin (width * (t+1) + residual) → Bool) × (Fin coins → Bool)
    let wins := Finset.univ.filter fun z : S =>
      let y := product f d (List.ofFn z.1)
      product f d (invert (token,(y,List.ofFn z.2))) = y
    (wins.card : ℚ) / (2 : ℚ) ^ (N + coins) ≤
      ((productSuccess t (List.ofFn (n := width)) f
        (fun y tape => adapt d invert (y,(token,List.ofFn (n := coins) tape)))).card : ℚ) /
        ((Fintype.card (Fin width → Bool) : ℚ) ^ (t + 1) * Fintype.card (Fin coins → Bool)) := by
  dsimp only
  let S := (Fin (width * (t+1) + residual) → Bool) × (Fin coins → Bool)
  let wins := Finset.univ.filter fun z : S =>
    let y := product f d (List.ofFn z.1)
    product f d (invert (token,(y,List.ofFn z.2))) = y
  let winsTyped := productSuccess t (List.ofFn (n := width)) f
    (fun y tape => adapt d invert (y,(token,List.ofFn (n := coins) tape)))
  let split := R4UniformBlocks.splitWithResidual width (t+1) residual
  have accepted (z : wins) : ((split z.val.1).1,z.val.2) ∈ winsTyped := by
    let payload := productAt t List.ofFn f (split z.val.1).1
    have expected : product f d (List.ofFn z.val.1) =
        tag (List.replicate token.length false) payload := by
      have size : (List.ofFn z.val.1).length = token.length :=
        List.length_ofFn.trans (lengthEq.trans tokenLength.symm)
      unfold product payload productAt
      rw [size, blocks_ofFn d N width (t+1) residual _ lengthEq widthEq countEq]
      have packed := R4ProductFrame.fixedProduct_pack f
        (List.ofFn (List.ofFn ∘ (split z.val.1).1))
      rw [List.length_ofFn] at packed
      rw [packed]
      rfl
    have win := (Finset.mem_filter.mp z.property).2
    dsimp only at win
    rw [expected] at win
    have actual := adapt_correct f d invert token payload (List.ofFn z.val.2) win
    rw [tokenLength, countEq] at actual
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actual⟩
  let transport (z : wins) : winsTyped × (Fin residual → Bool) :=
    (⟨((split z.val.1).1,z.val.2),accepted z⟩,(split z.val.1).2)
  have injective : Function.Injective transport := by
    intro x y same
    apply Subtype.ext
    apply Prod.ext
    · apply split.injective
      exact Prod.ext (congrArg (fun z : winsTyped × (Fin residual → Bool) => z.1.val.1) same)
        (congrArg (fun z : winsTyped × (Fin residual → Bool) => z.2) same)
    · exact congrArg (fun z : winsTyped × (Fin residual → Bool) => z.1.val.2) same
  have bound : wins.card ≤ winsTyped.card * 2 ^ residual := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      using Fintype.card_le_of_injective transport injective
  have total : (2 : ℚ) ^ (N + coins) =
      ((Fintype.card (Fin width → Bool) : ℚ) ^ (t+1) * Fintype.card (Fin coins → Bool)) * 2^residual := by
    rw [← lengthEq, Nat.add_right_comm, pow_add, pow_add, pow_mul]
    simp [mul_assoc]
  rw [total]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)).trans_eq ?_
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

end OMA.R4ScheduledSuccess

/- From R4RetryCoinBudget. -/

/- One polynomial coin budget covers repeated trials at every candidate product length. -/
namespace OMA.R4RetryCoinBudget

open Polynomial
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)
open R4TrialWidthTime (trialWidth trialWidth_exact_of_scheduled)
open R4RetrySetupTime (indexWidth indexWidth_dyadic)

noncomputable def coinBudget (d p b : ℕ) (q : Polynomial ℕ) : Polynomial ℕ :=
  (C d * X + X ^ (d + 1) + q.comp ((2 * X) ^ (d + 1))) * X ^ (p + b)

theorem eval_coinBudget (d p b : ℕ) (q : Polynomial ℕ) (n : ℕ) :
    (coinBudget d p b q).eval n =
      (d * n + n ^ (d + 1) + q.eval ((2 * n) ^ (d + 1))) * n ^ (p + b) := by
  simp [coinBudget, eval_pow, eval_comp]

theorem scheduled_trialWidth_le (d : ℕ) (q : Polynomial ℕ) (u : List Bool) (N j : ℕ)
    (dyadic : u.length = 2 ^ j) (scheduled : u.length = R4LengthSchedule.blockLength d N) :
    trialWidth d q (u, N) ≤ d * u.length + u.length ^ (d + 1) + q.eval ((2 * u.length) ^ (d + 1)) := by
  have j_le : j ≤ u.length := by
    rw [dyadic]
    exact (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  have index_le : indexWidth d u ≤ d * u.length := by
    rw [indexWidth_dyadic d j u dyadic]
    exact Nat.mul_le_mul_left d j_le
  have replace_le : u.length * (u.length ^ d - 1) ≤ u.length ^ (d + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have nominal_le : N ≤ (2 * u.length) ^ (d + 1) := by
    rw [scheduled]
    exact (R4LengthSchedule.length_lt_next d N).le
  rw [trialWidth_exact_of_scheduled d q u N scheduled]
  exact Nat.add_le_add (Nat.add_le_add index_le replace_le) (eval_mono q nominal_le)

theorem scheduled_retryCoins_le (d p b : ℕ) (q : Polynomial ℕ) (u : List Bool) (N j : ℕ)
    (dyadic : u.length = 2 ^ j) (scheduled : u.length = R4LengthSchedule.blockLength d N) :
    trialWidth d q (u, N) * u.length ^ (p + b) ≤ (coinBudget d p b q).eval u.length := by
  rw [eval_coinBudget]
  exact Nat.mul_le_mul_right _ (scheduled_trialWidth_le d q u N j dyadic scheduled)

theorem scheduled_retryCoins_add_residual (d p b : ℕ) (q : Polynomial ℕ) (u : List Bool) (N j : ℕ)
    (dyadic : u.length = 2 ^ j) (scheduled : u.length = R4LengthSchedule.blockLength d N) :
    trialWidth d q (u, N) * u.length ^ (p + b) +
      ((coinBudget d p b q).eval u.length - trialWidth d q (u, N) * u.length ^ (p + b)) =
        (coinBudget d p b q).eval u.length :=
  Nat.add_sub_of_le (scheduled_retryCoins_le d p b q u N j dyadic scheduled)


end OMA.R4RetryCoinBudget

/- From R4WeakToStrongTyped. -/

/- Uniform weak-to-strong inversion amplification in the typed machine interface. -/
namespace OMA.R4WeakToStrongTyped

open ComplexityTheory
open R4ScheduledProductTime (Inverter adapt)
open R4ScheduledRetryTime (invertWeak)
open R4AverageFailure (allFailures)

def Weak (f : List Bool → List Bool) (c : ℕ) : Prop :=
  ∀ (invert : Inverter) (coins : Polynomial ℕ), IsPolyTime invert →
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let fail := allFailures fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := f (List.ofFn z.1)
        f (invert (List.replicate n true,y,List.ofFn z.2)) ≠ y
      1 / (n : ℚ) ^ c ≤ (fail.card : ℚ) / (2 : ℚ) ^ (n + coins.eval n)

def Strong (f : List Bool → List Bool) : Prop :=
  ∀ (invert : Inverter) (coins : Polynomial ℕ), IsPolyTime invert →
    ∀ k : ℕ, ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      let wins := Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := f (List.ofFn z.1)
        f (invert (List.replicate n false,y,List.ofFn z.2)) = y
      (wins.card : ℚ) / (2 : ℚ) ^ (n + coins.eval n) < 1 / (n : ℚ) ^ k

private theorem transport_left {N M C : ℕ} (size : M = N)
    (test : List Bool → (Fin C → Bool) → Prop) [DecidableRel test] :
    (Finset.univ.filter fun z : (Fin M → Bool) × (Fin C → Bool) => test (List.ofFn z.1) z.2).card =
      (Finset.univ.filter fun z : (Fin N → Bool) × (Fin C → Bool) => test (List.ofFn z.1) z.2).card := by
  subst M
  rfl

private theorem transport_right {N M C : ℕ} (size : M = N)
    (test : (Fin C → Bool) → List Bool → Prop) :
    (allFailures fun z : (Fin C → Bool) × (Fin M → Bool) => test z.1 (List.ofFn z.2)).card =
      (allFailures fun z : (Fin C → Bool) × (Fin N → Bool) => test z.1 (List.ofFn z.2)).card := by
  subst M
  rfl

theorem amplify (f : List Bool → List Bool) (c : ℕ) (hf : IsPolyTime f) (weak : Weak f c) :
    Strong (R4ScheduledProduct.product f (R4QuantitativeBounds.productDegree (c+1))) := by
  classical
  intro attack q ha k
  let d := R4QuantitativeBounds.productDegree (c+1)
  let p := R4QuantitativeBounds.trialExponent (c+1) k
  let r := p+(c+2)
  let budget := R4RetryCoinBudget.coinBudget d p (c+2) q
  let solver := invertWeak f attack d r q
  have solverTime : IsPolyTime solver := R4ScheduledRetryTime.invertWeak_time f attack d r q hf ha
  obtain ⟨n₁, hardness⟩ := weak solver budget solverTime
  obtain ⟨N₀, threshold⟩ := R4QuantitativeBounds.scheduled_eventual_threshold (c+1) k
  let bound := max N₀ ((2 * max n₁ 2) ^ (d+1) + 1)
  refine ⟨bound, by dsimp [bound]; omega, ?_⟩
  intro N after
  dsimp only
  let u := List.replicate (R4LengthSchedule.blockLength d N) true
  let n := u.length
  let t := n^d - 1
  let token := List.replicate N false
  have nScheduled : n = R4LengthSchedule.blockLength d N := List.length_replicate
  have tokenEq : u = List.replicate n true := congrArg (fun m => List.replicate m true) nScheduled.symm
  have positive : 0 < N := by dsimp [bound] at after; omega
  have en : max n₁ 2 ≤ n := by
    rw [nScheduled]
    exact R4LengthSchedule.threshold_le_blockLength (by dsimp [bound] at after; omega)
  have enough : n₁ ≤ n := (le_max_left _ _).trans en
  have large : 2 ≤ n := (le_max_right _ _).trans en
  have one : 1 ≤ n^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have count : t+1 = n^d := Nat.sub_add_cancel one
  have countEq : R4LengthSchedule.blockCount d N = t+1 := by
    rw [R4LengthSchedule.blockCount_eq_pow, ← nScheduled, count]
  by_contra! highRaw
  let unused := N - n * (t+1)
  have used : n * (t+1) ≤ N := by
    rw [← countEq, nScheduled]
    exact R4LengthSchedule.usedLength_le positive
  have split : n * (t+1) + unused = N := Nat.add_sub_of_le used
  have transfer := R4ScheduledSuccess.success_probability_le f attack d N n t unused (q.eval N)
    token (by simp [token]) split nScheduled.symm countEq
  dsimp only at transfer
  let rawTest := fun raw (tape : Fin (q.eval N) → Bool) =>
    let y := R4ScheduledProduct.product f d raw
    R4ScheduledProduct.product f d (attack (token,y,List.ofFn tape)) = y
  rw [transport_left split rawTest] at transfer
  have thresholdN := threshold N ((le_max_left _ _).trans after)
  have estimate : (1 - 1 / (n : ℚ) ^ (c+1)) ^ (t+1) + (t+1) * (1 / (n : ℚ)^p) <
      1 / (N : ℚ)^k := by
    have countQ : (t : ℚ) + 1 = (n : ℚ)^d := by exact_mod_cast count
    rw [count, countQ, mul_one_div, nScheduled]
    exact thresholdN
  have high := estimate.trans_le (highRaw.trans transfer)
  let width := R4RetrySetupTime.indexWidth d u + (n * t + q.eval N)
  have widthEq : R4TrialWidthTime.trialWidth d q (u,N) = width := by
    rw [R4TrialWidthTime.trialWidth_exact_of_scheduled d q u N nScheduled, Nat.add_assoc]
  have budgetEq := R4RetryCoinBudget.scheduled_retryCoins_add_residual d p (c+2) q u N
    (R4LengthSchedule.exponent d N) nScheduled nScheduled
  rw [widthEq] at budgetEq
  let residual := budget.eval n - width * n^r
  have tapeEq : width * n^r + residual = budget.eval n := budgetEq
  have breaks := R4ScheduledContradiction.failure_of_high f attack d N p c residual q u positive
    large nScheduled high
  dsimp only at breaks
  let weakTest := fun (x : Fin n → Bool) bits =>
    let y := f (List.ofFn x)
    f (solver (u,y,bits)) ≠ y
  rw [transport_right tapeEq weakTest] at breaks
  have total : ((Fintype.card (Fin n → Bool) : ℚ) *
      Fintype.card (Fin (width * n^r + residual) → Bool)) = (2 : ℚ)^(n + budget.eval n) := by
    rw [tapeEq, pow_add]
    simp
  rw [total] at breaks
  have hard := hardness n enough
  dsimp only at hard
  rw [← tokenEq] at hard
  exact breaks.not_ge hard

end OMA.R4WeakToStrongTyped

/- From R4WeakToStrongExact. -/

/- Connect checked weak-to-strong amplification to the exact merged R4.H1. -/
namespace OMA.R4WeakToStrongExact

open ComplexityTheory Turing
open R4WeakToStrongTyped (Weak amplify)
open R4InverterEncoding (ExactInput TypedInput enc unary canonicalInverter)
open R4AverageFailure (allFailures)

def WeakExact (f : List Bool → List Bool) (c : ℕ) : Prop :=
  ∀ (invert : ExactInput → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let fail := allFailures fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let y := f (List.ofFn z.1)
        f (invert (n,y,List.ofFn z.2)) ≠ y
      1 / (n : ℚ) ^ c ≤ (fail.card : ℚ) / (2 : ℚ) ^ (n + coins.eval n)

theorem weak_iff (f : List Bool → List Bool) (c : ℕ) : WeakExact f c ↔ Weak f c := by
  constructor
  · intro weak attack coins timed
    exact weak (canonicalInverter attack) coins (R4TernaryInputMachine.typed_to_exact attack timed)
  · intro weak attack coins timed
    let liftAttack := fun p : TypedInput => attack (p.1.length,p.2)
    have typed : IsPolyTime liftAttack := R4TypedAttackMachine.Decoder.typed_attack attack timed
    obtain ⟨N,bound⟩ := weak liftAttack coins typed
    refine ⟨N,fun n enough => ?_⟩
    simpa only [liftAttack,List.length_replicate] using bound n enough

theorem implies_H1 (f : List Bool → List Bool) (c : ℕ)
    (hf : IsPolyTime f) (weak : Weak f c) : OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  let d := R4QuantitativeBounds.productDegree (c+1)
  let g := R4ScheduledProduct.product f d
  have raw := (R4ScheduledProductTime.raw_iff_typed g).mpr (R4ScheduledProductTime.product_time f d hf)
  refine ⟨g, raw, ?_⟩
  intro invert coins timed k
  let liftAttack := fun p : R4InverterEncoding.TypedInput => invert (p.1.length,p.2)
  have typed : IsPolyTime liftAttack := R4TypedAttackMachine.Decoder.typed_attack invert timed
  obtain ⟨N, positive, bound⟩ := amplify f c hf weak liftAttack coins typed k
  refine ⟨N, positive, fun n enough => ?_⟩
  simpa only [liftAttack, List.length_replicate] using bound n enough

theorem exact_implies_H1 (f : List Bool → List Bool) (c : ℕ)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) (weak : WeakExact f c) :
    OMA.R_ComplexityTheory_P_ne_NP_R4.H1 :=
  implies_H1 f c ((R4ScheduledProductTime.raw_iff_typed f).mp hf) ((weak_iff f c).mp weak)

end OMA.R4WeakToStrongExact

/- From R4WeakAmplificationStep. -/

/- Check the packaged amplification hypothesis against the local implementation. -/
namespace OMA.R4WeakAmplificationStep

theorem solution : R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2 := by
  intro f c timed weak
  apply R4WeakToStrongExact.exact_implies_H1 f c timed
  intro invert coins machine
  obtain ⟨N,lower⟩ := weak invert coins machine
  refine ⟨N,fun n after => ?_⟩
  let failed := fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
    let y := f (List.ofFn z.1)
    f (invert (n,y,List.ofFn z.2)) ≠ y
  have same : R4AverageFailure.allFailures failed = Finset.univ.filter failed := by
    ext z
    simp [R4AverageFailure.allFailures]
  change _ ≤ ((R4AverageFailure.allFailures failed).card : ℚ) / _
  rw [same]
  exact lower n after

end OMA.R4WeakAmplificationStep

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2 := OMA.R4WeakAmplificationStep.solution
