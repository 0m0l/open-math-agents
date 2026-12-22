import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2
import Mathlib

-- Credit: @NotoriousPyro

/-! Polynomial-time testing of masked modular collisions and cyclic distance.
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

theorem all_time : IsPolyTime (fun xs : List Bool => xs.all id) := by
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

/- From R4BinaryMultiplyTime. -/

/- Timed binary digit primitives for a future multiplication machine. -/
namespace OMA.R4BinaryMultiplyTime
open ComplexityTheory OMA.PolyTimeLib

def bitValue (b : Bool) : ℕ := if b then 1 else 0

def fullAdder (p : Bool × (Bool × Bool)) : Bool × Bool :=
  let a := p.1
  let b := p.2.1
  let carry := p.2.2
  (!(a == b) != carry, (a && b) || (carry && !(a == b)))

theorem fullAdder_correct (a b c : Bool) :
    bitValue (fullAdder (a,b,c)).1 + 2 * bitValue (fullAdder (a,b,c)).2 =
      bitValue a + bitValue b + bitValue c := by
  cases a <;> cases b <;> cases c <;> decide

theorem fullAdder_time : IsPolyTime fullAdder := by
  have a := isPolyTime_fst (α := Bool) (β := Bool × Bool)
  have bc := isPolyTime_snd (α := Bool) (β := Bool × Bool)
  have b := isPolyTime_comp' isPolyTime_fst bc
  have c := isPolyTime_comp' isPolyTime_snd bc
  have eq := isPolyTime_comp' StreamingNumbers.time_bool_eq (isPolyTime_pair a b)
  have xor := isPolyTime_comp' StreamingNumbers.time_not eq
  have xoreq := isPolyTime_comp' StreamingNumbers.time_bool_eq (isPolyTime_pair xor c)
  have sum := isPolyTime_comp' StreamingNumbers.time_not xoreq
  have ab := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair a b)
  have cxor := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair c xor)
  have carry := isPolyTime_ite ab (isPolyTime_const true) cxor
  have result := isPolyTime_pair sum carry
  convert result using 1
  funext p
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def appendBit (p : ℕ × Bool) : ℕ := 2*p.1 + bitValue p.2

theorem appendBit_time : IsPolyTime appendBit := by
  have doubled := isPolyTime_comp' isPolyTime_natDouble (isPolyTime_fst (α := ℕ) (β := Bool))
  have incremented := isPolyTime_comp' isPolyTime_natSucc doubled
  have h := isPolyTime_ite (isPolyTime_snd (α := ℕ) (β := Bool)) incremented doubled
  convert h using 1
  funext p
  rcases p with ⟨n,b⟩
  cases b <;> simp [appendBit, bitValue]


open BitstringEncoding OMA.R1TypedLists

abbrev DigitPair := Bool × Bool
abbrev AddState := Bool × List Bool

def addStep (p : AddState × DigitPair) : AddState :=
  let d := fullAdder (p.2.1,p.2.2,p.1.1)
  (d.2,p.1.2 ++ [d.1])

theorem addStep_time : IsPolyTime addStep := by
  have state := isPolyTime_fst (α := AddState) (β := DigitPair)
  have digit := isPolyTime_snd (α := AddState) (β := DigitPair)
  have carry := isPolyTime_comp' isPolyTime_fst state
  have output := isPolyTime_comp' isPolyTime_snd state
  have lhs := isPolyTime_comp' isPolyTime_fst digit
  have rhs := isPolyTime_comp' isPolyTime_snd digit
  have adder := isPolyTime_comp' fullAdder_time (isPolyTime_pair lhs (isPolyTime_pair rhs carry))
  have value := isPolyTime_comp' isPolyTime_fst adder
  have nextCarry := isPolyTime_comp' isPolyTime_snd adder
  have single := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair value (isPolyTime_const []))
  have nextOutput := isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair output single)
  exact isPolyTime_pair nextCarry nextOutput

theorem addFold_length (digits : List DigitPair) (s : AddState) :
    (digits.foldl (fun st d => addStep (st,d)) s).2.length = s.2.length + digits.length := by
  induction digits generalizing s with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    simp [addStep, Nat.add_comm, Nat.add_left_comm]

private theorem boolCode (b : Bool) : (bitEncode b).length = 1 := by cases b <;> rfl

private theorem stateCode (s : AddState) : (bitEncode s).length = 3 + 3*s.2.length := by
  change (delimit (bitEncode s.1) ++ bitEncode s.2).length = _
  simp only [List.length_append, length_delimit, boolCode, StreamingPayload.bitEncode_length]

theorem addFold_time : IsPolyTime (fun p : AddState × List DigitPair =>
    p.2.foldl (fun st d => addStep (st,d)) p.1) := by
  apply foldl_bound_from_prefix addStep addStep_time (false,false) (4*Polynomial.X)
  intro p i
  have h := addFold_length (p.2.take i) p.1
  have sSize : (bitEncode p.1).length ≤ (bitEncode p).length := by
    change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append, length_delimit]
    omega
  have dSize : p.2.length ≤ (bitEncode p).length := by
    have inBound : (bitEncode p.2).length ≤ (bitEncode p).length := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    exact (length_le_code p.2).trans inBound
  have takeBound : (p.2.take i).length ≤ p.2.length := by simp
  rw [stateCode, h]
  rw [stateCode] at sSize
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega


def valueLE : List Bool → ℕ
  | [] => 0
  | b :: bits => bitValue b + 2 * valueLE bits

theorem value_append (xs ys : List Bool) :
    valueLE (xs ++ ys) = valueLE xs + 2 ^ xs.length * valueLE ys := by
  induction xs with
  | nil => simp [valueLE]
  | cons b xs ih =>
    simp only [List.cons_append, valueLE, List.length_cons, ih, pow_succ]
    ring

theorem addFold_correct (digits : List DigitPair) (s : AddState) :
    let out := digits.foldl (fun st d => addStep (st,d)) s
    valueLE out.2 + 2 ^ out.2.length * bitValue out.1 =
      valueLE s.2 + 2 ^ s.2.length *
        (valueLE (digits.map Prod.fst) + valueLE (digits.map Prod.snd) + bitValue s.1) := by
  induction digits generalizing s with
  | nil => simp [valueLE]
  | cons d ds ih =>
    dsimp only
    rw [List.foldl_cons]
    rw [ih (addStep (s,d))]
    have hd := fullAdder_correct d.1 d.2 s.1
    simp only [List.map_cons, valueLE, addStep, List.length_append, List.length_singleton,
      value_append, pow_succ] at *
    have scaled := congrArg (fun n : ℕ => 2 ^ s.2.length * n) hd
    nlinarith


abbrev RawInputs := List Bool × List Bool

def paddedDigit (p : RawInputs × ℕ) : DigitPair :=
  (p.1.1[p.2]?.getD false, p.1.2[p.2]?.getD false)

theorem paddedDigit_time : IsPolyTime paddedDigit := by
  have input := isPolyTime_fst (α := RawInputs) (β := ℕ)
  have i := isPolyTime_snd (α := RawInputs) (β := ℕ)
  have xs := isPolyTime_comp' isPolyTime_fst input
  have ys := isPolyTime_comp' isPolyTime_snd input
  have a := isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD false) (isPolyTime_pair i xs)
  have b := isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD false) (isPolyTime_pair i ys)
  exact isPolyTime_pair a b

def paddedDigits (p : RawInputs) : List DigitPair :=
  (List.range (p.1 ++ p.2).length).map (fun i => paddedDigit (p,i))

theorem paddedDigits_time : IsPolyTime paddedDigits := by
  have xs := isPolyTime_fst (α := List Bool) (β := List Bool)
  have ys := isPolyTime_snd (α := List Bool) (β := List Bool)
  have joined := isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair xs ys)
  have range := isPolyTime_comp' (R1ListEnumerate.isPolyTime_range_of_typed_length false) joined
  have result := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith paddedDigit paddedDigit_time 0)
    (isPolyTime_pair isPolyTime_id range)
  exact result

def addBits (p : RawInputs) : List Bool :=
  let out := (paddedDigits p).foldl (fun st d => addStep (st,d)) (false,[])
  out.2 ++ [out.1]

theorem addBits_time : IsPolyTime addBits := by
  have ds := paddedDigits_time
  have run := isPolyTime_comp' addFold_time (isPolyTime_pair (isPolyTime_const (false,[])) ds)
  have result := isPolyTime_comp' isPolyTime_snd run
  have carry := isPolyTime_comp' isPolyTime_fst run
  have single := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair carry (isPolyTime_const []))
  unfold addBits
  exact isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair result single)

theorem addBits_pair_value (p : RawInputs) :
    valueLE (addBits p) = valueLE ((paddedDigits p).map Prod.fst) +
      valueLE ((paddedDigits p).map Prod.snd) := by
  have h := addFold_correct (paddedDigits p) (false,[])
  simpa [addBits, value_append, valueLE, bitValue] using h

theorem paddedValue (n : ℕ) (xs : List Bool) (h : xs.length ≤ n) :
    valueLE ((List.range n).map (fun i => xs[i]?.getD false)) = valueLE xs := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, valueLE]
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [List.range_succ_eq_map, List.map_cons, List.getElem?_nil, Option.getD_none,
        List.map_map, Function.comp_def, valueLE, bitValue]
      have z := ih [] (by simp)
      simpa [List.map_map, Function.comp_def, valueLE] using z
    | cons a xs =>
      have len : xs.length ≤ n := by simp only [List.length_cons] at h; omega
      simp only [List.range_succ_eq_map, List.map_cons, List.getElem?_cons_zero, Option.getD_some,
        List.map_map, Function.comp_def, List.getElem?_cons_succ, valueLE]
      rw [ih xs len]

theorem addBits_correct (p : RawInputs) : valueLE (addBits p) = valueLE p.1 + valueLE p.2 := by
  rw [addBits_pair_value]
  have h1 := paddedValue (p.1 ++ p.2).length p.1 (by simp)
  have h2 := paddedValue (p.1 ++ p.2).length p.2 (by simp)
  simpa [paddedDigits, paddedDigit, List.map_map, Function.comp_def] using congrArg₂ (· + ·) h1 h2


abbrev MulState := List Bool × List Bool

def mulStep (p : MulState × Bool) : MulState :=
  (p.1.1, if p.2 then addBits (false :: p.1.2,p.1.1) else false :: p.1.2)

theorem mulStep_time : IsPolyTime mulStep := by
  have state := isPolyTime_fst (α := MulState) (β := Bool)
  have digit := isPolyTime_snd (α := MulState) (β := Bool)
  have x := isPolyTime_comp' isPolyTime_fst state
  have acc := isPolyTime_comp' isPolyTime_snd state
  have doubled := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair (isPolyTime_const false) acc)
  have plus := isPolyTime_comp' addBits_time (isPolyTime_pair doubled x)
  have result := isPolyTime_ite digit plus doubled
  exact isPolyTime_pair x result

theorem addBits_length (p : RawInputs) : (addBits p).length = p.1.length + p.2.length + 1 := by
  unfold addBits paddedDigits
  rw [List.length_append, List.length_singleton, addFold_length]
  simp

private theorem mulFold_bounds (digits : List Bool) (s : MulState) :
    (digits.foldl (fun st b => mulStep (st,b)) s).1 = s.1 ∧
    (digits.foldl (fun st b => mulStep (st,b)) s).2.length ≤ s.2.length + digits.length * (s.1.length + 2) := by
  induction digits generalizing s with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (mulStep (s,b))
    constructor
    · simpa [mulStep] using h.1
    · have k : (mulStep (s,b)).2.length ≤ s.2.length + s.1.length + 2 := by
        cases b <;> simp [mulStep, addBits_length] <;> omega
      simp only [mulStep] at h k
      simpa only [mulStep] using (show _ from by nlinarith [h.2, k])

private theorem mulStateCode (s : MulState) :
    (bitEncode s).length = 6*s.1.length + 3*s.2.length + 1 := by
  change (delimit (bitEncode s.1) ++ bitEncode s.2).length = _
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]
  omega

private theorem mulFold_time : IsPolyTime (fun p : MulState × List Bool =>
    p.2.foldl (fun st b => mulStep (st,b)) p.1) := by
  apply foldl_bound_from_prefix mulStep mulStep_time false (8*Polynomial.X*Polynomial.X+Polynomial.X)
  intro p i
  have h := mulFold_bounds (p.2.take i) p.1
  have base : (bitEncode p.1).length ≤ (bitEncode p).length := by
    change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append, length_delimit]
    omega
  have len : p.2.length ≤ (bitEncode p).length := by
    have input : (bitEncode p.2).length ≤ (bitEncode p).length := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    exact (length_le_code p.2).trans input
  have pref : (p.2.take i).length ≤ p.2.length := by simp
  rw [mulStateCode, h.1]
  rw [mulStateCode] at base
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith

def mulBits (p : RawInputs) : List Bool :=
  ((p.2.reverse).foldl (fun st b => mulStep (st,b)) (p.1,[])).2

theorem mulBits_time : IsPolyTime mulBits := by
  have xs := isPolyTime_fst (α := List Bool) (β := List Bool)
  have ys := isPolyTime_snd (α := List Bool) (β := List Bool)
  have reversed := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse ys
  have setup := isPolyTime_pair (isPolyTime_pair xs (isPolyTime_const ([] : List Bool))) reversed
  unfold mulBits
  exact isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' mulFold_time setup)

theorem mulStep_value (s : MulState) (b : Bool) :
    valueLE (mulStep (s,b)).2 = 2 * valueLE s.2 + bitValue b * valueLE s.1 := by
  cases b <;> simp [mulStep, addBits_correct, valueLE, bitValue]

theorem mulFold_value (digits : List Bool) (s : MulState) :
    valueLE (digits.foldl (fun st b => mulStep (st,b)) s).2 =
      2^digits.length * valueLE s.2 + valueLE digits.reverse * valueLE s.1 := by
  induction digits generalizing s with
  | nil => simp [valueLE]
  | cons b tail ih =>
    rw [List.foldl_cons, ih, mulStep_value]
    simp only [mulStep, List.length_cons, List.reverse_cons, value_append, valueLE,
      List.length_reverse, pow_succ]
    ring

theorem mulBits_correct (p : RawInputs) :
    valueLE (mulBits p) = valueLE p.1 * valueLE p.2 := by
  unfold mulBits
  rw [mulFold_value]
  simp [valueLE, Nat.mul_comm]

end OMA.R4BinaryMultiplyTime

/- From R4NatBinaryBridge. -/

/- Reuse raw little-endian arithmetic on canonically encoded natural numbers. -/
namespace OMA.R4NatBinaryBridge

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open R4BinaryMultiplyTime (bitValue valueLE addBits addBits_time addBits_correct)

private theorem read_pos (n : PosNum) : valueLE (Computability.encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change valueLE (false :: Computability.encodePosNum n) = (PosNum.bit0 n : ℕ)
    rw [valueLE, ih, PosNum.cast_bit0]
    change 0+2*(n:ℕ) = (n:ℕ)+(n:ℕ)
    omega
  | bit1 n ih =>
    change valueLE (true :: Computability.encodePosNum n) = (PosNum.bit1 n : ℕ)
    rw [valueLE, ih, PosNum.cast_bit1]
    change 1+2*(n:ℕ) = (n:ℕ)+(n:ℕ)+1
    omega

theorem read_nat (n : ℕ) : valueLE (bitEncode n) = n := by
  change valueLE (Computability.encodeNat n) = n
  unfold Computability.encodeNat
  cases repr : (n : Num) with
  | zero =>
    have z : n = 0 := by simpa using congrArg ((↑) : Num → ℕ) repr
    rw [z]
    rfl
  | pos p =>
    have z : n = (p : ℕ) := by simpa using congrArg ((↑) : Num → ℕ) repr
    exact (read_pos p).trans z.symm

theorem index_reverse (bits : List Bool) : StreamingAddresses.index bits.reverse = valueLE bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    have last : StreamingAddresses.index (tail.reverse ++ [b]) =
        2 * StreamingAddresses.index tail.reverse + bitValue b := by
      simp [StreamingAddresses.index,List.foldl_append,bitValue]
    rw [List.reverse_cons,last,ih,valueLE,Nat.add_comm]

theorem time_via_bits (operation : ℕ × ℕ → ℕ)
    (raw : List Bool × List Bool → List Bool) (timed : IsPolyTime raw)
    (correct : ∀ p, valueLE (raw p) = operation (valueLE p.1,valueLE p.2)) :
    IsPolyTime operation := by
  have left := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ)
    (isPolyTime_fst (α := ℕ) (β := ℕ))
  have right := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ)
    (isPolyTime_snd (α := ℕ) (β := ℕ))
  have computed := isPolyTime_comp' timed (isPolyTime_pair left right)
  have reversed := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse computed
  have result := isPolyTime_comp' AddressMachine.isPolyTime_index reversed
  convert result using 1
  funext p
  rw [index_reverse,correct,read_nat,read_nat]

theorem addition_time : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) :=
  time_via_bits _ addBits addBits_time addBits_correct

theorem multiplication_time : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) :=
  time_via_bits _ R4BinaryMultiplyTime.mulBits R4BinaryMultiplyTime.mulBits_time R4BinaryMultiplyTime.mulBits_correct

end OMA.R4NatBinaryBridge
namespace OMA.R4NatBitLength
open BitstringEncoding

private theorem pos_length (p : PosNum) : 0 < (Computability.encodePosNum p).length := by
  cases p <;> simp [Computability.encodePosNum]

private theorem pos_lower (p : PosNum) :
    2 ^ ((Computability.encodePosNum p).length - 1) ≤ (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    change 2 ^ ((false :: Computability.encodePosNum p).length - 1) ≤ (PosNum.bit0 p : ℕ)
    rw [List.length_cons, PosNum.cast_bit0]
    have length := pos_length p
    have h : (Computability.encodePosNum p).length + 1 - 1 =
        ((Computability.encodePosNum p).length - 1) + 1 := by omega
    rw [h, pow_succ]
    omega
  | bit1 p ih =>
    change 2 ^ ((true :: Computability.encodePosNum p).length - 1) ≤ (PosNum.bit1 p : ℕ)
    rw [List.length_cons, PosNum.cast_bit1]
    have length := pos_length p
    have h : (Computability.encodePosNum p).length + 1 - 1 =
        ((Computability.encodePosNum p).length - 1) + 1 := by omega
    rw [h, pow_succ]
    omega

theorem bitLength_positive (m : ℕ) (positive : 0 < m) :
    (bitEncode m).length = Nat.log 2 m + 1 := by
  have lower : 2 ^ ((bitEncode m).length - 1) ≤ m := by
    change 2 ^ ((Computability.encodeNat m).length - 1) ≤ m
    unfold Computability.encodeNat
    cases repr : (m : Num) with
    | zero =>
      have z : m = 0 := by simpa using congrArg ((↑) : Num → ℕ) repr
      omega
    | pos p =>
      have z : m = (p : ℕ) := by simpa using congrArg ((↑) : Num → ℕ) repr
      rw [z]
      exact pos_lower p
  have bitsPositive : 0 < (bitEncode m).length := by
    by_contra h
    have eq : bitEncode m = [] := List.length_eq_zero_iff.mp (by omega)
    have hm := R4NatBinaryBridge.read_nat m
    rw [eq] at hm
    have : m = 0 := by simpa [R4BinaryMultiplyTime.valueLE] using hm.symm
    omega
  have upper : m < 2 ^ (bitEncode m).length := by
    have h := StreamingAddresses.address_bound (bitEncode m).reverse
    rw [R4NatBinaryBridge.index_reverse, R4NatBinaryBridge.read_nat, List.length_reverse] at h
    exact h
  have h : Nat.log 2 m = (bitEncode m).length - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow lower
    have eq : (bitEncode m).length - 1 + 1 = (bitEncode m).length := by omega
    simpa only [eq] using upper
  omega

end OMA.R4NatBitLength
namespace OMA.R4SquareRootTime
open ComplexityTheory OMA.PolyTimeLib

def square (n : ℕ) : ℕ := n*n

theorem square_time : IsPolyTime square := by
  unfold square
  exact isPolyTime_comp' R4NatBinaryBridge.multiplication_time (isPolyTime_pair isPolyTime_id isPolyTime_id)

def isSquareWitness (p : ℕ × ℕ) : Bool := decide (square p.1 = p.2)

theorem isSquareWitness_time : IsPolyTime isSquareWitness := by
  have n := isPolyTime_fst (α := ℕ) (β := ℕ)
  have target := isPolyTime_snd (α := ℕ) (β := ℕ)
  have value := isPolyTime_comp' square_time n
  unfold isSquareWitness
  exact isPolyTime_comp' StreamingNumbers.time_nat_eq (isPolyTime_pair value target)

theorem isSquareWitness_correct (root target : ℕ) :
    isSquareWitness (root,target) = true ↔ root*root = target := by
  change decide (root * root = target) = true ↔ root * root = target
  by_cases h : root * root = target <;> simp [h]

/-- Verify that a supplied candidate is the floor square root. -/
def sqrtWitness (p : ℕ × ℕ) : Bool :=
  !(decide (p.2 < square p.1)) && decide (p.2 < square (p.1+1))

theorem sqrtWitness_time : IsPolyTime sqrtWitness := by
  have root := isPolyTime_fst (α := ℕ) (β := ℕ)
  have target := isPolyTime_snd (α := ℕ) (β := ℕ)
  have first := isPolyTime_comp' square_time root
  have succ := isPolyTime_comp' isPolyTime_natSucc root
  have second := isPolyTime_comp' square_time succ
  have lower := isPolyTime_comp' StreamingNumbers.time_not
    (isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair target first))
  have upper := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair target second)
  unfold sqrtWitness
  exact isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair lower upper)

theorem sqrtWitness_correct (root target : ℕ) :
    sqrtWitness (root,target) = true ↔ root = Nat.sqrt target := by
  have character : (¬ target < root*root ∧ target < (root+1)*(root+1)) ↔ root = Nat.sqrt target := by
    rw [not_lt, ← Nat.le_sqrt, ← Nat.sqrt_lt]
    omega
  by_cases a : target < root*root <;> by_cases b : target < (root+1)*(root+1) <;>
    simp [sqrtWitness, square, a, b] at * <;> assumption

open BitstringEncoding OMA.R1TypedLists OMA.R4BinaryMultiplyTime

theorem valueLE_time : IsPolyTime valueLE := by
  have reverse := WitnessMachinePrimitives.isPolyTime_reverse
  have run := isPolyTime_comp' AddressMachine.isPolyTime_index reverse
  convert run using 1
  funext bits
  exact (R4NatBinaryBridge.index_reverse bits).symm

abbrev SqrtState := ℕ × (List Bool × List Bool)

def sqrtStep (p : SqrtState × Bool) : SqrtState :=
  let n := p.1.1
  let lo := p.1.2.1
  let width := p.1.2.2.tail
  let candidate := addBits (lo,width)
  (n,(if decide (n < square (valueLE candidate)) then lo else candidate,width))

theorem sqrtStep_time : IsPolyTime sqrtStep := by
  have state := isPolyTime_fst (α := SqrtState) (β := Bool)
  have n := isPolyTime_comp' isPolyTime_fst state
  have pair := isPolyTime_comp' isPolyTime_snd state
  have lo := isPolyTime_comp' isPolyTime_fst pair
  have width := isPolyTime_comp' CounterMachine.isPolyTime_tail (isPolyTime_comp' isPolyTime_snd pair)
  have candidate := isPolyTime_comp' addBits_time (isPolyTime_pair lo width)
  have value := isPolyTime_comp' valueLE_time candidate
  have sq := isPolyTime_comp' square_time value
  have tooLarge := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair n sq)
  have selected := isPolyTime_ite tooLarge lo candidate
  exact isPolyTime_pair n (isPolyTime_pair selected width)

private theorem step_width (s : SqrtState) (b : Bool) :
    (sqrtStep (s,b)).2.2.length ≤ s.2.2.length := by
  simp [sqrtStep, List.length_tail]

private theorem step_lo (s : SqrtState) (b : Bool) :
    (sqrtStep (s,b)).2.1.length ≤ s.2.1.length + s.2.2.length + 1 := by
  simp only [sqrtStep]
  split
  · omega
  · rw [addBits_length]
    dsimp only
    have h : s.2.2.tail.length ≤ s.2.2.length := by simp
    omega

private theorem fold_size (fuel : List Bool) (s : SqrtState) :
    let out := fuel.foldl (fun st b => sqrtStep (st,b)) s
    out.1 = s.1 ∧ out.2.2.length ≤ s.2.2.length ∧
      out.2.1.length ≤ s.2.1.length + fuel.length * (s.2.2.length + 1) := by
  induction fuel generalizing s with
  | nil => simp
  | cons b bs ih =>
    dsimp only
    rw [List.foldl_cons]
    have h := ih (sqrtStep (s,b))
    have width := step_width s b
    have lo := step_lo s b
    have n : (sqrtStep (s,b)).1 = s.1 := rfl
    refine ⟨h.1.trans n, h.2.1.trans width, ?_⟩
    simp only [List.length_cons]
    nlinarith [h.2.2]

private theorem sqrtStateCode (s : SqrtState) :
    (bitEncode s).length = 2 * (bitEncode s.1).length + 6*s.2.1.length + 3*s.2.2.length + 2 := by
  change (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++ bitEncode s.2.2)).length = _
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]
  omega

private theorem sqrtFold_time : IsPolyTime (fun p : SqrtState × List Bool =>
    p.2.foldl (fun st b => sqrtStep (st,b)) p.1) := by
  apply foldl_bound_from_prefix sqrtStep sqrtStep_time false (8*Polynomial.X*Polynomial.X + 2*Polynomial.X)
  intro p i
  have h := fold_size (p.2.take i) p.1
  dsimp only at h
  have base : (bitEncode p.1).length ≤ (bitEncode p).length := by
    change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append, length_delimit]
    omega
  have len : p.2.length ≤ (bitEncode p).length := by
    have input : (bitEncode p.2).length ≤ (bitEncode p).length := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    exact (length_le_code p.2).trans input
  have pref : (p.2.take i).length ≤ p.2.length := by simp
  rw [sqrtStateCode, h.1]
  rw [sqrtStateCode] at base
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith [h.2.1,h.2.2]

def powWidth (k : ℕ) : List Bool := List.replicate k false ++ [true]

theorem powWidth_value (k : ℕ) : valueLE (powWidth k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change valueLE (false :: powWidth k) = 2^(k+1)
    simp only [valueLE, bitValue, Bool.false_eq_true, ↓reduceIte, zero_add, ih, pow_succ]
    ring

theorem sqrtStep_interval (n : ℕ) (lo : List Bool) (k : ℕ) (b : Bool)
    (lower : valueLE lo * valueLE lo ≤ n)
    (upper : n < (valueLE lo + 2^(k+1)) * (valueLE lo + 2^(k+1))) :
    let out := sqrtStep ((n,(lo,powWidth (k+1))),b)
    out.1 = n ∧ out.2.2 = powWidth k ∧
    valueLE out.2.1 * valueLE out.2.1 ≤ n ∧
      n < (valueLE out.2.1 + 2^k) * (valueLE out.2.1 + 2^k) := by
  have width : (powWidth (k+1)).tail = powWidth k := rfl
  have value : valueLE (addBits (lo,powWidth k)) = valueLE lo + 2^k := by
    rw [addBits_correct, powWidth_value]
  dsimp only
  simp only [sqrtStep, width]
  by_cases h : n < square (valueLE (addBits (lo,powWidth k)))
  · simp only [h, decide_true, ↓reduceIte]
    exact ⟨True.intro,True.intro,lower, by simpa [square, value] using h⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨True.intro,True.intro,?_,?_⟩
    · simpa [square] using Nat.le_of_not_gt h
    · rw [value]
      rw [pow_succ] at upper
      nlinarith

theorem sqrtFold_interval (fuel : List Bool) (n : ℕ) (lo : List Bool)
    (lower : valueLE lo * valueLE lo ≤ n)
    (upper : n < (valueLE lo + 2^fuel.length) * (valueLE lo + 2^fuel.length)) :
    let out := fuel.foldl (fun st b => sqrtStep (st,b)) (n,(lo,powWidth fuel.length))
    valueLE out.2.1 * valueLE out.2.1 ≤ n ∧
      n < (valueLE out.2.1 + 1) * (valueLE out.2.1 + 1) := by
  induction fuel generalizing lo with
  | nil => simpa using And.intro lower upper
  | cons b bs ih =>
    dsimp only
    rw [List.length_cons] at upper ⊢
    rw [List.foldl_cons]
    let out := sqrtStep ((n,(lo,powWidth (bs.length+1))),b)
    have h := sqrtStep_interval n lo bs.length b lower upper
    change out.1 = n ∧ out.2.2 = powWidth bs.length ∧
      valueLE out.2.1 * valueLE out.2.1 ≤ n ∧
      n < (valueLE out.2.1 + 2^bs.length) * (valueLE out.2.1 + 2^bs.length) at h
    have state : out = (n,(out.2.1,powWidth bs.length)) :=
      Prod.ext h.1 (Prod.ext rfl h.2.1)
    simpa only [← state] using ih out.2.1 h.2.2.1 h.2.2.2

def sqrtCandidate (n : ℕ) : ℕ :=
  let fuel := bitEncode n
  let width := fuel.map (fun _ => false) ++ [true]
  valueLE ((fuel.foldl (fun st b => sqrtStep (st,b)) (n,([],width))).2.1)

theorem sqrtCandidate_time : IsPolyTime sqrtCandidate := by
  have fuel := R1RawEncodingMachine.isPolyTime_encode ℕ
  have zeros := isPolyTime_comp' (R1ListMapTime.isPolyTime_map (fun _ : Bool => false) (isPolyTime_const false) false) fuel
  have width := isPolyTime_comp' (isPolyTime_append (α := Bool))
    (isPolyTime_pair zeros (isPolyTime_const [true]))
  have setup := isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_pair (isPolyTime_const ([] : List Bool)) width)) fuel
  have run := isPolyTime_comp' sqrtFold_time setup
  have lo := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd run)
  unfold sqrtCandidate
  exact isPolyTime_comp' valueLE_time lo

theorem sqrtCandidate_correct (n : ℕ) : sqrtCandidate n = Nat.sqrt n := by
  let fuel := bitEncode n
  have bound : n < 2^fuel.length := by
    have h := StreamingAddresses.address_bound fuel.reverse
    rw [R4NatBinaryBridge.index_reverse, R4NatBinaryBridge.read_nat, List.length_reverse] at h
    exact h
  have positive : 0 < 2^fuel.length := pow_pos (by decide) _
  have upper : n < (valueLE [] + 2^fuel.length) * (valueLE [] + 2^fuel.length) := by
    simp only [valueLE, zero_add]
    nlinarith
  have lower : valueLE [] * valueLE [] ≤ n := by simp [valueLE]
  have h := sqrtFold_interval fuel n [] lower upper
  have interval : sqrtCandidate n * sqrtCandidate n ≤ n ∧
      n < (sqrtCandidate n + 1) * (sqrtCandidate n + 1) := by
    simpa [sqrtCandidate, powWidth, fuel] using h
  have l : sqrtCandidate n ≤ Nat.sqrt n := Nat.le_sqrt.mpr interval.1
  have r : Nat.sqrt n < sqrtCandidate n + 1 := Nat.sqrt_lt.mpr interval.2
  omega

theorem isPolyTime_sqrt : IsPolyTime Nat.sqrt := by
  convert sqrtCandidate_time using 1
  funext n
  exact (sqrtCandidate_correct n).symm

end OMA.R4SquareRootTime
namespace OMA.R4NatSubtractionTime
open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R4BinaryMultiplyTime

private theorem value_bound (xs : List Bool) : valueLE xs < 2^xs.length := by
  have h := StreamingAddresses.address_bound xs.reverse
  rw [R4NatBinaryBridge.index_reverse, List.length_reverse] at h
  exact h

private theorem complement_value (xs : List Bool) :
    valueLE xs + valueLE (xs.map Bool.not) + 1 = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [List.map_cons, Bool.not_false, Bool.not_true, valueLE, bitValue,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ] <;> omega

private theorem take_value (xs : List Bool) (k : ℕ) (h : k ≤ xs.length) :
    valueLE (xs.take k) = valueLE xs % 2^k := by
  have split := value_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at split
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have bound := value_bound (xs.take k)
  simpa [List.length_take, Nat.min_eq_left h] using bound

def complementY (p : RawInputs) : List Bool :=
  ((paddedDigits p).map Prod.snd).map Bool.not

def rawDifference (p : RawInputs) : List Bool :=
  let width := (p.1 ++ p.2).length
  let comp := complementY p
  let total := addBits (addBits (p.1,comp),[true])
  total.take width

theorem rawDifference_time : IsPolyTime rawDifference := by
  have p := isPolyTime_id (α := RawInputs)
  have digits := paddedDigits_time
  have sndTime := isPolyTime_snd (α := Bool) (β := Bool)
  have ys := isPolyTime_comp' (R1ListMapTime.isPolyTime_map Prod.snd sndTime (false,false)) digits
  have comp := isPolyTime_comp' (R1ListMapTime.isPolyTime_map Bool.not StreamingNumbers.time_not false) ys
  have xs := isPolyTime_fst (α := List Bool) (β := List Bool)
  have total1 := isPolyTime_comp' addBits_time (isPolyTime_pair xs comp)
  have total := isPolyTime_comp' addBits_time (isPolyTime_pair total1 (isPolyTime_const [true]))
  have joined := isPolyTime_comp' (isPolyTime_append (α := Bool)) p
  have width := isPolyTime_comp' StreamingNumbers.time_length joined
  unfold rawDifference complementY
  exact isPolyTime_comp' (GapListTakeTime.isPolyTime_take false) (isPolyTime_pair width total)

theorem rawDifference_correct (p : RawInputs) (hxy : valueLE p.2 ≤ valueLE p.1) :
    valueLE (rawDifference p) = valueLE p.1 - valueLE p.2 := by
  let width := (p.1 ++ p.2).length
  let ys := (paddedDigits p).map Prod.snd
  let xs := (paddedDigits p).map Prod.fst
  let comp := complementY p
  let total := addBits (addBits (p.1,comp),[true])
  have xeq : valueLE xs = valueLE p.1 := by
    have h := paddedValue width p.1 (by dsimp [width]; simp)
    simpa [xs, paddedDigits, paddedDigit, List.map_map, Function.comp_def, width] using h
  have yeq : valueLE ys = valueLE p.2 := by
    have h := paddedValue width p.2 (by dsimp [width]; simp)
    simpa [ys, paddedDigits, paddedDigit, List.map_map, Function.comp_def, width] using h
  have xlen : xs.length = width := by simp [xs, paddedDigits, width]
  have ylen : ys.length = width := by simp [ys, paddedDigits, width]
  have xmax : valueLE p.1 < 2^width := by
    have h := value_bound xs
    rw [xlen, xeq] at h
    exact h
  have compEq : valueLE p.2 + valueLE comp + 1 = 2^width := by
    have h := complement_value ys
    change valueLE ys + valueLE comp + 1 = 2^ys.length at h
    simpa only [yeq, ylen] using h
  have tlen : width ≤ total.length := by
    simp only [total, addBits_length, List.length_singleton]
    have clen : comp.length = width := by simp [comp, complementY, paddedDigits, width]
    omega
  have totalEq : valueLE total = valueLE p.1 + valueLE comp + 1 := by
    simp [total, addBits_correct, valueLE, bitValue]
  have relation : valueLE total = (valueLE p.1 - valueLE p.2) + 2^width := by omega
  have diffLt : valueLE p.1 - valueLE p.2 < 2^width := by omega
  change valueLE (total.take width) = _
  rw [take_value total width tlen, relation, Nat.add_mod_right, Nat.mod_eq_of_lt diffLt]

def subtractBits (p : RawInputs) : List Bool :=
  if decide (valueLE p.1 < valueLE p.2) then [] else rawDifference p

theorem subtractBits_time : IsPolyTime subtractBits := by
  have x := isPolyTime_comp' R4SquareRootTime.valueLE_time (isPolyTime_fst (α := List Bool) (β := List Bool))
  have y := isPolyTime_comp' R4SquareRootTime.valueLE_time (isPolyTime_snd (α := List Bool) (β := List Bool))
  have small := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair x y)
  unfold subtractBits
  exact isPolyTime_ite small (isPolyTime_const []) rawDifference_time

theorem subtractBits_correct (p : RawInputs) :
    valueLE (subtractBits p) = valueLE p.1 - valueLE p.2 := by
  by_cases h : valueLE p.1 < valueLE p.2
  · simp [subtractBits,h,valueLE,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · have bound : valueLE p.2 ≤ valueLE p.1 := Nat.le_of_not_gt h
    simp only [subtractBits,h,decide_false,Bool.false_eq_true,↓reduceIte]
    exact rawDifference_correct p bound

theorem isPolyTime_sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) :=
  R4NatBinaryBridge.time_via_bits _ subtractBits subtractBits_time subtractBits_correct

end OMA.R4NatSubtractionTime


/-! Binary long division computes natural remainders in the pinned FinTM2 model. -/
namespace OMA.R4ModularRemainderTime

open ComplexityTheory BitstringEncoding PolyTimeLib R1TypedLists
open R4NatBinaryBridge (addition_time multiplication_time)
open R4NatSubtractionTime (isPolyTime_sub)
open R4BinaryMultiplyTime (bitValue)

abbrev State := ℕ × ℕ

private def digit (r : ℕ) (b : Bool) : ℕ := 2*r+bitValue b

private theorem digit_time : IsPolyTime (fun p : ℕ × Bool => digit p.1 p.2) := by
  have twice := isPolyTime_comp' multiplication_time
    (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_fst (α := ℕ) (β := Bool)))
  have bit : IsPolyTime bitValue := by
    have test := isPolyTime_ite (isPolyTime_id (α := Bool)) (isPolyTime_const (1:ℕ)) (isPolyTime_const 0)
    convert test using 1
    funext b
    cases b <;> rfl
  exact isPolyTime_comp' addition_time (isPolyTime_pair twice (isPolyTime_comp' bit isPolyTime_snd))

def step (p : State × Bool) : State :=
  let m := p.1.1
  let r := p.1.2
  let d := digit r p.2
  (m, if r < m then (if d < m then d else d-m) else 0)

theorem step_time : IsPolyTime step := by
  have state := isPolyTime_fst (α := State) (β := Bool)
  have m := isPolyTime_comp' isPolyTime_fst state
  have r := isPolyTime_comp' isPolyTime_snd state
  have d := isPolyTime_comp' digit_time (isPolyTime_pair r isPolyTime_snd)
  have below := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair d m)
  have valid := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair r m)
  have difference := isPolyTime_comp' isPolyTime_sub (isPolyTime_pair d m)
  have timed := isPolyTime_pair m (isPolyTime_ite valid (isPolyTime_ite below d difference) (isPolyTime_const 0))
  convert timed using 1
  funext p
  by_cases fits : p.1.2 < p.1.1 <;> simp [step,fits]

private theorem digit_lt_twice {m r : ℕ} (b : Bool) (valid : r < m) : digit r b < 2*m := by
  cases b <;> simp [digit,bitValue] <;> omega

theorem step_bounded (p : State × Bool) : (step p).2 ≤ p.1.1 := by
  by_cases valid : p.1.2 < p.1.1
  · have size := digit_lt_twice p.2 valid
    by_cases small : digit p.1.2 p.2 < p.1.1 <;> simp [step,valid,small] <;> omega
  · simp [step,valid]

private def read (s : State) (bits : List Bool) : State := bits.foldl (fun s b => step (s,b)) s

private theorem read_bounded (s : State) (bits : List Bool) :
    (read s bits).1 = s.1 ∧ (read s bits).2 ≤ max s.1 s.2 := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,le_max_right _ _⟩
  | cons b tail ih =>
    change (read (step (s,b)) tail).1 = s.1 ∧ (read (step (s,b)) tail).2 ≤ max s.1 s.2
    obtain ⟨fst,snd⟩ := ih (step (s,b))
    exact ⟨fst,snd.trans (max_le (le_max_left _ _) ((step_bounded (s,b)).trans (le_max_left _ _)))⟩

theorem length_mono {a b : ℕ} (ordered : a ≤ b) :
    (bitEncode a).length ≤ (bitEncode b).length := by
  by_cases positive : 0 < a
  · rw [R4NatBitLength.bitLength_positive _ positive,
        R4NatBitLength.bitLength_positive _ (positive.trans_le ordered)]
    exact Nat.succ_le_succ (Nat.log_mono_right ordered)
  · have zero : a = 0 := by omega
    subst a
    exact Nat.zero_le _

private theorem read_time : IsPolyTime (fun p : State × List Bool => read p.1 p.2) := by
  apply foldl_bound_from_prefix step step_time false (2*Polynomial.X)
  intro p i
  let out := read p.1 (p.2.take i)
  obtain ⟨fst,snd⟩ := read_bounded p.1 (p.2.take i)
  have size : (bitEncode out.2).length ≤ (bitEncode (max p.1.1 p.1.2)).length := length_mono snd
  have maxSize : (bitEncode (max p.1.1 p.1.2)).length ≤
      (bitEncode p.1.1).length+(bitEncode p.1.2).length := by
    rcases le_total p.1.1 p.1.2 with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  change (delimit (bitEncode out.1) ++ bitEncode out.2).length ≤
    2*(delimit (delimit (bitEncode p.1.1) ++ bitEncode p.1.2) ++ bitEncode p.2).length
  rw [fst]
  simp only [List.length_append,length_delimit]
  omega

private theorem step_correct (m r : ℕ) (b : Bool) (positive : 0 < m) :
    step ((m,r%m),b) = (m,digit r b%m) := by
  have valid := Nat.mod_lt r positive
  have small := digit_lt_twice b valid
  have congruence : digit (r%m) b%m = digit r b%m := by
    unfold digit
    rw [Nat.add_mod (2*(r%m)),Nat.add_mod (2*r),Nat.mul_mod_mod]
  change (m,if r%m < m then (if digit (r%m) b < m then digit (r%m) b else digit (r%m) b-m) else 0) = _
  rw [if_pos valid,← congruence]
  congr 1
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have le : m ≤ digit (r%m) b := by omega
    have sub : digit (r%m) b-m < m := by omega
    exact ((Nat.mod_eq_sub_mod le).trans (Nat.mod_eq_of_lt sub)).symm

private theorem read_correct (m r : ℕ) (bits : List Bool) (positive : 0 < m) :
    read (m,r%m) bits = (m,(bits.foldl digit r)%m) := by
  induction bits generalizing r with
  | nil => rfl
  | cons b tail ih =>
    change read (step ((m,r%m),b)) tail = (m,(tail.foldl digit (digit r b))%m)
    rw [step_correct m r b positive,ih]

def remainder (p : ℕ × ℕ) : ℕ :=
  if p.2 = 0 then p.1 else (read (p.2,0) (bitEncode p.1).reverse).2

theorem remainder_correct (p : ℕ × ℕ) : remainder p = p.1%p.2 := by
  unfold remainder
  split
  · simp_all
  · have positive : 0 < p.2 := Nat.pos_of_ne_zero (by assumption)
    have run := congrArg Prod.snd (read_correct p.2 0 (bitEncode p.1).reverse positive)
    rw [Nat.zero_mod] at run
    rw [run]
    have step_eq : digit = (fun j b => 2*j + cond b 1 0) := by
      funext j b
      cases b <;> rfl
    rw [step_eq]
    change StreamingAddresses.index (bitEncode p.1).reverse % p.2 = _
    rw [R4NatBinaryBridge.index_reverse,R4NatBinaryBridge.read_nat]

theorem isPolyTime_mod : IsPolyTime (fun p : ℕ × ℕ => p.1%p.2) := by
  have n := isPolyTime_fst (α := ℕ) (β := ℕ)
  have m := isPolyTime_snd (α := ℕ) (β := ℕ)
  have raw := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ) n
  have digits := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse raw
  have run := isPolyTime_comp' read_time
    (isPolyTime_pair (isPolyTime_pair m (isPolyTime_const 0)) digits)
  have nonzero := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) m)
  have result := isPolyTime_ite nonzero (isPolyTime_comp' isPolyTime_snd run) n
  convert result using 1
  funext p
  rw [← remainder_correct p]
  by_cases zero : p.2 = 0 <;> simp [remainder,zero,Nat.pos_of_ne_zero]

end OMA.R4ModularRemainderTime



/-! Repeated squaring evaluates modular powers in binary polynomial time. -/
namespace OMA.R4ModularPowerTime

open ComplexityTheory BitstringEncoding PolyTimeLib R1TypedLists
open R4ModularRemainderTime (isPolyTime_mod length_mono)
open R4NatBinaryBridge (multiplication_time)
open R4BinaryMultiplyTime (bitValue)

abbrev State := ℕ × ℕ × ℕ

private def step (p : State × Bool) : State :=
  let m := p.1.1
  let a := p.1.2.1
  let r := p.1.2.2
  let squared := r*r%m
  (m,a,if p.2 then squared*a%m else squared)

private theorem step_time : IsPolyTime step := by
  have state := isPolyTime_fst (α := State) (β := Bool)
  have m := isPolyTime_comp' isPolyTime_fst state
  have ar := isPolyTime_comp' isPolyTime_snd state
  have a := isPolyTime_comp' isPolyTime_fst ar
  have r := isPolyTime_comp' isPolyTime_snd ar
  have square := isPolyTime_comp' multiplication_time (isPolyTime_pair r r)
  have squared := isPolyTime_comp' isPolyTime_mod (isPolyTime_pair square m)
  have times := isPolyTime_comp' multiplication_time (isPolyTime_pair squared a)
  have reduced := isPolyTime_comp' isPolyTime_mod (isPolyTime_pair times m)
  have out := isPolyTime_ite isPolyTime_snd reduced squared
  exact isPolyTime_pair m (isPolyTime_pair a out)

private def run (s : State) (bits : List Bool) : State := bits.foldl (fun s b => step (s,b)) s

private theorem run_bounded (s : State) (bits : List Bool) (positive : 0 < s.1) :
    (run s bits).1 = s.1 ∧ (run s bits).2.1 = s.2.1 ∧ (run s bits).2.2 ≤ max s.1 s.2.2 := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,rfl,le_max_right _ _⟩
  | cons b tail ih =>
    change (run (step (s,b)) tail).1 = s.1 ∧ (run (step (s,b)) tail).2.1 = s.2.1 ∧ _
    obtain ⟨m,a,r⟩ := ih (step (s,b)) positive
    have small : (step (s,b)).2.2 ≤ s.1 := by
      cases b <;> simp [step,Nat.mod_lt _ positive |>.le]
    exact ⟨m,a,r.trans (max_le (le_max_left _ _) (small.trans (le_max_left _ _)))⟩

private def initialState (p : ℕ × ℕ × ℕ) : State := (max 1 p.2.2,p.1,1%max 1 p.2.2)

private theorem initialState_time : IsPolyTime initialState := by
  have bc := isPolyTime_snd (α := ℕ) (β := ℕ × ℕ)
  have c := isPolyTime_comp' isPolyTime_snd bc
  have one := isPolyTime_const (α := ℕ × ℕ × ℕ) (1:ℕ)
  have small := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair c one)
  have m : IsPolyTime (fun p : ℕ × ℕ × ℕ => max 1 p.2.2) := by
    have choose := isPolyTime_ite small one c
    convert choose using 1
    funext p
    by_cases le : p.2.2 < 1
    · simp [le,max_eq_left le.le]
    · simp [le,max_eq_right (Nat.le_of_not_gt le)]
  have operands := isPolyTime_pair one m
  have residue := isPolyTime_comp' isPolyTime_mod operands
  exact isPolyTime_pair m (isPolyTime_pair isPolyTime_fst residue)

private def guardedStep (p : State × Bool) : State := if p.1.1 = 0 then p.1 else step p

private theorem guarded_time : IsPolyTime guardedStep := by
  have state := isPolyTime_fst (α := State) (β := Bool)
  have m := isPolyTime_comp' isPolyTime_fst state
  have positive := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) m)
  have timed := isPolyTime_ite positive step_time state
  convert timed using 1
  funext p
  by_cases zero : p.1.1 = 0 <;> simp [guardedStep,zero,Nat.pos_of_ne_zero]

private def guardedRun (s : State) (bits : List Bool) : State :=
  bits.foldl (fun s b => guardedStep (s,b)) s

private theorem guardedRun_eq (s : State) (bits : List Bool) :
    guardedRun s bits = if s.1 = 0 then s else run s bits := by
  induction bits generalizing s with
  | nil => simp [guardedRun,run]
  | cons b tail ih =>
    change guardedRun (guardedStep (s,b)) tail = if s.1 = 0 then s else run (step (s,b)) tail
    by_cases zero : s.1 = 0 <;> rw [ih] <;> simp [guardedStep,step,zero]

private theorem guardedRun_time : IsPolyTime (fun p : State × List Bool => guardedRun p.1 p.2) := by
  apply foldl_bound_from_prefix guardedStep guarded_time false (2*Polynomial.X)
  intro p i
  let out := guardedRun p.1 (p.2.take i)
  have bound : out.1 = p.1.1 ∧ out.2.1 = p.1.2.1 ∧ out.2.2 ≤ max p.1.1 p.1.2.2 := by
    dsimp only [out]
    rw [guardedRun_eq]
    split
    · exact ⟨rfl,rfl,le_max_right _ _⟩
    · exact run_bounded _ _ (Nat.pos_of_ne_zero (by assumption))
  have size := length_mono bound.2.2
  have maxSize : (bitEncode (max p.1.1 p.1.2.2)).length ≤
      (bitEncode p.1.1).length+(bitEncode p.1.2.2).length := by
    rcases le_total p.1.1 p.1.2.2 with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  change (delimit (bitEncode out.1) ++ (delimit (bitEncode out.2.1) ++ bitEncode out.2.2)).length ≤
    2*(delimit (delimit (bitEncode p.1.1) ++ (delimit (bitEncode p.1.2.1) ++ bitEncode p.1.2.2)) ++
      bitEncode p.2).length
  rw [bound.1,bound.2.1]
  simp only [List.length_append,length_delimit]
  omega

private def addDigit (e : ℕ) (b : Bool) : ℕ := 2*e+bitValue b

private theorem step_correct (m a e : ℕ) (b : Bool) :
    step ((m,a,a^e%m),b) = (m,a,a^(addDigit e b)%m) := by
  have sq : (a^e%m)*(a^e%m)%m = a^(2*e)%m := by
    rw [← Nat.mul_mod,Nat.mul_comm 2 e,pow_mul,pow_two]
  change (m,a,if b then ((a^e%m)*(a^e%m)%m)*a%m else (a^e%m)*(a^e%m)%m) = _
  rw [sq]
  cases b <;> simp [addDigit,bitValue,pow_succ,Nat.mod_mul_mod]

private theorem run_correct (m a e : ℕ) (bits : List Bool) :
    run (m,a,a^e%m) bits = (m,a,a^(bits.foldl addDigit e)%m) := by
  induction bits generalizing e with
  | nil => rfl
  | cons b tail ih =>
    change run (step ((m,a,a^e%m),b)) tail = (m,a,a^(tail.foldl addDigit (addDigit e b))%m)
    rw [step_correct,ih]

def modularPower (p : ℕ × ℕ × ℕ) : ℕ :=
  (guardedRun (initialState p) (bitEncode p.2.1).reverse).2.2

theorem modularPower_correct (p : ℕ × ℕ × ℕ) : modularPower p = p.1^p.2.1%max 1 p.2.2 := by
  let m := max 1 p.2.2
  have positive : 0 < m := (by decide : 0 < 1).trans_le (le_max_left _ _)
  unfold modularPower
  rw [guardedRun_eq]
  change (if m = 0 then (m,p.1,1%m) else run (m,p.1,1%m) (bitEncode p.2.1).reverse).2.2 = _
  rw [if_neg positive.ne']
  have one : 1%m = p.1^0%m := by rw [pow_zero]
  rw [one,run_correct]
  have step_eq : addDigit = (fun j b => 2*j+cond b 1 0) := by
    funext j b
    cases b <;> rfl
  rw [step_eq]
  change p.1^StreamingAddresses.index (bitEncode p.2.1).reverse%m = _
  rw [R4NatBinaryBridge.index_reverse,R4NatBinaryBridge.read_nat]

theorem modularPower_time : IsPolyTime modularPower := by
  have tail := isPolyTime_snd (α := ℕ) (β := ℕ × ℕ)
  have exponent := isPolyTime_comp' isPolyTime_fst tail
  have raw := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ) exponent
  have digits := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse raw
  have out := isPolyTime_comp' guardedRun_time (isPolyTime_pair initialState_time digits)
  have pair := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := ℕ × ℕ)) out
  have result := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := ℕ)) pair
  exact result

end OMA.R4ModularPowerTime



/-! Record quotient digits while running the binary remainder scan. -/
namespace OMA.R4BinaryQuotient

open BitstringEncoding
open R4BinaryMultiplyTime (bitValue)
open R4ModularRemainderTime
open ComplexityTheory PolyTimeLib R1TypedLists
open R4NatBinaryBridge (addition_time multiplication_time)

abbrev State := R4ModularRemainderTime.State × ℕ

def step (p : State × Bool) : State :=
  let m := p.1.1.1
  let r := p.1.1.2
  let q := p.1.2
  let d := 2*r + bitValue p.2
  (R4ModularRemainderTime.step (p.1.1, p.2), 2*q + if d < m then 0 else 1)

def digit (x : ℕ) (b : Bool) : ℕ := 2*x + bitValue b

private theorem twice_time : IsPolyTime (fun n : ℕ => 2*n) := by
  have timed := isPolyTime_comp' multiplication_time
    (isPolyTime_pair (isPolyTime_const (2 : ℕ)) (isPolyTime_id (α := ℕ)))
  exact timed

private theorem bit_time : IsPolyTime bitValue := by
  have timed := isPolyTime_ite (isPolyTime_id (α := Bool)) (isPolyTime_const (1:ℕ)) (isPolyTime_const 0)
  convert timed using 1
  funext b
  cases b <;> rfl

theorem step_time : IsPolyTime step := by
  have state := isPolyTime_fst (α := State) (β := Bool)
  have rem := isPolyTime_comp' isPolyTime_fst state
  have m := isPolyTime_comp' isPolyTime_fst rem
  have r := isPolyTime_comp' isPolyTime_snd rem
  have q := isPolyTime_comp' isPolyTime_snd state
  have bit := isPolyTime_comp' bit_time (isPolyTime_snd (α := State) (β := Bool))
  have d := isPolyTime_comp' addition_time (isPolyTime_pair (isPolyTime_comp' twice_time r) bit)
  have below := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair d m)
  have emitted := isPolyTime_ite below (isPolyTime_const (0:ℕ)) (isPolyTime_const 1)
  have timed := isPolyTime_pair
    (isPolyTime_comp' R4ModularRemainderTime.step_time (isPolyTime_pair rem isPolyTime_snd))
    (isPolyTime_comp' addition_time (isPolyTime_pair (isPolyTime_comp' twice_time q) emitted))
  convert timed using 1
  funext p
  by_cases small : 2*p.1.1.2 + bitValue p.2 < p.1.1.1 <;> simp [step, small]

theorem step_correct (m x : ℕ) (b : Bool) (positive : 0 < m) :
    step (((m, x%m), x/m), b) = ((m, digit x b%m), digit x b/m) := by
  have valid := Nat.mod_lt x positive
  let d := digit (x%m) b
  have small : d < 2*m := by
    cases b <;> simp [d, digit, bitValue] <;> omega
  have decomp : digit x b = d + (2*(x/m))*m := by
    have equal : x = x%m + (x/m)*m := by
      simpa [Nat.mul_comm] using (Nat.mod_add_div x m).symm
    simp only [digit, d]
    conv_lhs => rw [equal]
    ring
  have bit : d/m = if d < m then 0 else 1 := by
    split
    · exact Nat.div_eq_of_lt (by assumption)
    · apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using small))
      · exact (Nat.le_div_iff_mul_le positive).mpr (by simp; omega)
  change ((m, if x%m < m then (if d < m then d else d-m) else 0),
    2*(x/m) + if d < m then 0 else 1) = _
  rw [if_pos valid, decomp, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ positive, bit]
  congr 1
  · congr 1
    split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · have le : m ≤ d := by omega
      rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega : d-m < m)]
  · omega

def scan (s : State) (bits : List Bool) : State := bits.foldl (fun st b => step (st,b)) s

theorem scan_quotient_bound (s : State) (bits : List Bool) :
    (scan s bits).2 + 1 ≤ (s.2 + 1) * 2^bits.length := by
  induction bits generalizing s with
  | nil => simp [scan]
  | cons b tail ih =>
    change (scan (step (s,b)) tail).2 + 1 ≤ (s.2 + 1) * 2^(tail.length+1)
    have one : (step (s,b)).2 + 1 ≤ 2*(s.2+1) := by
      unfold step
      dsimp only
      split <;> omega
    calc
      _ ≤ ((step (s,b)).2 + 1) * 2^tail.length := ih _
      _ ≤ (2*(s.2+1))*2^tail.length := Nat.mul_le_mul_right _ one
      _ = _ := by rw [pow_succ]; ring

private theorem scan_remainder_bound (s : State) (bits : List Bool) :
    (scan s bits).1.1 = s.1.1 ∧ (scan s bits).1.2 ≤ max s.1.1 s.1.2 := by
  induction bits generalizing s with
  | nil => exact ⟨rfl, le_max_right _ _⟩
  | cons b bs ih =>
    obtain ⟨divisor, remainder⟩ := ih (step (s,b))
    have bound := R4ModularRemainderTime.step_bounded (s.1,b)
    exact ⟨divisor, remainder.trans
      (max_le (le_max_left _ _) (bound.trans (le_max_left _ _)))⟩

private theorem quotient_length_le (s : State) (bits : List Bool) :
    (bitEncode (scan s bits).2).length ≤ (bitEncode s.2).length + bits.length := by
  have before := StreamingAddresses.address_bound (bitEncode s.2).reverse
  rw [R4NatBinaryBridge.index_reverse, R4NatBinaryBridge.read_nat, List.length_reverse] at before
  have bound := (scan_quotient_bound s bits).trans
    (Nat.mul_le_mul_right (2^bits.length) before)
  rw [← pow_add] at bound
  by_cases positive : 0 < (scan s bits).2
  · rw [R4NatBitLength.bitLength_positive _ positive]
    have log : Nat.log 2 (scan s bits).2 < (bitEncode s.2).length + bits.length :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) positive.ne').mpr (by omega)
    omega
  · have zero : (scan s bits).2 = 0 := by omega
    rw [zero]
    exact Nat.zero_le _

theorem scan_time : IsPolyTime (fun p : State × List Bool => scan p.1 p.2) := by
  apply foldl_bound_from_prefix step step_time false (2*Polynomial.X)
  intro p i
  let out := scan p.1 (p.2.take i)
  obtain ⟨divisor, remainder⟩ := scan_remainder_bound p.1 (p.2.take i)
  have remSize := (length_mono remainder).trans
    (show (bitEncode (max p.1.1.1 p.1.1.2)).length ≤
        (bitEncode p.1.1.1).length + (bitEncode p.1.1.2).length by
      rcases le_total p.1.1.1 p.1.1.2 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega)
  have qSize := quotient_length_le p.1 (p.2.take i)
  rw [List.length_take] at qSize
  have prefixSize := min_le_right i p.2.length
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  change (delimit (delimit (bitEncode out.1.1) ++ bitEncode out.1.2) ++ bitEncode out.2).length ≤
    2*(delimit (delimit (delimit (bitEncode p.1.1.1) ++ bitEncode p.1.1.2) ++ bitEncode p.1.2) ++ bitEncode p.2).length
  rw [divisor]
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]
  dsimp only [out]
  omega

theorem scan_correct (m x : ℕ) (bits : List Bool) (positive : 0 < m) :
    scan ((m,x%m),x/m) bits =
      ((m,(bits.foldl digit x)%m),(bits.foldl digit x)/m) := by
  induction bits generalizing x with
  | nil => rfl
  | cons b bits ih =>
    change scan (step (((m,x%m),x/m),b)) bits = _
    rw [step_correct m x b positive, ih]
    rfl

def quotient (p : ℕ × ℕ) : ℕ :=
  if p.2 = 0 then 0 else (scan ((p.2,0),0) (bitEncode p.1).reverse).2

theorem quotient_correct (p : ℕ × ℕ) : quotient p = p.1/p.2 := by
  unfold quotient
  split
  · simp_all
  · have positive : 0 < p.2 := Nat.pos_of_ne_zero (by assumption)
    have run := congrArg Prod.snd (scan_correct p.2 0 (bitEncode p.1).reverse positive)
    rw [Nat.zero_mod, Nat.zero_div] at run
    rw [run]
    have step_eq : digit = (fun j b => 2*j + cond b 1 0) := by
      funext j b
      cases b <;> rfl
    rw [step_eq]
    change StreamingAddresses.index (bitEncode p.1).reverse / p.2 = _
    rw [R4NatBinaryBridge.index_reverse, R4NatBinaryBridge.read_nat]

theorem isPolyTime_div : IsPolyTime (fun p : ℕ × ℕ => p.1/p.2) := by
  have n := isPolyTime_fst (α := ℕ) (β := ℕ)
  have m := isPolyTime_snd (α := ℕ) (β := ℕ)
  have raw := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ) n
  have digits := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse raw
  have init := isPolyTime_pair (isPolyTime_pair m (isPolyTime_const (0:ℕ))) (isPolyTime_const (0:ℕ))
  have run := isPolyTime_comp' scan_time (isPolyTime_pair init digits)
  have nonzero := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) m)
  have result := isPolyTime_ite nonzero (isPolyTime_comp' isPolyTime_snd run) (isPolyTime_const (0:ℕ))
  convert result using 1
  funext p
  rw [← quotient_correct p]
  by_cases zero : p.2 = 0 <;> simp [quotient, zero, Nat.pos_of_ne_zero]


end OMA.R4BinaryQuotient

namespace OMA.R4PartitionQueryTime

open ComplexityTheory BitstringEncoding PolyTimeLib R1TypedLists
open R4NatBinaryBridge (multiplication_time)
private theorem lt_pow_length (a : ℕ) : a < 2^(bitEncode a).length := by
  rcases a.eq_zero_or_pos with rfl | positive
  · decide
  · rw [R4NatBitLength.bitLength_positive _ positive]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem length_mul_le (a b : ℕ) :
    (bitEncode (a*b)).length ≤ (bitEncode a).length+(bitEncode b).length := by
  by_cases zero : a*b = 0
  · rw [zero]
    change 0 ≤ _
    exact Nat.zero_le _
  have product : a*b < 2^((bitEncode a).length+(bitEncode b).length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (lt_pow_length a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (lt_pow_length b) (by positivity))
  rw [R4NatBitLength.bitLength_positive _ (Nat.pos_of_ne_zero zero)]
  exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) zero).mpr product)

private theorem length_fold (xs : List ℕ) (a : ℕ) :
    (bitEncode (xs.foldl (· * ·) a)).length ≤ (bitEncode a).length+(bitEncode xs).length := by
  induction xs generalizing a with
  | nil => simp [code_nil]
  | cons x xs ih =>
    rw [List.foldl_cons]
    have tail := ih (a*x)
    have head := length_mul_le a x
    simp only [code_cons,List.length_append,length_delimit]
    omega

theorem fold_product_time :
    IsPolyTime (fun p : ℕ × List ℕ => p.2.foldl (· * ·) p.1) := by
  apply foldl_bound_from_prefix (fun p : ℕ × ℕ => p.1*p.2) multiplication_time 0 Polynomial.X
  intro p i
  have accumulator := length_fold (p.2.take i) p.1
  have codes := congrArg (fun xs : List ℕ => (bitEncode xs).length) (List.take_append_drop i p.2)
  simp only [code_append,List.length_append] at codes
  rw [Polynomial.eval_X]
  change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
  simp only [List.length_append,length_delimit]
  omega

theorem product_time : IsPolyTime (List.prod : List ℕ → ℕ) := by
  have fold (xs : List ℕ) (a : ℕ) : xs.foldl (· * ·) a = a*xs.prod := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_assoc]
  have timed := isPolyTime_comp' fold_product_time (isPolyTime_pair (isPolyTime_const 1) isPolyTime_id)
  convert timed using 1
  funext xs
  symm
  simpa only [id_eq,Nat.one_mul] using fold xs 1

private theorem fixedPower_time (d : ℕ) : IsPolyTime (fun n : ℕ => n^d) := by
  induction d with
  | zero => simpa only [pow_zero] using (isPolyTime_const (α := ℕ) (1:ℕ))
  | succ d ih =>
    have result := isPolyTime_comp' multiplication_time (isPolyTime_pair ih isPolyTime_id)
    simpa only [pow_succ,id_eq] using result

def unaryPower (p : ℕ × List Bool) : ℕ := (p.2.map (fun _ => p.1)).prod

theorem unaryPower_time : IsPolyTime unaryPower := by
  have element : IsPolyTime (fun p : ℕ × Bool => p.1) := isPolyTime_fst
  have map := R1ListMapWithTime.isPolyTime_mapWith _ element false
  have result := isPolyTime_comp' product_time map
  exact result

theorem unaryPower_value (b : ℕ) (xs : List Bool) : unaryPower (b,xs) = b^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change b * unaryPower (b,xs) = b^(xs.length+1)
    rw [ih,pow_succ,Nat.mul_comm]
end OMA.R4PartitionQueryTime

namespace OMA.R4FixedWidthTime

open ComplexityTheory BitstringEncoding PolyTimeLib
open R4BinaryMultiplyTime (valueLE)

def emit (p : List Bool × ℕ) : List Bool :=
  (((bitEncode p.2) ++ p.1.map (fun _ => false)).take p.1.length).reverse

theorem emit_time : IsPolyTime emit := by
  have token := isPolyTime_fst (α := List Bool) (β := ℕ)
  have width := isPolyTime_comp' StreamingNumbers.time_length token
  have pad := isPolyTime_comp'
    (R1ListMapTime.isPolyTime_map (fun _ : Bool => false) (isPolyTime_const false) false) token
  have raw := isPolyTime_comp' (R1RawEncodingMachine.isPolyTime_encode ℕ)
    (isPolyTime_snd (α := List Bool) (β := ℕ))
  have padded := isPolyTime_comp' (R1TypedLists.isPolyTime_append (α := Bool)) (isPolyTime_pair raw pad)
  have extracted := isPolyTime_comp' (GapListTakeTime.isPolyTime_take false)
    (isPolyTime_pair width padded)
  have result := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_reverse extracted
  exact result

private theorem value_zeros (token : List Bool) : valueLE (token.map (fun _ => false)) = 0 := by
  induction token with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, valueLE, R4BinaryMultiplyTime.bitValue, Bool.false_eq_true,
      if_false, ih, Nat.mul_zero, Nat.add_zero]

theorem emit_length (token : List Bool) (k : ℕ) :
    (emit (token,k)).length = token.length := by
  simp [emit, List.length_take]

theorem emit_index (token : List Bool) (k : ℕ) :
    StreamingAddresses.index (emit (token,k)) = k % 2^token.length := by
  unfold emit
  rw [R4NatBinaryBridge.index_reverse, R4NatSubtractionTime.take_value]
  · rw [R4BinaryMultiplyTime.value_append, R4NatBinaryBridge.read_nat, value_zeros]
    simp
  · simp

end OMA.R4FixedWidthTime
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
namespace OMA.NoiseInputMachine
open BitstringEncoding

abbrev ExactInput := ℕ × List Bool × List Bool × List Bool
abbrev TypedInput := List Bool × List Bool × List Bool × List Bool

def enc (p : ExactInput) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.1.map some ++ [none] ++ p.2.2.2.map some

def unary (p : ExactInput) : TypedInput := (List.replicate p.1 true,p.2)

def emit (stage : Fin 4) (b : Bool) : List Bool :=
  if stage = 3 then [true,b,false] else [true,true,true,b,true,false]

def next (stage : Fin 4) : Fin 4 := if stage = 0 then 1 else if stage = 1 then 2 else 3

def scan : Fin 4 → List (Option Bool) → List Bool
  | _, [] => []
  | stage, some b :: rest => emit stage b ++ scan stage rest
  | stage, none :: rest => false :: scan (next stage) rest

theorem scan_final (xs : List Bool) : scan 3 (xs.map some) = bitEncode xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change true :: b :: false :: scan 3 (xs.map some) = true :: b :: false :: bitEncode xs
    rw [ih]

theorem scan_prefix (q : Fin 4) (hq : q ≠ 3) (xs : List Bool) (rest : List (Option Bool)) :
    scan q (xs.map some ++ none :: rest) = delimit (bitEncode xs) ++ scan (next q) rest := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons, List.cons_append, scan, ih, emit, if_neg hq]
    rfl

theorem scan_enc (p : ExactInput) : scan 0 (enc p) = bitEncode (unary p) := by
  rcases p with ⟨n,x,y,z⟩
  change scan 0 (enc (n,x,y,z)) = delimit (bitEncode (List.replicate n true)) ++
    (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z))
  simp only [enc, List.append_assoc, List.cons_append, List.nil_append]
  rw [← List.map_replicate (f := some) (a := true), scan_prefix 0 (by decide),
    scan_prefix (next 0) (by decide), scan_prefix (next (next 0)) (by decide)]
  exact congrArg (fun t => delimit (bitEncode (List.replicate n true)) ++
    (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ t))) (scan_final z)

theorem scan_length_le (stage : Fin 4) (input : List (Option Bool)) :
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
private abbrev Stage := Fin 4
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

end OMA.NoiseInputMachine

theorem noise_adapter :
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ h : List Bool × List Bool × List Bool × List Bool → Bool,
    ComplexityTheory.IsPolyTime h →
    Nonempty (Turing.TM2ComputableInPolyTime enc (fun b => [b])
      (fun p => h (List.replicate p.1 true,p.2))) := by
  intro enc h hh
  obtain ⟨M⟩ := hh
  exact OMA.PolyTimeLib.tm2_comp OMA.NoiseInputMachine.convert M

open Finset

private theorem noise_bit_sum (x d : ℕ) :
    ∑ j ∈ range d, (x.testBit j).toNat * 2^j = x % 2^d := by
  induction d generalizing x with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [sum_range_succ', pow_succ', Nat.mod_mul]
    have hx : (x.testBit 0).toNat = x % 2 := by
      rw [Nat.testBit_zero]
      have := Nat.mod_lt x (by decide : 0 < 2)
      by_cases h : x % 2 = 1
      · simp [h]
      · simp [show x % 2 = 0 by omega]
    simp only [Nat.testBit_succ, pow_succ, ← mul_assoc, ← sum_mul, ih, hx, pow_zero]
    ring

private theorem noise_read {n d : ℕ} (f : Fin n → Fin d → Bool) (i : Fin n) (j : Fin d) :
    (((List.ofFn fun k => List.ofFn (f k)).flatten)[i.val*d+j.val]?.getD false) = f i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [List.getElem?_append_left, j.isLt]
    · rw [List.getElem?_append_right (by simp [Nat.succ_mul]; omega)]
      simp only [List.length_ofFn, Fin.val_succ, Nat.succ_mul]
      rw [show k.val*d+d+j.val-d = k.val*d+j.val by omega]
      exact ih (fun l => f l.succ) k

private theorem noise_diff (M u v : ℕ) [NeZero M] (hv : v < M) :
    ((u : ZMod M) - v).val = (u+M-v)%M := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega : v ≤ u+M)]
  simp

private theorem noise_cycle (M u v : ℕ) [NeZero M] (hu : u < M) (hv : v < M) :
    (8*((u+M-v)%M) ≤ M ∨ 8*((v+M-u)%M) ≤ M) ↔
      ∃ p q : ℕ, 8*p ≤ M ∧ 8*q ≤ M ∧ (u : ZMod M) + p = (v : ZMod M) + q := by
  rw [← noise_diff M u v hv, ← noise_diff M v u hu]
  constructor
  · rintro (h|h)
    · refine ⟨0, _, by simp, h, ?_⟩
      rw [ZMod.natCast_zmod_val]
      simp
    · refine ⟨_, 0, h, by simp, ?_⟩
      rw [ZMod.natCast_zmod_val]
      simp
  · rintro ⟨p,q,hp,hq,he⟩
    rcases le_total p q with h|h
    · left
      have e : (u : ZMod M) - v = ↑(q-p) := by
        rw [Nat.cast_sub h]
        linear_combination he
      rw [e, ZMod.val_natCast]
      have := Nat.mod_le (q-p) M
      omega
    · right
      have e : (v : ZMod M) - u = ↑(p-q) := by
        rw [Nat.cast_sub h]
        linear_combination -he
      rw [e, ZMod.val_natCast]
      have := Nat.mod_le (p-q) M
      omega

theorem noise_interval (d : ℕ) (mask1 mask2 : List Bool) (b : Fin (2*d) → ZMod (2^d)) :
    let bits := (List.ofFn fun i => List.ofFn fun j : Fin d =>
      (b i).val.testBit j.val).flatten
    let dot := fun mask : List Bool =>
      ∑ i : Fin (2*d), ((mask[i.val]?.getD false).toNat : ZMod (2^d)) * b i
    let score := fun mask : List Bool => ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (bits[i*d+j]?.getD false).toNat * 2^j
    let M := 2^d
    let u := score mask1 % M
    let v := score mask2 % M
    (8*((u+M-v)%M) ≤ M ∨ 8*((v+M-u)%M) ≤ M) ↔
      ∃ p q : ℕ, 8*p ≤ M ∧ 8*q ≤ M ∧ dot mask1 + (p : ZMod (2^d)) = dot mask2 + q := by
  intro bits dot score M u v
  have hs (mask : List Bool) : ((score mask % M : ℕ) : ZMod M) = dot mask := by
    rw [ZMod.natCast_mod]
    unfold score dot
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    have hr : ∑ j ∈ range d, (bits[i.val*d+j]?.getD false).toNat * 2^j = (b i).val := by
      conv_rhs => rw [← Nat.mod_eq_of_lt (ZMod.val_lt (b i)), ← noise_bit_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [noise_read (fun k l => (b k).val.testBit l.val) i (⟨j, mem_range.mp hj⟩ : Fin d)]
    rw [Nat.cast_mul, hr, ZMod.natCast_zmod_val]
  rw [noise_cycle M u v (Nat.mod_lt _ (by unfold M; positivity)) (Nat.mod_lt _ (by unfold M; positivity))]
  unfold u v
  rw [hs, hs]
/-! Polynomial-time evaluation of the masked sum of little-endian rows. -/

namespace OMA.NoiseScore
open ComplexityTheory BitstringEncoding PolyTimeLib R1TypedLists
open R4NatBinaryBridge (addition_time multiplication_time)
open R4BinaryMultiplyTime (valueLE bitValue)

private theorem add_size (a b : ℕ) :
    (bitEncode (a+b)).length ≤ (bitEncode a).length + (bitEncode b).length + 1 := by
  have bound (x : ℕ) : x < 2^(bitEncode x).length := by
    rcases x.eq_zero_or_pos with rfl | positive
    · decide
    rw [R4NatBitLength.bitLength_positive _ positive]
    exact Nat.lt_pow_succ_log_self (by decide) _
  by_cases zero : a+b = 0
  · rw [zero]
    exact Nat.zero_le _
  have total : a+b < 2^((bitEncode a).length + (bitEncode b).length + 1) := by
    rw [pow_succ, Nat.mul_two]
    apply Nat.add_lt_add
    · exact (bound a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (bound b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [R4NatBitLength.bitLength_positive _ (Nat.pos_of_ne_zero zero)]
  exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) zero).mpr total)

private theorem fold_size (xs : List ℕ) (a : ℕ) :
    (bitEncode (xs.foldl (· + ·) a)).length ≤ (bitEncode a).length+(bitEncode xs).length := by
  induction xs generalizing a with
  | nil => simp [code_nil]
  | cons x xs ih =>
    rw [List.foldl_cons]
    have tail := ih (a+x)
    have head := add_size a x
    simp only [code_cons,List.length_append,length_delimit]
    omega

theorem sum_time : IsPolyTime (List.sum : List ℕ → ℕ) := by
  have timed : IsPolyTime (fun p : ℕ × List ℕ => p.2.foldl (· + ·) p.1) := by
    apply foldl_bound_from_prefix (fun p : ℕ × ℕ => p.1+p.2) addition_time 0 Polynomial.X
    intro p i
    have accumulator := fold_size (p.2.take i) p.1
    have codes := congrArg (fun xs : List ℕ => (bitEncode xs).length) (List.take_append_drop i p.2)
    simp only [code_append,List.length_append] at codes
    rw [Polynomial.eval_X]
    change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append,length_delimit]
    omega
  have fold (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a+xs.sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  convert isPolyTime_comp' timed (isPolyTime_pair (isPolyTime_const 0) isPolyTime_id) using 1
  funext xs
  symm
  simpa only [id_eq,Nat.zero_add] using fold xs 0

theorem read_row (d : ℕ) (xs : List Bool) :
    valueLE (xs.take d) =
      ∑ j ∈ Finset.range d, (xs[j]?.getD false).toNat * 2^j := by
  induction d generalizing xs with
  | zero => simp [valueLE]
  | succ d ih =>
    cases xs with
    | nil => simp [valueLE]
    | cons b xs =>
      rw [Finset.sum_range_succ']
      simp only [List.take_succ_cons, valueLE, ih, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one, pow_succ,
        ← mul_assoc, ← Finset.sum_mul]
      have hb : bitValue b = b.toNat := by cases b <;> rfl
      rw [hb, Nat.add_comm, Nat.mul_comm 2]

private abbrev Data := List Bool × List Bool × List Bool

private def row (p : Data × ℕ) : ℕ :=
  (p.1.2.2[p.2]?.getD false).toNat *
    valueLE ((p.1.2.1.drop (p.2*p.1.1.length)).take p.1.1.length)

private theorem row_time : IsPolyTime row := by
  have input := isPolyTime_fst (α := Data) (β := ℕ)
  have i := isPolyTime_snd (α := Data) (β := ℕ)
  have d := isPolyTime_comp' BoundedWitness.time_length (isPolyTime_comp' isPolyTime_fst input)
  have rest := isPolyTime_comp' isPolyTime_snd input
  have a := isPolyTime_comp' isPolyTime_fst rest
  have mask := isPolyTime_comp' isPolyTime_snd rest
  have bit := isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD false) (isPolyTime_pair i mask)
  have toNat : IsPolyTime Bool.toNat := by
    convert isPolyTime_ite (isPolyTime_id (α := Bool)) (isPolyTime_const (1:ℕ))
      (isPolyTime_const 0) using 1
    funext b
    cases b <;> rfl
  have offset := isPolyTime_comp' multiplication_time (isPolyTime_pair i d)
  have tail := isPolyTime_comp' (R1ListLookupTime.isPolyTime_drop false) (isPolyTime_pair offset a)
  have slice := isPolyTime_comp' (GapListTakeTime.isPolyTime_take false) (isPolyTime_pair d tail)
  have result := isPolyTime_comp' multiplication_time (isPolyTime_pair (isPolyTime_comp' toNat bit)
    (isPolyTime_comp' R4SquareRootTime.valueLE_time slice))
  exact result

theorem noise_score : ComplexityTheory.IsPolyTime (fun p : List Bool × List Bool × List Bool =>
    let d := p.1.length
    ∑ i ∈ Finset.range (2*d), (p.2.2[i]?.getD false).toNat *
      ∑ j ∈ Finset.range d, (p.2.1[i*d+j]?.getD false).toNat * 2^j) := by
  have token := isPolyTime_fst (α := List Bool) (β := List Bool × List Bool)
  have twice := isPolyTime_comp' R1TypedLists.isPolyTime_append (isPolyTime_pair token token)
  have indices := isPolyTime_comp' R1ListEnumerate.isPolyTime_range_of_length twice
  have rows := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith row row_time 0)
    (isPolyTime_pair isPolyTime_id indices)
  convert isPolyTime_comp' sum_time rows using 1
  funext p
  simp only [id_eq, List.length_append, ← Nat.two_mul, ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range, row, read_row, List.getElem?_drop]

end OMA.NoiseScore

namespace CollisionEval
open ComplexityTheory OMA OMA.PolyTimeLib StreamingNumbers Finset
open OMA.R1ListLookupTime OMA.GapListTakeTime OMA.R4BinaryQuotient
open OMA.R4PartitionQueryTime OMA.R4ModularRemainderTime OMA.R4NatBinaryBridge
open OMA.R4NatSubtractionTime

abbrev W := List Bool
abbrev Four := W × W × W × W

def score (p : W × W × W) : ℕ :=
  let d := p.1.length
  ∑ i ∈ range (2*d), (p.2.2[i]?.getD false).toNat *
    ∑ j ∈ range d, (p.2.1[i*d+j]?.getD false).toNat * 2^j

def near (p : ℕ × ℕ × ℕ) : Bool :=
  let M := p.1
  let u := p.2.1 % M
  let v := p.2.2 % M
  !(decide (M < 8*((u+M-v)%M)) && decide (M < 8*((v+M-u)%M)))

theorem near_time : IsPolyTime near := by
  have m := isPolyTime_fst (α := ℕ) (β := ℕ × ℕ)
  have p := isPolyTime_snd (α := ℕ) (β := ℕ × ℕ)
  have u := isPolyTime_comp' isPolyTime_mod (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst p) m)
  have v := isPolyTime_comp' isPolyTime_mod (isPolyTime_pair (isPolyTime_comp' isPolyTime_snd p) m)
  have test {a b : ℕ × ℕ × ℕ → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun z => decide (z.1 < 8*((a z + z.1 - b z) % z.1))) := by
    have sum := isPolyTime_comp' addition_time (isPolyTime_pair ha m)
    have sub := isPolyTime_comp' isPolyTime_sub (isPolyTime_pair sum hb)
    have rest := isPolyTime_comp' isPolyTime_mod (isPolyTime_pair sub m)
    have mul := isPolyTime_comp' multiplication_time (isPolyTime_pair (isPolyTime_const 8) rest)
    exact isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair m mul)
  have result := isPolyTime_comp' time_not
    (isPolyTime_comp' time_and (isPolyTime_pair (test u v) (test v u)))
  exact result

def evaluate (g : W × W × W → W) (p : Four) : Bool :=
  let n := p.2.1.length
  let d := n.sqrt / 2
  let token := p.2.1.take d
  let M := unaryPower (2, token)
  let w := g (p.1,p.2.1,p.2.2.1)
  let u := w.take (2*d)
  let v := (w.drop n).take (2*d)
  let a := p.2.1.drop (2*d)
  let b := p.2.2.2
  ((decide (w.length = 2*n) && !decide (u = v)) &&
    decide (score (token,a,u) % M = score (token,a,v) % M)) &&
    near (M,score (token,b,u),score (token,b,v))

theorem evaluate_time (hs : IsPolyTime score) (g : W × W × W → W) (hg : IsPolyTime g) :
    IsPolyTime (evaluate g) := by
  have rest := isPolyTime_snd (α := W) (β := W × W × W)
  have x := isPolyTime_comp' isPolyTime_fst rest
  have rb := isPolyTime_comp' isPolyTime_snd rest
  have r := isPolyTime_comp' isPolyTime_fst rb
  have b := isPolyTime_comp' isPolyTime_snd rb
  have w := isPolyTime_comp' hg (isPolyTime_pair isPolyTime_fst (isPolyTime_pair x r))
  have n := isPolyTime_comp' time_length x
  have d := isPolyTime_comp' isPolyTime_div
    (isPolyTime_pair (isPolyTime_comp' R4SquareRootTime.isPolyTime_sqrt n) (isPolyTime_const 2))
  have token := isPolyTime_comp' (isPolyTime_take false) (isPolyTime_pair d x)
  have m := isPolyTime_comp' unaryPower_time (isPolyTime_pair (isPolyTime_const 2) token)
  have k := isPolyTime_comp' isPolyTime_natDouble d
  have a := isPolyTime_comp' (isPolyTime_drop false) (isPolyTime_pair k x)
  have u := isPolyTime_comp' (isPolyTime_take false) (isPolyTime_pair k w)
  have back := isPolyTime_comp' (isPolyTime_drop false) (isPolyTime_pair n w)
  have v := isPolyTime_comp' (isPolyTime_take false) (isPolyTime_pair k back)
  have len := isPolyTime_comp' time_nat_eq
    (isPolyTime_pair (isPolyTime_comp' time_length w) (isPolyTime_comp' isPolyTime_natDouble n))
  have diff := isPolyTime_comp' time_not
    (isPolyTime_comp' R1GraphBitEquality.equality_time (isPolyTime_pair u v))
  have au := isPolyTime_comp' hs (isPolyTime_pair token (isPolyTime_pair a u))
  have av := isPolyTime_comp' hs (isPolyTime_pair token (isPolyTime_pair a v))
  have bu := isPolyTime_comp' hs (isPolyTime_pair token (isPolyTime_pair b u))
  have bv := isPolyTime_comp' hs (isPolyTime_pair token (isPolyTime_pair b v))
  have same := isPolyTime_comp' time_nat_eq (isPolyTime_pair
    (isPolyTime_comp' isPolyTime_mod (isPolyTime_pair au m))
    (isPolyTime_comp' isPolyTime_mod (isPolyTime_pair av m)))
  have last := isPolyTime_comp' near_time (isPolyTime_pair m (isPolyTime_pair bu bv))
  have both := isPolyTime_comp' time_and (isPolyTime_pair len diff)
  have valid := isPolyTime_comp' time_and (isPolyTime_pair both same)
  have result := isPolyTime_comp' time_and (isPolyTime_pair valid last)
  exact result

end CollisionEval

open CollisionEval in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2.H2 := by
  intro f hf
  let g := fun p : W × W × W => f (p.1.length,p.2)
  have hg : ComplexityTheory.IsPolyTime g := OMA.R4TypedAttackMachine.Decoder.typed_attack f hf
  have time := evaluate_time OMA.NoiseScore.noise_score g hg
  refine ⟨fun p => evaluate g (List.replicate p.1 true,p.2), noise_adapter _ time, ?_⟩
  intro n x r hx d a w u v score b bits dot
  have le : n.sqrt / 2 ≤ n := (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have token : (x.take (n.sqrt / 2)).length = n.sqrt / 2 := by
    rw [List.length_take,hx,min_eq_left le]
  have eq := noise_interval d u v b
  dsimp only at eq
  have logic (a b : ℕ) (M : ℕ) :
      (!(decide (M < a) && decide (M < b))) = true ↔ a ≤ M ∨ b ≤ M := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  simp only [evaluate, g, List.length_replicate, hx, OMA.R4PartitionQueryTime.unaryPower_value,
    CollisionEval.score, token, near, logic, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact and_congr and_assoc eq

