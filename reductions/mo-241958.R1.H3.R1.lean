-- Credit: @Qwert-ly
import OMAReductions.R_mo_241958_R1
import Mathlib

namespace OMA.R_mo_241958_R1_H3_R1

open OMA.S_mo_241958

def H1 : Prop :=
  ∀ B : ℕ, InP {w | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ls : List ℕ),
    w = encodeGraph n G ls ∧ normalized ls ∧ ls.sum = n ∧
    admissible G ∧ boundedExceptional B ls ∧
    ∃ bs, ChosenCycles G (ls.filter (fun k => k ≠ 3)) bs ∧
      LocalTest G (remaining bs)}

def H2 : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ∃ d : Word → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) d) ∧
      ∀ x y : Word, d (pairWords x y) = true ↔
        ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (ps : List (List (Fin n))),
          3 < k ∧ n = 3 * t + k ∧ admissible G ∧
          x = encodeGraph n G (List.replicate t 3 ++ [k]) ∧
          y = encodeType (ps.flatten.map Fin.val) ∧
          ps.map List.length = List.replicate t 3 ++ [k] ∧
          ps.flatten.Nodup ∧ ps.flatten.toFinset = Finset.univ ∧
          ∀ p ∈ ps, ∀ e ∈ p.zip (p.rotate 1), G.Adj e.1 e.2

def H3 : Prop :=
  ∀ m : ℕ, ∀ A : Set Word, InNP A →
    polyManyOne A {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      m ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G [] ∧
      CycleOn G n Finset.univ}

def H4 : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ f : Word → Word,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ x : Word,
      let D := Fin t × Fin 3
      let ok := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
        3 * t ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G []
      ((¬ ∃ n G, ok n G) → f x = []) ∧
      ∀ n G, ok n G →
        let V := (Fin n × Fin 5) ⊕ D
        let N := 5 * n + 3 * t
        ∃ (a : Fin n → Fin 3 → Fin n) (s : D ↪ Fin n)
          (C : SimpleGraph V) (J : SimpleGraph (Fin (N + 3 * t)))
          (r : (V ⊕ D) ≃ Fin (N + 3 * t)),
          (∀ i, Function.Injective (a i) ∧ ∀ j, G.Adj i j ↔ ∃ b, a i b = j) ∧
          (∀ i u j v, C.Adj (.inl (i,u)) (.inl (j,v)) ↔
            (i = j ∧ ((u < 3 ∧ 3 ≤ v) ∨ (v < 3 ∧ 3 ≤ u)) ∧
              ¬ ((∃ p, s p = i) ∧ ((u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)))) ∨
            (∃ b c : Fin 3, u.val = b.val ∧ v.val = c.val ∧
              a i b = j ∧ a j c = i)) ∧
          (∀ i u p, C.Adj (.inl (i,u)) (.inr p) ↔
            s p = i ∧ (u = 0 ∨ u = 3)) ∧
          (∀ p q, ¬ C.Adj (.inr p) (.inr q)) ∧
          (∀ z w, J.Adj (r z) (r w) ↔
            edge C (⟨Sum.inr, by intro p q h; exact Sum.inr.inj h⟩ : D ↪ V) z w) ∧
          f x = encodeGraph (N + 3 * t) J (List.replicate t 3 ++ [N])

section Helpers

section Machines
open Computability Turing StateTransition BigOperators

private instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
private instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
private instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
private instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

private theorem tm2CompPoly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Bool := ea x
    let Y : List Bool := eb (f x)
    let Z : List Bool := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private theorem tm2_word_comp {f g : Word → Word}
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hg : Nonempty (TM2ComputableInPolyTime id id g)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => g (f x))) :=
  tm2CompPoly hf hg

private theorem polyManyOne_trans {A B C : Set Word}
    (h : polyManyOne A B) (k : polyManyOne B C) : polyManyOne A C := by
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨g,hg,hy⟩ := k
  exact ⟨_, tm2_word_comp hf hg, fun x => (hx x).trans (hy (f x))⟩

end Machines

section Cycles

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def links (G : SimpleGraph V) (p : List V) (v : V) :=
  ∀ e ∈ p.zip (p.tail ++ [v]), G.Adj e.1 e.2

private lemma walkLinks {u v : V} (w : G.Walk u v) :
    ∃ p : List V, w.support = p ++ [v] ∧ links G p v := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [links]⟩
  | @cons x y z h w ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨x :: p, by simp [hp], ?_⟩
    have hy := w.support_eq_cons
    rw [hp] at hy
    cases p with
    | nil =>
      simp at hy
      subst y
      simpa [links] using h
    | cons a l =>
      have ha : a = y := (List.cons.inj hy).1
      subst a
      simpa [links] using And.intro h he

private lemma linksWalk (x v : V) (l : List V) (h : links G (x :: l) v) :
    ∃ w : G.Walk x v, w.support = (x :: l) ++ [v] := by
  induction l generalizing x with
  | nil =>
    have he : G.Adj x v := by simpa [links] using h
    exact ⟨.cons he .nil, rfl⟩
  | cons y l ih =>
    have he : G.Adj x y ∧ links G (y :: l) v := by simpa [links] using h
    obtain ⟨w,hw⟩ := ih y he.2
    exact ⟨.cons he.1 w, by simp [hw]⟩

private def ringEdges (G : SimpleGraph V) (p : List V) :=
  ∀ e ∈ p.zip (p.rotate 1), G.Adj e.1 e.2

private lemma cycleList {k : ℕ} {s : Finset V} :
    CycleOn G k s ↔ ∃ p : List V, p.length = k ∧ p.toFinset = s ∧
      3 ≤ p.length ∧ p.Nodup ∧ ringEdges G p := by
  constructor
  · rintro ⟨x,w,hw,rfl,rfl⟩
    obtain ⟨p,hp,he⟩ := walkLinks w
    have hl := w.length_support
    rw [hp,List.length_append,List.length_singleton] at hl
    have len := Nat.add_right_cancel hl
    have h3 := hw.three_le_length
    cases p with
    | nil => simp at len; omega
    | cons a l =>
      have h := w.support_eq_cons
      rw [hp] at h
      have ha : a = x := (List.cons.inj h).1
      subst a
      refine ⟨x :: l,len,?_,len.symm ▸ h3,?_,by simpa [ringEdges,links] using he⟩
      · rw [hp]
        ext b
        simp [or_comm, or_left_comm, or_assoc]
      · have hn := hw.support_nodup
        rw [hp] at hn
        exact List.nodup_rotate (n := 1) |>.mp (by simpa using hn)
  · rintro ⟨p,rfl,rfl,h3,hn,he⟩
    cases p with
    | nil => simp at h3
    | cons x l =>
      obtain ⟨w,hw⟩ := linksWalk x x l (G := G) (by simpa [ringEdges,links] using he)
      have hl := w.length_support
      rw [hw,List.length_append,List.length_singleton] at hl
      have len := Nat.add_right_cancel hl
      refine ⟨x,w,SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨?_,len ▸ h3⟩,len.symm,?_⟩
      · have hne : ¬ w.Nil := by
          intro h
          have hz := h.length_eq_zero
          omega
        rw [SimpleGraph.Walk.isPath_def,w.support_tail_of_not_nil hne,hw]
        simpa using (List.nodup_rotate (n := 1)).mpr hn
      · rw [hw]
        ext b
        simp [or_comm, or_left_comm, or_assoc]

private lemma cycleCard {k : ℕ} {s : Finset V} (h : CycleOn G k s) : s.card = k := by
  obtain ⟨p,rfl,rfl,_,hn,_⟩ := cycleList.mp h
  exact List.toFinset_card_of_nodup hn

private lemma cycleThree {s : Finset V} : CycleOn G 3 s ↔ Triangle G s := by
  constructor
  · intro h
    refine ⟨cycleCard h,?_⟩
    obtain ⟨p,hp,rfl,_,_,he⟩ := cycleList.mp h
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hp
    have e : G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by simpa [ringEdges] using he
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) hne <;>
      first | exact (hne rfl).elim | exact e.1 | exact e.1.symm | exact e.2.1 |
        exact e.2.1.symm | exact e.2.2 | exact e.2.2.symm
  · rintro ⟨hc,he⟩
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
    apply cycleList.mpr
    refine ⟨[a,b,c],rfl,by simp,by simp,by simp [hab,hac,hbc],?_⟩
    have e : G.Adj a b ∧ G.Adj b c ∧ G.Adj c a :=
      ⟨he a (by simp) b (by simp) hab,he b (by simp) c (by simp) hbc,
        he c (by simp) a (by simp) hac.symm⟩
    simpa [ringEdges] using e

end Cycles

section Partitions

variable {n : ℕ} {G : SimpleGraph (Fin n)} {ls : List ℕ}
  {bs : List (Finset (Fin n))} {s : Finset (Fin n)}

private lemma memRest {x : Fin n} :
    x ∈ remaining bs ↔ ∀ b ∈ bs, x ∉ b := by
  induction bs with
  | nil => simp [remaining]
  | cons b bs ih =>
    have e : x ∈ remaining (b :: bs) ↔ x ∉ b ∧ x ∈ remaining bs := by
      simp [remaining]
    rw [e,ih,List.forall_mem_cons]

private lemma chosenCons {k : ℕ} :
    ChosenCycles G (k :: ls) (s :: bs) ↔
      CycleOn G k s ∧ ChosenCycles G ls bs ∧ s ⊆ remaining bs := by
  have hd : (∀ b ∈ bs, Disjoint s b) ↔ s ⊆ remaining bs := by
    constructor
    · intro h x hx
      exact memRest.mpr fun b hb => Finset.disjoint_left.mp (h b hb) hx
    · intro h b hb
      exact Finset.disjoint_left.mpr fun x hx => memRest.mp (h hx) b hb
  simp only [ChosenCycles,List.forall₂_cons_left_iff,List.cons.injEq,
    List.pairwise_cons,hd]
  constructor
  · rintro ⟨⟨b,l,h,k,hb,hl⟩,hs,hp⟩
    subst b l
    exact ⟨h,⟨k,hp⟩,hs⟩
  · rintro ⟨h,⟨k,hp⟩,hs⟩
    exact ⟨⟨_,_,h,k,rfl,rfl⟩,hs,hp⟩

private lemma remainingCons : remaining (s :: bs) = remaining bs \ s := by
  ext x
  simp [memRest,and_comm]

private lemma restCard (h : ChosenCycles G ls bs) : (remaining bs).card + ls.sum = n := by
  induction ls generalizing bs with
  | nil =>
    have h' := h.1
    cases h'
    simp [remaining]
  | cons k ls ih =>
    obtain ⟨b,l,_,_,rfl⟩ := List.forall₂_cons_left_iff.mp h.1
    obtain ⟨hc,hb,hs⟩ := chosenCons.mp h
    have h₁ := ih hb
    have h₂ := Finset.card_le_card hs
    rw [remainingCons,Finset.card_sdiff_of_subset hs,List.sum_cons]
    have := cycleCard hc
    omega

private lemma addCover {b : Finset (Fin n)} (ht : Triangle G b)
    (hs : b ⊆ s) (h : TriangleCover G (s \ b)) : TriangleCover G s := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x => if x ∈ b then b else f x,?_⟩
  intro x hx
  dsimp only
  by_cases hxb : x ∈ b
  · rw [if_pos hxb]
    exact ⟨ht,hxb,hs,fun u hu => if_pos hu⟩
  · rw [if_neg hxb]
    obtain ⟨ha,hb,hc,hd⟩ := hf x (Finset.mem_sdiff.mpr ⟨hx,hxb⟩)
    refine ⟨ha,hb,fun u hu => (Finset.mem_sdiff.mp (hc hu)).1,?_⟩
    intro u hu
    rw [if_neg (Finset.mem_sdiff.mp (hc hu)).2,hd u hu]

private lemma removeCover (h : TriangleCover G s) (hp : 0 < s.card) :
    ∃ b, Triangle G b ∧ b ⊆ s ∧ TriangleCover G (s \ b) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨ht,_,hs,ha⟩ := hf x hx
  refine ⟨f x,ht,hs,f,?_⟩
  intro y hy
  obtain ⟨hys,hyx⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨ht',hm,hs',ha'⟩ := hf y hys
  refine ⟨ht',hm,?_,ha'⟩
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨hs' hz,fun hzx => hyx ?_⟩
  rw [← ha z hzx,ha' z hz]
  exact hm

private lemma stripTriangles (q : ℕ) (h : ChosenCycles G (List.replicate q 3 ++ ls) bs) :
    ∃ cs, ChosenCycles G ls cs ∧ remaining bs ⊆ remaining cs ∧
      TriangleCover G (remaining cs \ remaining bs) := by
  induction q generalizing bs with
  | zero =>
    refine ⟨bs,by simpa using h,Finset.Subset.refl _,fun _ => ∅,?_⟩
    simp
  | succ q ih =>
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨b,l,_,_,rfl⟩ := List.forall₂_cons_left_iff.mp h.1
    obtain ⟨hc,hl,hs⟩ := chosenCons.mp h
    obtain ⟨cs,hcs,hle,ht⟩ := ih hl
    rw [remainingCons]
    refine ⟨cs,hcs,fun x hx => hle (Finset.mem_sdiff.mp hx).1,
      addCover (cycleThree.mp hc) ?_ ?_⟩
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hle (hs hx),fun h' => (Finset.mem_sdiff.mp h').2 hx⟩
    · have he : (remaining cs \ (remaining l \ b)) \ b = remaining cs \ remaining l := by
        ext x
        simp only [Finset.mem_sdiff]
        have hh : x ∈ b → x ∈ remaining l := fun h => hs h
        tauto
      rw [he]
      exact ht

private lemma prependTriangles (q : ℕ) (h : ChosenCycles G ls bs)
    (ht : TriangleCover G (remaining bs)) (hc : (remaining bs).card = 3 * q) :
    specifiedFactor G (List.replicate q 3 ++ ls) := by
  induction q generalizing ls bs with
  | zero => exact ⟨bs,by simpa using h,Finset.card_eq_zero.mp (by omega)⟩
  | succ q ih =>
    obtain ⟨b,hb,hs,hrest⟩ := removeCover ht (by omega)
    have hh := chosenCons.mpr ⟨cycleThree.mpr hb,h,hs⟩
    rw [← remainingCons] at hrest
    have hcard : (remaining (b :: bs)).card = 3 * q := by
      rw [remainingCons,Finset.card_sdiff_of_subset hs,hb.1]
      omega
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih hh hrest hcard

private lemma splitNormal (h : normalized ls) :
    ∃ q, ls = List.replicate q 3 ++ ls.filter (fun k => k ≠ 3) := by
  induction ls with
  | nil => exact ⟨0,rfl⟩
  | cons k ls ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h.1
    by_cases hk : k = 3
    · subst k
      obtain ⟨q,hq⟩ := ih ⟨hb,fun j hj => h.2 j (by simp [hj])⟩
      exact ⟨q + 1,by simpa [List.replicate_succ] using congrArg (List.cons 3) hq⟩
    · have hlo := h.2 k (by simp)
      refine ⟨0,?_⟩
      simp only [List.replicate_zero,List.nil_append]
      symm
      apply List.filter_eq_self.mpr
      intro j hj
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hk
      · have := ha j hj
        omega

private lemma factorMixed (h : normalized ls) (hs : ls.sum = n) :
    specifiedFactor G ls ↔ MixedFactor G (ls.filter (fun k => k ≠ 3)) := by
  obtain ⟨q,hq⟩ := splitNormal h
  rw [hq] at hs
  simp only [List.sum_append,List.sum_replicate,smul_eq_mul] at hs
  constructor
  · rintro ⟨bs,hb,he⟩
    rw [hq] at hb
    obtain ⟨cs,hcs,_,ht⟩ := stripTriangles q hb
    exact ⟨cs,hcs,by simpa [he] using ht⟩
  · rintro ⟨bs,hb,ht⟩
    rw [hq]
    have := restCard hb
    exact prependTriangles q hb ht (by omega)

private lemma boundedResult (h1 : H1) (hr : recognitionLemmas) (B : ℕ) :
    InP (factorLanguage (boundedExceptional B)) := by
  classical
  obtain ⟨d,hd,hx⟩ := h1 B
  have eqv (n : ℕ) (G : SimpleGraph (Fin n)) (ls : List ℕ)
      (hn : normalized ls) (hs : ls.sum = n) (ha : admissible G) :=
    (factorMixed (G := G) hn hs).trans
      (hr.2 n G (fun v => by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (ha.1 v).le) _)
  refine ⟨d,hd,fun x => (hx x).trans ?_⟩
  constructor
  · rintro ⟨n,G,l,e,h,s,a,b,c⟩
    exact ⟨n,G,l,e,h,s,b,a,(eqv n G l h s a).mpr c⟩
  · rintro ⟨n,G,l,e,h,s,b,a,c⟩
    exact ⟨n,G,l,e,h,s,a,b,(eqv n G l h s a).mp c⟩

end Partitions

section Certificates

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma restLists (ps : List (List (Fin n))) {x : Fin n} :
    x ∈ remaining (ps.map List.toFinset) ↔ x ∉ ps.flatten := by
  simp [memRest,List.mem_flatten]


private lemma listsOfChosen {ls : List ℕ} {bs : List (Finset (Fin n))}
    (h : ChosenCycles G ls bs) :
    ∃ ps : List (List (Fin n)), ps.map List.length = ls ∧ ps.map List.toFinset = bs ∧
      ps.flatten.Nodup ∧ ∀ p ∈ ps, ringEdges G p := by
  induction ls generalizing bs with
  | nil =>
    have h' := h.1
    cases h'
    exact ⟨[],rfl,rfl,by simp⟩
  | cons k l ih =>
    obtain ⟨b,cs,_,_,rfl⟩ := List.forall₂_cons_left_iff.mp h.1
    obtain ⟨hc,hcs,hs⟩ := chosenCons.mp h
    obtain ⟨p,rfl,rfl,_,hp,he⟩ := cycleList.mp hc
    obtain ⟨ps,rfl,rfl,hn,hh⟩ := ih hcs
    refine ⟨p :: ps,rfl,rfl,?_,List.forall_mem_cons.mpr ⟨he,hh⟩⟩
    rw [List.flatten_cons,List.nodup_append']
    exact ⟨hp,hn,fun x hx => (restLists ps).mp (hs (List.mem_toFinset.mpr hx))⟩

private lemma chosenOfLists (ps : List (List (Fin n))) (hn : ps.flatten.Nodup)
    (hh : ∀ p ∈ ps, ringEdges G p) (hl : ∀ k ∈ ps.map List.length, 3 ≤ k) :
    ChosenCycles G (ps.map List.length) (ps.map List.toFinset) := by
  induction ps with
  | nil => exact ⟨.nil,.nil⟩
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append'] at hn
    rw [List.forall_mem_cons] at hh
    rw [List.map_cons,List.forall_mem_cons] at hl
    rw [List.map_cons,List.map_cons,chosenCons]
    exact ⟨cycleList.mpr ⟨p,rfl,rfl,hl.1,hn.1,hh.1⟩,ih hn.2.1 hh.2 hl.2,
      fun x hx => (restLists ps).mpr (hn.2.2 (List.mem_toFinset.mp hx))⟩

private lemma listsCover (ps : List (List (Fin n))) :
    remaining (ps.map List.toFinset) = ∅ ↔ ps.flatten.toFinset = Finset.univ := by
  rw [Finset.ext_iff,Finset.ext_iff]
  simp [restLists]

private lemma codeBound (p : List (Fin n)) :
    (encodeType (p.map Fin.val)).length ≤ p.length * n := by
  induction p with
  | nil => simp [encodeType]
  | cons x xs ih =>
    simp only [encodeType,List.map_cons,List.flatMap_cons,List.length_append,unary,
      List.length_replicate,List.length_nil,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

private lemma shapeNormal (t k : ℕ) (hk : 3 < k) :
    normalized (List.replicate t 3 ++ [k]) := by
  induction t with
  | zero => simp [normalized,hk.le]
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨List.pairwise_cons.mpr ⟨ih.2,ih.1⟩,List.forall_mem_cons.mpr ⟨le_rfl,ih.2⟩⟩

private lemma shapeSum (t k : ℕ) :
    (List.replicate t 3 ++ [k]).sum = 3 * t + k := by
  simp [List.sum_replicate,mul_comm]

private lemma certificateNP (h : H2) (t : ℕ) (ht : 1 ≤ t) :
    InNP (factorLanguage (trianglesAndOne t)) := by
  obtain ⟨d,hd,hx⟩ := h t ht
  refine ⟨d,2,hd,fun x => ?_⟩
  constructor
  · rintro ⟨n,G,l,rfl,_,hs,⟨k,hk,rfl⟩,ha,bs,hb,he⟩
    obtain ⟨ps,hp,rfl,hn,hh⟩ := listsOfChosen hb
    have hu := (listsCover ps).mp he
    refine ⟨_,?_,(hx _ _).mpr ⟨n,k,G,ps,hk,hs.symm.trans (shapeSum t k),
      ha,rfl,rfl,hp,hn,hu,hh⟩⟩
    have hl : ps.flatten.length = n := by
      rw [← List.toFinset_card_of_nodup hn,hu,Finset.card_univ,Fintype.card_fin]
    apply (codeBound ps.flatten).trans
    rw [hl,pow_two]
    apply Nat.mul_le_mul <;>
      simp only [encodeGraph,unary,List.length_append,List.length_replicate] <;> omega
  · rintro ⟨y,_,hy⟩
    obtain ⟨n,k,G,ps,hk,hs,ha,he,_,hp,hn,hu,hh⟩ := (hx x y).mp hy
    have hnorm := shapeNormal t k hk
    refine ⟨n,G,_,he,hnorm,(shapeSum t k).trans hs.symm,⟨k,hk,rfl⟩,ha,
      ps.map List.toFinset,?_,(listsCover ps).mpr hu⟩
    rw [← hp]
    exact chosenOfLists ps hn hh (by rw [hp]; exact hnorm.2)

end Certificates

section Parsing

private lemma unaryCancel {n m : ℕ} {u v : Word}
    (h : unary n ++ u = unary m ++ v) : n = m ∧ u = v := by
  induction n generalizing m with
  | zero => cases m <;> simp [unary,List.replicate_succ] at h ⊢ <;> assumption
  | succ n ih =>
    cases m with
    | zero => simp [unary,List.replicate_succ] at h
    | succ m =>
      have he : unary n ++ u = unary m ++ v := by
        simpa [unary,List.replicate_succ] using h
      exact ⟨congrArg Nat.succ (ih he).1,(ih he).2⟩

private lemma nonemptyCode (n : ℕ) (l : List ℕ) : unary n ++ encodeType l ≠ [] := by
  simp [unary]

private lemma typeInj : Function.Injective encodeType := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons m b => exact (nonemptyCode m b h.symm).elim
  | cons n a ih =>
    cases b with
    | nil => exact (nonemptyCode n a h).elim
    | cons m b =>
      obtain ⟨rfl,he⟩ := unaryCancel (n := n) (m := m) (u := encodeType a)
        (v := encodeType b) h
      rw [ih he]

private lemma rowsInj {n m : ℕ} (a b : Fin m → Fin n → Bool) (u v : Word)
    (h : (List.ofFn fun i => List.ofFn (a i)).flatten ++ u =
      (List.ofFn fun i => List.ofFn (b i)).flatten ++ v) : a = b ∧ u = v := by
  induction m with
  | zero => exact ⟨funext fun i => Fin.elim0 i,by simpa using h⟩
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.append_assoc] at h
    obtain ⟨h0,hs⟩ := List.append_inj h (by simp)
    obtain ⟨ht,hu⟩ := ih (fun i => a i.succ) (fun i => b i.succ) hs
    refine ⟨?_,hu⟩
    funext i
    exact Fin.cases (List.ofFn_injective h0) (fun j => congrFun ht j) i

private lemma graphTransport {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
    {l k : List ℕ} (h : encodeGraph n G l = encodeGraph m J k)
    (P : ∀ i, SimpleGraph (Fin i) → List ℕ → Prop) (hp : P m J k) : P n G l := by
  classical
  unfold encodeGraph at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨rfl,he⟩ := unaryCancel h
  obtain ⟨ha,hk⟩ := rowsInj (fun i j => decide (G.Adj i j))
    (fun i j => decide (J.Adj i j)) _ _ he
  have hg : G = J := by
    ext i j
    simpa using congrFun (congrFun ha i) j
  rw [hg,typeInj hk]
  exact hp

private lemma emptyReject (F : TypeFamily) : [] ∉ factorLanguage F := by
  rintro ⟨n,G,l,h,_⟩
  simp [encodeGraph,unary] at h

end Parsing

section Tours

variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {J : SimpleGraph W}

private def spreads (f : V → V) :=
  ∀ P : V → Prop, (∀ i, P i → P (f i)) → ∀ i, P i → ∀ j, P j

private def tour (G : SimpleGraph V) :=
  ∃ f : Equiv.Perm V, (∀ i, G.Adj i (f i)) ∧ spreads f

private lemma makeTour (f : V → V) (ha : ∀ i, G.Adj i (f i)) (hs : spreads f) :
    tour G := by
  have sur : Function.Surjective f := fun j =>
    hs (fun i => ∃ x, f x = i) (fun i _ => ⟨i,rfl⟩) (f j) ⟨j,rfl⟩ j
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,ha,hs⟩

private lemma noReturn (hn : 3 ≤ Fintype.card V) {f : Equiv.Perm V}
    (hs : spreads f) (i : V) : f (f i) ≠ i := by
  intro h
  have hu : (Finset.univ : Finset V) ⊆ {i,f i} := by
    intro j _
    apply hs (fun x => x ∈ ({i,f i} : Finset V)) _ i (by simp) j
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> simp [h]
  have hc := Finset.card_le_card hu
  rw [Finset.card_univ] at hc
  have := Finset.card_insert_le i ({f i} : Finset V)
  simp only [Finset.card_singleton] at this
  omega

private lemma zipMapLaw {α : Type} (p : List α) (f : α → α) (R : α → α → Prop) :
    (∀ e ∈ p.zip (p.map f), R e.1 e.2) ↔ ∀ x ∈ p, R x (f x) := by
  induction p with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.zip_cons_cons,List.forall_mem_cons,ih]

private lemma rotateMap {α : Type} [DecidableEq α] (p : List α) (hn : p.Nodup) :
    p.rotate 1 = p.map p.formPerm := by
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_rotate,List.getElem_map,List.formPerm_apply_getElem p hn]

private lemma listSpread {p : List V} (hn : p.Nodup) (hu : ∀ x, x ∈ p) :
    spreads p.formPerm := by
  intro P h i hi j
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (hu i)
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp (hu j)
  have aux (m : ℕ) : P (p[(k+m)%p.length]'(Nat.mod_lt _ (by omega))) := by
    induction m with
    | zero => simpa [Nat.mod_eq_of_lt hk] using hi
    | succ m ih =>
      have he := h _ ih
      rw [List.formPerm_apply_getElem p hn] at he
      have hidx : ((k + m) % p.length + 1) % p.length = (k + (m + 1)) % p.length := by
        rw [Nat.mod_add_mod,Nat.add_assoc]
      simpa only [hidx] using he
  have he := aux (p.length - k + l)
  simpa only [show k + (p.length - k + l) = l + p.length by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt hl] using he

private lemma tourOfList {p : List V} (hn : p.Nodup) (hu : ∀ x, x ∈ p)
    (ha : ringEdges G p) : tour G := by
  unfold ringEdges at ha
  rw [rotateMap p hn,zipMapLaw] at ha
  exact ⟨p.formPerm,fun x => ha x (hu x),listSpread hn hu⟩

private lemma tourList (ht : tour G) (hn : 3 ≤ Fintype.card V) :
    ∃ p : List V, p.Nodup ∧ (∀ x, x ∈ p) ∧ ringEdges G p := by
  obtain ⟨f,ha,hs⟩ := ht
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hd := f.nodup_toList x
  refine ⟨f.toList x,hd,?_,?_⟩
  · intro y
    rw [Equiv.Perm.mem_toList_iff]
    exact ⟨hs (f.SameCycle x) (fun _ h => h.apply_right) x
      (Equiv.Perm.SameCycle.refl f x) y,Equiv.Perm.mem_support.mpr (ha x).ne.symm⟩
  · unfold ringEdges
    rw [rotateMap _ hd,zipMapLaw]
    intro y hy
    rw [List.formPerm_apply_mem_eq_next hd y hy,f.next_toList_eq_apply x y hy]
    exact ha y

private lemma mapRing (p : List V) (e : V → W)
    (h : ∀ x y, J.Adj (e x) (e y) ↔ G.Adj x y) :
    ringEdges J (p.map e) ↔ ringEdges G p := by
  have aux (l k : List V) :
      (∀ a ∈ (l.map e).zip (k.map e), J.Adj a.1 a.2) ↔
      ∀ a ∈ l.zip k, G.Adj a.1 a.2 := by
    induction l generalizing k with
    | nil => simp
    | cons x l ih =>
      cases k with
      | nil => simp
      | cons y k => simp only [List.map_cons,List.zip_cons_cons,List.forall_mem_cons,h,ih]
  cases p with
  | nil => simp [ringEdges]
  | cons x p => simpa [ringEdges] using aux (x :: p) (p ++ [x])

private lemma tourCycle (h : tour G) (hn : 3 ≤ Fintype.card V) :
    CycleOn G (Fintype.card V) Finset.univ := by
  obtain ⟨p,hd,hu,he⟩ := tourList h hn
  have hp : p.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (hu x)
  have hl : p.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd,hp,Finset.card_univ]
  exact cycleList.mpr ⟨p,hl,hp,hl.symm ▸ hn,hd,he⟩

private lemma cycleTour {k : ℕ} (h : CycleOn G k Finset.univ) : tour G := by
  obtain ⟨p,_,hu,_,hn,he⟩ := cycleList.mp h
  exact tourOfList hn (fun x => List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ x)) he

end Tours

section Core

private abbrev Corn (t : ℕ) := Fin t × Fin 3
private abbrev Core (n t : ℕ) := (Fin n × Fin 5) ⊕ Corn t

variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : SimpleGraph (Core n t)}
  {a : Fin n → Fin 3 → Fin n} {s : Corn t ↪ Fin n}

private structure Copies (G : SimpleGraph (Fin n)) (a : Fin n → Fin 3 → Fin n)
    (s : Corn t ↪ Fin n) (C : SimpleGraph (Core n t)) : Prop where
  ports : ∀ i, Function.Injective (a i) ∧ ∀ j, G.Adj i j ↔ ∃ b, a i b = j
  old : ∀ i u j v, C.Adj (.inl (i,u)) (.inl (j,v)) ↔
    (i = j ∧ ((u < 3 ∧ 3 ≤ v) ∨ (v < 3 ∧ 3 ≤ u)) ∧
      ¬ ((∃ p, s p = i) ∧ ((u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)))) ∨
    (∃ b c : Fin 3, u.val = b.val ∧ v.val = c.val ∧ a i b = j ∧ a j c = i)
  sub : ∀ i u p, C.Adj (.inl (i,u)) (.inr p) ↔ s p = i ∧ (u = 0 ∨ u = 3)
  sep : ∀ p q, ¬ C.Adj (.inr p) (.inr q)

private def owner (s : Corn t ↪ Fin n) : Core n t → Fin n
  | .inl (i,_) => i
  | .inr p => s p

private def port (i : Fin n) (b : Fin 3) : Core n t :=
  .inl (i,⟨b.val,by omega⟩)

private lemma crossing (d : Copies G a s C) {x y : Core n t} (h : C.Adj x y)
    (hne : owner s x ≠ owner s y) :
    ∃ b c, x = port (owner s x) b ∧ y = port (owner s y) c ∧
      a (owner s x) b = owner s y ∧ a (owner s y) c = owner s x := by
  rcases x with ⟨i,u⟩|p <;> rcases y with ⟨j,v⟩|q
  · obtain ⟨b,c,hb,hc,hi,hj⟩ := ((d.old i u j v).mp h).resolve_left (fun h => hne h.1)
    exact ⟨b,c,by simp [owner,port,Fin.ext_iff,hb],by simp [owner,port,Fin.ext_iff,hc],hi,hj⟩
  · exact (hne ((d.sub i u q).mp h).1.symm).elim
  · exact (hne ((d.sub j v p).mp h.symm).1).elim
  · exact (d.sep p q h).elim

private lemma crossUnique (d : Copies G a s C) {x y z : Core n t}
    (hy : C.Adj x y) (hz : C.Adj x z)
    (ny : owner s x ≠ owner s y) (nz : owner s x ≠ owner s z) : y = z := by
  obtain ⟨b,c,hb,hc,hj,hi⟩ := crossing d hy ny
  obtain ⟨u,v,hu,hv,hk,hl⟩ := crossing d hz nz
  have hbu : b = u := by
    have he := hb.symm.trans hu
    simpa [port,Fin.ext_iff] using he
  subst u
  have he := hj.symm.trans hk
  rw [he] at hc hi
  exact hc.trans ((congrArg (port (owner s z)) ((d.ports _).1 (hi.trans hl.symm))).trans hv.symm)

private lemma crossTriangle (d : Copies G a s C) {x y z : Core n t}
    (h : C.Adj x y) (k : C.Adj y z) (l : C.Adj z x) : owner s x = owner s y := by
  by_contra ne
  by_cases he : owner s x = owner s z
  · exact l.ne (crossUnique d k h.symm (he ▸ Ne.symm ne) (Ne.symm ne))
  · exact k.ne (crossUnique d h l.symm ne he)

private lemma noTri (d : Copies G a s C) : ∀ x y z, C.Adj x y → C.Adj y z → C.Adj z x → False := by
  have inner (i : Fin n) (u v : Fin 5) (h : C.Adj (.inl (i,u)) (.inl (i,v))) :=
    ((d.old i u i v).mp h).resolve_right (by
      rintro ⟨b,c,_,_,hb,_⟩
      exact ((d.ports i).2 i |>.mpr ⟨b,hb⟩).ne rfl)
  have sub (p : Corn t) (x y : Core n t)
      (h : C.Adj (.inr p) x) (k : C.Adj x y) (l : C.Adj y (.inr p)) : False := by
    rcases x with ⟨i,u⟩|q
    · rcases y with ⟨j,v⟩|r
      · obtain ⟨rfl,hu⟩ := (d.sub i u p).mp h.symm
        obtain ⟨rfl,hv⟩ := (d.sub j v p).mp l
        obtain ⟨_,ha,hb⟩ := inner _ _ _ k
        exact hb ⟨⟨p,rfl⟩,by omega⟩
      · exact d.sep r p l
    · exact d.sep p q h
  rintro (⟨i,u⟩|p) y z h k l
  · rcases y with ⟨j,v⟩|q
    · rcases z with ⟨m,w⟩|r
      · have hij : i = j := crossTriangle d h k l
        have hjm : j = m := crossTriangle d k l h
        subst j m
        have h₁ := (inner _ _ _ h).2.1
        have h₂ := (inner _ _ _ k).2.1
        have h₃ := (inner _ _ _ l).2.1
        omega
      · exact sub r _ _ l h k
    · exact sub q _ _ k l h
  · exact sub p _ _ h k l

private lemma exitBound (d : Copies G a s C) (hn : 3 ≤ Fintype.card (Core n t))
    (f : Equiv.Perm (Core n t)) (ha : ∀ x, C.Adj x (f x)) (hs : spreads f)
    (i : Fin n) :
    ∀ x y, owner s x = i → owner s (f x) ≠ i →
      owner s y = i → owner s (f y) ≠ i → x = y := by
  let S := Finset.univ.filter fun x => owner s x = i
  let A := S.filter fun x => owner s (f x) = i
  let B := S.filter fun x => owner s (f.symm x) = i
  have ma (x) : x ∈ S \ A ↔ owner s x = i ∧ owner s (f x) ≠ i := by
    simp only [S,A,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,ne_eq]
    tauto
  have mb (x) : x ∈ S \ B ↔ owner s x = i ∧ owner s (f.symm x) ≠ i := by
    simp only [S,B,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,ne_eq]
    tauto
  have eq : A.image f = B := by
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [A,B,S,and_comm] using hx
    · intro h
      exact ⟨f.symm y,by simpa [A,B,S,and_comm] using h,f.apply_symm_apply y⟩
  have hc : A.card = B.card := by rw [← eq,Finset.card_image_of_injective _ f.injective]
  have rev (x) : C.Adj x (f.symm x) := by simpa using (ha (f.symm x)).symm
  have hd : Disjoint (S \ A) (S \ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hi,hj⟩ := (ma x).mp hx
    have hk := ((mb x).mp hy).2
    have he := crossUnique d (ha x) (rev x) (fun e => hj (e.symm.trans hi)) (fun e => hk (e.symm.trans hi))
    exact noReturn hn hs x (by rw [he,f.apply_symm_apply])
  have sub : (S \ A) ∪ (S \ B) ⊆ Finset.univ.image (port (t := t) i) := by
    intro x hx
    have aux (y) (h : C.Adj x y) (he : owner s x = i) (hne : owner s y ≠ i) :
        x ∈ Finset.univ.image (port (t := t) i) := by
      obtain ⟨b,_,hb,_⟩ := crossing d h (fun h => hne (h.symm.trans he))
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by rw [← he]; exact hb.symm⟩
    rcases Finset.mem_union.mp hx with h|h
    · exact aux _ (ha x) ((ma x).mp h).1 ((ma x).mp h).2
    · exact aux _ (rev x) ((mb x).mp h).1 ((mb x).mp h).2
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint hd,Finset.card_univ,Fintype.card_fin] at le
  have he : (S \ A).card = (S \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _),hc]
  intro x y hx hfx hy hfy
  exact Finset.card_le_one.mp (show (S \ A).card ≤ 1 by omega)
    x ((ma x).mpr ⟨hx,hfx⟩) y ((ma y).mpr ⟨hy,hfy⟩)

private lemma coreCard (n t : ℕ) : Fintype.card (Core n t) = 5*n + 3*t := by
  simp [Core,Corn,mul_comm]

private lemma contractTour (d : Copies G a s C) (hn : 3 ≤ n) (h : tour C) : tour G := by
  obtain ⟨f,ha,hs⟩ := h
  have exit (i : Fin n) : ∃ x, owner s x = i ∧ owner s (f x) ≠ i := by
    by_contra! hc
    have all (j : Fin n) : j = i :=
      hs (fun x => owner s x = i) hc (port i 0) rfl (port j 0)
    have e := (all ⟨0,by omega⟩).trans (all ⟨1,by omega⟩).symm
    exact Nat.zero_ne_one (congrArg Fin.val e)
  choose x hx he using exit
  let g := fun i => owner s (f (x i))
  apply makeTour g
  · intro i
    obtain ⟨b,_,_,_,hb,_⟩ := crossing d (ha (x i)) (by rw [hx]; exact (he i).symm)
    rw [hx] at hb
    exact ((d.ports i).2 _).mpr ⟨b,hb⟩
  · intro P hp i hi j
    refine hs (fun y => P (owner s y)) ?_ (port i 0) hi (port j 0)
    intro y hy
    by_cases h : owner s (f y) = owner s y
    · rwa [h]
    · have eq := exitBound d (by rw [coreCard]; omega) f ha hs (owner s y)
        y _ rfl h (hx _) (he _)
      have hg := hp _ hy
      unfold g at hg
      rwa [← eq] at hg

end Core

section Lift

private abbrev Slot := Option (Fin 5)
private def pin (b : Fin 3) : Slot := some ⟨b.val,by omega⟩

private def inside (m : Bool) : Slot → Slot → Prop
  | some u, some v => ((u < 3 ∧ 3 ≤ v) ∨ (v < 3 ∧ 3 ≤ u)) ∧
      ¬ (m = true ∧ ((u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)))
  | some u, none | none, some u => m = true ∧ (u = 0 ∨ u = 3)
  | none, none => False

private instance insideDec (m : Bool) (x y : Slot) : Decidable (inside m x y) := by
  cases x <;> cases y <;> unfold inside <;> infer_instance

private def active (m : Bool) (x : Slot) : Prop := x ≠ none ∨ m = true

private instance activeDec (m : Bool) (x : Slot) : Decidable (active m x) := by
  unfold active
  infer_instance

private def pathStep (m : Bool) (b c : Fin 3) (x : Slot) : Slot :=
  let across := fun u : Fin 5 => if m then none else some u
  match b.val,c.val with
  | 0,1 =>
    match x with
    | none => some 3
    | some 0 => across 3
    | some 3 => some 2
    | some 2 => some 4
    | some 4 => some 1
    | _ => x
  | 1,0 =>
    match x with
    | none => some 0
    | some 1 => some 4
    | some 4 => some 2
    | some 2 => some 3
    | some 3 => across 0
    | _ => x
  | 0,2 =>
    match x with
    | none => some 3
    | some 0 => across 3
    | some 3 => some 1
    | some 1 => some 4
    | some 4 => some 2
    | _ => x
  | 2,0 =>
    match x with
    | none => some 0
    | some 2 => some 4
    | some 4 => some 1
    | some 1 => some 3
    | some 3 => across 0
    | _ => x
  | 1,2 =>
    match x with
    | none => some 0
    | some 1 => some 3
    | some 3 => across 0
    | some 0 => some 4
    | some 4 => some 2
    | _ => x
  | 2,1 =>
    match x with
    | none => some 3
    | some 2 => some 4
    | some 4 => some 0
    | some 0 => across 3
    | some 3 => some 1
    | _ => x
  | _,_ => x

set_option maxHeartbeats 1800000 in
private lemma stepCorrect : ∀ (m : Bool) (b c : Fin 3), b ≠ c → ∀ x : Slot,
    active m x → x ≠ pin c →
      active m (pathStep m b c x) ∧ inside m x (pathStep m b c x) := by
  decide

set_option maxHeartbeats 3000000 in
private lemma stepCovers : ∀ (m : Bool) (b c : Fin 3), b ≠ c → ∀ x : Slot,
    active m x → ∃ k : Fin 6, (pathStep m b c)^[k.val] (pin b) = x := by
  decide

private lemma stepEnd : ∀ (m : Bool) (b c : Fin 3), pathStep m b c (pin c) = pin c := by
  decide

variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : SimpleGraph (Core n t)}
  {a : Fin n → Fin 3 → Fin n} {s : Corn t ↪ Fin n}

private def slot : Core n t → Slot
  | .inl (_,u) => some u
  | .inr _ => none

private def marked (s : Corn t ↪ Fin n) (i : Fin n) : Bool := by
  exact decide (i ∈ Finset.univ.image s)

private lemma mark (i : Fin n) : marked s i = true ↔ ∃ p, s p = i := by
  classical
  simp [marked]

private lemma live (s : Corn t ↪ Fin n) (x : Core n t) :
    active (marked s (owner s x)) (slot x) := by
  rcases x with ⟨i,u⟩|p
  · exact Or.inl (by simp [slot])
  · exact Or.inr ((mark _).mpr ⟨p,rfl⟩)

private lemma slotInj {x y : Core n t} (he : owner s x = owner s y)
    (hu : slot x = slot y) : x = y := by
  rcases x with ⟨i,u⟩|p <;> rcases y with ⟨j,v⟩|q <;> simp [slot,owner] at hu he ⊢
  · exact ⟨he,hu⟩
  · simpa using he

private lemma localEdge (d : Copies G a s C) (x y : Core n t) (h : owner s x = owner s y) :
    C.Adj x y ↔ inside (marked s (owner s x)) (slot x) (slot y) := by
  rcases x with ⟨i,u⟩|p <;> rcases y with ⟨j,v⟩|q
  · change i = j at h
    subst j
    rw [d.old]
    have hne (b) : a i b ≠ i := fun he =>
      (((d.ports i).2 i).mpr ⟨b,he⟩).ne rfl
    simp [inside,slot,owner,mark,hne]
  · change i = s q at h
    subst i
    simp [d.sub,inside,slot,owner,(mark (s q)).mpr ⟨q,rfl⟩]
  · change s p = j at h
    subst j
    rw [SimpleGraph.adj_comm]
    simp [d.sub,inside,slot,owner,(mark (s p)).mpr ⟨p,rfl⟩]
  · exact iff_of_false (d.sep p q) (fun h => h)

private lemma realize (s : Corn t ↪ Fin n) (i : Fin n) (u : Slot)
    (hu : active (marked s i) u) : ∃ x, owner s x = i ∧ slot x = u := by
  cases u with
  | some u => exact ⟨.inl (i,u),rfl,rfl⟩
  | none =>
    obtain ⟨p,hp⟩ := (mark i).mp (hu.resolve_left (by simp))
    exact ⟨.inr p,hp,rfl⟩

private lemma liftTour (d : Copies G a s C) (hn : 3 ≤ n) (h : tour G) : tour C := by
  classical
  obtain ⟨f,ha,hs⟩ := h
  have back (i) : G.Adj i (f.symm i) := by simpa using (ha (f.symm i)).symm
  choose b hb using fun i => ((d.ports i).2 _).mp (back i)
  choose c hc using fun i => ((d.ports i).2 _).mp (ha i)
  have ne (i) : b i ≠ c i := by
    intro e
    have he := hb i
    rw [e,hc] at he
    exact noReturn (V := Fin n) (by simpa using hn) hs i
      (by rw [he,f.apply_symm_apply])
  let next := fun i => pathStep (marked s i) (b i) (c i)
  let start := fun i => port (t := t) i (b i)
  let last := fun i => port (t := t) i (c i)
  have jump (i) : C.Adj (last i) (start (f i)) :=
    (d.old _ _ _ _).mpr (.inr ⟨c i,b (f i),rfl,rfl,hc i,by rw [hb,f.symm_apply_apply]⟩)
  have succ (x : Core n t) : ∃ y, C.Adj x y ∧
      (x = last (owner s x) → y = start (f (owner s x))) ∧
      (x ≠ last (owner s x) → owner s y = owner s x ∧ slot y = next (owner s x) (slot x)) := by
    by_cases e : x = last (owner s x)
    · exact ⟨start (f (owner s x)),(congrArg (fun z => C.Adj z (start (f (owner s x)))) e).mpr
        (jump _),fun _ => rfl,fun h => (h e).elim⟩
    have he : slot x ≠ pin (c (owner s x)) :=
      fun hh => e (slotInj (s := s) (x := x) (y := last (owner s x)) rfl hh)
    obtain ⟨hl,hi⟩ := stepCorrect _ _ _ (ne _) _ (live s x) he
    obtain ⟨y,hy,hu⟩ := realize s _ _ hl
    exact ⟨y,(localEdge d x y hy.symm).mpr (by rw [hu]; exact hi),
      fun h => (e h).elim,fun _ => ⟨hy,hu⟩⟩
  choose g hg hlast hnext using succ
  apply makeTour g hg
  intro P hp x hx y
  have run (i) (v : Core n t) (hv : owner s v = i) (hv' : P v) (m : ℕ) :
      ∃ z, owner s z = i ∧ slot z = (next i)^[m] (slot v) ∧ P z := by
    induction m with
    | zero => exact ⟨v,hv,rfl,hv'⟩
    | succ m ih =>
      obtain ⟨z,hz,hu,hp'⟩ := ih
      rw [Function.iterate_succ_apply',← hu]
      by_cases he : z = last (owner s z)
      · rw [hz] at he
        subst z
        exact ⟨last i,rfl,(stepEnd _ _ _).symm,hp'⟩
      · have hj := hnext z he
        rw [hz] at hj
        exact ⟨g z,hj.1,hj.2,hp z hp'⟩
  have cover (i) (v : Core n t) (hv : owner s v = i) (hi : P (start i)) : P v := by
    have hl := live s v
    rw [hv] at hl
    obtain ⟨k,hk⟩ := stepCovers _ _ _ (ne i) _ hl
    obtain ⟨z,hz,hu,hp'⟩ := run i (start i) rfl hi k.val
    rwa [← slotInj (hz.trans hv.symm) (hu.trans hk)]
  have seed : ∃ i, P (start i) := by
    let i := owner s x
    obtain ⟨k,hk⟩ := stepCovers _ _ _ (ne i) _ (live s x)
    obtain ⟨l,hL⟩ := stepCovers (marked s i) _ _ (ne i) (pin (c i)) (Or.inl (by simp [pin]))
    obtain ⟨z,hz,hu,hp'⟩ := run i x rfl hx l.val
    have fix : (next i)^[k.val] (pin (c i)) = pin (c i) :=
      Function.iterate_fixed (stepEnd _ _ _) _
    change (next i)^[k.val] (pin (b i)) = slot x at hk
    change (next i)^[l.val] (pin (b i)) = pin (c i) at hL
    rw [← hk,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,
      hL,fix] at hu
    have he : z = last (owner s z) := by
      rw [hz]
      exact slotInj (s := s) (x := z) (y := last i) hz hu
    have h := hp z hp'
    rw [hlast z he] at h
    exact ⟨_,h⟩
  obtain ⟨i,hi⟩ := seed
  apply cover _ y rfl
  refine hs (fun j => P (start j)) ?_ i hi _
  intro j hj
  have h := hp _ (cover j (last j) rfl hj)
  rw [hlast (last j) rfl] at h
  exact h

end Lift

section Output

private abbrev Total (n t : ℕ) := Core n t ⊕ Corn t
private def loc (n t : ℕ) : Corn t ↪ Core n t :=
  ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

variable {n t m : ℕ} {G : SimpleGraph (Fin n)} {C : SimpleGraph (Core n t)}
  {a : Fin n → Fin 3 → Fin n} {s : Corn t ↪ Fin n}
  {J : SimpleGraph (Fin m)} {r : Total n t ≃ Fin m}

private def attached (C : SimpleGraph (Core n t)) (J : SimpleGraph (Fin m))
    (r : Total n t ≃ Fin m) :=
  ∀ z w, J.Adj (r z) (r w) ↔ edge C (loc n t) z w

private def extra (u : Slot) := u = none ∨ ∃ b, u = pin b
private instance extraDec (u : Slot) : Decidable (extra u) := by
  unfold extra
  infer_instance

set_option maxHeartbeats 1000000 in
private lemma localCount : ∀ (m : Bool) (u : Slot), active m u →
    (Finset.univ.filter fun v => active m v ∧ inside m u v).card +
      (if extra u then 1 else 0) = 3 := by
  decide

private lemma external (d : Copies G a s C) (x : Core n t) :
    let R := fun z : Total n t => edge C (loc n t) (.inl x) z ∧
      ¬ ∃ y, z = .inl y ∧ owner s y = owner s x
    (∀ z, R z → extra (slot x)) ∧ (extra (slot x) → ∃! z, R z) := by
  dsimp only
  constructor
  · rintro (y|p) ⟨h,k⟩
    · obtain ⟨b,_,hb,_⟩ := crossing d (x := x) (y := y) h
        (fun e => k ⟨y,rfl,e.symm⟩)
      exact Or.inr ⟨b,congrArg slot hb⟩
    · change Sum.inr p = x at h
      subst x
      exact Or.inl rfl
  · rcases x with ⟨i,u⟩|p
    · rintro (h|⟨b,hb⟩)
      · cases h
      have hp : (Sum.inl (i,u) : Core n t) = port i b :=
        slotInj (s := s) (x := .inl (i,u)) (y := port i b) rfl hb
      rw [hp]
      have he := ((d.ports i).2 (a i b)).mpr ⟨b,rfl⟩
      obtain ⟨c,hc⟩ := ((d.ports _).2 _).mp he.symm
      have h : C.Adj (port i b) (port (a i b) c) :=
        (d.old _ _ _ _).mpr (.inr ⟨b,c,rfl,rfl,rfl,hc⟩)
      refine ⟨.inl (port (a i b) c),⟨h,?_⟩,?_⟩
      · rintro ⟨y,e,hy⟩
        cases e
        exact he.ne hy.symm
      · rintro (y|q) ⟨h',k⟩
        · exact congrArg Sum.inl (crossUnique d (x := port i b) (y := y) h' h
            (fun e => k ⟨y,rfl,e.symm⟩) he.ne)
        · cases h'
    · intro _
      refine ⟨.inr p,⟨rfl,by simp⟩,?_⟩
      rintro (y|q) ⟨h,k⟩
      · obtain ⟨b,_,hb,_⟩ := crossing d (x := .inr p) (y := y) h
          (fun e => k ⟨y,rfl,e.symm⟩)
        cases hb
      · exact congrArg Sum.inr ((loc n t).injective h)

private lemma coreDegree (d : Copies G a s C) (e : attached C J r)
    [DecidableRel J.Adj] (x : Core n t) : J.degree (r (.inl x)) = 3 := by
  classical
  let i := owner s x
  let S := J.neighborFinset (r (.inl x))
  let P := fun w => ∃ y, w = r (.inl y) ∧ owner s y = i
  let T := Finset.univ.filter fun y => C.Adj x y ∧ owner s y = i
  have inner : S.filter P = T.image (fun y => r (.inl y)) := by
    ext w
    simp only [S,T,P,Finset.mem_filter,SimpleGraph.mem_neighborFinset,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,y,rfl,hy⟩
      exact ⟨y,⟨(e _ _).mp h,hy⟩,rfl⟩
    · rintro ⟨y,⟨h,hy⟩,rfl⟩
      exact ⟨(e _ _).mpr h,y,rfl,hy⟩
  have img : T.image slot =
      Finset.univ.filter fun v => active (marked s i) v ∧ inside (marked s i) (slot x) v := by
    ext v
    simp only [Finset.mem_image,T,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨he ▸ live s y,(localEdge d x y he.symm).mp hy⟩
    · rintro ⟨hv,hi⟩
      obtain ⟨y,hy,rfl⟩ := realize s i _ hv
      exact ⟨y,⟨(localEdge d x y hy.symm).mpr hi,hy⟩,rfl⟩
  have hin : Set.InjOn slot (T : Set (Core n t)) := by
    intro y hy z hz
    exact slotInj ((Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2.2.symm)
  let U := S.filter fun w => ¬ P w
  have mem (z : Total n t) : r z ∈ U ↔ edge C (loc n t) (.inl x) z ∧
      ¬ ∃ y, z = .inl y ∧ owner s y = owner s x := by
    simp only [U,S,P,i,Finset.mem_filter,SimpleGraph.mem_neighborFinset,e _ _,r.injective.eq_iff]
  have out : U.card = if extra (slot x) then 1 else 0 := by
    obtain ⟨ha,hb⟩ := external d x
    split
    · rename_i h
      obtain ⟨z,hz,hu⟩ := hb h
      apply Finset.card_eq_one_iff_existsUnique.mpr
      refine ⟨r z,(mem z).mpr hz,?_⟩
      intro w hw
      obtain ⟨v,rfl⟩ := r.surjective w
      exact congrArg r (hu v ((mem v).mp hw))
    · rename_i h
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨v,rfl⟩ := r.surjective w
      exact h (ha v ((mem v).mp hw))
  have inj : Function.Injective (fun y : Core n t => r (.inl y)) :=
    fun _ _ h => Sum.inl.inj (r.injective h)
  have splitCard : (S.filter P).card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not P
  change S.card = 3
  rw [← splitCard,inner,Finset.card_image_of_injective _ inj,
    ← Finset.card_image_iff.mpr hin,img,out]
  exact localCount _ _ (live s x)

private lemma cornerDegree (e : attached C J r) [DecidableRel J.Adj] (p : Corn t) :
    J.degree (r (.inr p)) = 3 := by
  let g := fun b : Fin 3 => r (.inr (p.1,b))
  have inj : Function.Injective g := by
    intro b c h
    exact congrArg Prod.snd (Sum.inr.inj (r.injective h))
  have h : J.neighborFinset (r (.inr p)) =
      insert (r (.inl (.inr p))) ((Finset.univ.erase p.2).image g) := by
    ext w
    obtain ⟨z,rfl⟩ := r.surjective w
    rw [SimpleGraph.mem_neighborFinset,e _ _]
    rcases z with y|⟨j,b⟩
    · simp [edge,g,loc,eq_comm]; rfl
    · change (p.1 = j ∧ p.2 ≠ b) ↔ _
      rw [Finset.mem_insert,Finset.mem_image]
      constructor
      · rintro ⟨rfl,hb⟩
        exact Or.inr ⟨b,Finset.mem_erase.mpr ⟨hb.symm,Finset.mem_univ _⟩,rfl⟩
      · rintro (he|⟨c,hc,he⟩)
        · cases r.injective he
        · have hp : (p.1,c) = (j,b) := Sum.inr.inj (r.injective he)
          have hcb : c = b := congrArg Prod.snd hp
          subst c
          exact ⟨congrArg Prod.fst hp,(Finset.mem_erase.mp hc).1.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,Finset.card_insert_of_notMem
    (by simp [g]),Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem
    (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

private lemma bridgeCut (e : attached C J r) (ht : tour C)
    (hn : 3 ≤ Fintype.card (Core n t)) (P : Fin m → Prop)
    (uniqueCut : ∀ x y u v, J.Adj x y → J.Adj u v → P x → ¬ P y → P u → ¬ P v →
      x = u ∧ y = v) : ∀ x y, P x → P y := by
  classical
  obtain ⟨f,ha,hs⟩ := ht
  let Q := fun z => P (r (.inl z))
  have adj (z) : J.Adj (r (.inl z)) (r (.inl (f z))) := (e _ _).mpr (ha z)
  have same (x y) (hx : Q x) : Q y := by
    by_contra hy
    have out : ∃ z, Q z ∧ ¬ Q (f z) := by
      by_contra! h
      exact hy (hs Q h x hx y)
    have back : ∃ z, ¬ Q z ∧ Q (f z) := by
      by_contra! h
      exact hs (fun z => ¬ Q z) h y hy x hx
    obtain ⟨z,hz,hz'⟩ := out
    obtain ⟨w,hw,hw'⟩ := back
    obtain ⟨h,k⟩ := uniqueCut _ _ _ _ (adj z) (adj w).symm hz hz' hw' hw
    have h₁ := Sum.inl.inj (r.injective h)
    have h₂ := Sum.inl.inj (r.injective k)
    exact noReturn hn hs z (by rw [h₂,← h₁])
  have agree (p : Corn t) : P (r (.inr p)) ↔ Q (.inr p) := by
    let q : Corn t := (p.1,if p.2 = 0 then 1 else 0)
    have ne : p.2 ≠ q.2 := by
      change p.2 ≠ if p.2 = 0 then 1 else 0
      split <;> omega
    have np : p ≠ q := fun h => ne (congrArg Prod.snd h)
    have link (u : Corn t) : J.Adj (r (.inr u)) (r (.inl (.inr u))) := (e _ _).mpr rfl
    have peer : J.Adj (r (.inr p)) (r (.inr q)) := (e _ _).mpr ⟨rfl,ne⟩
    constructor
    · intro h
      by_contra k
      by_cases hq : P (r (.inr q))
      · have he := uniqueCut _ _ _ _ (link p) (link q) h k hq (fun h' => k (same _ _ h'))
        exact np (Sum.inr.inj (r.injective he.1))
      · have he := uniqueCut _ _ _ _ (link p) peer h k h hq
        cases r.injective he.2
    · intro h
      by_contra k
      by_cases hq : P (r (.inr q))
      · have he := uniqueCut _ _ _ _ (link p).symm peer.symm h k hq k
        cases r.injective he.1
      · have he := uniqueCut _ _ _ _ (link p).symm (link q).symm h k (same _ _ h) hq
        exact np (Sum.inr.inj (r.injective he.2))
  have rep (w) : ∃ z, P w ↔ Q z := by
    obtain ⟨x,rfl⟩ := r.surjective w
    cases x with
    | inl z => exact ⟨z,Iff.rfl⟩
    | inr p => exact ⟨_,agree p⟩
  intro x y hx
  obtain ⟨u,hu⟩ := rep x
  obtain ⟨v,hv⟩ := rep y
  exact hv.mpr (same u v (hu.mp hx))

private lemma outputAdmissible (d : Copies G a s C) (e : attached C J r)
    (ht : tour C) (hn : 3 ≤ Fintype.card (Core n t)) : admissible J := by
  classical
  constructor
  · intro w
    obtain ⟨z,rfl⟩ := r.surjective w
    cases z with
    | inl x => exact coreDegree d e x
    | inr p => exact cornerDegree e p
  · intro b
    induction b using Sym2.inductionOn with
    | hf u v =>
      intro _ hb
      apply SimpleGraph.isBridge_iff.mp hb
      let P := (J.deleteEdges {s(u,v)}).Reachable u
      have one (x y) (h : J.Adj x y) (hx : P x) (hy : ¬ P y) : s(x,y) = s(u,v) := by
        by_contra he
        have hadj : (J.deleteEdges {s(u,v)}).Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨h,by simpa using he⟩
        exact hy (SimpleGraph.Reachable.trans hx hadj.reachable)
      refine bridgeCut e ht hn P ?_ u v (SimpleGraph.Reachable.refl _)
      intro x y z w h k hx hy hz hw
      rcases Sym2.eq_iff.mp ((one x y h hx hy).trans (one z w k hz hw).symm) with hh|hh
      · exact hh
      · exact (hw (hh.1 ▸ hx)).elim

end Output

section Isolation

variable {n t m : ℕ} {G : SimpleGraph (Fin n)} {C : SimpleGraph (Core n t)}
  {a : Fin n → Fin 3 → Fin n} {s : Corn t ↪ Fin n}
  {J : SimpleGraph (Fin m)} {r : Total n t ≃ Fin m}

private def body (r : Total n t ≃ Fin m) :=
  Finset.univ.image (fun x : Core n t => r (.inl x))

private lemma inBody (r : Total n t ≃ Fin m) (x : Core n t) : r (.inl x) ∈ body r :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

private lemma outside (r : Total n t ≃ Fin m) (p : Corn t) : r (.inr p) ∉ body r := by
  simp [body]

private lemma bodySize (r : Total n t ≃ Fin m) : (body r).card = 5*n + 3*t := by
  have inj : Function.Injective (fun x : Core n t => r (.inl x)) :=
    fun _ _ h => Sum.inl.inj (r.injective h)
  unfold body
  rw [Finset.card_image_of_injective _ inj,
    Finset.card_univ,coreCard]

private lemma isolate (h : hardnessLemmas) (d : Copies G a s C) (e : attached C J r)
    (x : Core n t) (y z : Fin m) (ha : J.Adj (r (.inl x)) y)
    (hb : J.Adj y z) (hc : J.Adj z (r (.inl x))) : False := by
  let b := Fintype.equivFin (Core n t)
  let L := SimpleGraph.comap b.symm C
  let l := (loc n t).trans b.toEmbedding
  let f : Total n t → Fin (Fintype.card (Core n t)) ⊕ Corn t := Sum.map b id
  have tr (u v) (hu : J.Adj (r u) (r v)) : edge L l (f u) (f v) := by
    have hp := (e u v).mp hu
    cases u <;> cases v <;> simpa [edge,L,l,f] using hp
  have nt : ∀ i j k, L.Adj i j → L.Adj j k → L.Adj k i → False :=
    fun i j k => noTri d (b.symm i) (b.symm j) (b.symm k)
  obtain ⟨u,rfl⟩ := r.surjective y
  obtain ⟨v,rfl⟩ := r.surjective z
  obtain ⟨_,_,_,_,he,_⟩ := h.2 _ t L l nt _ _ _
    (tr _ _ ha) (tr _ _ hb) (tr _ _ hc)
  cases he

private lemma coverOutside (e : attached C J r) :
    TriangleCover J (Finset.univ \ body r) := by
  let g := fun i : Fin t => fun b : Fin 3 => r (.inr (i,b))
  let B := fun i => Finset.univ.image (g i)
  let block := fun x => Sum.elim (fun _ => ∅) (fun p : Corn t => B p.1) (r.symm x)
  refine ⟨block,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := r.surjective x
  rcases z with u|⟨i,b⟩
  · exact ((Finset.mem_sdiff.mp hx).2 (inBody r u)).elim
  have eq (i b) : block (r (.inr (i,b))) = B i := by simp [block]
  rw [eq]
  have inj : Function.Injective (g i) := fun _ _ he =>
    congrArg Prod.snd (Sum.inr.inj (r.injective he))
  refine ⟨⟨?_,?_⟩,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,?_,?_⟩
  · unfold B
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · intro u hu v hv hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
    exact (e _ _).mpr ⟨rfl,fun h => hne (congrArg (g i) h)⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside r _⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact eq _ _

private lemma bodyForced (h : hardnessLemmas) (d : Copies G a s C) (e : attached C J r)
    (b : Finset (Fin m)) (hc : CycleOn J (5*n+3*t) b)
    (ht : TriangleCover J (Finset.univ \ b)) : b = body r := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [bodySize,cycleCard hc])
  intro w hw
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
  by_contra hn
  obtain ⟨f,hf⟩ := ht
  obtain ⟨⟨hk,ha⟩,hm,_⟩ := hf _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  obtain ⟨u,v,z,huv,huz,hvz,hb⟩ := Finset.card_eq_three.mp hk
  have h₁ := ha u (by rw [hb]; simp) v (by rw [hb]; simp) huv
  have h₂ := ha v (by rw [hb]; simp) z (by rw [hb]; simp) hvz
  have h₃ := ha z (by rw [hb]; simp) u (by rw [hb]; simp) huz.symm
  rw [hb] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact isolate h d e x _ _ h₁ h₂ h₃
  · exact isolate h d e x _ _ h₂ h₃ h₁
  · exact isolate h d e x _ _ h₃ h₁ h₂

private lemma bodyCycle (e : attached C J r) (hn : 3 < 5*n + 3*t) :
    CycleOn J (5*n + 3*t) (body r) ↔ tour C := by
  let g := fun x : Core n t => r (.inl x)
  have inj : Function.Injective g := fun _ _ h => Sum.inl.inj (r.injective h)
  have rel (x y) : J.Adj (g x) (g y) ↔ C.Adj x y := e _ _
  constructor
  · intro h
    obtain ⟨p,_,hp,_,hd,he⟩ := cycleList.mp h
    have ex (l : List (Fin m)) (hl : ∀ w ∈ l, w ∈ body r) : ∃ q, List.map g q = l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons w l ih =>
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hl w (by simp))
        obtain ⟨q,rfl⟩ := ih fun v hv => hl v (by simp [hv])
        exact ⟨x :: q,rfl⟩
    obtain ⟨q,rfl⟩ := ex p fun w hw => hp ▸ List.mem_toFinset.mpr hw
    apply tourOfList ((List.nodup_map_iff inj).mp hd) _ ((mapRing q g rel).mp he)
    intro x
    have hx : g x ∈ (q.map g).toFinset := by rw [hp]; exact inBody r x
    obtain ⟨y,hy,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (inj hh) ▸ hy
  · intro h
    have h₃ : 3 ≤ Fintype.card (Core n t) := by rw [coreCard]; omega
    obtain ⟨p,hl,hp,hk,hd,he⟩ := cycleList.mp (tourCycle h h₃)
    exact cycleList.mpr ⟨p.map g,by rw [List.length_map,hl,coreCard],
      by
        ext w
        have hu (x) : x ∈ p := List.mem_toFinset.mp (by rw [hp]; simp)
        simp [body,g,hu],by simpa using hk,
      hd.map inj,(mapRing p g rel).mpr he⟩

private lemma factorTour (h : hardnessLemmas) (d : Copies G a s C) (e : attached C J r)
    (hn : 3 < 5*n+3*t) (hm : m = 5*n+3*t+3*t) :
    specifiedFactor J (List.replicate t 3 ++ [5*n+3*t]) ↔ tour C := by
  rw [factorMixed (shapeNormal _ _ hn) (by rw [shapeSum,hm]; omega)]
  have hf : (List.replicate t 3 ++ [5*n+3*t]).filter (fun k => k ≠ 3) = [5*n+3*t] := by
    simp [List.filter_replicate,hn.ne']
  rw [hf]
  constructor
  · rintro ⟨bs,⟨hb,_⟩,ht⟩
    obtain ⟨b,l,hc,hl,rfl⟩ := List.forall₂_cons_left_iff.mp hb
    cases hl
    have hh : TriangleCover J (Finset.univ \ b) := by simpa [remaining] using ht
    rw [bodyForced h d e b hc hh] at hc
    exact (bodyCycle e hn).mp hc
  · intro ht
    exact ⟨[body r],⟨.cons ((bodyCycle e hn).mpr ht) .nil,by simp⟩,
      by simpa [remaining] using coverOutside e⟩

end Isolation

private def source (t : ℕ) : Set Word :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    3*t ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G [] ∧
      CycleOn G n Finset.univ}

private lemma sourceCycle {n t : ℕ} {G : SimpleGraph (Fin n)}
    (h : encodeGraph n G [] ∈ source t) : tour G := by
  obtain ⟨m,J,_,_,_,he,hc⟩ := h
  exact graphTransport he (fun _ K _ => tour K) (cycleTour hc)

private lemma targetFactor {n t : ℕ} {G : SimpleGraph (Fin n)} {ls : List ℕ}
    (h : encodeGraph n G ls ∈ factorLanguage (trianglesAndOne t)) :
    specifiedFactor G ls := by
  obtain ⟨m,J,k,he,_,_,_,_,hc⟩ := h
  exact graphTransport he (fun _ K l => specifiedFactor K l) hc

private lemma gadgetReduction (h4 : H4) (h : hardnessLemmas) (t : ℕ) (ht : 1 ≤ t) :
    polyManyOne (source t) (factorLanguage (trianglesAndOne t)) := by
  classical
  obtain ⟨f,hf,hh⟩ := h4 t ht
  refine ⟨f,hf,fun x => ?_⟩
  let ok := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    3*t ≤ n ∧ admissible G ∧ G.Connected ∧ x = encodeGraph n G []
  by_cases hx : ∃ n G, ok n G
  · obtain ⟨n,G,hg⟩ := hx
    obtain ⟨a,s,C,J,r,hp,ho,hu,hs,he,hf'⟩ := (hh x).2 n G hg
    have d : Copies G a s C := ⟨hp,ho,hu,hs⟩
    have e : attached C J r := he
    obtain ⟨hn,ha,hc,hx⟩ := hg
    have hn' : 3 ≤ n := by omega
    have hk : 3 < 5*n+3*t := by omega
    rw [hf']
    constructor
    · intro hsrc
      rw [hx] at hsrc
      have tourC := liftTour d hn' (sourceCycle hsrc)
      exact ⟨_,J,_,rfl,shapeNormal t _ hk,by rw [shapeSum]; omega,⟨_,hk,rfl⟩,
        outputAdmissible d e tourC (by rw [coreCard]; omega),
        (factorTour h d e hk rfl).mpr tourC⟩
    · intro htar
      have tourC := (factorTour h d e hk rfl).mp (targetFactor htar)
      exact ⟨n,G,hn,ha,hc,hx,by
        simpa using tourCycle (contractTour d hn' tourC) (by simpa using hn')⟩
  · rw [(hh x).1 hx]
    constructor
    · rintro ⟨n,G,hn,ha,hc,he,_⟩
      exact (hx ⟨n,G,hn,ha,hc,he⟩).elim
    · exact fun htar => (emptyReject _ htar).elim

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_241958_R1.H3 := by
  intro h1 h2 h3 h4
  refine ⟨boundedResult h1,?_⟩
  intro h t ht
  refine ⟨certificateNP h2 t ht,?_⟩
  intro A hA
  exact polyManyOne_trans (h3 (3*t) A hA) (gadgetReduction h4 h t ht)

end OMA.R_mo_241958_R1_H3_R1
