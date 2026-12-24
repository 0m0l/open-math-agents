import OMAReductions.R_opg_p_vs_np_R9

-- Credit: @mcmorrod-web

/-!
Proof of `OMA.R_opg_p_vs_np_R9.H3`: given a polynomial-time decider `D`, a target Boolean `b`, and
a fixed bitstring `a`, the function `fun x => if D x = b then a else x` is computable in polynomial
time by a `FinTM2`.

Construction: host stacks `io = .inl false` (both `k₀` and `k₁`) and `bak = .inl true` sit
alongside the callee stacks `.inr k` of `D`'s machine `M`.
1. `lRev1`: move `x` from `io` to `bak` (reversed) in `|x| + 1` steps.
2. `lRev2`: move `bak` back to `io` (restoring `x`) while also copying `x` (via
   `M.inputAlphabet.invFun`) onto `.inr M.tm.k₀` in `|x| + 1` steps.
3. Run embedded `M` on `.inr` stacks in `≤ M.time.eval |x|` steps, leaving `io = x` untouched.
4. `lFinish`: pop `M`'s single-bit output from `.inr M.tm.k₁` (clearing all callee stacks); if
   `D x ≠ b`, halt immediately with `io = x`; if `D x = b`, jump to `lClear`.
5. `lClear`: empty `io` in `|x| + 1` steps, then push `a` onto `io` and halt.
Total time bound: `M.time + 3 * X + 4`.
-/

namespace OMA.P_opg_p_vs_np_R9_H3

open Computability OMA.S_opg_p_vs_np StateTransition Turing

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

private lemma iterate_bind_trans {α : Type*} {f : α → Option α} {a b c : α} {m n : ℕ}
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

private def pushList {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | c :: cs, q => pushList k cs (.push k (fun _ => c) q)

private lemma stepAux_pushList {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k', List (Γ k')) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l ++ S k)) := by
  induction l generalizing q with
  | nil =>
      simp [pushList]
  | cons c cs ih =>
      simp only [pushList]
      rw [ih (.push k (fun _ => c) q)]
      simp [TM2.stepAux]

private abbrev H3Γ (tm : FinTM2) : Bool ⊕ tm.K → Type
  | .inl _ => Bool
  | .inr k => tm.Γ k

private def mkStk {tm : FinTM2} (io bak : List Bool)
    (S_M : ∀ k : tm.K, List (tm.Γ k)) : ∀ k : Bool ⊕ tm.K, List (H3Γ tm k)
  | .inl false => io
  | .inl true => bak
  | .inr k => S_M k

private lemma update_mkStk_io {tm : FinTM2} (io io' bak : List Bool)
    (S_M : ∀ k : tm.K, List (tm.Γ k)) :
    Function.update (mkStk io bak S_M) (.inl false) io' = mkStk io' bak S_M := by
  funext x
  cases x with
  | inl b => cases b <;> simp [mkStk, Function.update]
  | inr k => simp [mkStk, Function.update]

private lemma update_mkStk_bak {tm : FinTM2} (io bak bak' : List Bool)
    (S_M : ∀ k : tm.K, List (tm.Γ k)) :
    Function.update (mkStk io bak S_M) (.inl true) bak' = mkStk io bak' S_M := by
  funext x
  cases x with
  | inl b => cases b <;> simp [mkStk, Function.update]
  | inr k => simp [mkStk, Function.update]

private lemma update_mkStk_inr {tm : FinTM2} (io bak : List Bool)
    (S_M : ∀ k : tm.K, List (tm.Γ k)) (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (mkStk io bak S_M) (.inr k) l =
      mkStk io bak (Function.update S_M k l) := by
  funext x
  cases x with
  | inl b => cases b <;> simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

private def embedStmt {tm : FinTM2} :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (H3Γ tm) (Fin 4 ⊕ tm.Λ) (Option Bool × tm.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt q₁) (embedStmt q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun _ => .inl 2)

private lemma stepAux_embedStmt {tm : FinTM2}
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (vH : Option Bool) (vM : tm.σ)
    (io bak : List Bool) (S_M : ∀ k : tm.K, List (tm.Γ k)) :
    let r := TM2.stepAux q vM S_M
    TM2.stepAux (embedStmt q) (vH, vM) (mkStk io bak S_M) =
      ⟨some (r.l.elim (.inl 2) .inr), (vH, r.var), mkStk io bak r.stk⟩ := by
  induction q generalizing vM S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih vM (Function.update S_M k (f vM :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f vM (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f vM (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f vM) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f vM
      · exact ih₂ vM S_M
      · exact ih₁ vM S_M
  | goto f =>
      simp [embedStmt, TM2.stepAux]
  | halt =>
      simp [embedStmt, TM2.stepAux]

private lemma iterate_step_embed {tm : FinTM2}
    (m_host : Fin 4 ⊕ tm.Λ → TM2.Stmt (H3Γ tm) (Fin 4 ⊕ tm.Λ) (Option Bool × tm.σ))
    (hm : ∀ l : tm.Λ, m_host (.inr l) = embedStmt (tm.m l))
    (vH : Option Bool) (io bak : List Bool) :
    ∀ (steps : ℕ) (l : tm.Λ) (vM vM' : tm.σ) (S_M S_M' : ∀ k : tm.K, List (tm.Γ k)),
      (flip bind tm.step)^[steps] (some ⟨some l, vM, S_M⟩) = some ⟨none, vM', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (vH, vM), mkStk io bak S_M⟩) =
        some ⟨some (.inl 2), (vH, vM'), mkStk io bak S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l vM vM' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l vM vM' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind tm.step)^[steps] (tm.step ⟨some l, vM, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (vH, vM), mkStk io bak S_M⟩) = _
      have hMstep : tm.step ⟨some l, vM, S_M⟩ = some (TM2.stepAux (tm.m l) vM S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (vH, vM), mkStk io bak S_M⟩ =
          some (TM2.stepAux (embedStmt (tm.m l)) (vH, vM) (mkStk io bak S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (tm.m l) vH vM io bak S_M]
      rcases hr : TM2.stepAux (tm.m l) vM S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind tm.step)^[steps'] (tm.step ⟨none, rv, rs⟩) = _ at h
              have hnone : tm.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv vM' rs S_M' h

private def h3Prog {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) :
    Fin 4 ⊕ M.tm.Λ → TM2.Stmt (H3Γ M.tm) (Fin 4 ⊕ M.tm.Λ) (Option Bool × M.tm.σ)
  | .inr l => embedStmt (M.tm.m l)
  | .inl 0 =>
      .pop (.inl false) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (.inl true) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2)) (.goto (fun _ => .inl 0))))
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inl 1))))
  | .inl 1 =>
      .pop (.inl true) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (.inl false) (fun s => s.1.getD false)
            (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.1.getD false))
              (.load (fun s => (none, s.2)) (.goto (fun _ => .inl 1)))))
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inr M.tm.main))))
  | .inl 2 =>
      .pop (.inr M.tm.k₁) (fun s o => (o.map M.outputAlphabet, s.2))
        (.branch (fun s => s.1 == some b)
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inl 3)))
          (.load (fun s => (none, s.2)) .halt))
  | .inl 3 =>
      .pop (.inl false) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inl 3)))
          (.load (fun s => (none, s.2)) (pushList (.inl false) a .halt)))

private def h3TM {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) : FinTM2 :=
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  { K := Bool ⊕ M.tm.K
    k₀ := .inl false
    k₁ := .inl false
    Γ := H3Γ M.tm
    Λ := Fin 4 ⊕ M.tm.Λ
    main := .inl 0
    σ := Option Bool × M.tm.σ
    initialState := (none, M.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := h3Prog M b a }

private lemma initList_h3TM {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a x : List Bool) :
    initList (h3TM M b a) x =
      ⟨some (.inl 0), (none, M.tm.initialState), mkStk x [] (fun _ => [])⟩ := by
  unfold initList
  dsimp only [h3TM]
  congr 1
  funext k
  cases k with
  | inl c => cases c <;> simp [mkStk] <;> rfl
  | inr k' => simp [mkStk]

private lemma haltList_h3TM {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a res : List Bool) :
    haltList (h3TM M b a) res =
      ⟨none, (none, M.tm.initialState), mkStk res [] (fun _ => [])⟩ := by
  unfold haltList
  dsimp only [h3TM]
  congr 1
  funext k
  cases k with
  | inl c => cases c <;> simp [mkStk] <;> rfl
  | inr k' => simp [mkStk]

private lemma initList_nil_stk (tm : FinTM2) :
    (initList tm []).stk = fun _ => [] := by
  funext k
  unfold initList
  dsimp only
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma update_initList_stk {tm : FinTM2} (l : List (tm.Γ tm.k₀)) (g : tm.Γ tm.k₀) :
    Function.update (initList tm l).stk tm.k₀ (g :: (initList tm l).stk tm.k₀) =
      (initList tm (g :: l)).stk := by
  funext k
  by_cases hk : k = tm.k₀
  · subst hk; simp [initList, Function.update]
  · simp [initList, Function.update, hk]

private lemma clear_haltList_stk {tm : FinTM2} (g : tm.Γ tm.k₁) :
    Function.update (haltList tm [g]).stk tm.k₁ ((haltList tm [g]).stk tm.k₁).tail =
      fun _ => [] := by
  funext k
  by_cases hk : k = tm.k₁
  · subst hk; simp [haltList, Function.update]
  · simp [haltList, Function.update, hk]

private lemma phase_rev1 {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) (vM : M.tm.σ) (S_M : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ (xs acc : List Bool),
      (flip bind (h3TM M b a).step)^[xs.length + 1]
          (some ⟨some (.inl 0), (none, vM), mkStk xs acc S_M⟩) =
        some ⟨some (.inl 1), (none, vM), mkStk [] (xs.reverse ++ acc) S_M⟩ := by
  intro xs
  induction xs with
  | nil =>
      intro acc
      change (h3TM M b a).step ⟨some (.inl 0), (none, vM), mkStk [] acc S_M⟩ = _
      change some (TM2.stepAux (h3Prog M b a (.inl 0)) (none, vM) (mkStk [] acc S_M)) = _
      congr 1
      simp only [h3Prog, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false, List.reverse_nil, List.nil_append]
      erw [update_mkStk_io]
      rfl
  | cons c cs ih =>
      intro acc
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]
      have hstep : (h3TM M b a).step ⟨some (.inl 0), (none, vM), mkStk (c :: cs) acc S_M⟩ =
          some ⟨some (.inl 0), (none, vM), mkStk cs (c :: acc) S_M⟩ := by
        change some (TM2.stepAux (h3Prog M b a (.inl 0)) (none, vM) (mkStk (c :: cs) acc S_M)) = _
        congr 1
        simp only [h3Prog, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        erw [update_mkStk_io]
        simp only [mkStk]
        erw [update_mkStk_bak]
        rfl
      change (flip bind (h3TM M b a).step)^[cs.length + 1]
        ((h3TM M b a).step ⟨some (.inl 0), (none, vM), mkStk (c :: cs) acc S_M⟩) = _
      rw [hstep]
      simpa [List.reverse_cons] using ih (c :: acc)

private lemma phase_rev2 {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) (vM : M.tm.σ) :
    ∀ (bak io : List Bool) (accM : List (M.tm.Γ M.tm.k₀)),
      (flip bind (h3TM M b a).step)^[bak.length + 1]
          (some ⟨some (.inl 1), (none, vM), mkStk io bak (initList M.tm accM).stk⟩) =
        some ⟨some (.inr M.tm.main), (none, vM),
          mkStk (bak.reverse ++ io) []
            (initList M.tm ((bak.map M.inputAlphabet.invFun).reverse ++ accM)).stk⟩ := by
  intro bak
  induction bak with
  | nil =>
      intro io accM
      change (h3TM M b a).step
        ⟨some (.inl 1), (none, vM), mkStk io [] (initList M.tm accM).stk⟩ = _
      change some (TM2.stepAux (h3Prog M b a (.inl 1)) (none, vM)
        (mkStk io [] (initList M.tm accM).stk)) = _
      congr 1
      simp only [h3Prog, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false, List.map_nil, List.reverse_nil, List.nil_append]
      erw [update_mkStk_bak]
      rfl
  | cons c cs ih =>
      intro io accM
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]
      have hstep : (h3TM M b a).step
          ⟨some (.inl 1), (none, vM), mkStk io (c :: cs) (initList M.tm accM).stk⟩ =
          some ⟨some (.inl 1), (none, vM),
            mkStk (c :: io) cs (initList M.tm (M.inputAlphabet.invFun c :: accM)).stk⟩ := by
        change some (TM2.stepAux (h3Prog M b a (.inl 1)) (none, vM)
          (mkStk io (c :: cs) (initList M.tm accM).stk)) = _
        congr 1
        simp only [h3Prog, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        erw [update_mkStk_bak]
        simp only [mkStk]
        erw [update_mkStk_io]
        simp only [mkStk]
        erw [update_mkStk_inr]
        rw [update_initList_stk]
        rfl
      change (flip bind (h3TM M b a).step)^[cs.length + 1]
        ((h3TM M b a).step
          ⟨some (.inl 1), (none, vM), mkStk io (c :: cs) (initList M.tm accM).stk⟩) = _
      rw [hstep]
      simpa [List.map_cons, List.reverse_cons] using ih (c :: io) (M.inputAlphabet.invFun c :: accM)

private lemma phase_clear {D : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool D)
    (b : Bool) (a : List Bool) (vM : M.tm.σ) :
    ∀ (xs : List Bool),
      (flip bind (h3TM M b a).step)^[xs.length + 1]
          (some ⟨some (.inl 3), (none, vM), mkStk xs [] (fun _ => [])⟩) =
        some ⟨none, (none, vM), mkStk a [] (fun _ => [])⟩ := by
  intro xs
  induction xs with
  | nil =>
      change (h3TM M b a).step ⟨some (.inl 3), (none, vM), mkStk [] [] (fun _ => [])⟩ = _
      change some (TM2.stepAux (h3Prog M b a (.inl 3)) (none, vM)
        (mkStk [] [] (fun _ => []))) = _
      congr 1
      simp only [h3Prog, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false]
      erw [update_mkStk_io]
      rw [stepAux_pushList]
      simp only [TM2.stepAux, mkStk, List.append_nil]
      erw [update_mkStk_io]
      rfl
  | cons c cs ih =>
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]
      have hstep : (h3TM M b a).step
          ⟨some (.inl 3), (none, vM), mkStk (c :: cs) [] (fun _ => [])⟩ =
          some ⟨some (.inl 3), (none, vM), mkStk cs [] (fun _ => [])⟩ := by
        change some (TM2.stepAux (h3Prog M b a (.inl 3)) (none, vM)
          (mkStk (c :: cs) [] (fun _ => []))) = _
        congr 1
        simp only [h3Prog, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true]
        erw [update_mkStk_io]
        rfl
      change (flip bind (h3TM M b a).step)^[cs.length + 1]
        ((h3TM M b a).step ⟨some (.inl 3), (none, vM), mkStk (c :: cs) [] (fun _ => [])⟩) = _
      rw [hstep]
      exact ih

theorem proof_H3 : OMA.R_opg_p_vs_np_R9.H3 := by
  rintro D ⟨M⟩ b a
  let timePoly : Polynomial ℕ := M.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  refine ⟨⟨⟨h3TM M b a, Equiv.refl Bool, Equiv.refl Bool⟩, timePoly, fun x => ?_⟩⟩
  have h1 : (flip bind (h3TM M b a).step)^[x.length + 1]
      (some (initList (h3TM M b a) x)) =
      some ⟨some (.inl 1), (none, M.tm.initialState),
        mkStk [] x.reverse (initList M.tm []).stk⟩ := by
    refine (congrArg (fun c => (flip bind (h3TM M b a).step)^[x.length + 1] (some c))
      (initList_h3TM M b a x)).trans ?_
    rw [initList_nil_stk]
    simpa [List.append_nil] using
      phase_rev1 M b a M.tm.initialState (fun _ => []) x []
  have h2 : (flip bind (h3TM M b a).step)^[x.length + 1]
      (some ⟨some (.inl 1), (none, M.tm.initialState),
        mkStk [] x.reverse (initList M.tm []).stk⟩) =
      some ⟨some (.inr M.tm.main), (none, M.tm.initialState),
        mkStk x [] (initList M.tm (x.map M.inputAlphabet.invFun)).stk⟩ := by
    have h2' := phase_rev2 M b a M.tm.initialState x.reverse [] []
    simpa [List.length_reverse, List.append_nil, List.map_reverse] using h2'
  have hM := M.outputsFun x
  have hMsteps : (flip bind M.tm.step)^[hM.steps]
      (some ⟨some M.tm.main, M.tm.initialState,
        (initList M.tm (x.map M.inputAlphabet.invFun)).stk⟩) =
      some ⟨none, M.tm.initialState,
        (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩ := by
    simpa [Computability.encodeBool, initList, haltList] using hM.evals_in_steps
  have h3 : (flip bind (h3TM M b a).step)^[hM.steps]
      (some ⟨some (.inr M.tm.main), (none, M.tm.initialState),
        mkStk x [] (initList M.tm (x.map M.inputAlphabet.invFun)).stk⟩) =
      some ⟨some (.inl 2), (none, M.tm.initialState),
        mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩ :=
    iterate_step_embed (h3Prog M b a) (fun _ => rfl) none x [] hM.steps
      M.tm.main M.tm.initialState M.tm.initialState
      (initList M.tm (x.map M.inputAlphabet.invFun)).stk
      (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk hMsteps
  have h123 := iterate_bind_trans (iterate_bind_trans h1 h2) h3
  have htime : timePoly.eval x.length = M.time.eval x.length + 3 * x.length + 4 := by
    simp [timePoly]
  have hMle : hM.steps ≤ M.time.eval x.length := hM.steps_le_m
  by_cases hDb : D x = b
  · have h4 : (flip bind (h3TM M b a).step)^[1]
        (some ⟨some (.inl 2), (none, M.tm.initialState),
          mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩) =
        some ⟨some (.inl 3), (none, M.tm.initialState), mkStk x [] (fun _ => [])⟩ := by
      change (h3TM M b a).step ⟨some (.inl 2), (none, M.tm.initialState),
        mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩ = _
      change some (TM2.stepAux (h3Prog M b a (.inl 2)) (none, M.tm.initialState)
        (mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk)) = _
      congr 1
      simp only [h3Prog, TM2.stepAux, mkStk]
      have hhead : ((haltList M.tm [M.outputAlphabet.invFun (D x)]).stk M.tm.k₁).head? =
          some (M.outputAlphabet.invFun (D x)) := by
        simp [haltList]
      erw [hhead]
      have hinv : M.outputAlphabet (M.outputAlphabet.invFun (D x)) = D x :=
        M.outputAlphabet.right_inv (D x)
      simp only [Option.map_some]
      rw [hinv, hDb]
      simp only [beq_self_eq_true, cond_true]
      erw [update_mkStk_inr]
      erw [clear_haltList_stk]
      rfl
    have h5 : (flip bind (h3TM M b a).step)^[x.length + 1]
        (some ⟨some (.inl 3), (none, M.tm.initialState), mkStk x [] (fun _ => [])⟩) =
        some (haltList (h3TM M b a) a) :=
      (phase_clear M b a M.tm.initialState x).trans
        (congrArg some (haltList_h3TM M b a a).symm)
    exact
      { steps := x.length + 1 + (x.length + 1) + hM.steps + 1 + (x.length + 1)
        evals_in_steps := by
          change (flip bind (h3TM M b a).step)^[x.length + 1 + (x.length + 1) + hM.steps + 1 + (x.length + 1)]
              (some (initList (h3TM M b a) (List.map id x))) =
            some (haltList (h3TM M b a) (List.map id (if D x = b then a else x)))
          erw [List.map_id, List.map_id]
          simp only [hDb, ↓reduceIte]
          exact iterate_bind_trans (iterate_bind_trans h123 h4) h5
        steps_le_m := by
          simp only [id_eq, htime]
          omega }
  · have h4 : (flip bind (h3TM M b a).step)^[1]
        (some ⟨some (.inl 2), (none, M.tm.initialState),
          mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩) =
        some (haltList (h3TM M b a) x) := by
      refine Eq.trans ?_ (congrArg some (haltList_h3TM M b a x).symm)
      change (h3TM M b a).step ⟨some (.inl 2), (none, M.tm.initialState),
        mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk⟩ = _
      change some (TM2.stepAux (h3Prog M b a (.inl 2)) (none, M.tm.initialState)
        (mkStk x [] (haltList M.tm [M.outputAlphabet.invFun (D x)]).stk)) = _
      congr 1
      simp only [h3Prog, TM2.stepAux, mkStk]
      have hhead : ((haltList M.tm [M.outputAlphabet.invFun (D x)]).stk M.tm.k₁).head? =
          some (M.outputAlphabet.invFun (D x)) := by
        simp [haltList]
      erw [hhead]
      have hinv : M.outputAlphabet (M.outputAlphabet.invFun (D x)) = D x :=
        M.outputAlphabet.right_inv (D x)
      have hne : (some (D x) == some b) = false := by
        simp [hDb]
      simp only [Option.map_some, hinv, hne, cond_false]
      erw [update_mkStk_inr]
      erw [clear_haltList_stk]
      rfl
    exact
      { steps := x.length + 1 + (x.length + 1) + hM.steps + 1
        evals_in_steps := by
          change (flip bind (h3TM M b a).step)^[x.length + 1 + (x.length + 1) + hM.steps + 1]
              (some (initList (h3TM M b a) (List.map id x))) =
            some (haltList (h3TM M b a) (List.map id (if D x = b then a else x)))
          erw [List.map_id, List.map_id]
          simp only [hDb, ↓reduceIte]
          exact iterate_bind_trans h123 h4
        steps_le_m := by
          simp only [id_eq, htime]
          omega }

end OMA.P_opg_p_vs_np_R9_H3

theorem OMA.solution : OMA.R_opg_p_vs_np_R9.H3 :=
  OMA.P_opg_p_vs_np_R9_H3.proof_H3
