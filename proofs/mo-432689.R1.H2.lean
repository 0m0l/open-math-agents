import OMAReductions.R_mo_432689_R1

/-!
# Polynomial-time TM2 verifier for the frog game on trees

This file proves `OMA.R_mo_432689_R1.H2` by constructing a finite multi-stack Turing machine
(`Turing.TM2ComputableInPolyTime`) with finite (`Bool`) stack alphabets that verifies instances
`(x, y)` of the frog game on trees:
1. A general structured stack-program DSL `Prog K σ` compiled into `Turing.FinTM2`, with a
   big-step operational semantics `Exec` proved sound with respect to `Turing.TM2OutputsInTime`.
2. A pure boolean verifier `verifyBool (x y : Bits) : Bool` that parses `x` as `(n, r, adjMat)`,
   verifies `G.IsTree` via edge count `2 * (n - 1)` and `n`-step BFS connectivity from `0`,
   parses `y` as `n - 1` legal moves, and simulates the frog game checking `G.dist u v = f u`
   via BFS, proved equivalent to the existential specification in `OMA.R_mo_432689_R1.H2`.
3. Reusable stack subroutines and a complete `Prog` implementation `verifyProg` proved to
   compute `[verifyBool x y]` in polynomial time `O((|paired (x, y)| + 1)^6)`.
-/

namespace OMA.P_mo_432689_R1_H2

open OMA.S_mo_432689 Turing StateTransition

-- ============================================================================
-- PART 1: Structured Stack-Program DSL Compiled to Turing.FinTM2
-- ============================================================================

section TM2Compiler

inductive Prog (K σ : Type) where
  | nop
  | seq (p q : Prog K σ)
  | push (k : K) (f : σ → Bool)
  | pop (k : K) (f : σ → Option Bool → σ)
  | peek (k : K) (f : σ → Option Bool → σ)
  | load (f : σ → σ)
  | ite (c : σ → Bool) (p q : Prog K σ)
  | while (c : σ → Bool) (body : Prog K σ)

private def Prog.Label {K σ : Type} : Prog K σ → Type
  | .nop => Empty
  | .seq p q => p.Label ⊕ q.Label
  | .push _ _ => Unit
  | .pop _ _ => Unit
  | .peek _ _ => Unit
  | .load _ => Unit
  | .ite _ p q => Unit ⊕ p.Label ⊕ q.Label
  | .while _ body => Unit ⊕ body.Label

private local instance Prog.labelFintype {K σ : Type} : (p : Prog K σ) → Fintype p.Label
  | .nop => inferInstanceAs (Fintype Empty)
  | .seq p q => @instFintypeSum _ _ p.labelFintype q.labelFintype
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ _ => inferInstanceAs (Fintype Unit)
  | .peek _ _ => inferInstanceAs (Fintype Unit)
  | .load _ => inferInstanceAs (Fintype Unit)
  | .ite _ p q =>
      @instFintypeSum _ _ (inferInstanceAs (Fintype Unit))
        (@instFintypeSum _ _ p.labelFintype q.labelFintype)
  | .while _ body =>
      @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) body.labelFintype

private def jumpStmt {K Λ σ : Type} (next : Option Λ) : TM2.Stmt (fun _ : K => Bool) Λ σ :=
  match next with
  | none => .halt
  | some l => .goto (fun _ => l)

private lemma stepAux_jumpStmt {K Λ σ : Type} [DecidableEq K]
    (next : Option Λ) (v : σ) (S : K → List Bool) :
    TM2.stepAux (jumpStmt next) v S = ⟨next, v, S⟩ := by
  cases next <;> rfl

private def Prog.entry {K σ Λ : Type} : (p : Prog K σ) → (p.Label → Λ) → Option Λ → Option Λ
  | .nop, _, next => next
  | .seq p q, emb, next => p.entry (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next)
  | .push _ _, emb, _ => some (emb ())
  | .pop _ _, emb, _ => some (emb ())
  | .peek _ _, emb, _ => some (emb ())
  | .load _, emb, _ => some (emb ())
  | .ite _ _ _, emb, _ => some (emb (Sum.inl ()))
  | .while _ _, emb, _ => some (emb (Sum.inl ()))

private def Prog.emit {K σ Λ : Type} :
    (p : Prog K σ) → (p.Label → Λ) → Option Λ → p.Label → TM2.Stmt (fun _ : K => Bool) Λ σ
  | .nop, _, _, l => Empty.elim l
  | .seq p q, emb, next, Sum.inl l =>
      p.emit (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) l
  | .seq _ q, emb, next, Sum.inr l =>
      q.emit (emb ∘ Sum.inr) next l
  | .push k f, _, next, () => .push k f (jumpStmt next)
  | .pop k f, _, next, () => .pop k f (jumpStmt next)
  | .peek k f, _, next, () => .peek k f (jumpStmt next)
  | .load f, _, next, () => .load f (jumpStmt next)
  | .ite c p q, emb, next, Sum.inl () =>
      .branch c
        (jumpStmt (p.entry (emb ∘ Sum.inr ∘ Sum.inl) next))
        (jumpStmt (q.entry (emb ∘ Sum.inr ∘ Sum.inr) next))
  | .ite _ p _, emb, next, Sum.inr (Sum.inl l) =>
      p.emit (emb ∘ Sum.inr ∘ Sum.inl) next l
  | .ite _ _ q, emb, next, Sum.inr (Sum.inr l) =>
      q.emit (emb ∘ Sum.inr ∘ Sum.inr) next l
  | .while c body, emb, next, Sum.inl () =>
      .branch c
        (jumpStmt (body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ())))))
        (jumpStmt next)
  | .while _ body, emb, _, Sum.inr l =>
      body.emit (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) l

private def Reaches {K Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (c₁ : TM2.Cfg (fun _ : K => Bool) Λ σ) (t : ℕ)
    (c₂ : TM2.Cfg (fun _ : K => Bool) Λ σ) : Prop :=
  (flip bind (TM2.step M))^[t] (some c₁) = some c₂

private lemma reaches_zero {K Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (c : TM2.Cfg (fun _ : K => Bool) Λ σ) : Reaches M c 0 c := rfl

private lemma reaches_step {K Λ σ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c₁ c₂ : TM2.Cfg (fun _ : K => Bool) Λ σ}
    (h : TM2.step M c₁ = some c₂) : Reaches M c₁ 1 c₂ := by
  simp [Reaches, flip, h]

private lemma reaches_trans {K Λ σ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c₁ c₂ c₃ : TM2.Cfg (fun _ : K => Bool) Λ σ} {t₁ t₂ : ℕ}
    (h1 : Reaches M c₁ t₁ c₂) (h2 : Reaches M c₂ t₂ c₃) :
    Reaches M c₁ (t₁ + t₂) c₃ := by
  unfold Reaches at *
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private inductive Exec {K σ : Type} [DecidableEq K] :
    Prog K σ → σ × (K → List Bool) → ℕ → σ × (K → List Bool) → Prop
  | nop (v : σ) (S : K → List Bool) :
      Exec .nop (v, S) 0 (v, S)
  | push (k : K) (f : σ → Bool) (v : σ) (S : K → List Bool) :
      Exec (.push k f) (v, S) 1 (v, Function.update S k (f v :: S k))
  | pop (k : K) (f : σ → Option Bool → σ) (v : σ) (S : K → List Bool) :
      Exec (.pop k f) (v, S) 1 (f v (S k).head?, Function.update S k (S k).tail)
  | peek (k : K) (f : σ → Option Bool → σ) (v : σ) (S : K → List Bool) :
      Exec (.peek k f) (v, S) 1 (f v (S k).head?, S)
  | load (f : σ → σ) (v : σ) (S : K → List Bool) :
      Exec (.load f) (v, S) 1 (f v, S)
  | seq {p q : Prog K σ} {s₀ s₁ s₂ : σ × (K → List Bool)} {t₁ t₂ : ℕ}
      (hp : Exec p s₀ t₁ s₁) (hq : Exec q s₁ t₂ s₂) :
      Exec (.seq p q) s₀ (t₁ + t₂) s₂
  | ite_true {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {t : ℕ} {s' : σ × (K → List Bool)}
      (hc : c v = true) (hp : Exec p (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | ite_false {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {t : ℕ} {s' : σ × (K → List Bool)}
      (hc : c v = false) (hq : Exec q (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | while_false {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool}
      (hc : c v = false) :
      Exec (.while c body) (v, S) 1 (v, S)
  | while_true {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool}
      {s₁ s₂ : σ × (K → List Bool)} {t₁ t₂ : ℕ}
      (hc : c v = true) (hb : Exec body (v, S) t₁ s₁) (hw : Exec (.while c body) s₁ t₂ s₂) :
      Exec (.while c body) (v, S) (1 + t₁ + t₂) s₂

private lemma exec_emit_sound {K σ Λ : Type} [DecidableEq K]
    {p : Prog K σ} {s₁ s₂ : σ × (K → List Bool)} {t : ℕ}
    (hex : Exec p s₁ t s₂) :
    ∀ (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (emb : p.Label → Λ) (next : Option Λ),
      (∀ l : p.Label, M (emb l) = p.emit emb next l) →
      Reaches M ⟨p.entry emb next, s₁.1, s₁.2⟩ t ⟨next, s₂.1, s₂.2⟩ := by
  induction hex with
  | nop v S =>
    intro M emb next _; exact reaches_zero M _
  | push k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | pop k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | peek k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | load f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | @seq p q s₀ s₁ s₂ t₁ t₂ _ _ ihp ihq =>
    intro M emb next hM
    have h1 := ihp M (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) (fun l => hM (Sum.inl l))
    have h2 := ihq M (emb ∘ Sum.inr) next (fun l => hM (Sum.inr l))
    exact reaches_trans h1 h2
  | @ite_true c p q v S t s' hc _ ihp =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨p.entry (emb ∘ Sum.inr ∘ Sum.inl) next, v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, stepAux_jumpStmt]
    have h1 := ihp M (emb ∘ Sum.inr ∘ Sum.inl) next (fun l => hM (Sum.inr (Sum.inl l)))
    exact reaches_trans h0 h1
  | @ite_false c p q v S t s' hc _ ihq =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨q.entry (emb ∘ Sum.inr ∘ Sum.inr) next, v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false, stepAux_jumpStmt]
    have h1 := ihq M (emb ∘ Sum.inr ∘ Sum.inr) next (fun l => hM (Sum.inr (Sum.inr l)))
    exact reaches_trans h0 h1
  | @while_false c body v S hc =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false, stepAux_jumpStmt]
  | @while_true c body v S s₁ s₂ t₁ t₂ hc _ _ ihb ihw =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ()))), v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, stepAux_jumpStmt]
    have h1 := ihb M (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) (fun l => hM (Sum.inr l))
    have h2 := ihw M emb next hM
    exact reaches_trans (reaches_trans h0 h1) h2

private def compileProg {K σ : Type} [DecidableEq K] [Fintype K] [Fintype σ]
    (k₀ k₁ : K) (v₀ : σ) (p : Prog K σ) : FinTM2 where
  K := K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := k₀
  k₁ := k₁
  Γ := fun _ => Bool
  Λ := Unit ⊕ p.Label
  main := Sum.inl ()
  ΛFin := @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) p.labelFintype
  σ := σ
  initialState := v₀
  σFin := inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun l => match l with
    | Sum.inl () => jumpStmt (p.entry Sum.inr none)
    | Sum.inr lp => p.emit Sum.inr none lp

private lemma compileProg_outputs {K σ : Type} [DecidableEq K] [Fintype K] [Fintype σ]
    (k₀ k₁ : K) (v₀ : σ) (p : Prog K σ) (inp out : List Bool) (t bound : ℕ)
    (ht : t + 1 ≤ bound)
    (hex : Exec p (v₀, fun k : K => if k = k₀ then inp else []) t
                  (v₀, fun k : K => if k = k₁ then out else [])) :
    Nonempty (TM2OutputsInTime (compileProg k₀ k₁ v₀ p) inp (some out) bound) := by
  let tm := compileProg k₀ k₁ v₀ p
  have h0 : Reaches tm.m (initList tm inp) 1
      ⟨p.entry Sum.inr none, v₀, fun k : K => if k = k₀ then inp else []⟩ := by
    refine reaches_step ?_
    change some (TM2.stepAux (jumpStmt (p.entry Sum.inr none)) v₀
      (fun k : K => if k = k₀ then inp else [])) = _
    rw [stepAux_jumpStmt]
    rfl
  have h1 : Reaches tm.m ⟨p.entry Sum.inr none, v₀, fun k : K => if k = k₀ then inp else []⟩ t
      (haltList tm out) :=
    exec_emit_sound hex tm.m Sum.inr none (fun _ => rfl)
  have htot : Reaches tm.m (initList tm inp) (1 + t) (haltList tm out) := reaches_trans h0 h1
  exact ⟨⟨⟨1 + t, htot⟩, by dsimp only; omega⟩⟩

end TM2Compiler

-- ============================================================================
-- PART 2: Pure Boolean Verifier & Exact Equivalence with OMA.R_mo_432689_R1.H2
-- ============================================================================

section PureVerify

open scoped Classical

private def parseUnaryAux : Bits → ℕ → Option (ℕ × Bits)
  | [], _ => none
  | false :: rest, acc => some (acc, rest)
  | true :: rest, acc => parseUnaryAux rest (acc + 1)

private def parseUnary (b : Bits) : Option (ℕ × Bits) := parseUnaryAux b 0

private lemma parseUnaryAux_unary (m acc : ℕ) (rest : Bits) :
    parseUnaryAux (unary m ++ rest) acc = some (acc + m, rest) := by
  induction m generalizing acc with
  | zero => simp [unary, parseUnaryAux]
  | succ m ih =>
    have hcons : unary (m + 1) ++ rest = true :: (unary m ++ rest) := by
      simp [unary, List.replicate_succ]
    rw [hcons, parseUnaryAux, ih (acc + 1)]
    congr 2; omega

private lemma parseUnary_unary (m : ℕ) (rest : Bits) :
    parseUnary (unary m ++ rest) = some (m, rest) := by
  simpa [parseUnary] using parseUnaryAux_unary m 0 rest

private lemma parseUnaryAux_eq_some {b rest : Bits} {acc m : ℕ}
    (h : parseUnaryAux b acc = some (m, rest)) :
    acc ≤ m ∧ b = unary (m - acc) ++ rest := by
  induction b generalizing acc with
  | nil => simp [parseUnaryAux] at h
  | cons hd tl ih =>
    cases hd
    · simp only [parseUnaryAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by simp [unary]⟩
    · simp only [parseUnaryAux] at h
      rcases ih h with ⟨hle, htl⟩
      refine ⟨by omega, ?_⟩
      have hsub : m - acc = (m - (acc + 1)) + 1 := by omega
      rw [hsub, unary, List.replicate_succ, List.cons_append]
      congr 1

private lemma parseUnary_eq_some {b rest : Bits} {m : ℕ}
    (h : parseUnary b = some (m, rest)) : b = unary m ++ rest := by
  have := (parseUnaryAux_eq_some h).2
  simpa using this

-- Check if a matrix `mat` of length n*n is loopless and symmetric
private def matGet (n : ℕ) (mat : Bits) (i j : ℕ) : Bool :=
  mat.getD (i * n + j) false

private def checkMatrix (n : ℕ) (mat : Bits) : Bool :=
  decide (mat.length = n * n) &&
  (List.range n).all fun i =>
    !matGet n mat i i &&
    (List.range n).all fun j => decide (matGet n mat i j = matGet n mat j i)

-- Single BFS relaxation step on a Bool array of length n
private def bfsStep (n : ℕ) (mat vis : Bits) : Bits :=
  (List.range n).map fun j =>
    vis.getD j false || (List.range n).any fun i => vis.getD i false && matGet n mat i j

private def bfsIter (n : ℕ) (mat : Bits) : ℕ → Bits → Bits
  | 0, vis => vis
  | k + 1, vis => bfsIter n mat k (bfsStep n mat vis)

private def initVis (n u : ℕ) : Bits :=
  (List.range n).map fun i => decide (i = u)

private def countTrue (b : Bits) : ℕ := b.count true

private def checkTree (n : ℕ) (mat : Bits) : Bool :=
  decide (countTrue mat = 2 * (n - 1)) &&
  (bfsIter n mat n (initVis n 0)).all id

-- Parse exactly k moves (u, v) with u < n, v < n from y
private def parseMoves (n : ℕ) : ℕ → Bits → Option (List (Move n))
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, b =>
    match parseUnary b with
    | none => none
    | some (u, b1) =>
      match parseUnary b1 with
      | none => none
      | some (v, b2) =>
        if hu : u < n then
          if hv : v < n then
            match parseMoves n k b2 with
            | none => none
            | some ws => some ((⟨u, hu⟩, ⟨v, hv⟩) :: ws)
          else none
        else none

-- Simulate frog game on list of frog counts `frogs : List ℕ` (length n)
private def checkDistEq (n : ℕ) (mat : Bits) (u v d : ℕ) : Bool :=
  if d = 0 then false
  else
    let prev := bfsIter n mat (d - 1) (initVis n u)
    let curr := bfsStep n mat prev
    !prev.getD v false && curr.getD v false

private def simMoves (n : ℕ) (mat : Bits) : List ℕ → List (Move n) → Option (List ℕ)
  | frogs, [] => some frogs
  | frogs, (u, v) :: ws =>
    let fu := frogs.getD u.val 0
    let fv := frogs.getD v.val 0
    if u ≠ v ∧ 0 < fu ∧ 0 < fv ∧ checkDistEq n mat u.val v.val fu = true then
      let frogs1 := frogs.set u.val 0
      let frogs2 := frogs1.set v.val (fu + fv)
      simMoves n mat frogs2 ws
    else none

private def checkGoal (n r : ℕ) (frogs : List ℕ) : Bool :=
  decide (frogs.length = n) &&
  (List.range n).all fun i => decide (frogs.getD i 0 = if i = r then n else 0)

private def verifyBool (p : Bits × Bits) : Bool :=
  match parseUnary p.1 with
  | none => false
  | some (n, x1) =>
    match parseUnary x1 with
    | none => false
    | some (r, mat) =>
      if r < n && checkMatrix n mat && checkTree n mat then
        match parseMoves n (n - 1) p.2 with
        | none => false
        | some ws =>
          match simMoves n mat (List.replicate n 1) ws with
          | none => false
          | some frogsFinal => checkGoal n r frogsFinal
      else false

-- ============================================================================
-- Correctness of Pure Verifier: verifyBool (x, y) = true ↔ ∃ n G r w, ...
-- ============================================================================

private def graphOfMat (n : ℕ) (mat : Bits) (hmat : checkMatrix n mat = true) : SimpleGraph (Fin n) where
  Adj u v := matGet n mat u.val v.val = true
  symm := ⟨fun u v huv => by
    simp only [checkMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hmat
    have hrow := (hmat.2 u.val u.isLt).2 v.val v.isLt
    rwa [← hrow]⟩
  loopless := ⟨fun u hu => by
    simp only [checkMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hmat
    have hdiag := (hmat.2 u.val u.isLt).1
    rw [hu] at hdiag; cases hdiag⟩

private lemma encode_mat_getD {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    let mat := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)
    mat.getD (u.val * n + v.val) false = decide (G.Adj u v) := by
  classical
  dsimp only
  -- General lemma for flatMap over List.finRange n of uniform length n
  have hrow_len : ∀ a : Fin n, ((List.finRange n).map fun b => decide (G.Adj a b)).length = n := by
    intro a; simp
  have hget : ∀ (L : List (Fin n)) (i j : ℕ) (hi : i < L.length) (hj : j < n),
      (L.flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).getD (i * n + j) false =
      decide (G.Adj (L[i]'hi) ⟨j, hj⟩) := by
    intro L
    induction L with
    | nil => intro _ _ hi; simp at hi
    | cons hd tl ih =>
      intro i j hi hj
      simp only [List.flatMap_cons]
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
        have hlen : ((List.finRange n).map fun b => decide (G.Adj hd b)).length = n := hrow_len hd
        rw [List.getElem?_append_left (by omega)]
        simp [hj]
      | succ i' =>
        simp only [List.getD_eq_getElem?_getD]
        have hlen : ((List.finRange n).map fun b => decide (G.Adj hd b)).length = n := hrow_len hd
        have hge : n ≤ (i' + 1) * n + j := by nlinarith
        rw [List.getElem?_append_right (by omega)]
        have hsub : (i' + 1) * n + j - n = i' * n + j := by
          have : (i' + 1) * n = i' * n + n := by ring
          omega
        rw [hlen, hsub]
        have hi' : i' < tl.length := by simpa using hi
        simpa [List.getD_eq_getElem?_getD] using ih i' j hi' hj
  have hu : u.val < (List.finRange n).length := by simp [u.isLt]
  have h := hget (List.finRange n) u.val v.val hu v.isLt
  simpa using h

private lemma encode_mat_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).length = n * n := by
  classical
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

private lemma encode_eq_graphOfMat {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true) (r : Fin n) :
    encode (graphOfMat n mat hmat) r = unary n ++ unary r.val ++ mat := by
  classical
  unfold encode
  rw [List.append_assoc, List.append_assoc]
  congr 1; congr 1
  have hlen1 : ((List.finRange n).flatMap fun u => (List.finRange n).map fun v =>
      decide ((graphOfMat n mat hmat).Adj u v)).length = n * n := encode_mat_length _
  have hlen2 : mat.length = n * n := by
    simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat; exact hmat.1
  refine List.ext_getElem (by omega) fun idx h1 h2 => ?_
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)
  let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
  let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
  have hidx : idx = u.val * n + v.val := by
    have := Nat.div_add_mod idx n; dsimp [u, v]; linarith
  have hget1 := encode_mat_getD (graphOfMat n mat hmat) u v
  rw [← hidx] at hget1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hget1
  rw [hget1]
  have hval : (graphOfMat n mat hmat).Adj u v ↔ mat[idx] = true := by
    change matGet n mat u.val v.val = true ↔ mat[idx] = true
    simp only [matGet, ← hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  by_cases h : mat[idx] = true
  · rw [h, decide_eq_true (hval.mpr h)]
  · have hf : mat[idx] = false := Bool.eq_false_iff.mpr h
    rw [hf, decide_eq_false (fun ha => h (hval.mp ha))]

private lemma checkMatrix_of_encode {n : ℕ} (G : SimpleGraph (Fin n)) :
    let mat := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)
    checkMatrix n mat = true := by
  classical
  dsimp only
  simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine ⟨encode_mat_length G, fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · have h := encode_mat_getD G ⟨i, hi⟩ ⟨i, hi⟩
    change _ = false
    rw [matGet, h]; simp
  · have h1 := encode_mat_getD G ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := encode_mat_getD G ⟨j, hj⟩ ⟨i, hi⟩
    rw [matGet, matGet, h1, h2]
    simp [G.adj_comm]

-- BFS exact characterization: (bfsIter n mat k (initVis n u)).getD v false = true ↔ ∃ walk of length ≤ k
private lemma bfsStep_length (n : ℕ) (mat vis : Bits) : (bfsStep n mat vis).length = n := by
  simp [bfsStep]

private lemma bfsIter_length (n : ℕ) (mat : Bits) (k : ℕ) (vis : Bits) (hvis : vis.length = n) :
    (bfsIter n mat k vis).length = n := by
  induction k generalizing vis with
  | zero => exact hvis
  | succ k ih => exact ih _ (bfsStep_length n mat vis)

private lemma bfsIter_iff_walk {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true)
    (u : Fin n) (k : ℕ) :
    ∀ v : Fin n, (bfsIter n mat k (initVis n u.val)).getD v.val false = true ↔
      ∃ p : (graphOfMat n mat hmat).Walk u v, p.length ≤ k := by
  induction k with
  | zero =>
    intro v
    simp only [bfsIter, initVis, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.isLt, Option.map_some, Option.getD_some, decide_eq_true_eq]
    constructor
    · intro hv
      have hvu : u = v := Fin.ext hv.symm
      subst hvu
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ k ih =>
    -- Use bfsIter (k+1) = bfsStep (bfsIter k)!
    have hiter_succ : ∀ (m : ℕ) (vis : Bits), bfsIter n mat (m + 1) vis = bfsStep n mat (bfsIter n mat m vis) := by
      intro m
      induction m with
      | zero => intro vis; rfl
      | succ m ihm => intro vis; simp only [bfsIter]; exact ihm (bfsStep n mat vis)
    intro v
    rw [hiter_succ k (initVis n u.val)]
    simp only [bfsStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro (hstay | ⟨i, hi, hreach, hadj⟩)
      · rcases (ih v).mp (by simpa [List.getD_eq_getElem?_getD] using hstay) with ⟨p, hp⟩
        exact ⟨p, Nat.le_succ_of_le hp⟩
      · rcases (ih ⟨i, hi⟩).mp (by simpa [List.getD_eq_getElem?_getD] using hreach) with ⟨p, hp⟩
        have hadjG : (graphOfMat n mat hmat).Adj ⟨i, hi⟩ v := hadj
        exact ⟨p.concat hadjG, by simp; omega⟩
    · rintro ⟨p, hp⟩
      by_cases hle : p.length ≤ k
      · left; exact by simpa [List.getD_eq_getElem?_getD] using (ih v).mpr ⟨p, hle⟩
      · right
        have hp_pos : 0 < p.length := by omega
        -- Split off the last edge of p by reversing
        cases hrev : p.reverse with
        | nil =>
          have : p.length = 0 := by rw [← SimpleGraph.Walk.length_reverse, hrev]; rfl
          omega
        | @cons _ w _ hadj_vw q =>
          have hadj_wv : (graphOfMat n mat hmat).Adj w v := (graphOfMat n mat hmat).symm.symm _ _ hadj_vw
          have hq_len : q.reverse.length ≤ k := by
            have h1 : p.length = q.length + 1 := by
              rw [← SimpleGraph.Walk.length_reverse, hrev]; simp
            rw [SimpleGraph.Walk.length_reverse]; omega
          refine ⟨w.val, w.isLt, ?_, hadj_wv⟩
          have hr := (ih w).mpr ⟨q.reverse, hq_len⟩
          simpa [List.getD_eq_getElem?_getD] using hr

-- Count of true entries in mat = 2 * Nat.card G.edgeSet
private lemma countTrue_mat_eq_twice_edges {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true) :
    countTrue mat = 2 * Nat.card (graphOfMat n mat hmat).edgeSet := by
  classical
  let G := graphOfMat n mat hmat
  have hmat_len : mat.length = n * n := by
    simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat; exact hmat.1
  -- Express countTrue mat as ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 1 else 0
  have hmat_eq : mat = (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b) := by
    have h1 := encode_eq_graphOfMat mat hmat
    cases n with
    | zero =>
      simp only [Nat.mul_zero, List.length_eq_zero_iff] at hmat_len; simp [hmat_len]
    | succ m =>
      have h2 := h1 ⟨0, Nat.zero_lt_succ m⟩
      unfold encode at h2
      rw [List.append_assoc, List.append_assoc] at h2
      exact (List.append_cancel_left (List.append_cancel_left h2)).symm
  have hcount_sum : countTrue mat = ∑ u : Fin n, G.degree u := by
    rw [hmat_eq, countTrue]
    have hflat : ∀ (L : List (Fin n)),
        (L.flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).count true =
        (L.map fun a => G.degree a).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]
        congr 1
        rw [List.count_eq_length_filter]
        have hdeg : G.degree a = (Finset.univ.filter (fun b : Fin n => G.Adj a b)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
        rw [hdeg]
        have hlen_f : (((List.finRange n).map fun b => decide (G.Adj a b)).filter (· == true)).length =
            ((List.finRange n).filter (fun b => decide (G.Adj a b))).length := by
          rw [List.filter_map, List.length_map]
          congr 2; funext b; simp
        rw [hlen_f]
        have hnd : ((List.finRange n).filter (fun b => decide (G.Adj a b))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext b; simp
    rw [hflat (List.finRange n), ← Fin.sum_univ_def]
  rw [hcount_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rfl

private lemma checkTree_iff_isTree {n : ℕ} (hn : 0 < n) (mat : Bits) (hmat : checkMatrix n mat = true) :
    checkTree n mat = true ↔ (graphOfMat n mat hmat).IsTree := by
  let G := graphOfMat n mat hmat
  rw [SimpleGraph.isTree_iff_connected_and_card]
  simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq]
  rw [countTrue_mat_eq_twice_edges mat hmat]
  have hcardV : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcardV]
  have hconn_iff : (∀ x ∈ bfsIter n mat n (initVis n 0), x = true) ↔ G.Connected := by
    have hlen : (bfsIter n mat n (initVis n 0)).length = n :=
      bfsIter_length n mat n (initVis n 0) (by simp [initVis])
    have hall_iff : (∀ x ∈ bfsIter n mat n (initVis n 0), x = true) ↔
        ∀ v : Fin n, (bfsIter n mat n (initVis n 0)).getD v.val false = true := by
      constructor
      · intro hall v
        have hv : v.val < (bfsIter n mat n (initVis n 0)).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact hall _ (List.getElem_mem hv)
      · intro hget x hx
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have h := hget ⟨i, by omega⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
    rw [hall_iff]
    constructor
    · intro hreach
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      refine ⟨fun a b => ?_⟩
      rcases (bfsIter_iff_walk mat hmat ⟨0, hn⟩ n a).mp (hreach a) with ⟨pa, _⟩
      rcases (bfsIter_iff_walk mat hmat ⟨0, hn⟩ n b).mp (hreach b) with ⟨pb, _⟩
      exact ⟨pa.reverse.append pb⟩
    · intro hconn v
      rw [bfsIter_iff_walk mat hmat ⟨0, hn⟩ n v]
      rcases (hconn ⟨0, hn⟩ v).exists_isPath with ⟨p, hp⟩
      exact ⟨p, le_of_lt (by simpa using hp.length_lt)⟩
  rw [hconn_iff]
  constructor
  · rintro ⟨he, hc⟩; exact ⟨hc, by omega⟩
  · rintro ⟨hc, he⟩; exact ⟨by omega, hc⟩

-- Move count invariant for wins: every legal move reduces #{v | 0 < f v} by 1
private def supportCard {n : ℕ} (f : State n) : ℕ :=
  (Finset.univ.filter fun v : Fin n => 0 < f v).card

private lemma supportCard_afterMove {n : ℕ} {G : SimpleGraph (Fin n)} {f : State n} {p : Move n}
    (h : legal G f p) : supportCard (afterMove f p) + 1 = supportCard f := by
  rcases h with ⟨hne, hp1, hp2, _⟩
  unfold supportCard afterMove
  have hsub : (Finset.univ.filter fun v : Fin n => 0 < Function.update (Function.update f p.1 0) p.2 (f p.1 + f p.2) v) =
      (Finset.univ.filter fun v : Fin n => 0 < f v).erase p.1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h2 : v = p.2
    · subst h2
      rw [Function.update_self]
      exact ⟨fun _ => ⟨hne.symm, hp2⟩, fun _ => by omega⟩
    · rw [Function.update_of_ne h2]
      by_cases h1 : v = p.1
      · subst h1; simp [Function.update_self]
      · rw [Function.update_of_ne h1]; simp [h1]
  have hmem : p.1 ∈ Finset.univ.filter (fun v : Fin n => 0 < f v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
  rw [hsub, Finset.card_erase_add_one hmem]

private lemma supportCard_foldl {n : ℕ} {G : SimpleGraph (Fin n)} {f : State n} {w : List (Move n)}
    (h : legalWord G f w) : supportCard (w.foldl afterMove f) + w.length = supportCard f := by
  induction w generalizing f with
  | nil => simp
  | cons p ps ih =>
    rcases h with ⟨hp, hps⟩
    have h1 := ih hps
    have h2 := supportCard_afterMove hp
    simp only [List.foldl_cons, List.length_cons]; omega

private lemma wins_length {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {w : List (Move n)}
    (hw : wins G r w) : w.length = n - 1 := by
  have h1 := supportCard_foldl hw.1
  rw [hw.2] at h1
  have hinit : supportCard (fun _ : Fin n => 1) = n := by
    unfold supportCard; simp
  have hgoal : supportCard (goal r) = 1 := by
    unfold supportCard goal
    have hfilt : (Finset.univ.filter fun v : Fin n => 0 < if v = r then n else 0) = {r} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hv : v = r
      · subst hv; simp [Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt]
      · simp [hv]
    rw [hfilt, Finset.card_singleton]
  omega

-- parseMoves exact equivalence with certificate
private lemma parseMoves_certificate {n : ℕ} (w : List (Move n)) :
    parseMoves n w.length (certificate w) = some w := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons, certificate, List.flatMap_cons, parseMoves, List.append_assoc,
      parseUnary_unary, p.1.isLt, p.2.isLt, ↓reduceDIte]
    change (match parseMoves n ps.length (certificate ps) with
      | none => none
      | some ws => some ((⟨p.1.val, p.1.isLt⟩, ⟨p.2.val, p.2.isLt⟩) :: ws)) = some (p :: ps)
    rw [ih]

private lemma parseMoves_eq_some {n k : ℕ} {y : Bits} {w : List (Move n)}
    (h : parseMoves n k y = some w) : w.length = k ∧ certificate w = y := by
  induction k generalizing y w with
  | zero =>
    cases y with
    | nil => simp [parseMoves] at h; subst h; exact ⟨rfl, rfl⟩
    | cons _ _ => simp [parseMoves] at h
  | succ k ih =>
    simp only [parseMoves] at h
    cases h1 : parseUnary y with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨u, b1⟩
      simp only [h1] at h
      cases h2 : parseUnary b1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨v, b2⟩
        simp only [h2] at h
        split_ifs at h with hu hv
        cases h3 : parseMoves n k b2 with
        | none => simp [h3] at h
        | some ws =>
          simp only [h3, Option.some.injEq] at h; subst h
          rcases ih h3 with ⟨hlen, hcert⟩
          refine ⟨by simp [hlen], ?_⟩
          rw [parseUnary_eq_some h1, parseUnary_eq_some h2]
          change unary u ++ unary v ++ certificate ws = _
          rw [hcert, List.append_assoc]

-- Distance check equivalence for connected graph G
private lemma checkDistEq_iff {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true)
    (hconn : (graphOfMat n mat hmat).Connected) (u v : Fin n) {d : ℕ} (hd : 0 < d) :
    checkDistEq n mat u.val v.val d = true ↔ (graphOfMat n mat hmat).dist u v = d := by
  let G := graphOfMat n mat hmat
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hiter_succ : ∀ (m : ℕ) (vis : Bits), bfsIter n mat (m + 1) vis = bfsStep n mat (bfsIter n mat m vis) := by
    intro m; induction m with | zero => intro _; rfl | succ m ih => intro vis; simp only [bfsIter]; exact ih _
  have hcurr_eq : bfsStep n mat (bfsIter n mat (d - 1) (initVis n u.val)) = bfsIter n mat d (initVis n u.val) := by
    have hsub : d - 1 + 1 = d := by omega
    rw [← hiter_succ, hsub]
  simp only [checkDistEq, hd0, ↓reduceIte, hcurr_eq, Bool.and_eq_true, Bool.not_eq_true']
  have hprev := bfsIter_iff_walk mat hmat u (d - 1) v
  have hcurr := bfsIter_iff_walk mat hmat u d v
  have hdist_le_iff : ∀ k : ℕ, (∃ p : G.Walk u v, p.length ≤ k) ↔ G.dist u v ≤ k := by
    intro k
    constructor
    · rintro ⟨p, hp⟩; exact le_trans (SimpleGraph.dist_le p) hp
    · intro hle
      rcases hconn.exists_walk_length_eq_dist u v with ⟨p, hp⟩
      exact ⟨p, hp.symm ▸ hle⟩
  have hprev_false : (bfsIter n mat (d - 1) (initVis n u.val)).getD v.val false = false ↔ ¬ (G.dist u v ≤ d - 1) := by
    rw [← hdist_le_iff, ← hprev]
    cases (bfsIter n mat (d - 1) (initVis n u.val)).getD v.val false <;> simp
  rw [hprev_false, hcurr, hdist_le_iff]
  change (¬ G.dist u v ≤ d - 1 ∧ G.dist u v ≤ d) ↔ G.dist u v = d
  omega

-- Simulation equivalence between List ℕ and State n = Fin n → ℕ
private def listMatchesState {n : ℕ} (frogs : List ℕ) (f : State n) : Prop :=
  frogs.length = n ∧ ∀ i : Fin n, frogs.getD i.val 0 = f i

private lemma listMatchesState_init (n : ℕ) :
    listMatchesState (List.replicate n 1) (fun _ : Fin n => 1) := by
  refine ⟨List.length_replicate, fun i => ?_⟩
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma listMatchesState_afterMove {n : ℕ} {frogs : List ℕ} {f : State n}
    (hm : listMatchesState frogs f) (u v : Fin n) :
    let fu := frogs.getD u.val 0
    let fv := frogs.getD v.val 0
    listMatchesState ((frogs.set u.val 0).set v.val (fu + fv)) (afterMove f (u, v)) := by
  rcases hm with ⟨hlen, hget⟩
  refine ⟨by simp [hlen], fun i => ?_⟩
  have hlen1 : (frogs.set u.val 0).length = n := by simp [hlen]
  unfold afterMove
  by_cases hiv : i = v
  · subst hiv
    simp only [Function.update_self, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : i.val < (frogs.set u.val 0).length), Option.getD_some]
    simp only [← List.getD_eq_getElem?_getD, hget u, hget i]
  · have hne_v : v.val ≠ i.val := fun h => hiv (Fin.ext h.symm)
    rw [Function.update_of_ne hiv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_v]
    by_cases hiu : i = u
    · subst hiu
      simp only [Function.update_self, List.getElem?_set_self (by omega : i.val < frogs.length), Option.getD_some]
    · have hne_u : u.val ≠ i.val := fun h => hiu (Fin.ext h.symm)
      rw [Function.update_of_ne hiu, List.getElem?_set_ne hne_u]
      simpa [List.getD_eq_getElem?_getD] using hget i

private lemma simMoves_iff {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true)
    (hconn : (graphOfMat n mat hmat).Connected) (r : Fin n)
    (w : List (Move n)) (frogs : List ℕ) (f : State n) (hm : listMatchesState frogs f) :
    (∃ frogsFinal, simMoves n mat frogs w = some frogsFinal ∧ checkGoal n r.val frogsFinal = true) ↔
    (legalWord (graphOfMat n mat hmat) f w ∧ w.foldl afterMove f = goal r) := by
  induction w generalizing frogs f with
  | nil =>
    simp only [simMoves, Option.some.injEq, exists_eq_left', legalWord, List.foldl_nil, true_and]
    simp only [checkGoal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      hm.1, true_and]
    constructor
    · intro hall; funext i
      have h := hall i.val i.isLt
      rw [hm.2 i] at h
      unfold goal
      by_cases hir : i = r
      · subst hir; simpa using h
      · have hval : i.val ≠ r.val := fun hv => hir (Fin.ext hv)
        simpa [hir, hval] using h
    · intro hgoal i hi
      have h := congrFun hgoal ⟨i, hi⟩
      rw [hm.2 ⟨i, hi⟩, h]
      unfold goal
      by_cases hir : (⟨i, hi⟩ : Fin n) = r
      · have hval : i = r.val := congrArg Fin.val hir
        simp [hval]
      · have hval : i ≠ r.val := fun hv => hir (Fin.ext hv)
        simp [hir, hval]
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    simp only [simMoves, legalWord, List.foldl_cons]
    have hfu : frogs.getD u.val 0 = f u := hm.2 u
    have hfv : frogs.getD v.val 0 = f v := hm.2 v
    have hcond_iff : (u ≠ v ∧ 0 < frogs.getD u.val 0 ∧ 0 < frogs.getD v.val 0 ∧
        checkDistEq n mat u.val v.val (frogs.getD u.val 0) = true) ↔
        legal (graphOfMat n mat hmat) f (u, v) := by
      unfold legal
      rw [hfu, hfv]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, (checkDistEq_iff mat hmat hconn u v h2).mp h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, (checkDistEq_iff mat hmat hconn u v h2).mpr h4⟩
    by_cases hleg : legal (graphOfMat n mat hmat) f (u, v)
    · rw [if_pos (hcond_iff.mpr hleg)]
      rw [ih _ _ (listMatchesState_afterMove hm u v)]
      exact ⟨fun h => ⟨⟨hleg, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    · rw [if_neg (fun h => hleg (hcond_iff.mp h))]
      simp [hleg]

-- Main Pure Equivalence Theorem (Theorem A)
private lemma verifyBool_eq_true_iff (x y : Bits) :
    verifyBool (x, y) = true ↔
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n) (w : List (Move n)),
      G.IsTree ∧ encode G r = x ∧ certificate w = y ∧ wins G r w := by
  constructor
  · intro hv
    unfold verifyBool at hv
    cases hx1 : parseUnary x with
    | none => simp [hx1] at hv
    | some p1 =>
      rcases p1 with ⟨n, x1⟩
      simp only [hx1] at hv
      cases hx2 : parseUnary x1 with
      | none => simp [hx2] at hv
      | some p2 =>
        rcases p2 with ⟨rVal, mat⟩
        simp only [hx2] at hv
        split_ifs at hv with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hrn, hmat⟩, htree⟩
        cases hmw : parseMoves n (n - 1) y with
        | none => simp [hmw] at hv
        | some ws =>
          simp only [hmw] at hv
          cases hsim : simMoves n mat (List.replicate n 1) ws with
          | none => simp [hsim] at hv
          | some frogsFinal =>
            simp only [hsim] at hv
            let G := graphOfMat n mat hmat
            let r : Fin n := ⟨rVal, hrn⟩
            have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hrn
            have hGtree : G.IsTree := (checkTree_iff_isTree hn mat hmat).mp htree
            have henc : encode G r = x := by
              rw [encode_eq_graphOfMat mat hmat r, parseUnary_eq_some hx1, parseUnary_eq_some hx2, List.append_assoc]
            have hcert : certificate ws = y := (parseMoves_eq_some hmw).2
            have hwins : wins G r ws :=
              (simMoves_iff mat hmat hGtree.connected r ws _ _ (listMatchesState_init n)).mp
                ⟨frogsFinal, hsim, hv⟩
            exact ⟨n, G, r, ws, hGtree, henc, hcert, hwins⟩
  · rintro ⟨n, G, r, w, htree, rfl, rfl, hwins⟩
    unfold verifyBool encode
    simp only [List.append_assoc, parseUnary_unary]
    let mat := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)
    have hmat : checkMatrix n mat = true := checkMatrix_of_encode G
    have hG_eq : graphOfMat n mat hmat = G := by
      ext u v
      change matGet n mat u.val v.val = true ↔ G.Adj u v
      rw [matGet, encode_mat_getD G u v, decide_eq_true_iff]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have htree_b : checkTree n mat = true := by
      rw [checkTree_iff_isTree hn mat hmat, hG_eq]; exact htree
    have hcond : (decide (r.val < n) && checkMatrix n mat && checkTree n mat) = true := by
      simp [r.isLt, hmat, htree_b]
    change (if (decide (r.val < n) && checkMatrix n mat && checkTree n mat) = true then _ else false) = true
    rw [if_pos hcond]
    have hlen : w.length = n - 1 := wins_length hwins
    change (match parseMoves n (n - 1) (certificate w) with
      | none => false
      | some ws => match simMoves n mat (List.replicate n 1) ws with
        | none => false
        | some frogsFinal => checkGoal n r.val frogsFinal) = true
    rw [← hlen, parseMoves_certificate w]
    have hsim : ∃ frogsFinal, simMoves n mat (List.replicate n 1) w = some frogsFinal ∧
        checkGoal n r.val frogsFinal = true := by
      rw [simMoves_iff mat hmat (hG_eq.symm ▸ htree.connected) r w _ _ (listMatchesState_init n), hG_eq]
      exact hwins
    rcases hsim with ⟨frogsFinal, hsim_eq, hgoal_eq⟩
    dsimp only
    rw [hsim_eq]
    exact hgoal_eq

end PureVerify

-- ============================================================================
-- PART 3A: Stack Machine Primitives & Bounded Big-Step Semantics
-- ============================================================================

section StackPrimitives

private inductive Stk where
  | inp | out | xStk | mat | nStk | rStk | frogs | vis | visNext
  | mRem | kRem | iIdx | iRem | jIdx | jRem
  | uStk | vStk | fuStk | fvStk | addr | s1 | s2 | s3
  deriving DecidableEq

private def Stk.toFin : Stk → Fin 23
  | .inp => 0 | .out => 1 | .xStk => 2 | .mat => 3 | .nStk => 4 | .rStk => 5
  | .frogs => 6 | .vis => 7 | .visNext => 8 | .mRem => 9 | .kRem => 10
  | .iIdx => 11 | .iRem => 12 | .jIdx => 13 | .jRem => 14
  | .uStk => 15 | .vStk => 16 | .fuStk => 17 | .fvStk => 18
  | .addr => 19 | .s1 => 20 | .s2 => 21 | .s3 => 22

private def Stk.ofFin : Fin 23 → Stk
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .out | ⟨2, _⟩ => .xStk | ⟨3, _⟩ => .mat
  | ⟨4, _⟩ => .nStk | ⟨5, _⟩ => .rStk | ⟨6, _⟩ => .frogs | ⟨7, _⟩ => .vis
  | ⟨8, _⟩ => .visNext | ⟨9, _⟩ => .mRem | ⟨10, _⟩ => .kRem | ⟨11, _⟩ => .iIdx
  | ⟨12, _⟩ => .iRem | ⟨13, _⟩ => .jIdx | ⟨14, _⟩ => .jRem | ⟨15, _⟩ => .uStk
  | ⟨16, _⟩ => .vStk | ⟨17, _⟩ => .fuStk | ⟨18, _⟩ => .fvStk | ⟨19, _⟩ => .addr
  | ⟨20, _⟩ => .s1 | ⟨21, _⟩ => .s2 | ⟨22, _⟩ => .s3
  | ⟨_ + 23, h⟩ => absurd h (by omega)

private local instance : Fintype Stk :=
  Fintype.ofEquiv (Fin 23)
    { toFun := Stk.ofFin
      invFun := Stk.toFin
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private structure Reg where
  ok : Bool
  flag : Bool
  b1 : Bool
  b2 : Bool
  opt : Option Bool
  deriving DecidableEq

private def r0 : Reg := ⟨true, false, false, false, none⟩

private local instance : Fintype Reg :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Option Bool)
    { toFun := fun ⟨ok, flag, b1, b2, opt⟩ => ⟨ok, flag, b1, b2, opt⟩
      invFun := fun r => (r.ok, r.flag, r.b1, r.b2, r.opt)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

private abbrev MProg := Prog Stk Reg
private abbrev MState := Reg × (Stk → Bits)

private def ExecB (p : MProg) (s₁ : MState) (B : ℕ) (s₂ : MState) : Prop :=
  ∃ t, t ≤ B ∧ Exec p s₁ t s₂

private lemma eb_mono {p : MProg} {s₁ s₂ : MState} {B₁ B₂ : ℕ}
    (h : ExecB p s₁ B₁ s₂) (hle : B₁ ≤ B₂) : ExecB p s₁ B₂ s₂ :=
  let ⟨t, ht, hex⟩ := h; ⟨t, ht.trans hle, hex⟩

private lemma eb_nop (s : MState) : ExecB .nop s 0 s :=
  ⟨0, le_rfl, Exec.nop s.1 s.2⟩

private lemma eb_push (k : Stk) (f : Reg → Bool) (r : Reg) (S : Stk → Bits) :
    ExecB (.push k f) (r, S) 1 (r, Function.update S k (f r :: S k)) :=
  ⟨1, le_rfl, Exec.push k f r S⟩

private lemma eb_pop (k : Stk) (f : Reg → Option Bool → Reg) (r : Reg) (S : Stk → Bits) :
    ExecB (.pop k f) (r, S) 1 (f r (S k).head?, Function.update S k (S k).tail) :=
  ⟨1, le_rfl, Exec.pop k f r S⟩

private lemma eb_peek (k : Stk) (f : Reg → Option Bool → Reg) (r : Reg) (S : Stk → Bits) :
    ExecB (.peek k f) (r, S) 1 (f r (S k).head?, S) :=
  ⟨1, le_rfl, Exec.peek k f r S⟩

private lemma eb_load (f : Reg → Reg) (r : Reg) (S : Stk → Bits) :
    ExecB (.load f) (r, S) 1 (f r, S) :=
  ⟨1, le_rfl, Exec.load f r S⟩

private lemma eb_seq {p q : MProg} {s₀ s₁ s₂ : MState} {B₁ B₂ : ℕ}
    (hp : ExecB p s₀ B₁ s₁) (hq : ExecB q s₁ B₂ s₂) :
    ExecB (.seq p q) s₀ (B₁ + B₂) s₂ :=
  let ⟨t₁, h1, e1⟩ := hp
  let ⟨t₂, h2, e2⟩ := hq
  ⟨t₁ + t₂, Nat.add_le_add h1 h2, Exec.seq e1 e2⟩

private lemma eb_ite_true {c : Reg → Bool} {p q : MProg} {r : Reg} {S : Stk → Bits}
    {B : ℕ} {s' : MState} (hc : c r = true) (hp : ExecB p (r, S) B s') :
    ExecB (.ite c p q) (r, S) (1 + B) s' :=
  let ⟨t, ht, hex⟩ := hp; ⟨1 + t, Nat.add_le_add_left ht 1, Exec.ite_true hc hex⟩

private lemma eb_ite_false {c : Reg → Bool} {p q : MProg} {r : Reg} {S : Stk → Bits}
    {B : ℕ} {s' : MState} (hc : c r = false) (hq : ExecB q (r, S) B s') :
    ExecB (.ite c p q) (r, S) (1 + B) s' :=
  let ⟨t, ht, hex⟩ := hq; ⟨1 + t, Nat.add_le_add_left ht 1, Exec.ite_false hc hex⟩

private lemma eb_while_fn (c : Reg → Bool) {body : MProg} (stepB : ℕ)
    (inv : ℕ → MState) (k : ℕ)
    (hfalse : c (inv 0).1 = false)
    (hstep : ∀ m < k, c (inv (m + 1)).1 = true ∧ ExecB body (inv (m + 1)) stepB (inv m)) :
    ExecB (.while c body) (inv k) (k * (1 + stepB) + 1) (inv 0) := by
  induction k with
  | zero =>
    exact ⟨1, by omega, Exec.while_false hfalse⟩
  | succ k ih =>
    rcases hstep k (Nat.lt_succ_self k) with ⟨hc, ⟨tb, htb, heb⟩⟩
    rcases ih (fun m hm => hstep m (Nat.lt_succ_of_lt hm)) with ⟨tw, htw, hew⟩
    refine ⟨1 + tb + tw, ?_, Exec.while_true hc heb hew⟩
    have hmul : (k + 1) * (1 + stepB) + 1 = 1 + stepB + (k * (1 + stepB) + 1) := by ring
    omega

private def whenOk (p : MProg) : MProg :=
  .ite (fun r => r.ok) p .nop

private lemma eb_whenOk_true {p : MProg} {r : Reg} {S : Stk → Bits} {B : ℕ} {s' : MState}
    (hok : r.ok = true) (hp : ExecB p (r, S) B s') :
    ExecB (whenOk p) (r, S) (1 + B) s' :=
  eb_ite_true hok hp

private lemma eb_whenOk_false {p : MProg} {r : Reg} {S : Stk → Bits}
    (hok : r.ok = false) :
    ExecB (whenOk p) (r, S) 1 (r, S) :=
  eb_ite_false hok (eb_nop (r, S))

private def seqList : List MProg → MProg
  | [] => .nop
  | [p] => p
  | p :: ps => .seq p (seqList ps)

-- 1. clearStk k: empty stack k
private def clearStk (k : Stk) : MProg :=
  .seq (.pop k fun r o => { r with opt := o })
       (.while (fun r => r.opt.isSome) (.pop k fun r o => { r with opt := o }))

private lemma clearStk_spec (k : Stk) (r : Reg) (S : Stk → Bits) :
    ExecB (clearStk k) (r, S) (2 * (S k).length + 2)
      ({ r with opt := none }, Function.update S k []) := by
  unfold clearStk
  have h1 := eb_pop k (fun r o => { r with opt := o }) r S
  cases hSk : S k with
  | nil =>
    have h2 : ExecB (.while (fun r => r.opt.isSome) (.pop k fun r o => { r with opt := o }))
        ({ r with opt := none }, Function.update S k []) 1
        ({ r with opt := none }, Function.update S k []) :=
      ⟨1, le_rfl, Exec.while_false rfl⟩
    have h := eb_seq h1 (by simpa [hSk] using h2)
    exact eb_mono (by simpa [hSk] using h) (by omega)
  | cons hd tl =>
    let inv : ℕ → MState := fun m =>
      match m with
      | 0 => ({ r with opt := none }, Function.update S k [])
      | m + 1 => ({ r with opt := some ((hd :: tl).getD (tl.length - m) false) },
                  Function.update S k ((hd :: tl).drop (tl.length + 1 - m)))
    have hinit : inv (tl.length + 1) =
        ({ r with opt := some hd }, Function.update S k tl) := by
      simp [inv]
    have hloop := eb_while_fn (fun r => r.opt.isSome) 1 inv (tl.length + 1) rfl (fun m hm => by
      refine ⟨rfl, ?_⟩
      cases m with
      | zero =>
        have hdrop : (hd :: tl).drop (tl.length + 1) = [] := by simp
        have hp := eb_pop k (fun r o => { r with opt := o })
          ({ r with opt := some ((hd :: tl).getD tl.length false) })
          (Function.update S k ((hd :: tl).drop (tl.length + 1)))
        simpa [inv, hdrop, Function.update_idem] using hp
      | succ m =>
        have hlt : tl.length - m < (hd :: tl).length := by simp
        have hidx : tl.length + 1 - (m + 1) = tl.length - m := by omega
        have hdrop_cons : (hd :: tl).drop (tl.length - m) =
            (hd :: tl).getD (tl.length - m) false :: (hd :: tl).drop (tl.length - m + 1) := by
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.drop_eq_getElem_cons hlt
        have hp := eb_pop k (fun r o => { r with opt := o })
          ({ r with opt := some ((hd :: tl).getD (tl.length - (m + 1)) false) })
          (Function.update S k ((hd :: tl).drop (tl.length + 1 - (m + 1))))
        have hnext : tl.length + 1 - m = tl.length - m + 1 := by omega
        simpa [inv, hidx, hnext, hdrop_cons, Function.update_idem] using hp)
    rw [hinit] at hloop
    have h := eb_seq (by simpa [hSk] using h1) hloop
    exact eb_mono h (by simp; omega)

-- 2. revMove src dst: pop all of src and push onto dst
private def revMove (src dst : Stk) : MProg :=
  .seq (.pop src fun r o => { r with opt := o })
       (.while (fun r => r.opt.isSome)
         (.seq (.push dst fun r => r.opt.getD false)
               (.pop src fun r o => { r with opt := o })))

private lemma revMove_spec {src dst : Stk} (hne : src ≠ dst) (r : Reg) (S : Stk → Bits) :
    ExecB (revMove src dst) (r, S) (3 * (S src).length + 2)
      ({ r with opt := none }, Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)) := by
  unfold revMove
  let L := S src
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ r with opt := none },
            Function.update (Function.update S src []) dst (L.reverse ++ S dst))
    | m + 1 =>
      let idx := L.length - 1 - m
      ({ r with opt := some (L.getD idx false) },
       Function.update (Function.update S src (L.drop (idx + 1))) dst ((L.take idx).reverse ++ S dst))
  have h1 := eb_pop src (fun r o => { r with opt := o }) r S
  cases hL : L with
  | nil =>
    have hS : S src = [] := hL
    have h2 : ExecB (.while (fun r => r.opt.isSome)
        (.seq (.push dst fun r => r.opt.getD false) (.pop src fun r o => { r with opt := o })))
        ({ r with opt := none }, Function.update S src []) 1
        ({ r with opt := none }, Function.update S src []) :=
      ⟨1, le_rfl, Exec.while_false rfl⟩
    have h := eb_seq (by simpa [hS] using h1) h2
    have hupd : Function.update (Function.update S src []) dst (S dst) = Function.update S src [] := by
      ext k
      by_cases hkd : k = dst
      · subst hkd; simp [hne.symm]
      · simp [hkd]
    have h' : ExecB (.seq (.pop src fun r o => { r with opt := o })
        (.while (fun r => r.opt.isSome)
          (.seq (.push dst fun r => r.opt.getD false) (.pop src fun r o => { r with opt := o }))))
        (r, S) 2 ({ r with opt := none },
          Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)) := by
      simpa [hS, hupd] using h
    exact eb_mono h' (by simp [hS])
  | cons hd tl =>
    have hS : S src = hd :: tl := hL
    have hlen : L.length = tl.length + 1 := by simp [hL]
    have hinit : inv L.length = ({ r with opt := some hd }, Function.update S src tl) := by
      rw [hlen]
      have hidx : tl.length + 1 - 1 - tl.length = 0 := by omega
      have hdrop : L.drop 1 = tl := by simp [hL]
      have htake : L.take 0 = [] := rfl
      have hget : L.getD 0 false = hd := by simp [hL]
      dsimp only [inv]
      rw [hlen, hidx, hget, hdrop, htake]
      simp only [List.reverse_nil, List.nil_append]
      congr 1; ext k
      by_cases hkd : k = dst
      · subst hkd; simp [hne.symm]
      · simp [hkd]
    have hloop := eb_while_fn (fun r => r.opt.isSome) 2 inv L.length rfl (fun m hm => by
      refine ⟨rfl, ?_⟩
      let idx := L.length - 1 - m
      have hidx_lt : idx < L.length := by omega
      have htake_succ : (L.take (idx + 1)).reverse = L.getD idx false :: (L.take idx).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt, Option.toList_some,
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.getD_eq_getElem _ _ hidx_lt]
      have hp1 := eb_push dst (fun r => r.opt.getD false)
        ({ r with opt := some (L.getD idx false) })
        (Function.update (Function.update S src (L.drop (idx + 1))) dst ((L.take idx).reverse ++ S dst))
      simp only [Option.getD_some, Function.update_self, Function.update_idem] at hp1
      have hcons_app : L.getD idx false :: ((L.take idx).reverse ++ S dst) =
          (L.take (idx + 1)).reverse ++ S dst := by
        rw [← List.cons_append, ← htake_succ]
      rw [hcons_app] at hp1
      have hp2 := eb_pop src (fun r o => { r with opt := o })
        ({ r with opt := some (L.getD idx false) })
        (Function.update (Function.update S src (L.drop (idx + 1))) dst ((L.take (idx + 1)).reverse ++ S dst))
      have hsrc_val : (Function.update (Function.update S src (L.drop (idx + 1))) dst
          ((L.take (idx + 1)).reverse ++ S dst)) src = L.drop (idx + 1) := by
        simp [hne]
      rw [hsrc_val] at hp2
      have hstep_seq := eb_seq hp1 hp2
      cases m with
      | zero =>
        have hidx_eq : idx + 1 = L.length := by omega
        have hdrop_nil : L.drop (idx + 1) = [] := by rw [hidx_eq, List.drop_length]
        have htake_all : L.take (idx + 1) = L := by rw [hidx_eq, List.take_length]
        have hhd : (L.drop (idx + 1)).head? = none := by rw [hdrop_nil]; rfl
        have htl : (L.drop (idx + 1)).tail = [] := by rw [hdrop_nil]; rfl
        rw [hhd, htl] at hstep_seq
        have hupd_comm :
            Function.update (Function.update (Function.update S src (L.drop (idx + 1))) dst
              ((L.take (idx + 1)).reverse ++ S dst)) src [] =
            Function.update (Function.update S src []) dst (L.reverse ++ S dst) := by
          rw [htake_all]
          ext k
          by_cases hks : k = src
          · subst hks; simp [hne]
          · by_cases hkd : k = dst
            · subst hkd; simp [hne.symm]
            · simp [hks, hkd]
        rw [hupd_comm] at hstep_seq
        simpa [inv, idx] using hstep_seq
      | succ m =>
        have hidx_next : L.length - 1 - m = idx + 1 := by omega
        have hidx_next_lt : idx + 1 < L.length := by omega
        have hdrop_cons : L.drop (idx + 1) = L.getD (idx + 1) false :: L.drop (idx + 1 + 1) := by
          rw [List.getD_eq_getElem _ _ hidx_next_lt]
          exact List.drop_eq_getElem_cons hidx_next_lt
        have hhd : (L.drop (idx + 1)).head? = some (L.getD (idx + 1) false) := by
          rw [hdrop_cons]; rfl
        have htl : (L.drop (idx + 1)).tail = L.drop (idx + 1 + 1) := by
          rw [hdrop_cons]; rfl
        rw [hhd, htl] at hstep_seq
        have hupd_comm :
            Function.update (Function.update (Function.update S src (L.drop (idx + 1))) dst
              ((L.take (idx + 1)).reverse ++ S dst)) src (L.drop (idx + 1 + 1)) =
            Function.update (Function.update S src (L.drop (idx + 1 + 1))) dst
              ((L.take (idx + 1)).reverse ++ S dst) := by
          ext k
          by_cases hks : k = src
          · subst hks; simp [hne]
          · by_cases hkd : k = dst
            · subst hkd; simp [hne.symm]
            · simp [hks, hkd]
        rw [hupd_comm] at hstep_seq
        simpa [inv, idx, hidx_next] using hstep_seq)
    rw [hinit] at hloop
    have h := eb_seq (by simpa [hS] using h1) hloop
    exact eb_mono h (by change 1 + (L.length * (1 + 2) + 1) ≤ 3 * L.length + 2; omega)

-- 3. revMoveToBoth src dst1 dst2: pop all of src and push onto BOTH dst1 and dst2
private def revMoveToBoth (src dst1 dst2 : Stk) : MProg :=
  .seq (.pop src fun r o => { r with opt := o })
       (.while (fun r => r.opt.isSome)
         (seqList [
           .push dst1 fun r => r.opt.getD false,
           .push dst2 fun r => r.opt.getD false,
           .pop src fun r o => { r with opt := o }
         ]))

private lemma revMoveToBoth_spec {src dst1 dst2 : Stk}
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (r : Reg) (S : Stk → Bits) :
    ExecB (revMoveToBoth src dst1 dst2) (r, S) (4 * (S src).length + 2)
      ({ r with opt := none },
       Function.update (Function.update (Function.update S src [])
         dst1 ((S src).reverse ++ S dst1)) dst2 ((S src).reverse ++ S dst2)) := by
  unfold revMoveToBoth seqList
  let L := S src
  let mkS : Bits → Bits → Bits → Stk → Bits := fun a b c =>
    Function.update (Function.update (Function.update S src a) dst1 b) dst2 c
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ r with opt := none }, mkS [] (L.reverse ++ S dst1) (L.reverse ++ S dst2))
    | m + 1 =>
      let idx := L.length - 1 - m
      ({ r with opt := some (L.getD idx false) },
       mkS (L.drop (idx + 1)) ((L.take idx).reverse ++ S dst1) ((L.take idx).reverse ++ S dst2))
  have hpop0 := eb_pop src (fun r o => { r with opt := o }) r S
  cases hL : L with
  | nil =>
    have hS : S src = [] := hL
    have hloop : ExecB (.while (fun r => r.opt.isSome)
        (.seq (.push dst1 fun r => r.opt.getD false)
          (.seq (.push dst2 fun r => r.opt.getD false)
            (.pop src fun r o => { r with opt := o }))))
        ({ r with opt := none }, Function.update S src []) 1
        ({ r with opt := none }, Function.update S src []) :=
      ⟨1, le_rfl, Exec.while_false rfl⟩
    have h := eb_seq (by simpa [hS] using hpop0) hloop
    have hmk : mkS [] (S dst1) (S dst2) = Function.update S src [] := by
      ext k
      by_cases hk2 : k = dst2
      · subst hk2; simp [mkS, h2.symm]
      · by_cases hk1 : k = dst1
        · subst hk1; simp [mkS, h1.symm, hk2]
        · simp [mkS, hk1, hk2]
    have h' : ExecB (.seq (.pop src fun r o => { r with opt := o })
        (.while (fun r => r.opt.isSome)
          (.seq (.push dst1 fun r => r.opt.getD false)
            (.seq (.push dst2 fun r => r.opt.getD false)
              (.pop src fun r o => { r with opt := o })))))
        (r, S) 2 ({ r with opt := none },
          Function.update (Function.update (Function.update S src [])
            dst1 ((S src).reverse ++ S dst1)) dst2 ((S src).reverse ++ S dst2)) := by
      simpa [hS, mkS, hmk] using h
    exact eb_mono h' (by simp [hS])
  | cons hd tl =>
    have hS : S src = hd :: tl := hL
    have hlen : L.length = tl.length + 1 := by simp [hL]
    have hinit : inv L.length = ({ r with opt := some hd }, Function.update S src tl) := by
      rw [hlen]
      have hidx : tl.length + 1 - 1 - tl.length = 0 := by omega
      have hdrop : L.drop 1 = tl := by simp [hL]
      have hget : L.getD 0 false = hd := by simp [hL]
      dsimp only [inv]
      rw [hlen, hidx, hget, hdrop]
      simp only [List.take_zero, List.reverse_nil, List.nil_append]
      congr 1; ext k
      by_cases hk2 : k = dst2
      · subst hk2; simp [mkS, h2.symm]
      · by_cases hk1 : k = dst1
        · subst hk1; simp [mkS, h1.symm, hk2]
        · simp [mkS, hk1, hk2]
    have hloop := eb_while_fn (fun r => r.opt.isSome) 3 inv L.length rfl (fun m hm => by
      refine ⟨rfl, ?_⟩
      let idx := L.length - 1 - m
      have hidx_lt : idx < L.length := by omega
      have htake_succ : (L.take (idx + 1)).reverse = L.getD idx false :: (L.take idx).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt, Option.toList_some,
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.getD_eq_getElem _ _ hidx_lt]
      let rcur := { r with opt := some (L.getD idx false) }
      let Scur := mkS (L.drop (idx + 1)) ((L.take idx).reverse ++ S dst1) ((L.take idx).reverse ++ S dst2)
      have hp1 := eb_push dst1 (fun r => r.opt.getD false) rcur Scur
      have hS1 : Function.update Scur dst1 (rcur.opt.getD false :: Scur dst1) =
          mkS (L.drop (idx + 1)) ((L.take (idx + 1)).reverse ++ S dst1) ((L.take idx).reverse ++ S dst2) := by
        ext k
        by_cases hk2 : k = dst2
        · subst hk2; simp [Scur, mkS, h12.symm]
        · by_cases hk1 : k = dst1
          · subst hk1; simp [Scur, mkS, rcur, h12, htake_succ]
          · simp [Scur, mkS, hk1, hk2]
      rw [hS1] at hp1
      let Smid := mkS (L.drop (idx + 1)) ((L.take (idx + 1)).reverse ++ S dst1) ((L.take idx).reverse ++ S dst2)
      have hp2 := eb_push dst2 (fun r => r.opt.getD false) rcur Smid
      have hS2 : Function.update Smid dst2 (rcur.opt.getD false :: Smid dst2) =
          mkS (L.drop (idx + 1)) ((L.take (idx + 1)).reverse ++ S dst1) ((L.take (idx + 1)).reverse ++ S dst2) := by
        ext k
        by_cases hk2 : k = dst2
        · subst hk2; simp [Smid, mkS, rcur, htake_succ]
        · simp [Smid, mkS, hk2]
      rw [hS2] at hp2
      let Sfin := mkS (L.drop (idx + 1)) ((L.take (idx + 1)).reverse ++ S dst1) ((L.take (idx + 1)).reverse ++ S dst2)
      have hp3 := eb_pop src (fun r o => { r with opt := o }) rcur Sfin
      have hsrc_val : Sfin src = L.drop (idx + 1) := by simp [Sfin, mkS, h1, h2]
      rw [hsrc_val] at hp3
      have hstep := eb_seq hp1 (eb_seq hp2 hp3)
      have hupd_src : ∀ newSrc, Function.update Sfin src newSrc =
          mkS newSrc ((L.take (idx + 1)).reverse ++ S dst1) ((L.take (idx + 1)).reverse ++ S dst2) := by
        intro newSrc; ext k
        by_cases hks : k = src
        · subst hks; simp [Sfin, mkS, h1, h2]
        · by_cases hk2 : k = dst2
          · subst hk2; simp [Sfin, mkS, h2.symm]
          · by_cases hk1 : k = dst1
            · subst hk1; simp [Sfin, mkS, h1.symm, hk2]
            · simp [Sfin, mkS, hks, hk1, hk2]
      cases m with
      | zero =>
        have hidx_eq : idx + 1 = L.length := by omega
        have hdrop_nil : L.drop (idx + 1) = [] := by rw [hidx_eq, List.drop_length]
        have htake_all : L.take (idx + 1) = L := by rw [hidx_eq, List.take_length]
        have hhd : (L.drop (idx + 1)).head? = none := by rw [hdrop_nil]; rfl
        have htl : (L.drop (idx + 1)).tail = [] := by rw [hdrop_nil]; rfl
        rw [hhd, htl] at hstep
        rw [hupd_src, htake_all] at hstep
        simpa [inv, idx, rcur, Scur] using hstep
      | succ m =>
        have hidx_next : L.length - 1 - m = idx + 1 := by omega
        have hidx_next_lt : idx + 1 < L.length := by omega
        have hdrop_cons : L.drop (idx + 1) = L.getD (idx + 1) false :: L.drop (idx + 1 + 1) := by
          rw [List.getD_eq_getElem _ _ hidx_next_lt]
          exact List.drop_eq_getElem_cons hidx_next_lt
        have hhd : (L.drop (idx + 1)).head? = some (L.getD (idx + 1) false) := by
          rw [hdrop_cons]; rfl
        have htl : (L.drop (idx + 1)).tail = L.drop (idx + 1 + 1) := by
          rw [hdrop_cons]; rfl
        rw [hhd, htl, hupd_src] at hstep
        simpa [inv, idx, hidx_next, rcur, Scur] using hstep)
    rw [hinit] at hloop
    have h := eb_seq (by simpa [hS] using hpop0) hloop
    exact eb_mono h (by change 1 + (L.length * (1 + (1 + (1 + 1))) + 1) ≤ 4 * L.length + 2; omega)

-- 4. copyStk src dst tmp: prepend a copy of src onto dst, preserving src and tmp (= [])
private def copyStk (src dst tmp : Stk) : MProg :=
  .seq (revMove src tmp) (revMoveToBoth tmp src dst)

private lemma copyStk_spec {src dst tmp : Stk}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (r : Reg) (S : Stk → Bits) (htmp : S tmp = []) :
    ExecB (copyStk src dst tmp) (r, S) (7 * (S src).length + 4)
      ({ r with opt := none }, Function.update S dst (S src ++ S dst)) := by
  unfold copyStk
  have h1 := revMove_spec hst r S
  let S1 := Function.update (Function.update S src []) tmp ((S src).reverse ++ S tmp)
  have h2 := revMoveToBoth_spec hst.symm hdt.symm hsd ({ r with opt := none }) S1
  have hS1_tmp : S1 tmp = (S src).reverse := by simp [S1, htmp]
  have hS1_src : S1 src = [] := by simp [S1, hst]
  have hS1_dst : S1 dst = S dst := by simp [S1, hsd.symm, hdt]
  have hfin :
      Function.update (Function.update (Function.update S1 tmp [])
        src ((S1 tmp).reverse ++ S1 src)) dst ((S1 tmp).reverse ++ S1 dst) =
      Function.update S dst (S src ++ S dst) := by
    rw [hS1_tmp, hS1_src, hS1_dst, List.reverse_reverse, List.append_nil]
    ext k
    by_cases hkd : k = dst
    · subst hkd; simp
    · by_cases hks : k = src
      · subst hks; simp [hsd]
      · by_cases hkt : k = tmp
        · subst hkt; simp [hst.symm, hdt.symm, htmp]
        · simp [S1, hkd, hks, hkt]
  rw [hfin] at h2
  have h := eb_seq h1 h2
  rw [hS1_tmp, List.length_reverse] at h
  exact eb_mono h (by omega)

-- 5. popUnaryTo src dst: parse unary from src into dst (assumes S dst = [])
private def popUnaryTo (src dst : Stk) : MProg :=
  seqList [
    .pop src (fun r o => { r with opt := o }),
    .while (fun r => r.opt == some true)
      (.seq (.push dst fun _ => true)
            (.pop src fun r o => { r with opt := o })),
    .load (fun r => { r with flag := (r.opt == some false), opt := none })
  ]

private lemma popUnaryTo_some {src dst : Stk} (hne : src ≠ dst)
    (r : Reg) (S : Stk → Bits) (hdst : S dst = []) {m : ℕ} {rest : Bits}
    (hsrc : parseUnary (S src) = some (m, rest)) :
    ExecB (popUnaryTo src dst) (r, S) (3 * (S src).length + 4)
      ({ r with flag := true, opt := none },
       Function.update (Function.update S src rest) dst (List.replicate m true)) := by
  have hS : S src = unary m ++ rest := parseUnary_eq_some hsrc
  unfold popUnaryTo seqList
  let inv : ℕ → MState := fun k =>
    match k with
    | 0 => ({ r with opt := some false },
            Function.update (Function.update S src rest) dst (List.replicate m true))
    | k + 1 =>
      ({ r with opt := some true },
       Function.update (Function.update S src (List.replicate k true ++ (false :: rest)))
         dst (List.replicate (m - 1 - k) true))
  have hpop0 := eb_pop src (fun r o => { r with opt := o }) r S
  have hS_split : S src = List.replicate m true ++ (false :: rest) := by
    rw [hS, unary, List.append_assoc]; rfl
  have hloop := eb_while_fn (fun r => r.opt == some true) 2 inv m rfl (fun k hk => by
    refine ⟨rfl, ?_⟩
    let Scur := Function.update (Function.update S src (List.replicate k true ++ (false :: rest)))
      dst (List.replicate (m - 1 - k) true)
    have hp1 := eb_push dst (fun _ => true) ({ r with opt := some true }) Scur
    have hrep : true :: List.replicate (m - 1 - k) true = List.replicate (m - k) true := by
      have : m - k = (m - 1 - k) + 1 := by omega
      rw [this, List.replicate_succ]
    have hS1 : Function.update Scur dst (true :: Scur dst) =
        Function.update (Function.update S src (List.replicate k true ++ (false :: rest)))
          dst (List.replicate (m - k) true) := by
      simp [Scur, hrep]
    rw [hS1] at hp1
    let Smid := Function.update (Function.update S src (List.replicate k true ++ (false :: rest)))
      dst (List.replicate (m - k) true)
    have hp2 := eb_pop src (fun r o => { r with opt := o }) ({ r with opt := some true }) Smid
    have hsrc_v : Smid src = List.replicate k true ++ (false :: rest) := by simp [Smid, hne]
    rw [hsrc_v] at hp2
    have hstep := eb_seq hp1 hp2
    cases k with
    | zero =>
      have hmk : m - 0 = m := by omega
      have hupd : Function.update Smid src rest =
          Function.update (Function.update S src rest) dst (List.replicate m true) := by
        ext x
        by_cases hxs : x = src
        · subst hxs; simp [hne]
        · by_cases hxd : x = dst
          · subst hxd; simp [Smid, hne.symm, hmk]
          · simp [Smid, hxs, hxd]
      simpa [inv, Scur, hupd] using hstep
    | succ k =>
      have hmk : m - (k + 1) = m - 1 - k := by omega
      have hupd : Function.update Smid src (List.replicate k true ++ (false :: rest)) =
          Function.update (Function.update S src (List.replicate k true ++ (false :: rest)))
            dst (List.replicate (m - 1 - k) true) := by
        ext x
        by_cases hxs : x = src
        · subst hxs; simp [hne]
        · by_cases hxd : x = dst
          · subst hxd; simp [Smid, hne.symm, hmk]
          · simp [Smid, hxs, hxd]
      simpa [inv, Scur, List.replicate_succ, hupd] using hstep)
  have hinit : inv m = ({ r with opt := (S src).head? }, Function.update S src (S src).tail) := by
    cases m with
    | zero =>
      simp only [inv, hS_split, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons]
      congr 1; ext x
      by_cases hxd : x = dst
      · subst hxd; simp [hne.symm, hdst]
      · simp [hxd]
    | succ m =>
      simp only [inv, hS_split, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons]
      have h0 : m + 1 - 1 - m = 0 := by omega
      rw [h0, List.replicate_zero]
      congr 1; ext x
      by_cases hxd : x = dst
      · subst hxd; simp [hne.symm, hdst]
      · simp [hxd]
  rw [hinit] at hloop
  have hload := eb_load (fun r => { r with flag := (r.opt == some false), opt := none })
    ({ r with opt := some false })
    (Function.update (Function.update S src rest) dst (List.replicate m true))
  have htot := eb_seq hpop0 (eb_seq hloop (by simpa using hload))
  have hlen : m ≤ (S src).length := by
    rw [hS, List.length_append, unary, List.length_append, List.length_replicate]; omega
  exact eb_mono htot (by omega)

private lemma popUnaryTo_none {src dst : Stk} (hne : src ≠ dst)
    (r : Reg) (S : Stk → Bits) (hdst : S dst = [])
    (hsrc : parseUnary (S src) = none) :
    ExecB (popUnaryTo src dst) (r, S) (3 * (S src).length + 4)
      ({ r with flag := false, opt := none },
       Function.update (Function.update S src []) dst (List.replicate (S src).length true)) := by
  have hall : ∀ b : Bits, ∀ acc, parseUnaryAux b acc = none → b = List.replicate b.length true := by
    intro b; induction b with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro acc h
      cases hd
      · simp [parseUnaryAux] at h
      · simp only [parseUnaryAux] at h
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (true :: ·) (ih (acc + 1) h)
  have hS : S src = List.replicate (S src).length true := hall (S src) 0 hsrc
  let m := (S src).length
  unfold popUnaryTo seqList
  let inv : ℕ → MState := fun k =>
    match k with
    | 0 => ({ r with opt := none },
            Function.update (Function.update S src []) dst (List.replicate m true))
    | k + 1 =>
      ({ r with opt := some true },
       Function.update (Function.update S src (List.replicate k true))
         dst (List.replicate (m - 1 - k) true))
  have hpop0 := eb_pop src (fun r o => { r with opt := o }) r S
  have hloop := eb_while_fn (fun r => r.opt == some true) 2 inv m rfl (fun k hk => by
    refine ⟨rfl, ?_⟩
    let Scur := Function.update (Function.update S src (List.replicate k true))
      dst (List.replicate (m - 1 - k) true)
    have hp1 := eb_push dst (fun _ => true) ({ r with opt := some true }) Scur
    have hrep : true :: List.replicate (m - 1 - k) true = List.replicate (m - k) true := by
      have : m - k = (m - 1 - k) + 1 := by omega
      rw [this, List.replicate_succ]
    have hS1 : Function.update Scur dst (true :: Scur dst) =
        Function.update (Function.update S src (List.replicate k true))
          dst (List.replicate (m - k) true) := by
      simp [Scur, hrep]
    rw [hS1] at hp1
    let Smid := Function.update (Function.update S src (List.replicate k true))
      dst (List.replicate (m - k) true)
    have hp2 := eb_pop src (fun r o => { r with opt := o }) ({ r with opt := some true }) Smid
    have hsrc_v : Smid src = List.replicate k true := by simp [Smid, hne]
    rw [hsrc_v] at hp2
    have hstep := eb_seq hp1 hp2
    cases k with
    | zero =>
      have hmk : m - 0 = m := by omega
      have hupd : Function.update Smid src [] =
          Function.update (Function.update S src []) dst (List.replicate m true) := by
        ext x
        by_cases hxs : x = src
        · subst hxs; simp [hne]
        · by_cases hxd : x = dst
          · subst hxd; simp [Smid, hne.symm, hmk]
          · simp [Smid, hxs, hxd]
      simpa [inv, Scur, hupd] using hstep
    | succ k =>
      have hmk : m - (k + 1) = m - 1 - k := by omega
      have hupd : Function.update Smid src (List.replicate k true) =
          Function.update (Function.update S src (List.replicate k true))
            dst (List.replicate (m - 1 - k) true) := by
        ext x
        by_cases hxs : x = src
        · subst hxs; simp [hne]
        · by_cases hxd : x = dst
          · subst hxd; simp [Smid, hne.symm, hmk]
          · simp [Smid, hxs, hxd]
      simpa [inv, Scur, List.replicate_succ, hupd] using hstep)
  have hinit : inv m = ({ r with opt := (S src).head? }, Function.update S src (S src).tail) := by
    cases hm : m with
    | zero =>
      have hSnil : S src = [] := List.eq_nil_of_length_eq_zero hm
      simp only [inv, hSnil, List.head?_nil, List.tail_nil]
      congr 1; funext x
      by_cases hxd : x = dst
      · subst hxd; simp [hne.symm, hdst, hm]
      · simp [hxd]
    | succ m' =>
      have hS' : S src = true :: List.replicate m' true := by
        rw [hS]; change List.replicate m true = _; rw [hm, List.replicate_succ]
      simp only [inv, hS', List.head?_cons, List.tail_cons]
      have h0 : m - 1 - m' = 0 := by omega
      rw [h0, List.replicate_zero]
      congr 1; ext x
      by_cases hxd : x = dst
      · subst hxd; simp [hne.symm, hdst]
      · simp [hxd]
  rw [hinit] at hloop
  have hload := eb_load (fun r => { r with flag := (r.opt == some false), opt := none })
    ({ r with opt := none })
    (Function.update (Function.update S src []) dst (List.replicate m true))
  have htot := eb_seq hpop0 (eb_seq hloop (by simpa using hload))
  exact eb_mono htot (by change 1 + (m * (1 + (1 + 1)) + 1 + 1) ≤ 3 * m + 4; omega)

-- 6. cmpLen a b t1 t2: compare |a| vs |b|, preserving all stacks
-- Sets b1 := (|a| < |b|), b2 := (|a| = |b|), opt := none
private def cmpLen (a b t1 t2 : Stk) : MProg :=
  seqList [
    .peek a (fun r o => { r with b1 := o.isSome }),
    .peek b (fun r o => { r with b2 := o.isSome }),
    .while (fun r => r.b1 && r.b2)
      (seqList [
        .pop a (fun r o => { r with opt := o }),
        .push t1 (fun r => r.opt.getD false),
        .pop b (fun r o => { r with opt := o }),
        .push t2 (fun r => r.opt.getD false),
        .peek a (fun r o => { r with b1 := o.isSome }),
        .peek b (fun r o => { r with b2 := o.isSome })
      ]),
    .load (fun r => { r with b1 := !r.b1 && r.b2, b2 := !r.b1 && !r.b2, opt := none }),
    revMove t1 a,
    revMove t2 b
  ]

private lemma cmpLen_spec {a b t1 t2 : Stk}
    (hab : a ≠ b) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (ht12 : t1 ≠ t2)
    (r : Reg) (S : Stk → Bits) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    ExecB (cmpLen a b t1 t2) (r, S) (13 * min (S a).length (S b).length + 9)
      ({ r with b1 := decide ((S a).length < (S b).length),
                b2 := decide ((S a).length = (S b).length),
                opt := none }, S) := by
  unfold cmpLen seqList
  let la := S a
  let lb := S b
  let k := min la.length lb.length
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update (Function.update S
      a (la.drop j)) b (lb.drop j)) t1 (la.take j).reverse) t2 (lb.take j).reverse
  let mkR : ℕ → Reg := fun j =>
    { r with
      b1 := (la.drop j).head?.isSome,
      b2 := (lb.drop j).head?.isSome,
      opt := if j = 0 then r.opt else some (lb.getD (j - 1) false) }
  have hp1 := eb_peek a (fun r o => { r with b1 := o.isSome }) r S
  have hp2 := eb_peek b (fun r o => { r with b2 := o.isSome }) ({ r with b1 := (S a).head?.isSome }) S
  let inv : ℕ → MState := fun m => (mkR (k - m), mkS (k - m))
  have hinit : inv k = ({ r with b1 := (S a).head?.isSome, b2 := (S b).head?.isSome }, S) := by
    simp only [inv, Nat.sub_self, mkR, mkS, List.drop_zero, List.take_zero, List.reverse_nil, ↓reduceIte]
    congr 1; ext x
    by_cases h1 : x = t2
    · subst h1; simp [ht2]
    · by_cases h2 : x = t1
      · subst h2; simp [h1, ht1]
      · by_cases h3 : x = b
        · subst h3; simp [h1, h2, lb]
        · by_cases h4 : x = a
          · subst h4; simp [h1, h2, h3, la]
          · simp [h1, h2, h3, h4]
  have hfalse : ((inv 0).1.b1 && (inv 0).1.b2) = false := by
    simp only [inv, Nat.sub_zero, mkR]
    by_cases hle : la.length ≤ lb.length
    · have hk : k = la.length := min_eq_left hle
      simp [hk, List.drop_length]
    · have hk : k = lb.length := min_eq_right (Nat.le_of_not_ge hle)
      simp [hk, List.drop_length]
  have hloop := eb_while_fn (fun r => r.b1 && r.b2) 6 inv k hfalse (fun m hm => by
    let j := k - (m + 1)
    have hj_lt : j < k := by omega
    have hja : j < la.length := lt_of_lt_of_le hj_lt (min_le_left _ _)
    have hjb : j < lb.length := lt_of_lt_of_le hj_lt (min_le_right _ _)
    have hda : la.drop j = la.getD j false :: la.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ hja]; exact List.drop_eq_getElem_cons hja
    have hdb : lb.drop j = lb.getD j false :: lb.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ hjb]; exact List.drop_eq_getElem_cons hjb
    have hta : (la.take (j + 1)).reverse = la.getD j false :: (la.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hja, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hja]
    have htb : (lb.take (j + 1)).reverse = lb.getD j false :: (lb.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjb, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hjb]
    have hc : ((inv (m + 1)).1.b1 && (inv (m + 1)).1.b2) = true := by
      simp [inv, mkR, j, hda, hdb]
    refine ⟨hc, ?_⟩
    have hj1 : k - m = j + 1 := by omega
    have h1 := eb_pop a (fun r o => { r with opt := o }) (mkR j) (mkS j)
    have ha_val : mkS j a = la.getD j false :: la.drop (j + 1) := by
      simp [mkS, hab, hat1, hat2, hda]
    rw [ha_val] at h1
    let S1 := Function.update (mkS j) a (la.drop (j + 1))
    let R1 := { mkR j with opt := some (la.getD j false) }
    have h2 := eb_push t1 (fun r => r.opt.getD false) R1 S1
    let S2 := Function.update S1 t1 ((la.take (j + 1)).reverse)
    have hS2 : Function.update S1 t1 (R1.opt.getD false :: S1 t1) = S2 := by
      have ht1_val : S1 t1 = (la.take j).reverse := by simp [S1, mkS, hat1.symm, ht12]
      simp [S2, R1, ht1_val, hta]
    rw [hS2] at h2
    have h3 := eb_pop b (fun r o => { r with opt := o }) R1 S2
    have hb_val : S2 b = lb.getD j false :: lb.drop (j + 1) := by
      simp [S2, S1, mkS, hab.symm, hbt1, hbt2, hdb]
    rw [hb_val] at h3
    let S3 := Function.update S2 b (lb.drop (j + 1))
    let R2 := { R1 with opt := some (lb.getD j false) }
    have h4 := eb_push t2 (fun r => r.opt.getD false) R2 S3
    have hS4 : Function.update S3 t2 (R2.opt.getD false :: S3 t2) = mkS (j + 1) := by
      have ht2_val : S3 t2 = (lb.take j).reverse := by
        simp [S3, S2, S1, mkS, hat2.symm, hbt2.symm, ht12.symm]
      rw [ht2_val]
      simp only [R2, Option.getD_some, ← htb]
      ext x
      by_cases hx4 : x = t2
      · subst hx4; simp [mkS]
      · by_cases hx3 : x = t1
        · subst hx3; simp [S3, S2, mkS, hbt1.symm, hx4]
        · by_cases hx2 : x = b
          · subst hx2; simp [S3, mkS, hx4, hx3]
          · by_cases hx1 : x = a
            · subst hx1; simp [S3, S2, S1, mkS, hx4, hx3, hx2]
            · simp [S3, S2, S1, mkS, hx4, hx3, hx2, hx1]
    rw [hS4] at h4
    have h5 := eb_peek a (fun r o => { r with b1 := o.isSome }) R2 (mkS (j + 1))
    have ha_val2 : mkS (j + 1) a = la.drop (j + 1) := by simp [mkS, hab, hat1, hat2]
    rw [ha_val2] at h5
    have h6 := eb_peek b (fun r o => { r with b2 := o.isSome })
      ({ R2 with b1 := (la.drop (j + 1)).head?.isSome }) (mkS (j + 1))
    have hb_val2 : mkS (j + 1) b = lb.drop (j + 1) := by simp [mkS, hbt1, hbt2]
    rw [hb_val2] at h6
    have hRfin : ({ R2 with b1 := (la.drop (j + 1)).head?.isSome,
                            b2 := (lb.drop (j + 1)).head?.isSome }) = mkR (j + 1) := by
      simp [R2, R1, mkR]
    rw [hRfin] at h6
    have hbody := eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 (eb_seq h5 h6))))
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have hload := eb_load
    (fun r => { r with b1 := !r.b1 && r.b2, b2 := !r.b1 && !r.b2, opt := none })
    (inv 0).1 (inv 0).2
  have hrb :
      ({ (inv 0).1 with b1 := !(inv 0).1.b1 && (inv 0).1.b2,
                        b2 := !(inv 0).1.b1 && !(inv 0).1.b2,
                        opt := none }) =
      { r with b1 := decide (la.length < lb.length),
               b2 := decide (la.length = lb.length),
               opt := none } := by
    simp only [inv, Nat.sub_zero, mkR]
    rcases lt_trichotomy la.length lb.length with hlt | heq | hgt
    · have hk : k = la.length := min_eq_left (Nat.le_of_lt hlt)
      simp [hk, List.drop_length, hlt, Nat.ne_of_lt hlt]
    · have hk : k = la.length := by simp [k, heq]
      simp [hk, heq, List.drop_length]
    · have hk : k = lb.length := min_eq_right (Nat.le_of_lt hgt)
      simp [hk, List.drop_length, hgt, Nat.not_lt_of_gt hgt, Nat.ne_of_gt hgt]
  rw [hrb] at hload
  let Rfin := { r with b1 := decide (la.length < lb.length),
                       b2 := decide (la.length = lb.length), opt := none }
  have hrev1 := revMove_spec hat1.symm Rfin (mkS k)
  have hS_t1 : mkS k t1 = (la.take k).reverse := by simp [mkS, ht12]
  have hS_a : mkS k a = la.drop k := by simp [mkS, hab, hat1, hat2]
  let Sm1 := Function.update (Function.update (mkS k) t1 []) a ((mkS k t1).reverse ++ mkS k a)
  have hrev2 := revMove_spec hbt2.symm ({ Rfin with opt := none }) Sm1
  have hSm1_t2 : Sm1 t2 = (lb.take k).reverse := by simp [Sm1, mkS, hat2.symm, ht12.symm]
  have hSm1_b : Sm1 b = lb.drop k := by simp [Sm1, mkS, hab.symm, hbt1, hbt2]
  have hSfinal : Function.update (Function.update Sm1 t2 []) b ((Sm1 t2).reverse ++ Sm1 b) = S := by
    rw [hSm1_t2, hSm1_b, List.reverse_reverse, List.take_append_drop]
    funext x
    by_cases hxb : x = b
    · subst hxb; simp [lb]
    · by_cases hxt2 : x = t2
      · subst hxt2; simp [hxb, ht2]
      · by_cases hxa : x = a
        · subst hxa
          simp only [Function.update_of_ne hxb, Function.update_of_ne hxt2]
          simp only [Sm1, Function.update_self, hS_t1, hS_a, List.reverse_reverse,
            List.take_append_drop, la]
        · by_cases hxt1 : x = t1
          · subst hxt1; simp [Sm1, hxb, hxt2, hxa, ht1]
          · simp [Sm1, mkS, hxb, hxt2, hxa, hxt1]
  rw [hSfinal] at hrev2
  have htot := eb_seq hp1 (eb_seq hp2 (eb_seq hloop (eb_seq hload (eb_seq hrev1 hrev2))))
  have hlen1 : (mkS k t1).length = k := by
    rw [hS_t1, List.length_reverse, List.length_take]; omega
  have hlen2 : (Sm1 t2).length = k := by
    rw [hSm1_t2, List.length_reverse, List.length_take]; omega
  rw [hlen1, hlen2] at htot
  have hRopt : ({ Rfin with opt := none }) = Rfin := rfl
  rw [hRopt] at htot
  have hk_eq : k = min (S a).length (S b).length := rfl
  exact eb_mono htot (by rw [← hk_eq]; omega)

-- 7. readBitAt arr idx t1 t2: read arr.getD (|idx|) false into b1, preserving all stacks
private def readBitAt (arr idx t1 t2 : Stk) : MProg :=
  seqList [
    .peek idx (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop idx (fun r o => { r with opt := o }),
        .push t1 (fun r => r.opt.getD false),
        .pop arr (fun r o => { r with opt := o }),
        .ite (fun r => r.opt.isSome) (.push t2 fun r => r.opt.getD false) .nop,
        .peek idx (fun r o => { r with flag := o.isSome })
      ]),
    .peek arr (fun r o => { r with b1 := o.getD false, opt := none }),
    revMove t2 arr,
    revMove t1 idx
  ]

private lemma readBitAt_spec {arr idx t1 t2 : Stk}
    (hai : arr ≠ idx) (hat1 : arr ≠ t1) (hat2 : arr ≠ t2)
    (hit1 : idx ≠ t1) (hit2 : idx ≠ t2) (ht12 : t1 ≠ t2)
    (r : Reg) (S : Stk → Bits) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    ExecB (readBitAt arr idx t1 t2) (r, S) (14 * (S idx).length + 8)
      ({ r with flag := false, b1 := (S arr).getD (S idx).length false, opt := none }, S) := by
  unfold readBitAt seqList
  let la := S arr
  let li := S idx
  let k := li.length
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update (Function.update S
      arr (la.drop j)) idx (li.drop j)) t1 (li.take j).reverse) t2 (la.take j).reverse
  let mkR : ℕ → Reg := fun j =>
    { r with
      flag := (li.drop j).head?.isSome,
      opt := if j = 0 then r.opt else (la.drop (j - 1)).head? }
  have hp0 := eb_peek idx (fun r o => { r with flag := o.isSome }) r S
  let inv : ℕ → MState := fun m => (mkR (k - m), mkS (k - m))
  have hinit : inv k = ({ r with flag := (S idx).head?.isSome }, S) := by
    simp only [inv, Nat.sub_self, mkR, mkS, List.drop_zero, List.take_zero, List.reverse_nil, ↓reduceIte]
    congr 1; ext x
    by_cases h1 : x = t2
    · subst h1; simp [ht2]
    · by_cases h2 : x = t1
      · subst h2; simp [h1, ht1]
      · by_cases h3 : x = idx
        · subst h3; simp [h1, h2, li]
        · by_cases h4 : x = arr
          · subst h4; simp [h1, h2, h3, la]
          · simp [h1, h2, h3, h4]
  have hfalse : (inv 0).1.flag = false := by
    simp [inv, mkR, k, List.drop_length]
  have hloop := eb_while_fn (fun r => r.flag) 6 inv k hfalse (fun m hm => by
    let j := k - (m + 1)
    have hji : j < li.length := by omega
    have hdi : li.drop j = li.getD j false :: li.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ hji]; exact List.drop_eq_getElem_cons hji
    have hti : (li.take (j + 1)).reverse = li.getD j false :: (li.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hji, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hji]
    have hc : (inv (m + 1)).1.flag = true := by simp [inv, mkR, j, hdi]
    refine ⟨hc, ?_⟩
    have hj1 : k - m = j + 1 := by omega
    have h1 := eb_pop idx (fun r o => { r with opt := o }) (mkR j) (mkS j)
    have hi_val : mkS j idx = li.getD j false :: li.drop (j + 1) := by
      simp [mkS, hit1, hit2, hdi]
    rw [hi_val] at h1
    let S1 := Function.update (mkS j) idx (li.drop (j + 1))
    let R1 := { mkR j with opt := some (li.getD j false) }
    have h2 := eb_push t1 (fun r => r.opt.getD false) R1 S1
    let S2 := Function.update S1 t1 (li.take (j + 1)).reverse
    have hS2 : Function.update S1 t1 (R1.opt.getD false :: S1 t1) = S2 := by
      have ht1v : S1 t1 = (li.take j).reverse := by simp [S1, mkS, hit1.symm, ht12]
      simp [S2, R1, ht1v, hti]
    rw [hS2] at h2
    have h3 := eb_pop arr (fun r o => { r with opt := o }) R1 S2
    have ha_val : S2 arr = la.drop j := by simp [S2, S1, mkS, hai, hat1, hat2]
    rw [ha_val] at h3
    let S3 := Function.update S2 arr (la.drop j).tail
    let R2 := { R1 with opt := (la.drop j).head? }
    have h4 : ExecB (.ite (fun r => r.opt.isSome) (.push t2 fun r => r.opt.getD false) .nop)
        (R2, S3) 2 (R2, mkS (j + 1)) := by
      by_cases hja : j < la.length
      · have hda : la.drop j = la.getD j false :: la.drop (j + 1) := by
          rw [List.getD_eq_getElem _ _ hja]; exact List.drop_eq_getElem_cons hja
        have hta : (la.take (j + 1)).reverse = la.getD j false :: (la.take j).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem hja, Option.toList_some,
              List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.getD_eq_getElem _ _ hja]
        have hsome : R2.opt.isSome = true := by simp [R2, hda]
        have hp := eb_push t2 (fun r => r.opt.getD false) R2 S3
        have hS4 : Function.update S3 t2 (R2.opt.getD false :: S3 t2) = mkS (j + 1) := by
          have ht2v : S3 t2 = (la.take j).reverse := by
            simp [S3, S2, S1, mkS, hat2.symm, hit2.symm, ht12.symm]
          rw [ht2v]
          have hoptv : R2.opt.getD false = la.getD j false := by simp [R2, hda]
          rw [hoptv, ← hta]
          ext x
          by_cases hx4 : x = t2
          · subst hx4; simp [mkS]
          · by_cases hx3 : x = t1
            · subst hx3; simp [S3, S2, mkS, hat1.symm, hx4]
            · by_cases hx2 : x = idx
              · subst hx2; simp [S3, S2, S1, mkS, hai.symm, hx4, hx3]
              · by_cases hx1 : x = arr
                · subst hx1; simp [S3, mkS, hda, hx4, hx3, hx2]
                · simp [S3, S2, S1, mkS, hx4, hx3, hx2, hx1]
        rw [hS4] at hp
        exact eb_ite_true hsome hp
      · have hge : la.length ≤ j := Nat.le_of_not_lt hja
        have hda : la.drop j = [] := List.drop_eq_nil_of_le hge
        have hda1 : la.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hta1 : la.take (j + 1) = la.take j := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
        have hnone : R2.opt.isSome = false := by simp [R2, hda]
        have hS3 : S3 = mkS (j + 1) := by
          ext x
          by_cases hx4 : x = t2
          · subst hx4; simp [S3, S2, S1, mkS, hat2.symm, hit2.symm, ht12.symm, hta1]
          · by_cases hx3 : x = t1
            · subst hx3; simp [S3, S2, mkS, hat1.symm, hx4]
            · by_cases hx2 : x = idx
              · subst hx2; simp [S3, S2, S1, mkS, hai.symm, hx4, hx3]
              · by_cases hx1 : x = arr
                · subst hx1; simp [S3, mkS, hda, hda1, hx4, hx3, hx2]
                · simp [S3, S2, S1, mkS, hx4, hx3, hx2, hx1]
        rw [hS3]
        exact eb_mono (eb_ite_false hnone (eb_nop (R2, mkS (j + 1)))) (by omega)
    have h5 := eb_peek idx (fun r o => { r with flag := o.isSome }) R2 (mkS (j + 1))
    have hi_val2 : mkS (j + 1) idx = li.drop (j + 1) := by simp [mkS, hit1, hit2]
    rw [hi_val2] at h5
    have hRfin : ({ R2 with flag := (li.drop (j + 1)).head?.isSome }) = mkR (j + 1) := by
      simp [R2, R1, mkR]
    rw [hRfin] at h5
    have hbody := eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have hpeek := eb_peek arr (fun r o => { r with b1 := o.getD false, opt := none })
    (inv 0).1 (inv 0).2
  have ha_fin : (inv 0).2 arr = la.drop k := by simp [inv, mkS, hai, hat1, hat2]
  have hgetD : (la.drop k).head?.getD false = la.getD k false := by
    by_cases hlt : k < la.length
    · rw [List.drop_eq_getElem_cons hlt, List.head?_cons, Option.getD_some,
          List.getD_eq_getElem _ _ hlt]
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt), List.head?_nil, Option.getD_none,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
  rw [ha_fin, hgetD] at hpeek
  have hRpeek : ({ (inv 0).1 with b1 := la.getD k false, opt := none }) =
      { r with flag := false, b1 := la.getD k false, opt := none } := by
    simp [inv, mkR, k, List.drop_length]
  rw [hRpeek] at hpeek
  let Rfin := { r with flag := false, b1 := la.getD k false, opt := none }
  have hrev1 := revMove_spec hat2.symm Rfin (mkS k)
  have hS_t2 : mkS k t2 = (la.take k).reverse := by simp [mkS]
  have hS_a : mkS k arr = la.drop k := by simp [mkS, hai, hat1, hat2]
  let Sm1 := Function.update (Function.update (mkS k) t2 []) arr ((mkS k t2).reverse ++ mkS k arr)
  have hrev2 := revMove_spec hit1.symm ({ Rfin with opt := none }) Sm1
  have hSm1_t1 : Sm1 t1 = (li.take k).reverse := by simp [Sm1, mkS, hat1.symm, ht12]
  have hSm1_i : Sm1 idx = li.drop k := by simp [Sm1, mkS, hai.symm, hit1, hit2]
  have hSfinal : Function.update (Function.update Sm1 t1 []) idx ((Sm1 t1).reverse ++ Sm1 idx) = S := by
    rw [hSm1_t1, hSm1_i, List.reverse_reverse, List.take_append_drop]
    funext x
    by_cases hxi : x = idx
    · subst hxi; simp [li]
    · by_cases hxt1 : x = t1
      · subst hxt1; simp [hxi, ht1]
      · by_cases hxa : x = arr
        · subst hxa
          simp only [Function.update_of_ne hxi, Function.update_of_ne hxt1]
          simp only [Sm1, Function.update_self, hS_t2, hS_a, List.reverse_reverse,
            List.take_append_drop, la]
        · by_cases hxt2 : x = t2
          · subst hxt2; simp [Sm1, hxi, hxt1, hxa, ht2]
          · simp [Sm1, mkS, hxi, hxt1, hxa, hxt2]
  rw [hSfinal] at hrev2
  have htot := eb_seq hp0 (eb_seq hloop (eb_seq hpeek (eb_seq hrev1 hrev2)))
  have hlen1 : (mkS k t2).length ≤ k := by
    rw [hS_t2, List.length_reverse, List.length_take]; exact min_le_left _ _
  have hlen2 : (Sm1 t1).length = k := by
    rw [hSm1_t1, List.length_reverse, List.length_take]; omega
  rw [hlen2] at htot
  have hRopt : ({ Rfin with opt := none }) = Rfin := rfl
  rw [hRopt] at htot
  have hk_eq : k = (S idx).length := rfl
  exact eb_mono htot (by omega)

-- 8. mulAddTo a b c dst t1 t2: sets dst to a list of length |a|*|b| + |c| (allows a = c!)
private def mulAddTo (a b c dst t1 t2 : Stk) : MProg :=
  seqList [
    copyStk c dst t1,
    .peek a (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop a (fun r o => { r with opt := o }),
        .push t2 (fun r => r.opt.getD false),
        copyStk b dst t1,
        .peek a (fun r o => { r with flag := o.isSome })
      ]),
    revMove t2 a
  ]

private lemma mulAddTo_spec {a b c dst t1 t2 : Stk}
    (hab : a ≠ b) (had : a ≠ dst) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbd : b ≠ dst) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hcd : c ≠ dst) (hct1 : c ≠ t1)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (ht12 : t1 ≠ t2)
    (r : Reg) (S : Stk → Bits) (hdst : S dst = []) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    ∃ L : Bits, L.length = (S a).length * (S b).length + (S c).length ∧
      ExecB (mulAddTo a b c dst t1 t2) (r, S)
        (7 * (S c).length + (S a).length * (7 * (S b).length + 11) + 9)
        ({ r with flag := false, opt := none }, Function.update S dst L) := by
  unfold mulAddTo seqList
  let la := S a
  let lb := S b
  let lc := S c
  let k := la.length
  let buildL : ℕ → Bits := fun j => (List.replicate j lb).flatten ++ lc
  have hbuildL_len : ∀ j, (buildL j).length = j * lb.length + lc.length := by
    intro j; induction j with
    | zero => simp [buildL]
    | succ j ih => simp [buildL, List.replicate_succ, ih]; ring
  have h1 := copyStk_spec hcd hct1 hdt1 r S ht1
  let S0 := Function.update S dst (lc ++ S dst)
  have hS0_dst : S0 dst = lc := by simp [S0, hdst]
  have h2 := eb_peek a (fun r o => { r with flag := o.isSome }) ({ r with opt := none }) S0
  have hS0_a : S0 a = la := by simp [S0, had, la]
  rw [hS0_a] at h2
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update S
      dst (buildL j)) a (la.drop j)) t2 (la.take j).reverse
  let mkR : ℕ → Reg := fun j =>
    { r with flag := (la.drop j).head?.isSome, opt := none }
  let inv : ℕ → MState := fun m => (mkR (k - m), mkS (k - m))
  have hinit : inv k = ({ r with flag := la.head?.isSome, opt := none }, S0) := by
    simp only [inv, Nat.sub_self, mkR, mkS, List.drop_zero, List.take_zero, List.reverse_nil, buildL,
      List.replicate_zero, List.flatten_nil, List.nil_append]
    congr 1; ext x
    by_cases hx1 : x = t2
    · subst hx1; simp [S0, hdt2.symm, ht2]
    · by_cases hx2 : x = a
      · subst hx2; simp [S0, hx1, had, la]
      · by_cases hx3 : x = dst
        · subst hx3; simp [S0, hx1, hx2, hdst]
        · simp [S0, hx1, hx2, hx3]
  have hfalse : (inv 0).1.flag = false := by simp [inv, mkR, k, List.drop_length]
  have hloop := eb_while_fn (fun r => r.flag) (7 * lb.length + 7) inv k hfalse (fun m hm => by
    let j := k - (m + 1)
    have hja : j < la.length := by omega
    have hda : la.drop j = la.getD j false :: la.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ hja]; exact List.drop_eq_getElem_cons hja
    have hta : (la.take (j + 1)).reverse = la.getD j false :: (la.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hja, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hja]
    have hc : (inv (m + 1)).1.flag = true := by simp [inv, mkR, j, hda]
    refine ⟨hc, ?_⟩
    have hj1 : k - m = j + 1 := by omega
    have hp1 := eb_pop a (fun r o => { r with opt := o }) (mkR j) (mkS j)
    have ha_v : mkS j a = la.getD j false :: la.drop (j + 1) := by simp [mkS, hat2, hda]
    rw [ha_v] at hp1
    let S1 := Function.update (mkS j) a (la.drop (j + 1))
    let R1 := { mkR j with opt := some (la.getD j false) }
    have hp2 := eb_push t2 (fun r => r.opt.getD false) R1 S1
    let S2 := Function.update S1 t2 (la.take (j + 1)).reverse
    have hS2 : Function.update S1 t2 (R1.opt.getD false :: S1 t2) = S2 := by
      have ht2v : S1 t2 = (la.take j).reverse := by simp [S1, mkS, hat2.symm]
      simp [S2, R1, ht2v, hta]
    rw [hS2] at hp2
    have hS2_t1 : S2 t1 = [] := by simp [S2, S1, mkS, hat1.symm, hdt1.symm, ht12, ht1]
    have hS2_b : S2 b = lb := by simp [S2, S1, mkS, hab.symm, hbd, hbt2, lb]
    have hp3 := copyStk_spec hbd hbt1 hdt1 R1 S2 hS2_t1
    rw [hS2_b] at hp3
    have hS3 : Function.update S2 dst (lb ++ S2 dst) = mkS (j + 1) := by
      have hdstv : S2 dst = buildL j := by simp [S2, S1, mkS, had.symm, hdt2]
      rw [hdstv]
      have hbl : lb ++ buildL j = buildL (j + 1) := by simp [buildL, List.replicate_succ]
      rw [hbl]
      ext x
      by_cases hx1 : x = dst
      · subst hx1; simp [mkS, had.symm, hdt2]
      · by_cases hx2 : x = t2
        · subst hx2; simp [S2, mkS, hx1]
        · by_cases hx3 : x = a
          · subst hx3; simp [S2, S1, mkS, hx1, hx2]
          · simp [S2, S1, mkS, hx1, hx2, hx3]
    rw [hS3] at hp3
    have hp4 := eb_peek a (fun r o => { r with flag := o.isSome })
      ({ R1 with opt := none }) (mkS (j + 1))
    have ha_v2 : mkS (j + 1) a = la.drop (j + 1) := by simp [mkS, hat2]
    rw [ha_v2] at hp4
    have hRfin : ({ R1 with opt := none, flag := (la.drop (j + 1)).head?.isSome }) = mkR (j + 1) := by
      simp [R1, mkR]
    rw [hRfin] at hp4
    have hbody := eb_seq hp1 (eb_seq hp2 (eb_seq hp3 hp4))
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have hrev := revMove_spec hat2.symm (inv 0).1 (inv 0).2
  have ht2_fin : (inv 0).2 t2 = la.reverse := by simp [inv, mkS, k, List.take_length]
  have ha_fin : (inv 0).2 a = [] := by simp [inv, mkS, k, hat2, List.drop_length]
  have hSfin :
      Function.update (Function.update (inv 0).2 t2 []) a (((inv 0).2 t2).reverse ++ (inv 0).2 a) =
      Function.update S dst (buildL k) := by
    rw [ht2_fin, ha_fin, List.reverse_reverse, List.append_nil]
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [had, la]
    · by_cases hxt2 : x = t2
      · subst hxt2; simp [hxa, hdt2.symm, ht2]
      · by_cases hxd : x = dst
        · subst hxd; simp [inv, mkS, hxa, hxt2]
        · simp [inv, mkS, hxa, hxt2, hxd]
  rw [hSfin] at hrev
  have hRfin : ({ (inv 0).1 with opt := none }) = { r with flag := false, opt := none } := by
    simp [inv, mkR, k, List.drop_length]
  rw [hRfin] at hrev
  have htot := eb_seq h1 (eb_seq h2 (eb_seq hloop hrev))
  rw [ht2_fin, List.length_reverse] at htot
  refine ⟨buildL k, hbuildL_len k, eb_mono htot ?_⟩
  have hmul : k * (1 + (7 * lb.length + 7)) + 1 + (3 * k + 2) =
      k * (7 * lb.length + 11) + 3 := by ring
  have hk_eq : k = (S a).length := rfl
  have hlb_eq : lb.length = (S b).length := rfl
  have hlc_eq : lc.length = (S c).length := rfl
  rw [← hk_eq, ← hlb_eq]
  omega

-- 9. readMatBit iStk jStk: sets b1 := matGet |nStk| mat |iStk| |jStk|
private def readMatBit (iStk jStk : Stk) : MProg :=
  seqList [
    mulAddTo iStk .nStk jStk .addr .s1 .s2,
    readBitAt .mat .addr .s1 .s2,
    clearStk .addr
  ]

private lemma readMatBit_spec {iStk jStk : Stk}
    (hi : iStk ≠ .mat ∧ iStk ≠ .nStk ∧ iStk ≠ .addr ∧ iStk ≠ .s1 ∧ iStk ≠ .s2)
    (hj : jStk ≠ .addr ∧ jStk ≠ .s1)
    (r : Reg) (S : Stk → Bits)
    (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ExecB (readMatBit iStk jStk) (r, S)
      (23 * (S jStk).length + (S iStk).length * (23 * (S .nStk).length + 11) + 19)
      ({ r with flag := false,
                b1 := matGet (S .nStk).length (S .mat) (S iStk).length (S jStk).length,
                opt := none }, S) := by
  unfold readMatBit; simp only [seqList]
  rcases mulAddTo_spec hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    (by decide) (by decide) (by decide) hj.1 hj.2 (by decide) (by decide) (by decide)
    r S haddr hs1 hs2 with ⟨L, hLlen, hmul⟩
  let S1 := Function.update S .addr L
  have hS1_s1 : S1 .s1 = [] := by simp [S1, hs1]
  have hS1_s2 : S1 .s2 = [] := by simp [S1, hs2]
  have hread := readBitAt_spec (arr := .mat) (idx := .addr) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ({ r with flag := false, opt := none }) S1 hS1_s1 hS1_s2
  have hS1_addr : S1 .addr = L := by simp [S1]
  have hS1_mat : S1 .mat = S .mat := by simp [S1]
  rw [hS1_addr, hS1_mat, hLlen] at hread
  have hclr := clearStk_spec .addr
    ({ r with flag := false, b1 := (S .mat).getD ((S iStk).length * (S .nStk).length + (S jStk).length) false,
              opt := none }) S1
  rw [hS1_addr, hLlen] at hclr
  have hSfin : Function.update S1 .addr [] = S := by
    ext x
    by_cases hx : x = .addr
    · subst hx; simp [haddr]
    · simp [S1, hx]
  rw [hSfin] at hclr
  have htot := eb_seq hmul (eb_seq hread hclr)
  refine eb_mono (by simpa [matGet] using htot) ?_
  have hlin :
      7 * (S jStk).length + (S iStk).length * (7 * (S .nStk).length + 11) + 9 +
        (14 * ((S iStk).length * (S .nStk).length + (S jStk).length) + 8 +
          (2 * ((S iStk).length * (S .nStk).length + (S jStk).length) + 2)) =
      23 * (S jStk).length + (S iStk).length * (23 * (S .nStk).length + 11) + 19 := by ring
  omega

-- 10. skipFalses frogs s2 idx s1: skip |idx| unary entries of frogs into s2, moving idx to s1
private def skipOneUnary (src dst : Stk) : MProg :=
  seqList [
    .pop src (fun r o => { r with opt := o }),
    .push dst (fun r => r.opt.getD false),
    .while (fun r => r.opt == some true)
      (seqList [
        .pop src (fun r o => { r with opt := o }),
        .push dst (fun r => r.opt.getD false)
      ])
  ]

private lemma skipOneUnary_spec {src dst : Stk} (hne : src ≠ dst)
    (r : Reg) (S : Stk → Bits) (v : ℕ) (rest : Bits)
    (hsrc : S src = unary v ++ rest) :
    ExecB (skipOneUnary src dst) (r, S) (3 * v + 3)
      ({ r with opt := some false },
       Function.update (Function.update S src rest) dst ((unary v).reverse ++ S dst)) := by
  unfold skipOneUnary seqList
  have hS_split : S src = List.replicate v true ++ (false :: rest) := by
    rw [hsrc, unary, List.append_assoc]; rfl
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ r with opt := some false },
            Function.update (Function.update S src rest) dst ((unary v).reverse ++ S dst))
    | m + 1 =>
      ({ r with opt := some true },
       Function.update (Function.update S src (List.replicate m true ++ (false :: rest)))
         dst (List.replicate (v - m) true ++ S dst))
  have hp0 := eb_pop src (fun r o => { r with opt := o }) r S
  have hp1 := eb_push dst (fun r => r.opt.getD false)
    ({ r with opt := (S src).head? }) (Function.update S src (S src).tail)
  have hinit : ({ r with opt := (S src).head? },
      Function.update (Function.update S src (S src).tail) dst
        ((S src).head?.getD false :: (Function.update S src (S src).tail) dst)) = inv v := by
    cases v with
    | zero =>
      simp only [inv, hS_split, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.getD_some, unary, List.reverse_singleton, List.singleton_append]
      congr 1; simp [hne.symm]
    | succ v =>
      simp only [inv, hS_split, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some]
      have h1 : v + 1 - v = 1 := by omega
      rw [h1]
      congr 1; simp [hne.symm]
  rw [hinit] at hp1
  have hloop := eb_while_fn (fun r => r.opt == some true) 2 inv v rfl (fun m hm => by
    refine ⟨rfl, ?_⟩
    let Scur := Function.update (Function.update S src (List.replicate m true ++ (false :: rest)))
      dst (List.replicate (v - m) true ++ S dst)
    have h1 := eb_pop src (fun r o => { r with opt := o }) ({ r with opt := some true }) Scur
    have hsrcv : Scur src = List.replicate m true ++ (false :: rest) := by simp [Scur, hne]
    rw [hsrcv] at h1
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons] at h1
      let S1 := Function.update Scur src rest
      have h2 := eb_push dst (fun r => r.opt.getD false) ({ r with opt := some false }) S1
      have hS2 : Function.update S1 dst (false :: S1 dst) =
          Function.update (Function.update S src rest) dst ((unary v).reverse ++ S dst) := by
        have hdstv : S1 dst = List.replicate v true ++ S dst := by simp [S1, Scur, hne.symm]
        rw [hdstv]
        have hrev : (unary v).reverse = false :: List.replicate v true := by
          simp [unary, List.reverse_append, List.reverse_replicate]
        rw [hrev, List.cons_append]
        ext x
        by_cases hxd : x = dst
        · subst hxd; simp
        · by_cases hxs : x = src
          · subst hxs; simp [S1, hxd]
          · simp [S1, Scur, hxd, hxs]
      simpa [inv, Scur, hS2] using eb_seq h1 h2
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons] at h1
      let S1 := Function.update Scur src (List.replicate m true ++ (false :: rest))
      have h2 := eb_push dst (fun r => r.opt.getD false) ({ r with opt := some true }) S1
      have hS2 : Function.update S1 dst (true :: S1 dst) =
          Function.update (Function.update S src (List.replicate m true ++ (false :: rest)))
            dst (List.replicate (v - m) true ++ S dst) := by
        have hdstv : S1 dst = List.replicate (v - (m + 1)) true ++ S dst := by
          simp [S1, Scur, hne.symm]
        rw [hdstv]
        have hrep : true :: (List.replicate (v - (m + 1)) true ++ S dst) =
            List.replicate (v - m) true ++ S dst := by
          have : v - m = (v - (m + 1)) + 1 := by omega
          rw [this, List.replicate_succ, List.cons_append]
        rw [hrep]
        ext x
        by_cases hxd : x = dst
        · subst hxd; simp
        · by_cases hxs : x = src
          · subst hxs; simp [S1, hxd]
          · simp [S1, Scur, hxd, hxs]
      simpa [inv, Scur, hS2] using eb_seq h1 h2)
  have htot := eb_seq hp0 (eb_seq hp1 hloop)
  exact eb_mono htot (by omega)

private def skipFalses (src dst idx tmp : Stk) : MProg :=
  seqList [
    .peek idx (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop idx (fun r o => { r with opt := o }),
        .push tmp (fun r => r.opt.getD false),
        skipOneUnary src dst,
        .peek idx (fun r o => { r with flag := o.isSome })
      ])
  ]

private lemma flatMap_unary_split (F : List ℕ) {i : ℕ} (hi : i < F.length) :
    F.flatMap unary =
      (F.take i).flatMap unary ++ unary (F.getD i 0) ++ (F.drop (i + 1)).flatMap unary := by
  have hsplit : F = F.take i ++ F.getD i 0 :: F.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hsplit]
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma flatMap_unary_length (F : List ℕ) :
    (F.flatMap unary).length = F.sum + F.length := by
  induction F with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil, ih, List.sum_cons]
    omega

private lemma skipFalses_spec {src dst idx tmp : Stk}
    (hsd : src ≠ dst) (hsi : src ≠ idx) (hst : src ≠ tmp)
    (hdi : dst ≠ idx) (hdt : dst ≠ tmp) (hit : idx ≠ tmp)
    (r : Reg) (S : Stk → Bits) (F : List ℕ)
    (hsrc : S src = F.flatMap unary) (hdst : S dst = []) (htmp : S tmp = [])
    (hi : (S idx).length < F.length) :
    ExecB (skipFalses src dst idx tmp) (r, S)
      ((S idx).length * (3 * F.sum + 7) + 2)
      ({ r with flag := false, opt := if (S idx).length = 0 then r.opt else some false },
       Function.update (Function.update (Function.update (Function.update S
         src ((F.drop (S idx).length).flatMap unary))
         dst (((F.take (S idx).length).flatMap unary).reverse))
         idx []) tmp (S idx).reverse) := by
  unfold skipFalses; simp only [seqList]
  let li := S idx
  let k := li.length
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update (Function.update S
      src ((F.drop j).flatMap unary))
      dst (((F.take j).flatMap unary).reverse))
      idx (li.drop j)) tmp (li.take j).reverse
  let mkR : ℕ → Reg := fun j =>
    { r with flag := (li.drop j).head?.isSome, opt := if j = 0 then r.opt else some false }
  have hp0 := eb_peek idx (fun r o => { r with flag := o.isSome }) r S
  let inv : ℕ → MState := fun m => (mkR (k - m), mkS (k - m))
  have hinit : inv k = ({ r with flag := li.head?.isSome }, S) := by
    simp only [inv, Nat.sub_self, mkR, mkS, List.drop_zero, List.take_zero, List.flatMap_nil,
      List.reverse_nil, ↓reduceIte]
    congr 1; ext x
    by_cases h1 : x = tmp
    · subst h1; simp [htmp]
    · by_cases h2 : x = idx
      · subst h2; simp [h1, li]
      · by_cases h3 : x = dst
        · subst h3; simp [h1, h2, hdst]
        · by_cases h4 : x = src
          · subst h4; simp [h1, h2, h3, hsrc]
          · simp [h1, h2, h3, h4]
  have hfalse : (inv 0).1.flag = false := by simp [inv, mkR, k, List.drop_length]
  have hloop := eb_while_fn (fun r => r.flag) (3 * F.sum + 6) inv k hfalse (fun m hm => by
    let j := k - (m + 1)
    have hji : j < li.length := by omega
    have hjF : j < F.length := lt_trans hji hi
    have hdi_c : li.drop j = li.getD j false :: li.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ hji]; exact List.drop_eq_getElem_cons hji
    have hti_c : (li.take (j + 1)).reverse = li.getD j false :: (li.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hji, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hji]
    have hc : (inv (m + 1)).1.flag = true := by simp [inv, mkR, j, hdi_c]
    refine ⟨hc, ?_⟩
    have hj1 : k - m = j + 1 := by omega
    have h1 := eb_pop idx (fun r o => { r with opt := o }) (mkR j) (mkS j)
    have hi_v : mkS j idx = li.getD j false :: li.drop (j + 1) := by simp [mkS, hit, hdi_c]
    rw [hi_v] at h1
    let S1 := Function.update (mkS j) idx (li.drop (j + 1))
    let R1 := { mkR j with opt := some (li.getD j false) }
    have h2 := eb_push tmp (fun r => r.opt.getD false) R1 S1
    let S2 := Function.update S1 tmp (li.take (j + 1)).reverse
    have hS2 : Function.update S1 tmp (R1.opt.getD false :: S1 tmp) = S2 := by
      have htv : S1 tmp = (li.take j).reverse := by simp [S1, mkS, hit.symm]
      simp [S2, R1, htv, hti_c]
    rw [hS2] at h2
    have hdropF : (F.drop j).flatMap unary = unary (F.getD j 0) ++ (F.drop (j + 1)).flatMap unary := by
      rw [List.getD_eq_getElem _ _ hjF, List.drop_eq_getElem_cons hjF, List.flatMap_cons]
    have hS2_src : S2 src = unary (F.getD j 0) ++ (F.drop (j + 1)).flatMap unary := by
      simp [S2, S1, mkS, hsd, hsi, hst, hdropF]
    have h3 := skipOneUnary_spec hsd R1 S2 (F.getD j 0) ((F.drop (j + 1)).flatMap unary) hS2_src
    have hS3 :
        Function.update (Function.update S2 src ((F.drop (j + 1)).flatMap unary))
          dst ((unary (F.getD j 0)).reverse ++ S2 dst) = mkS (j + 1) := by
      have hdv : S2 dst = ((F.take j).flatMap unary).reverse := by
        simp [S2, S1, mkS, hdi, hdt]
      rw [hdv]
      have htakeF : ((F.take (j + 1)).flatMap unary).reverse =
          (unary (F.getD j 0)).reverse ++ ((F.take j).flatMap unary).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjF, Option.toList_some,
            List.flatMap_append, List.flatMap_singleton, List.reverse_append,
            List.getD_eq_getElem _ _ hjF]
      rw [← htakeF]
      ext x
      by_cases hx1 : x = dst
      · subst hx1; simp [mkS, hdi, hdt]
      · by_cases hx2 : x = src
        · subst hx2; simp [mkS, hx1, hsi, hst]
        · by_cases hx3 : x = tmp
          · subst hx3; simp [S2, mkS, hx1, hx2]
          · by_cases hx4 : x = idx
            · subst hx4; simp [S2, S1, mkS, hx1, hx2, hx3]
            · simp [S2, S1, mkS, hx1, hx2, hx3, hx4]
    rw [hS3] at h3
    have h4 := eb_peek idx (fun r o => { r with flag := o.isSome })
      ({ R1 with opt := some false }) (mkS (j + 1))
    have hi_v2 : mkS (j + 1) idx = li.drop (j + 1) := by simp [mkS, hit]
    rw [hi_v2] at h4
    have hRfin : ({ R1 with opt := some false, flag := (li.drop (j + 1)).head?.isSome }) = mkR (j + 1) := by
      simp [R1, mkR]
    rw [hRfin] at h4
    have hle_sum : F.getD j 0 ≤ F.sum := by
      rw [List.getD_eq_getElem _ _ hjF]
      exact List.le_sum_of_mem (List.getElem_mem hjF)
    have hbody := eb_seq h1 (eb_seq h2 (eb_seq h3 h4))
    have hbd_step : 1 + (1 + (3 * F.getD j 0 + 3 + 1)) ≤ 3 * F.sum + 6 := by omega
    exact eb_mono (by simpa [inv, j, hj1] using hbody) hbd_step)
  rw [hinit] at hloop
  have htot := eb_seq hp0 hloop
  have hfinS : (inv 0).2 =
      Function.update (Function.update (Function.update (Function.update S
        src ((F.drop k).flatMap unary))
        dst (((F.take k).flatMap unary).reverse))
        idx []) tmp li.reverse := by
    simp [inv, mkS, k, List.drop_length, List.take_length]
  have hfinR : (inv 0).1 = { r with flag := false, opt := if k = 0 then r.opt else some false } := by
    simp [inv, mkR, k]
  have hfin_pair : inv 0 =
      ({ r with flag := false, opt := if (S idx).length = 0 then r.opt else some false },
       Function.update (Function.update (Function.update (Function.update S
         src ((F.drop (S idx).length).flatMap unary))
         dst (((F.take (S idx).length).flatMap unary).reverse))
         idx []) tmp (S idx).reverse) :=
    Prod.ext hfinR hfinS
  rw [hfin_pair] at htot
  have hk_eq : k = (S idx).length := rfl
  have h1 : 1 + (3 * F.sum + 6) = 3 * F.sum + 7 := by omega
  exact eb_mono htot (by rw [← hk_eq, h1]; omega)

-- 11. readUnaryAt idx dst: reads F[|idx|] (from frogs = F.flatMap unary) into dst (= [])
private def readUnaryAt (idx dst : Stk) : MProg :=
  seqList [
    skipFalses .frogs .s2 idx .s1,
    .pop .frogs (fun r o => { r with opt := o }),
    .push .s2 (fun r => r.opt.getD false),
    .while (fun r => r.opt == some true)
      (seqList [
        .push dst (fun _ => true),
        .pop .frogs (fun r o => { r with opt := o }),
        .push .s2 (fun r => r.opt.getD false)
      ]),
    revMove .s2 .frogs,
    revMove .s1 idx
  ]

private lemma readUnaryAt_spec {idx dst : Stk}
    (hi : idx ≠ .frogs ∧ idx ≠ .s1 ∧ idx ≠ .s2)
    (hd : dst ≠ .frogs ∧ dst ≠ .s1 ∧ dst ≠ .s2)
    (hid : idx ≠ dst)
    (r : Reg) (S : Stk → Bits) (F : List ℕ)
    (hfrogs : S .frogs = F.flatMap unary) (hdst : S dst = [])
    (hs1 : S .s1 = []) (hs2 : S .s2 = [])
    (hidx : (S idx).length < F.length) :
    ExecB (readUnaryAt idx dst) (r, S)
      ((S idx).length * (3 * F.sum + 10) + 7 * F.sum + 3 * F.length + 10)
      ({ r with flag := false, opt := none },
       Function.update S dst (List.replicate (F.getD (S idx).length 0) true)) := by
  unfold readUnaryAt; simp only [seqList]
  let k := (S idx).length
  let v := F.getD k 0
  let pref := (F.take k).flatMap unary
  let suff := (F.drop (k + 1)).flatMap unary
  have hskip := skipFalses_spec (by decide) hi.1.symm (by decide) hi.2.2.symm (by decide) hi.2.1
    r S F hfrogs hs2 hs1 hidx
  let R0 := { r with flag := false, opt := if k = 0 then r.opt else some false }
  let S0 := Function.update (Function.update (Function.update (Function.update S
    .frogs ((F.drop k).flatMap unary))
    .s2 pref.reverse) idx []) .s1 (S idx).reverse
  have hS0_frogs : S0 .frogs = unary v ++ suff := by
    simp only [S0, Function.update_of_ne (by decide : Stk.frogs ≠ .s1),
      Function.update_of_ne hi.1.symm, Function.update_of_ne (by decide : Stk.frogs ≠ .s2),
      Function.update_self]
    rw [show v = F.getD k 0 from rfl, List.getD_eq_getElem _ _ hidx,
        List.drop_eq_getElem_cons hidx, List.flatMap_cons]
  have hS0_split : S0 .frogs = List.replicate v true ++ (false :: suff) := by
    rw [hS0_frogs, unary, List.append_assoc]; rfl
  let mkS : ℕ → Stk → Bits := fun m =>
    Function.update (Function.update (Function.update S0
      .frogs (List.replicate m true ++ (false :: suff)))
      .s2 (List.replicate (v - m) true ++ pref.reverse))
      dst (List.replicate (v - 1 - m) true)
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ R0 with opt := some false },
            Function.update (Function.update (Function.update S0 .frogs suff)
              .s2 ((pref ++ unary v).reverse)) dst (List.replicate v true))
    | m + 1 => ({ R0 with opt := some true }, mkS m)
  have hp0 := eb_pop .frogs (fun r o => { r with opt := o }) R0 S0
  have hp1 := eb_push .s2 (fun r => r.opt.getD false)
    ({ R0 with opt := (S0 .frogs).head? }) (Function.update S0 .frogs (S0 .frogs).tail)
  have hinit :
      ({ R0 with opt := (S0 .frogs).head? },
       Function.update (Function.update S0 .frogs (S0 .frogs).tail) .s2
         ((S0 .frogs).head?.getD false :: (Function.update S0 .frogs (S0 .frogs).tail) .s2)) = inv v := by
    cases hv : v with
    | zero =>
      simp only [inv, hS0_split, hv, List.replicate_zero, List.nil_append, List.head?_cons,
        List.tail_cons, Option.getD_some]
      congr 1; funext x
      by_cases hxd : x = dst
      · subst hxd; simp [S0, hd.1, hd.2.1, hd.2.2, hid.symm, hdst]
      · by_cases hxs2 : x = .s2
        · subst hxs2; simp [S0, hi.2.2.symm, hxd, unary, List.reverse_append]
        · by_cases hxf : x = .frogs
          · subst hxf; simp [hxd, hxs2]
          · simp [hxd, hxs2, hxf]
    | succ v' =>
      simp only [inv, mkS, hS0_split, hv, List.replicate_succ, List.cons_append, List.head?_cons,
        List.tail_cons, Option.getD_some]
      have h1 : v' + 1 - v' = 1 := by omega
      have h2 : v' + 1 - 1 - v' = 0 := by omega
      rw [h1, h2]
      congr 1; funext x
      by_cases hxd : x = dst
      · subst hxd; simp [S0, hd.1, hd.2.1, hd.2.2, hid.symm, hdst]
      · by_cases hxs2 : x = .s2
        · subst hxs2; simp [S0, hi.2.2.symm, hxd]
        · by_cases hxf : x = .frogs
          · subst hxf; simp [hxd, hxs2]
          · simp [hxd, hxs2, hxf]
  rw [hinit] at hp1
  have hloop := eb_while_fn (fun r => r.opt == some true) 3 inv v rfl (fun m hm => by
    refine ⟨rfl, ?_⟩
    have h1 := eb_push dst (fun _ => true) ({ R0 with opt := some true }) (mkS m)
    have hrep : true :: List.replicate (v - 1 - m) true = List.replicate (v - m) true := by
      have : v - m = (v - 1 - m) + 1 := by omega
      rw [this, List.replicate_succ]
    let S1 := Function.update (mkS m) dst (List.replicate (v - m) true)
    have hS1 : Function.update (mkS m) dst (true :: mkS m dst) = S1 := by
      simp [S1, mkS, hrep]
    rw [hS1] at h1
    have h2 := eb_pop .frogs (fun r o => { r with opt := o }) ({ R0 with opt := some true }) S1
    have hfv : S1 .frogs = List.replicate m true ++ (false :: suff) := by
      simp [S1, mkS, hd.1.symm]
    rw [hfv] at h2
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons] at h2
      let S2 := Function.update S1 .frogs suff
      have h3 := eb_push .s2 (fun r => r.opt.getD false) ({ R0 with opt := some false }) S2
      have hS3 : Function.update S2 .s2 (false :: S2 .s2) =
          Function.update (Function.update (Function.update S0 .frogs suff)
            .s2 ((pref ++ unary v).reverse)) dst (List.replicate v true) := by
        have hs2v : S2 .s2 = List.replicate v true ++ pref.reverse := by
          simp [S2, S1, mkS, hd.2.2.symm]
        rw [hs2v]
        have hrev : (pref ++ unary v).reverse = false :: (List.replicate v true ++ pref.reverse) := by
          simp [unary, List.reverse_append, List.reverse_replicate]
        rw [hrev]
        ext x
        by_cases hxd : x = dst
        · subst hxd; simp [S2, S1, hd.1, hd.2.2]
        · by_cases hxs2 : x = .s2
          · subst hxs2; simp [hxd]
          · by_cases hxf : x = .frogs
            · subst hxf; simp [S2, hxd, hxs2]
            · simp [S2, S1, mkS, hxd, hxs2, hxf]
      simpa [inv, hS3] using eb_seq h1 (eb_seq h2 h3)
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons] at h2
      let S2 := Function.update S1 .frogs (List.replicate m true ++ (false :: suff))
      have h3 := eb_push .s2 (fun r => r.opt.getD false) ({ R0 with opt := some true }) S2
      have hS3 : Function.update S2 .s2 (true :: S2 .s2) = mkS m := by
        have hs2v : S2 .s2 = List.replicate (v - (m + 1)) true ++ pref.reverse := by
          simp [S2, S1, mkS, hd.2.2.symm]
        rw [hs2v]
        have hrep2 : true :: (List.replicate (v - (m + 1)) true ++ pref.reverse) =
            List.replicate (v - m) true ++ pref.reverse := by
          have : v - m = (v - (m + 1)) + 1 := by omega
          rw [this, List.replicate_succ, List.cons_append]
        have hrep3 : v - (m + 1) = v - 1 - m := by omega
        rw [hrep2]
        ext x
        by_cases hxd : x = dst
        · subst hxd; simp [S2, S1, mkS, hd.1, hd.2.2, hrep3]
        · by_cases hxs2 : x = .s2
          · subst hxs2; simp [mkS, hxd]
          · by_cases hxf : x = .frogs
            · subst hxf; simp [S2, mkS, hxd, hxs2]
            · simp [S2, S1, mkS, hxd, hxs2, hxf]
      simpa [inv, hS3] using eb_seq h1 (eb_seq h2 h3))
  let Safter := Function.update (Function.update (Function.update S0 .frogs suff)
    .s2 ((pref ++ unary v).reverse)) dst (List.replicate v true)
  have hrev1 := revMove_spec (src := .s2) (dst := .frogs) (by decide) ({ R0 with opt := some false }) Safter
  have hs2_v : Safter .s2 = (pref ++ unary v).reverse := by simp [Safter, hd.2.2.symm]
  have hf_v : Safter .frogs = suff := by simp [Safter, hd.1.symm]
  let Sm1 := Function.update (Function.update Safter .s2 []) .frogs
    ((Safter .s2).reverse ++ Safter .frogs)
  have hrev2 := revMove_spec hi.2.1.symm ({ R0 with opt := none }) Sm1
  have hs1_v : Sm1 .s1 = (S idx).reverse := by simp [Sm1, Safter, S0, hd.2.1.symm]
  have hidx_v : Sm1 idx = [] := by simp [Sm1, Safter, S0, hi.1, hi.2.1, hi.2.2, hid]
  have hSfin : Function.update (Function.update Sm1 .s1 []) idx ((Sm1 .s1).reverse ++ Sm1 idx) =
      Function.update S dst (List.replicate v true) := by
    rw [hs1_v, hidx_v, List.reverse_reverse, List.append_nil]
    funext x
    by_cases hxd : x = dst
    · subst hxd; simp [Sm1, Safter, hd.1, hd.2.1, hd.2.2, hid.symm]
    · by_cases hxi : x = idx
      · subst hxi; simp [hxd]
      · by_cases hxs1 : x = .s1
        · subst hxs1; simp [hxd, hxi, hs1]
        · by_cases hxf : x = .frogs
          · subst hxf
            simp only [Function.update_of_ne hxi, Function.update_of_ne hxs1,
              Function.update_of_ne hxd]
            simp only [Sm1, Function.update_self, hs2_v, hf_v, List.reverse_reverse, hfrogs]
            exact (flatMap_unary_split F hidx).symm
          · by_cases hxs2 : x = .s2
            · subst hxs2; simp [Sm1, hxd, hxi, hxs1, hxf, hs2]
            · simp [Sm1, Safter, S0, hxd, hxi, hxs1, hxf, hxs2]
  rw [hSfin] at hrev2
  have htot := eb_seq hskip (eb_seq hp0 (eb_seq hp1 (eb_seq hloop (eb_seq hrev1 hrev2))))
  have hv_le : v ≤ F.sum := by
    rw [show v = F.getD k 0 from rfl, List.getD_eq_getElem _ _ hidx]
    exact List.le_sum_of_mem (List.getElem_mem hidx)
  have hs2_len : (Safter .s2).length ≤ F.sum + F.length := by
    rw [hs2_v, List.length_reverse]
    have hsplit_len := congrArg List.length (flatMap_unary_split F hidx)
    rw [flatMap_unary_length] at hsplit_len
    change F.sum + F.length = (pref ++ unary v ++ suff).length at hsplit_len
    simp only [List.length_append] at hsplit_len ⊢; omega
  have hs1_len : (Sm1 .s1).length = k := by rw [hs1_v, List.length_reverse]
  rw [hs1_len] at htot
  have hRfin : ({ R0 with opt := none }) = { r with flag := false, opt := none } := by
    simp [R0]
  rw [hRfin] at htot
  refine eb_mono htot ?_
  have hk_eq : k = (S idx).length := rfl
  have hlin :
      k * (3 * F.sum + 7) + 2 + (1 + (1 + (v * (1 + 3) + 1 + (3 * (Safter .s2).length + 2 + (3 * k + 2))))) =
      k * (3 * F.sum + 10) + 4 * v + 3 * (Safter .s2).length + 9 := by ring
  rw [← hk_eq]; omega

-- 12. writeUnaryAt idx val: updates frogs from F.flatMap unary to (F.set |idx| |val|).flatMap unary
-- Assumes val = List.replicate v true
private def discardOneUnary (src : Stk) : MProg :=
  seqList [
    .pop src (fun r o => { r with opt := o }),
    .while (fun r => r.opt == some true)
      (.pop src fun r o => { r with opt := o })
  ]

private lemma discardOneUnary_spec (src : Stk) (r : Reg) (S : Stk → Bits)
    (v : ℕ) (rest : Bits) (hsrc : S src = unary v ++ rest) :
    ExecB (discardOneUnary src) (r, S) (2 * v + 2)
      ({ r with opt := some false }, Function.update S src rest) := by
  unfold discardOneUnary seqList
  have hS_split : S src = List.replicate v true ++ (false :: rest) := by
    rw [hsrc, unary, List.append_assoc]; rfl
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ r with opt := some false }, Function.update S src rest)
    | m + 1 => ({ r with opt := some true },
                Function.update S src (List.replicate m true ++ (false :: rest)))
  have hp0 := eb_pop src (fun r o => { r with opt := o }) r S
  have hinit : ({ r with opt := (S src).head? }, Function.update S src (S src).tail) = inv v := by
    cases v <;> simp [inv, hS_split, List.replicate_succ]
  rw [hinit] at hp0
  have hloop := eb_while_fn (fun r => r.opt == some true) 1 inv v rfl (fun m hm => by
    refine ⟨rfl, ?_⟩
    have hp := eb_pop src (fun r o => { r with opt := o })
      ({ r with opt := some true })
      (Function.update S src (List.replicate m true ++ (false :: rest)))
    cases m <;> simpa [inv, List.replicate_succ, Function.update_idem] using hp)
  exact eb_mono (eb_seq hp0 hloop) (by omega)

private def writeUnaryAt (idx val : Stk) : MProg :=
  seqList [
    skipFalses .frogs .s2 idx .s1,
    discardOneUnary .frogs,
    .push .frogs (fun _ => false),
    copyStk val .frogs .s3,
    revMove .s2 .frogs,
    revMove .s1 idx
  ]

private lemma flatMap_unary_set (F : List ℕ) {i : ℕ} (hi : i < F.length) (v : ℕ) :
    (F.set i v).flatMap unary =
      (F.take i).flatMap unary ++ unary v ++ (F.drop (i + 1)).flatMap unary := by
  have hset : F.set i v = F.take i ++ v :: F.drop (i + 1) := by
    rw [List.set_eq_take_cons_drop _ hi]
  rw [hset]
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma writeUnaryAt_spec {idx val : Stk}
    (hi : idx ≠ .frogs ∧ idx ≠ .s1 ∧ idx ≠ .s2 ∧ idx ≠ .s3)
    (hv : val ≠ .frogs ∧ val ≠ .s1 ∧ val ≠ .s2 ∧ val ≠ .s3)
    (hiv : idx ≠ val)
    (r : Reg) (S : Stk → Bits) (F : List ℕ) (v : ℕ)
    (hfrogs : S .frogs = F.flatMap unary) (hval : S val = List.replicate v true)
    (hs1 : S .s1 = []) (hs2 : S .s2 = []) (hs3 : S .s3 = [])
    (hidx : (S idx).length < F.length) :
    ExecB (writeUnaryAt idx val) (r, S)
      ((S idx).length * (3 * F.sum + 10) + 5 * F.sum + 3 * F.length + 7 * v + 14)
      ({ r with flag := false, opt := none },
       Function.update S .frogs ((F.set (S idx).length v).flatMap unary)) := by
  unfold writeUnaryAt; simp only [seqList]
  let k := (S idx).length
  let oldv := F.getD k 0
  let pref := (F.take k).flatMap unary
  let suff := (F.drop (k + 1)).flatMap unary
  have hskip := skipFalses_spec (by decide) hi.1.symm (by decide) hi.2.2.1.symm (by decide) hi.2.1
    r S F hfrogs hs2 hs1 hidx
  let R0 := { r with flag := false, opt := if k = 0 then r.opt else some false }
  let S0 := Function.update (Function.update (Function.update (Function.update S
    .frogs ((F.drop k).flatMap unary))
    .s2 pref.reverse) idx []) .s1 (S idx).reverse
  have hS0_frogs : S0 .frogs = unary oldv ++ suff := by
    simp only [S0, Function.update_of_ne (by decide : Stk.frogs ≠ .s1),
      Function.update_of_ne hi.1.symm, Function.update_of_ne (by decide : Stk.frogs ≠ .s2),
      Function.update_self]
    rw [show oldv = F.getD k 0 from rfl, List.getD_eq_getElem _ _ hidx,
        List.drop_eq_getElem_cons hidx, List.flatMap_cons]
  have hdisc := discardOneUnary_spec .frogs R0 S0 oldv suff hS0_frogs
  let S1 := Function.update S0 .frogs suff
  have hpush := eb_push .frogs (fun _ => false) ({ R0 with opt := some false }) S1
  let S2 := Function.update S0 .frogs (false :: suff)
  have hS2 : Function.update S1 .frogs (false :: S1 .frogs) = S2 := by simp [S1, S2]
  rw [hS2] at hpush
  have hS2_s3 : S2 .s3 = [] := by simp [S2, S0, hi.2.2.2.symm, hs3]
  have hcopy := copyStk_spec hv.1 hv.2.2.2 (by decide) ({ R0 with opt := some false }) S2 hS2_s3
  have hS2_val : S2 val = List.replicate v true := by
    simp [S2, S0, hv.1, hv.2.1, hv.2.2.1, hiv.symm, hval]
  have hS2_frogs : S2 .frogs = false :: suff := by simp [S2]
  rw [hS2_val] at hcopy
  let S3 := Function.update S0 .frogs (unary v ++ suff)
  have hS3 : Function.update S2 .frogs (List.replicate v true ++ S2 .frogs) = S3 := by
    rw [hS2_frogs]
    have hu : List.replicate v true ++ (false :: suff) = unary v ++ suff := by
      simp [unary, List.append_assoc]
    simp [S2, S3, hu]
  rw [hS3] at hcopy
  have hrev1 := revMove_spec (src := .s2) (dst := .frogs) (by decide) ({ R0 with opt := none }) S3
  have hS3_s2 : S3 .s2 = pref.reverse := by simp [S3, S0, hi.2.2.1.symm]
  have hS3_f : S3 .frogs = unary v ++ suff := by simp [S3]
  let Sm1 := Function.update (Function.update S3 .s2 []) .frogs ((S3 .s2).reverse ++ S3 .frogs)
  have hrev2 := revMove_spec hi.2.1.symm ({ R0 with opt := none }) Sm1
  have hSm1_s1 : Sm1 .s1 = (S idx).reverse := by simp [Sm1, S3, S0]
  have hSm1_i : Sm1 idx = [] := by simp [Sm1, S3, S0, hi.1, hi.2.1, hi.2.2]
  have hSfin : Function.update (Function.update Sm1 .s1 []) idx ((Sm1 .s1).reverse ++ Sm1 idx) =
      Function.update S .frogs ((F.set k v).flatMap unary) := by
    rw [hSm1_s1, hSm1_i, List.reverse_reverse, List.append_nil]
    funext x
    by_cases hxi : x = idx
    · subst hxi; simp [hi.1]
    · by_cases hxs1 : x = .s1
      · subst hxs1; simp [hxi, hs1]
      · by_cases hxf : x = .frogs
        · subst hxf
          simp only [Function.update_of_ne hxi, Function.update_of_ne hxs1]
          simp only [Sm1, Function.update_self, hS3_s2, hS3_f, List.reverse_reverse,
            ← List.append_assoc]
          exact (flatMap_unary_set F hidx v).symm
        · by_cases hxs2 : x = .s2
          · subst hxs2; simp [Sm1, hxi, hxs1, hxf, hs2]
          · simp [Sm1, S3, S0, hxi, hxs1, hxf, hxs2]
  rw [hSfin] at hrev2
  have htot := eb_seq hskip (eb_seq hdisc (eb_seq hpush (eb_seq hcopy (eb_seq hrev1 hrev2))))
  have hold_le : oldv ≤ F.sum := by
    rw [show oldv = F.getD k 0 from rfl, List.getD_eq_getElem _ _ hidx]
    exact List.le_sum_of_mem (List.getElem_mem hidx)
  have hs2_len : (S3 .s2).length ≤ F.sum + F.length := by
    rw [hS3_s2, List.length_reverse]
    have hsplit_len := congrArg List.length (flatMap_unary_split F hidx)
    rw [flatMap_unary_length] at hsplit_len
    change F.sum + F.length = (pref ++ unary oldv ++ suff).length at hsplit_len
    simp only [List.length_append] at hsplit_len; omega
  have hs1_len : (Sm1 .s1).length = k := by rw [hSm1_s1, List.length_reverse]
  rw [hs1_len, List.length_replicate] at htot
  have hRfin : ({ R0 with opt := none }) = { r with flag := false, opt := none } := by
    simp [R0]
  rw [hRfin] at htot
  refine eb_mono htot ?_
  have hk_eq : k = (S idx).length := rfl
  have hlin :
      k * (3 * F.sum + 7) + 2 +
        (2 * oldv + 2 + (1 + (7 * v + 4 + (3 * (S3 .s2).length + 2 + (3 * k + 2))))) =
      k * (3 * F.sum + 10) + 2 * oldv + 3 * (S3 .s2).length + 7 * v + 13 := by ring
  rw [← hk_eq]; omega

-- 13. Generic `for i = 0 .. n - 1` loop using (idx, rem) dual counters
private def forRange (idx rem : Stk) (body : MProg) : MProg :=
  seqList [
    copyStk .nStk rem .s1,
    .peek rem (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        body,
        .pop rem (fun r _ => r),
        .push idx (fun _ => true),
        .peek rem (fun r o => { r with flag := o.isSome })
      ]),
    clearStk idx
  ]

private lemma forRange_acc {idx rem : Stk} {body : MProg}
    (hir : idx ≠ rem) (hin : idx ≠ .nStk) (his : idx ≠ .s1)
    (hrn : rem ≠ .nStk) (hrs : rem ≠ .s1)
    (r : Reg) (S : Stk → Bits) (n stepB : ℕ)
    (hn : S .nStk = List.replicate n true) (hidx : S idx = []) (hrem : S rem = []) (hs1 : S .s1 = [])
    (invR : ℕ → Reg)
    (h0 : invR 0 = { r with flag := decide (0 < n), opt := none })
    (hstep : ∀ i < n, ∃ r',
      let Si := Function.update (Function.update S idx (List.replicate i true)) rem (List.replicate (n - i) true)
      ExecB body (invR i, Si) stepB (r', Si) ∧
      invR (i + 1) = { r' with flag := decide (i + 1 < n) }) :
    ExecB (forRange idx rem body) (r, S) (n * (stepB + 4) + 9 * n + 8)
      ({ invR n with opt := none }, S) := by
  unfold forRange; simp only [seqList]
  have hcopy := copyStk_spec hrn.symm (by decide) hrs r S hs1
  rw [hn, List.length_replicate, hrem, List.append_nil] at hcopy
  let S0 := Function.update S rem (List.replicate n true)
  have hp0 := eb_peek rem (fun r o => { r with flag := o.isSome }) ({ r with opt := none }) S0
  have hS0_rem : S0 rem = List.replicate n true := by simp [S0]
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  rw [hS0_rem, hisSome] at hp0
  let mkS : ℕ → Stk → Bits := fun i =>
    Function.update (Function.update S idx (List.replicate i true)) rem (List.replicate (n - i) true)
  let inv : ℕ → MState := fun m => (invR (n - m), mkS (n - m))
  have hinit : inv n = ({ r with flag := decide (0 < n), opt := none }, S0) := by
    simp only [inv, Nat.sub_self, h0, mkS, List.replicate_zero, Nat.sub_zero]
    congr 1; funext x
    by_cases hxr : x = rem
    · subst hxr; simp [S0]
    · by_cases hxi : x = idx
      · subst hxi; simp [S0, hxr, hidx]
      · simp [S0, hxr, hxi]
  have hfalse : (inv 0).1.flag = false := by
    cases n with
    | zero => simp [inv, h0]
    | succ n' =>
      rcases hstep n' (Nat.lt_succ_self n') with ⟨r', _, hr'⟩
      simp [inv, hr']
  have hloop := eb_while_fn (fun r => r.flag) (stepB + 3) inv n hfalse (fun m hm => by
    let i := n - (m + 1)
    have hi : i < n := by omega
    have hi1 : n - m = i + 1 := by omega
    have hc : (inv (m + 1)).1.flag = true := by
      cases hi_eq : i with
      | zero =>
        have h0' : n - (m + 1) = 0 := hi_eq
        simp [inv, h0', h0]; omega
      | succ i' =>
        have hlt' : i' < n := by omega
        rcases hstep i' hlt' with ⟨r', _, hr'⟩
        have hfl : (invR (i' + 1)).flag = true := by rw [hr']; simp [show i' + 1 < n by omega]
        have hs' : n - (m + 1) = i' + 1 := hi_eq
        simpa [inv, hs'] using hfl
    refine ⟨hc, ?_⟩
    rcases hstep i hi with ⟨r', hbody, hr'⟩
    have hpop := eb_pop rem (fun r _ => r) r' (mkS i)
    have hrem_i : mkS i rem = List.replicate (n - i) true := by simp [mkS]
    have htail : (List.replicate (n - i) true).tail = List.replicate (n - (i + 1)) true := by
      have : n - i = (n - (i + 1)) + 1 := by omega
      rw [this, List.replicate_succ, List.tail_cons]
    rw [hrem_i, htail] at hpop
    let S1 := Function.update (mkS i) rem (List.replicate (n - (i + 1)) true)
    have hpush := eb_push idx (fun _ => true) r' S1
    have hS2 : Function.update S1 idx (true :: S1 idx) = mkS (i + 1) := by
      have hidx_i : S1 idx = List.replicate i true := by simp [S1, mkS, hir]
      rw [hidx_i, ← List.replicate_succ]
      funext x
      by_cases hxi : x = idx
      · subst hxi; simp [mkS, hir]
      · by_cases hxr : x = rem
        · subst hxr; simp [S1, mkS, hxi]
        · simp [S1, mkS, hxi, hxr]
    rw [hS2] at hpush
    have hpk := eb_peek rem (fun r o => { r with flag := o.isSome }) r' (mkS (i + 1))
    have hrem_next : mkS (i + 1) rem = List.replicate (n - (i + 1)) true := by simp [mkS]
    have hdec : decide (0 < n - (i + 1)) = decide (i + 1 < n) := by
      by_cases h : i + 1 < n <;> simp [h]
    rw [hrem_next, hisSome, hdec, ← hr'] at hpk
    have hstep_all := eb_seq hbody (eb_seq hpop (eb_seq hpush hpk))
    exact eb_mono (by simpa [inv, i, hi1] using hstep_all) (by omega))
  rw [hinit] at hloop
  have hclr := clearStk_spec idx (inv 0).1 (inv 0).2
  have hidx_fin : (inv 0).2 idx = List.replicate n true := by simp [inv, mkS, hir]
  rw [hidx_fin, List.length_replicate] at hclr
  have hSfin : Function.update (inv 0).2 idx [] = S := by
    funext x
    by_cases hxi : x = idx
    · subst hxi; simp [hidx]
    · by_cases hxr : x = rem
      · subst hxr; simp [inv, mkS, hxi, hrem]
      · simp [inv, mkS, hxi, hxr]
  rw [hSfin] at hclr
  have hRfin : ({ (inv 0).1 with opt := none }) = { invR n with opt := none } := by simp [inv]
  rw [hRfin] at hclr
  have htot := eb_seq hcopy (eb_seq hp0 (eb_seq hloop hclr))
  refine eb_mono htot ?_
  have hlin : 7 * n + 4 + (1 + (n * (1 + (stepB + 3)) + 1 + (2 * n + 2))) =
      n * (stepB + 4) + 9 * n + 8 := by ring
  omega

private lemma forRange_push {idx rem dst : Stk} {body : MProg}
    (hir : idx ≠ rem) (hin : idx ≠ .nStk) (his : idx ≠ .s1) (hid : idx ≠ dst)
    (hrn : rem ≠ .nStk) (hrs : rem ≠ .s1) (hrd : rem ≠ dst)
    (hdn : dst ≠ .nStk) (hds : dst ≠ .s1)
    (r : Reg) (S : Stk → Bits) (n stepB : ℕ) (f : ℕ → Bool)
    (hn : S .nStk = List.replicate n true) (hidx : S idx = []) (hrem : S rem = [])
    (hdst : S dst = []) (hs1 : S .s1 = [])
    (invR : ℕ → Reg)
    (h0 : invR 0 = { r with flag := decide (0 < n), opt := none })
    (hstep : ∀ i < n, ∃ r',
      let Si := Function.update (Function.update (Function.update S
        dst ((List.range i).map f).reverse) idx (List.replicate i true)) rem (List.replicate (n - i) true)
      ExecB body (invR i, Si) stepB (r', Function.update Si dst (f i :: Si dst)) ∧
      invR (i + 1) = { r' with flag := decide (i + 1 < n) }) :
    ExecB (forRange idx rem body) (r, S) (n * (stepB + 4) + 9 * n + 8)
      ({ invR n with opt := none }, Function.update S dst ((List.range n).map f).reverse) := by
  unfold forRange; simp only [seqList]
  have hcopy := copyStk_spec hrn.symm (by decide) hrs r S hs1
  rw [hn, List.length_replicate, hrem, List.append_nil] at hcopy
  let S0 := Function.update S rem (List.replicate n true)
  have hp0 := eb_peek rem (fun r o => { r with flag := o.isSome }) ({ r with opt := none }) S0
  have hS0_rem : S0 rem = List.replicate n true := by simp [S0]
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  rw [hS0_rem, hisSome] at hp0
  let mkS : ℕ → Stk → Bits := fun i =>
    Function.update (Function.update (Function.update S
      dst ((List.range i).map f).reverse) idx (List.replicate i true)) rem (List.replicate (n - i) true)
  let inv : ℕ → MState := fun m => (invR (n - m), mkS (n - m))
  have hinit : inv n = ({ r with flag := decide (0 < n), opt := none }, S0) := by
    simp only [inv, Nat.sub_self, h0, mkS, List.range_zero, List.map_nil, List.reverse_nil,
      List.replicate_zero, Nat.sub_zero]
    congr 1; funext x
    by_cases hxr : x = rem
    · subst hxr; simp [S0]
    · by_cases hxi : x = idx
      · subst hxi; simp [S0, hxr, hidx]
      · by_cases hxd : x = dst
        · subst hxd; simp [S0, hxr, hxi, hdst]
        · simp [S0, hxr, hxi, hxd]
  have hfalse : (inv 0).1.flag = false := by
    cases n with
    | zero => simp [inv, h0]
    | succ n' =>
      rcases hstep n' (Nat.lt_succ_self n') with ⟨r', _, hr'⟩
      simp [inv, hr']
  have hloop := eb_while_fn (fun r => r.flag) (stepB + 3) inv n hfalse (fun m hm => by
    let i := n - (m + 1)
    have hi : i < n := by omega
    have hi1 : n - m = i + 1 := by omega
    have hc : (inv (m + 1)).1.flag = true := by
      cases hi_eq : i with
      | zero =>
        have h0' : n - (m + 1) = 0 := hi_eq
        simp [inv, h0', h0]; omega
      | succ i' =>
        have hlt' : i' < n := by omega
        rcases hstep i' hlt' with ⟨r', _, hr'⟩
        have hfl : (invR (i' + 1)).flag = true := by rw [hr']; simp [show i' + 1 < n by omega]
        have hs' : n - (m + 1) = i' + 1 := hi_eq
        simpa [inv, hs'] using hfl
    refine ⟨hc, ?_⟩
    rcases hstep i hi with ⟨r', hbody, hr'⟩
    let Sb := Function.update (mkS i) dst (f i :: mkS i dst)
    have hSb_dst : Sb dst = ((List.range (i + 1)).map f).reverse := by
      have hprev : mkS i dst = ((List.range i).map f).reverse := by simp [mkS, hid.symm, hrd.symm]
      simp [Sb, hprev, List.range_succ, List.map_append, List.reverse_append]
    have hpop := eb_pop rem (fun r _ => r) r' Sb
    have hrem_i : Sb rem = List.replicate (n - i) true := by simp [Sb, mkS, hrd]
    have htail : (List.replicate (n - i) true).tail = List.replicate (n - (i + 1)) true := by
      have : n - i = (n - (i + 1)) + 1 := by omega
      rw [this, List.replicate_succ, List.tail_cons]
    rw [hrem_i, htail] at hpop
    let S1 := Function.update Sb rem (List.replicate (n - (i + 1)) true)
    have hpush := eb_push idx (fun _ => true) r' S1
    have hS2 : Function.update S1 idx (true :: S1 idx) = mkS (i + 1) := by
      have hidx_i : S1 idx = List.replicate i true := by simp [S1, Sb, mkS, hir, hid]
      rw [hidx_i, ← List.replicate_succ]
      funext x
      by_cases hxi : x = idx
      · subst hxi; simp [mkS, hir]
      · by_cases hxr : x = rem
        · subst hxr; simp [S1, mkS, hxi]
        · by_cases hxd : x = dst
          · subst hxd; simp [S1, mkS, hxi, hxr, hSb_dst]
          · simp [S1, Sb, mkS, hxi, hxr, hxd]
    rw [hS2] at hpush
    have hpk := eb_peek rem (fun r o => { r with flag := o.isSome }) r' (mkS (i + 1))
    have hrem_next : mkS (i + 1) rem = List.replicate (n - (i + 1)) true := by simp [mkS]
    have hdec : decide (0 < n - (i + 1)) = decide (i + 1 < n) := by
      by_cases h : i + 1 < n <;> simp [h]
    rw [hrem_next, hisSome, hdec, ← hr'] at hpk
    have hstep_all := eb_seq hbody (eb_seq hpop (eb_seq hpush hpk))
    exact eb_mono (by simpa [inv, i, hi1] using hstep_all) (by omega))
  rw [hinit] at hloop
  have hclr := clearStk_spec idx (inv 0).1 (inv 0).2
  have hidx_fin : (inv 0).2 idx = List.replicate n true := by simp [inv, mkS, hir]
  rw [hidx_fin, List.length_replicate] at hclr
  have hSfin : Function.update (inv 0).2 idx [] =
      Function.update S dst ((List.range n).map f).reverse := by
    funext x
    by_cases hxi : x = idx
    · subst hxi; simp [hid, hidx]
    · by_cases hxr : x = rem
      · subst hxr; simp [inv, mkS, hxi, hrd, hrem]
      · by_cases hxd : x = dst
        · subst hxd; simp [inv, mkS, hxi, hxr]
        · simp [inv, mkS, hxi, hxr, hxd]
  rw [hSfin] at hclr
  have hRfin : ({ (inv 0).1 with opt := none }) = { invR n with opt := none } := by simp [inv]
  rw [hRfin] at hclr
  have htot := eb_seq hcopy (eb_seq hp0 (eb_seq hloop hclr))
  refine eb_mono htot ?_
  have hlin : 7 * n + 4 + (1 + (n * (1 + (stepB + 3)) + 1 + (2 * n + 2))) =
      n * (stepB + 4) + 9 * n + 8 := by ring
  omega

-- ============================================================================
-- PART 3B: Verifier Phases (Cleanup, Split, Matrix, BFS/Tree, Moves, Main)
-- ============================================================================

-- Phase 6: Cleanup all non-out stacks, push r.ok onto out, reset Reg to r0
private def nonOutStks : List Stk :=
  [.inp, .xStk, .mat, .nStk, .rStk, .frogs, .vis, .visNext, .mRem, .kRem,
   .iIdx, .iRem, .jIdx, .jRem, .uStk, .vStk, .fuStk, .fvStk, .addr, .s1, .s2, .s3]

private def clearMany : List Stk → MProg
  | [] => .nop
  | k :: ks => .seq (clearStk k) (clearMany ks)

private lemma clearMany_spec (ks : List Stk) (r : Reg) (S : Stk → Bits) (M : ℕ)
    (hb : ∀ k, (S k).length ≤ M) :
    ∃ r', r'.ok = r.ok ∧
      ExecB (clearMany ks) (r, S) (ks.length * (2 * M + 2))
        (r', fun x => if x ∈ ks then [] else S x) := by
  induction ks generalizing r S with
  | nil =>
    exact ⟨r, rfl, by simpa [clearMany] using eb_nop (r, S)⟩
  | cons k ks ih =>
    have h1 := clearStk_spec k r S
    have hb1 : ∀ x, (Function.update S k [] x).length ≤ M := by
      intro x; by_cases h : x = k
      · subst h; simp
      · simp [h, hb x]
    rcases ih ({ r with opt := none }) (Function.update S k []) hb1 with ⟨r', hok', h2⟩
    refine ⟨r', hok', ?_⟩
    have hSfin : (fun x => if x ∈ ks then [] else Function.update S k [] x) =
        (fun x => if x ∈ k :: ks then [] else S x) := by
      funext x; by_cases hxk : x = k <;> by_cases hxks : x ∈ ks <;> simp [hxk, hxks]
    rw [hSfin] at h2
    have htot := eb_seq h1 h2
    have hkM : (S k).length ≤ M := hb k
    refine eb_mono htot ?_
    simp only [List.length_cons]
    have hlin : (ks.length + 1) * (2 * M + 2) = 2 * M + 2 + ks.length * (2 * M + 2) := by ring
    omega

private def cleanupAndOutputProg : MProg :=
  seqList [
    clearMany nonOutStks,
    .push .out (fun r => r.ok),
    .load (fun _ => r0)
  ]

private lemma cleanupAndOutput_spec (r : Reg) (S : Stk → Bits) (M : ℕ)
    (hout : S .out = []) (hb : ∀ k, (S k).length ≤ M) :
    ExecB cleanupAndOutputProg (r, S) (44 * M + 46)
      (r0, fun k => if k = .out then [r.ok] else []) := by
  unfold cleanupAndOutputProg; simp only [seqList]
  rcases clearMany_spec nonOutStks r S M hb with ⟨r', hok', hclr⟩
  let S1 := fun x => if x ∈ nonOutStks then [] else S x
  have hp := eb_push .out (fun r => r.ok) r' S1
  have hS1_out : S1 .out = [] := by
    have : Stk.out ∉ nonOutStks := by decide
    simp [S1, this, hout]
  have hSfin : Function.update S1 .out (r'.ok :: S1 .out) =
      (fun k => if k = .out then [r.ok] else []) := by
    rw [hS1_out, hok']
    funext k
    cases k <;> simp [S1, nonOutStks]
  rw [hSfin] at hp
  have hld := eb_load (fun _ => r0) r' (fun k => if k = .out then [r.ok] else [])
  have htot := eb_seq hclr (eb_seq hp hld)
  have hlen : nonOutStks.length = 22 := rfl
  rw [hlen] at htot
  exact eb_mono htot (by omega)

-- Phase 1: Split paired (x, y) on inp into xStk = x, inp = y
private def splitPairedProg : MProg :=
  seqList [
    popUnaryTo .inp .iRem,
    .peek .iRem (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop .iRem (fun r _ => r),
        .pop .inp (fun r o => { r with opt := o }),
        .push .s1 (fun r => r.opt.getD false),
        .peek .iRem (fun r o => { r with flag := o.isSome })
      ]),
    revMove .s1 .xStk
  ]

private lemma splitPaired_spec (x y : Bits) :
    ∃ r1 : Reg, r1.ok = true ∧
      ExecB splitPairedProg
        (r0, fun k : Stk => if k = .inp then paired (x, y) else [])
        (11 * (paired (x, y)).length + 10)
        (r1, fun k : Stk => if k = .xStk then x else if k = .inp then y else []) := by
  unfold splitPairedProg; simp only [seqList]
  let Sinit : Stk → Bits := fun k => if k = .inp then paired (x, y) else []
  have hpu : parseUnary (Sinit .inp) = some (x.length, x ++ y) := by
    simp only [Sinit, ↓reduceIte, paired, List.append_assoc, parseUnary_unary]
  have h1 := popUnaryTo_some (src := .inp) (dst := .iRem) (by decide) r0 Sinit rfl hpu
  let R1 := { r0 with flag := true, opt := none }
  let S1 := Function.update (Function.update Sinit .inp (x ++ y)) .iRem (List.replicate x.length true)
  have hp0 := eb_peek .iRem (fun r o => { r with flag := o.isSome }) R1 S1
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  have hS1_rem : S1 .iRem = List.replicate x.length true := by simp [S1]
  rw [hS1_rem, hisSome] at hp0
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update Sinit
      .inp (x.drop j ++ y)) .iRem (List.replicate (x.length - j) true)) .s1 (x.take j).reverse
  let mkR : ℕ → Reg := fun j =>
    { r0 with flag := decide (j < x.length),
              opt := if j = 0 then none else some (x.getD (j - 1) false) }
  let inv : ℕ → MState := fun m => (mkR (x.length - m), mkS (x.length - m))
  have hinit : inv x.length = ({ R1 with flag := decide (0 < x.length) }, S1) := by
    simp only [inv, Nat.sub_self, mkR, mkS, R1, List.drop_zero, List.take_zero, List.reverse_nil,
      Nat.sub_zero, ↓reduceIte]
    congr 1; funext k
    by_cases h1 : k = .s1
    · subst h1; simp [S1, Sinit]
    · by_cases h2 : k = .iRem
      · subst h2; simp [S1]
      · by_cases h3 : k = .inp
        · subst h3; simp [S1]
        · simp [S1, h1, h2, h3]
  have hfalse : (inv 0).1.flag = false := by simp [inv, mkR]
  have hloop := eb_while_fn (fun r => r.flag) 4 inv x.length hfalse (fun m hm => by
    let j := x.length - (m + 1)
    have hj : j < x.length := by omega
    have hj1 : x.length - m = j + 1 := by omega
    have hc : (inv (m + 1)).1.flag = true := by simp [inv, mkR, j, hj]
    refine ⟨hc, ?_⟩
    have ha := eb_pop .iRem (fun r _ => r) (mkR j) (mkS j)
    have hremv : mkS j .iRem = List.replicate (x.length - j) true := by simp [mkS]
    have htail : (List.replicate (x.length - j) true).tail = List.replicate (x.length - (j + 1)) true := by
      have : x.length - j = (x.length - (j + 1)) + 1 := by omega
      rw [this, List.replicate_succ, List.tail_cons]
    rw [hremv, htail] at ha
    let Sa := Function.update (mkS j) .iRem (List.replicate (x.length - (j + 1)) true)
    have hb := eb_pop .inp (fun r o => { r with opt := o }) (mkR j) Sa
    have hinpv : Sa .inp = x.getD j false :: (x.drop (j + 1) ++ y) := by
      simp only [Sa, mkS, Function.update_of_ne (by decide : Stk.inp ≠ .iRem),
        Function.update_of_ne (by decide : Stk.inp ≠ .s1), Function.update_self]
      rw [List.getD_eq_getElem _ _ hj, List.drop_eq_getElem_cons hj, List.cons_append]
    rw [hinpv] at hb
    let Sb := Function.update Sa .inp (x.drop (j + 1) ++ y)
    let Rb := { mkR j with opt := some (x.getD j false) }
    have hc2 := eb_push .s1 (fun r => r.opt.getD false) Rb Sb
    have hSc : Function.update Sb .s1 (Rb.opt.getD false :: Sb .s1) = mkS (j + 1) := by
      have hs1v : Sb .s1 = (x.take j).reverse := by simp [Sb, Sa, mkS]
      have htk : x.getD j false :: (x.take j).reverse = (x.take (j + 1)).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.getD_eq_getElem _ _ hj]
      rw [hs1v]
      simp only [Rb, Option.getD_some, htk]
      funext k
      by_cases h1 : k = .s1
      · subst h1; simp [mkS]
      · by_cases h2 : k = .inp
        · subst h2; simp [Sb, mkS, h1]
        · by_cases h3 : k = .iRem
          · subst h3; simp [Sb, Sa, mkS, h1, h2]
          · simp [Sb, Sa, mkS, h1, h2, h3]
    rw [hSc] at hc2
    have hd := eb_peek .iRem (fun r o => { r with flag := o.isSome }) Rb (mkS (j + 1))
    have hrem2 : mkS (j + 1) .iRem = List.replicate (x.length - (j + 1)) true := by simp [mkS]
    have hdec : decide (0 < x.length - (j + 1)) = decide (j + 1 < x.length) := by
      by_cases h : j + 1 < x.length <;> simp [h]
    rw [hrem2, hisSome, hdec] at hd
    have hRfin : ({ Rb with flag := decide (j + 1 < x.length) }) = mkR (j + 1) := by
      simp [Rb, mkR]
    rw [hRfin] at hd
    have hbody := eb_seq ha (eb_seq hb (eb_seq hc2 hd))
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have hrev := revMove_spec (src := .s1) (dst := .xStk) (by decide) (inv 0).1 (inv 0).2
  have hs1_fin : (inv 0).2 .s1 = x.reverse := by simp [inv, mkS, List.take_length]
  have hSfin : Function.update (Function.update (inv 0).2 .s1 []) .xStk
      (((inv 0).2 .s1).reverse ++ (inv 0).2 .xStk) =
      (fun k : Stk => if k = .xStk then x else if k = .inp then y else []) := by
    have hxstk_fin : (inv 0).2 .xStk = [] := by simp [inv, mkS, Sinit]
    rw [hs1_fin, hxstk_fin, List.reverse_reverse, List.append_nil]
    funext k
    by_cases h1 : k = .xStk
    · subst h1; simp
    · by_cases h2 : k = .s1
      · subst h2; simp [h1]
      · by_cases h3 : k = .inp
        · subst h3; simp [inv, mkS, h1, h2, List.drop_length]
        · by_cases h4 : k = .iRem
          · subst h4; simp [inv, mkS, h1, h2, h3]
          · simp [inv, mkS, Sinit, h1, h2, h3, h4]
  rw [hSfin] at hrev
  have htot := eb_seq h1 (eb_seq hp0 (eb_seq hloop hrev))
  rw [hs1_fin, List.length_reverse] at htot
  have hlen_x : x.length ≤ (paired (x, y)).length := by
    simp only [paired, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  refine ⟨{ (inv 0).1 with opt := none }, by simp [inv, mkR, r0], eb_mono htot ?_⟩
  have hSinit_inp : (Sinit .inp).length = (paired (x, y)).length := rfl
  rw [hSinit_inp]; omega

-- Existential wrappers over forRange_acc / forRange_push for ok-all, b2-any, and map-push
private lemma forRange_ok {idx rem : Stk} {body : MProg}
    (hir : idx ≠ rem) (hin : idx ≠ .nStk) (his : idx ≠ .s1)
    (hrn : rem ≠ .nStk) (hrs : rem ≠ .s1)
    (r : Reg) (S : Stk → Bits) (n stepB : ℕ) (P : ℕ → Bool)
    (hn : S .nStk = List.replicate n true) (hidx : S idx = []) (hrem : S rem = []) (hs1 : S .s1 = [])
    (hstep : ∀ i < n, ∀ rcur : Reg,
      let Si := Function.update (Function.update S idx (List.replicate i true)) rem (List.replicate (n - i) true)
      ∃ r', r'.ok = (rcur.ok && P i) ∧ ExecB body (rcur, Si) stepB (r', Si)) :
    ∃ r', r'.ok = (r.ok && (List.range n).all P) ∧
      ExecB (forRange idx rem body) (r, S) (n * (stepB + 4) + 9 * n + 8) (r', S) := by
  classical
  let nextR : ℕ → Reg → Reg := fun i rcur =>
    if h : i < n then { (Classical.choose (hstep i h rcur)) with flag := decide (i + 1 < n) }
    else rcur
  let invR : ℕ → Reg := Nat.rec { r with flag := decide (0 < n), opt := none } nextR
  have hinv_ok : ∀ i ≤ n, (invR i).ok = (r.ok && (List.range i).all P) := by
    intro i; induction i with
    | zero => intro _; simp [invR]
    | succ i ih =>
      intro hi
      have hlt : i < n := by omega
      have hspec := Classical.choose_spec (hstep i hlt (invR i))
      have hstep_eq : invR (i + 1) = nextR i (invR i) := rfl
      rw [hstep_eq]
      dsimp only [nextR]; rw [dif_pos hlt]; dsimp only
      rw [hspec.1, ih (Nat.le_of_lt hlt)]
      simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  have hrun := forRange_acc hir hin his hrn hrs r S n stepB hn hidx hrem hs1 invR rfl (fun i hi => by
    refine ⟨Classical.choose (hstep i hi (invR i)), (Classical.choose_spec (hstep i hi (invR i))).2, ?_⟩
    change nextR i (invR i) = _
    simp [nextR, hi])
  exact ⟨{ invR n with opt := none }, hinv_ok n le_rfl, hrun⟩

private lemma forRange_any {idx rem : Stk} {body : MProg}
    (hir : idx ≠ rem) (hin : idx ≠ .nStk) (his : idx ≠ .s1)
    (hrn : rem ≠ .nStk) (hrs : rem ≠ .s1)
    (r : Reg) (S : Stk → Bits) (n stepB : ℕ) (P : ℕ → Bool)
    (hn : S .nStk = List.replicate n true) (hidx : S idx = []) (hrem : S rem = []) (hs1 : S .s1 = [])
    (hstep : ∀ i < n, ∀ rcur : Reg,
      let Si := Function.update (Function.update S idx (List.replicate i true)) rem (List.replicate (n - i) true)
      ∃ r', r'.ok = rcur.ok ∧ r'.b2 = (rcur.b2 || P i) ∧ ExecB body (rcur, Si) stepB (r', Si)) :
    ∃ r', r'.ok = r.ok ∧ r'.b2 = (r.b2 || (List.range n).any P) ∧
      ExecB (forRange idx rem body) (r, S) (n * (stepB + 4) + 9 * n + 8) (r', S) := by
  classical
  let nextR : ℕ → Reg → Reg := fun i rcur =>
    if h : i < n then { (Classical.choose (hstep i h rcur)) with flag := decide (i + 1 < n) }
    else rcur
  let invR : ℕ → Reg := Nat.rec { r with flag := decide (0 < n), opt := none } nextR
  have hinv : ∀ i ≤ n, (invR i).ok = r.ok ∧ (invR i).b2 = (r.b2 || (List.range i).any P) := by
    intro i; induction i with
    | zero => intro _; simp [invR]
    | succ i ih =>
      intro hi
      have hlt : i < n := by omega
      have hspec := Classical.choose_spec (hstep i hlt (invR i))
      rcases ih (Nat.le_of_lt hlt) with ⟨hok, hb2⟩
      have hstep_eq : invR (i + 1) = nextR i (invR i) := rfl
      rw [hstep_eq]
      dsimp only [nextR]; rw [dif_pos hlt]; dsimp only
      rw [hspec.1, hspec.2.1, hok, hb2]
      simp [List.range_succ, Bool.or_assoc]
  have hrun := forRange_acc hir hin his hrn hrs r S n stepB hn hidx hrem hs1 invR rfl (fun i hi => by
    refine ⟨Classical.choose (hstep i hi (invR i)), (Classical.choose_spec (hstep i hi (invR i))).2.2, ?_⟩
    change nextR i (invR i) = _
    simp [nextR, hi])
  exact ⟨{ invR n with opt := none }, (hinv n le_rfl).1, (hinv n le_rfl).2, hrun⟩

private lemma forRange_map {idx rem dst : Stk} {body : MProg}
    (hir : idx ≠ rem) (hin : idx ≠ .nStk) (his : idx ≠ .s1) (hid : idx ≠ dst)
    (hrn : rem ≠ .nStk) (hrs : rem ≠ .s1) (hrd : rem ≠ dst)
    (hdn : dst ≠ .nStk) (hds : dst ≠ .s1)
    (r : Reg) (S : Stk → Bits) (n stepB : ℕ) (f : ℕ → Bool)
    (hn : S .nStk = List.replicate n true) (hidx : S idx = []) (hrem : S rem = [])
    (hdst : S dst = []) (hs1 : S .s1 = [])
    (hstep : ∀ i < n, ∀ rcur : Reg,
      let Si := Function.update (Function.update (Function.update S
        dst ((List.range i).map f).reverse) idx (List.replicate i true)) rem (List.replicate (n - i) true)
      ∃ r', r'.ok = rcur.ok ∧ ExecB body (rcur, Si) stepB (r', Function.update Si dst (f i :: Si dst))) :
    ∃ r', r'.ok = r.ok ∧
      ExecB (forRange idx rem body) (r, S) (n * (stepB + 4) + 9 * n + 8)
        (r', Function.update S dst ((List.range n).map f).reverse) := by
  classical
  let nextR : ℕ → Reg → Reg := fun i rcur =>
    if h : i < n then { (Classical.choose (hstep i h rcur)) with flag := decide (i + 1 < n) }
    else rcur
  let invR : ℕ → Reg := Nat.rec { r with flag := decide (0 < n), opt := none } nextR
  have hinv_ok : ∀ i ≤ n, (invR i).ok = r.ok := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hlt : i < n := by omega
      have hspec := Classical.choose_spec (hstep i hlt (invR i))
      have hstep_eq : invR (i + 1) = nextR i (invR i) := rfl
      rw [hstep_eq]
      dsimp only [nextR]; rw [dif_pos hlt]; dsimp only
      rw [hspec.1, ih (Nat.le_of_lt hlt)]
  have hrun := forRange_push hir hin his hid hrn hrs hrd hdn hds r S n stepB f
    hn hidx hrem hdst hs1 invR rfl (fun i hi => by
      refine ⟨Classical.choose (hstep i hi (invR i)), (Classical.choose_spec (hstep i hi (invR i))).2, ?_⟩
      change nextR i (invR i) = _
      simp [nextR, hi])
  exact ⟨{ invR n with opt := none }, hinv_ok n le_rfl, hrun⟩

-- Helper: checkMatrixProg (checks mat.length = n*n, loopless, symmetric)
private def checkMatrixProg : MProg :=
  seqList [
    copyStk .nStk .jIdx .s1,
    mulAddTo .jIdx .nStk .iIdx .addr .s1 .s2,
    clearStk .jIdx,
    cmpLen .mat .addr .s1 .s2,
    clearStk .addr,
    .load (fun r => { r with ok := r.ok && r.b2 }),
    whenOk (
      forRange .iIdx .iRem
        (seqList [
          readMatBit .iIdx .iIdx,
          .load (fun r => { r with ok := r.ok && !r.b1 }),
          forRange .jIdx .jRem
            (seqList [
              readMatBit .iIdx .jIdx,
              .load (fun r => { r with b2 := r.b1 }),
              readMatBit .jIdx .iIdx,
              .load (fun r => { r with ok := r.ok && (r.b2 == r.b1) })
            ])
        ])
    )
  ]

private lemma checkMatrixProg_spec (r : Reg) (S : Stk → Bits) (n : ℕ)
    (hok : r.ok = true)
    (hn : S .nStk = List.replicate n true)
    (hiI : S .iIdx = []) (hiR : S .iRem = [])
    (hjI : S .jIdx = []) (hjR : S .jRem = [])
    (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = checkMatrix n (S .mat) ∧
      ExecB checkMatrixProg (r, S)
        (80 * (n + 1) ^ 4 + 13 * (S .mat).length + 50) (r', S) := by
  unfold checkMatrixProg; simp only [seqList]
  have hc := copyStk_spec (src := .nStk) (dst := .jIdx) (tmp := .s1)
    (by decide) (by decide) (by decide) r S hs1
  rw [hn, List.length_replicate, hjI, List.append_nil] at hc
  let S1 := Function.update S .jIdx (List.replicate n true)
  rcases mulAddTo_spec (a := .jIdx) (b := .nStk) (c := .iIdx) (dst := .addr) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ({ r with opt := none }) S1 (by simp [S1, haddr]) (by simp [S1, hs1]) (by simp [S1, hs2])
    with ⟨L, hLlen, hmul⟩
  have hS1_j : S1 .jIdx = List.replicate n true := by simp [S1]
  have hS1_n : S1 .nStk = List.replicate n true := by simp [S1, hn]
  have hS1_i : S1 .iIdx = [] := by simp [S1, hiI]
  rw [hS1_j, hS1_n, hS1_i, List.length_replicate, List.length_nil, Nat.add_zero] at hLlen hmul
  let S2 := Function.update S1 .addr L
  have hclrJ := clearStk_spec .jIdx ({ r with flag := false, opt := none }) S2
  have hS2_j : S2 .jIdx = List.replicate n true := by simp [S2, S1]
  rw [hS2_j, List.length_replicate] at hclrJ
  let S3 := Function.update S .addr L
  have hS3_eq : Function.update S2 .jIdx [] = S3 := by
    funext x; by_cases h1 : x = .jIdx
    · subst h1; simp [S3, hjI]
    · by_cases h2 : x = .addr
      · subst h2; simp [S2, S3]
      · simp [S2, S1, S3, h1, h2]
  rw [hS3_eq] at hclrJ
  have hcmp := cmpLen_spec (a := .mat) (b := .addr) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ({ r with flag := false, opt := none }) S3 (by simp [S3, hs1]) (by simp [S3, hs2])
  have hS3_mat : S3 .mat = S .mat := by simp [S3]
  have hS3_addr : S3 .addr = L := by simp [S3]
  rw [hS3_mat, hS3_addr, hLlen] at hcmp
  let Rcmp := { r with flag := false, b1 := decide ((S .mat).length < n * n),
                       b2 := decide ((S .mat).length = n * n), opt := none }
  have hclrA := clearStk_spec .addr Rcmp S3
  rw [hS3_addr, hLlen] at hclrA
  have hS4_eq : Function.update S3 .addr [] = S := by
    funext x; by_cases h : x = .addr
    · subst h; simp [haddr]
    · simp [S3, h]
  rw [hS4_eq] at hclrA
  have hld := eb_load (fun r => { r with ok := r.ok && r.b2 }) ({ Rcmp with opt := none }) S
  let Rlen := { Rcmp with ok := decide ((S .mat).length = n * n), opt := none }
  have hRlen : ({ Rcmp with opt := none, ok := Rcmp.ok && Rcmp.b2 }) = Rlen := by
    simp [Rcmp, Rlen, hok]
  rw [hRlen] at hld
  have hpre := eb_seq hc (eb_seq hmul (eb_seq hclrJ (eb_seq hcmp (eb_seq hclrA hld))))
  have hpre_bd :
      7 * n + 4 + (7 * 0 + n * (7 * n + 11) + 9 + (2 * n + 2 +
        (13 * min (S .mat).length (n * n) + 9 + (2 * (n * n) + 2 + 1)))) ≤
      9 * (n * n) + 20 * n + 13 * (S .mat).length + 27 := by
    have hmin : min (S .mat).length (n * n) ≤ (S .mat).length := min_le_left _ _
    have hmul7 : n * (7 * n + 11) = 7 * (n * n) + 11 * n := by ring
    omega
  by_cases hlen_eq : (S .mat).length = n * n
  · have hok_len : Rlen.ok = true := by simp [Rlen, hlen_eq]
    -- Outer loop over i = 0 .. n - 1
    let Pouter : ℕ → Bool := fun i =>
      !matGet n (S .mat) i i &&
      (List.range n).all fun j => decide (matGet n (S .mat) i j = matGet n (S .mat) j i)
    let innerStepB : ℕ := 46 * (n * n) + 68 * n + 40
    let outerStepB : ℕ := n * (innerStepB + 4) + 23 * (n * n) + 43 * n + 28
    rcases forRange_ok (idx := .iIdx) (rem := .iRem)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      Rlen S n outerStepB Pouter hn hiI hiR hs1 (fun i hi rcur => by
        let Si := Function.update (Function.update S .iIdx (List.replicate i true))
          .iRem (List.replicate (n - i) true)
        have hdiag := readMatBit_spec (iStk := .iIdx) (jStk := .iIdx)
          (by decide) (by decide) rcur Si (by simp [Si, haddr]) (by simp [Si, hs1]) (by simp [Si, hs2])
        have hSi_n : Si .nStk = List.replicate n true := by simp [Si, hn]
        have hSi_m : Si .mat = S .mat := by simp [Si]
        have hSi_i : Si .iIdx = List.replicate i true := by simp [Si]
        rw [hSi_n, hSi_m, hSi_i, List.length_replicate, List.length_replicate] at hdiag
        let Rdiag := { rcur with flag := false, b1 := matGet n (S .mat) i i, opt := none }
        have hld1 := eb_load (fun r => { r with ok := r.ok && !r.b1 }) Rdiag Si
        let Rdiag' := { Rdiag with ok := rcur.ok && !matGet n (S .mat) i i }
        -- Inner loop over j = 0 .. n - 1
        let Pinner : ℕ → Bool := fun j => decide (matGet n (S .mat) i j = matGet n (S .mat) j i)
        rcases forRange_ok (idx := .jIdx) (rem := .jRem)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          Rdiag' Si n innerStepB Pinner hSi_n (by simp [Si, hjI]) (by simp [Si, hjR]) (by simp [Si, hs1])
          (fun j hj rj => by
            let Sij := Function.update (Function.update Si .jIdx (List.replicate j true))
              .jRem (List.replicate (n - j) true)
            have hrm1 := readMatBit_spec (iStk := .iIdx) (jStk := .jIdx)
              (by decide) (by decide) rj Sij
              (by simp [Sij, Si, haddr]) (by simp [Sij, Si, hs1]) (by simp [Sij, Si, hs2])
            have hSij_n : Sij .nStk = List.replicate n true := by simp [Sij, Si, hn]
            have hSij_m : Sij .mat = S .mat := by simp [Sij, Si]
            have hSij_i : Sij .iIdx = List.replicate i true := by simp [Sij, Si]
            have hSij_j : Sij .jIdx = List.replicate j true := by simp [Sij, Si]
            rw [hSij_n, hSij_m, hSij_i, hSij_j, List.length_replicate, List.length_replicate,
                List.length_replicate] at hrm1
            let Rj1 := { rj with flag := false, b1 := matGet n (S .mat) i j, opt := none }
            have hldj1 := eb_load (fun r => { r with b2 := r.b1 }) Rj1 Sij
            let Rj2 := { Rj1 with b2 := matGet n (S .mat) i j }
            have hrm2 := readMatBit_spec (iStk := .jIdx) (jStk := .iIdx)
              (by decide) (by decide) Rj2 Sij
              (by simp [Sij, Si, haddr]) (by simp [Sij, Si, hs1]) (by simp [Sij, Si, hs2])
            rw [hSij_n, hSij_m, hSij_i, hSij_j, List.length_replicate, List.length_replicate,
                List.length_replicate] at hrm2
            let Rj3 := { Rj2 with flag := false, b1 := matGet n (S .mat) j i, opt := none }
            have hldj2 := eb_load (fun r => { r with ok := r.ok && (r.b2 == r.b1) }) Rj3 Sij
            refine ⟨{ Rj3 with ok := rj.ok && (Rj3.b2 == Rj3.b1) },
              by simp [Rj3, Rj2, Pinner, Bool.beq_eq_decide_eq], ?_⟩
            have hbody_j := eb_seq hrm1 (eb_seq hldj1 (eb_seq hrm2 hldj2))
            refine eb_mono hbody_j ?_
            have hin_le : 23 * j + i * (23 * n + 11) + 19 + (1 + (23 * i + j * (23 * n + 11) + 19 + 1)) ≤
                innerStepB := by
              have h1 : i * (23 * n + 11) ≤ n * (23 * n + 11) := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
              have h2 : j * (23 * n + 11) ≤ n * (23 * n + 11) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
              have h3 : n * (23 * n + 11) = 23 * (n * n) + 11 * n := by ring
              dsimp only [innerStepB]; omega
            exact hin_le) with ⟨r_after, hok_after, hinner⟩
        refine ⟨r_after, by
          simp only [hok_after, Rdiag', Pouter, Pinner, Bool.and_assoc], ?_⟩
        have hbody_i := eb_seq hdiag (eb_seq hld1 hinner)
        refine eb_mono hbody_i ?_
        have hout_le : 23 * i + i * (23 * n + 11) + 19 + (1 + (n * (innerStepB + 4) + 9 * n + 8)) ≤
            outerStepB := by
          have h1 : i * (23 * n + 11) ≤ n * (23 * n + 11) := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
          have h2 : n * (23 * n + 11) = 23 * (n * n) + 11 * n := by ring
          dsimp only [outerStepB]; omega
        exact hout_le) with ⟨r_fin, hok_fin, houter⟩
    have hwhen := eb_whenOk_true hok_len houter
    have htot := eb_seq hc (eb_seq hmul (eb_seq hclrJ (eb_seq hcmp (eb_seq hclrA (eb_seq hld hwhen)))))
    refine ⟨r_fin, by simp [hok_fin, Rlen, hlen_eq, checkMatrix, Pouter], eb_mono htot ?_⟩
    have hpoly : 9 * (n * n) + 20 * n + 13 * (S .mat).length + 27 + (1 + (n * (outerStepB + 4) + 9 * n + 8)) ≤
        80 * (n + 1) ^ 4 + 13 * (S .mat).length + 50 := by
      dsimp only [outerStepB, innerStepB]
      have h1 : 80 * (n + 1) ^ 4 = 80 * n ^ 4 + 320 * n ^ 3 + 480 * n ^ 2 + 320 * n + 80 := by ring
      have h2 : n * (n * (46 * (n * n) + 68 * n + 40 + 4) + 23 * (n * n) + 43 * n + 28 + 4) =
          46 * n ^ 4 + 91 * n ^ 3 + 87 * n ^ 2 + 32 * n := by ring
      have h3 : 9 * (n * n) = 9 * n ^ 2 := by ring
      omega
    omega
  · have hok_len : Rlen.ok = false := by simp [Rlen, hlen_eq]
    have hwhen := eb_whenOk_false (p := forRange .iIdx .iRem
      (seqList [
        readMatBit .iIdx .iIdx,
        .load (fun r => { r with ok := r.ok && !r.b1 }),
        forRange .jIdx .jRem
          (seqList [
            readMatBit .iIdx .jIdx,
            .load (fun r => { r with b2 := r.b1 }),
            readMatBit .jIdx .iIdx,
            .load (fun r => { r with ok := r.ok && (r.b2 == r.b1) })
          ])
      ])) hok_len (S := S)
    have htot := eb_seq hc (eb_seq hmul (eb_seq hclrJ (eb_seq hcmp (eb_seq hclrA (eb_seq hld hwhen)))))
    refine ⟨Rlen, by simp [Rlen, checkMatrix, hlen_eq], eb_mono htot ?_⟩
    have h1 : 80 * (n + 1) ^ 4 ≥ 80 * n ^ 2 + 80 * n + 80 := by
      have : 80 * (n + 1) ^ 4 = 80 * n ^ 4 + 320 * n ^ 3 + 480 * n ^ 2 + 320 * n + 80 := by ring
      omega
    have h2 : 9 * (n * n) = 9 * n ^ 2 := by ring
    omega

-- Phase 2: Parse (n, r, mat) from xStk, check r < n and checkMatrix n mat
private def parseAndCheckMatrixProg : MProg :=
  seqList [
    popUnaryTo .xStk .nStk,
    .load (fun r => { r with ok := r.ok && r.flag }),
    whenOk (seqList [
      popUnaryTo .xStk .rStk,
      .load (fun r => { r with ok := r.ok && r.flag })
    ]),
    whenOk (seqList [
      cmpLen .rStk .nStk .s1 .s2,
      .load (fun r => { r with ok := r.ok && r.b1 })
    ]),
    whenOk (seqList [
      copyStk .xStk .mat .s1,
      clearStk .xStk,
      checkMatrixProg
    ])
  ]

private lemma parseAndCheckMatrix_spec (r1 : Reg) (x y : Bits) (hok1 : r1.ok = true) :
    let S1 : Stk → Bits := fun k => if k = .xStk then x else if k = .inp then y else []
    let L := (paired (x, y)).length
    (∀ n x1 r mat, parseUnary x = some (n, x1) → parseUnary x1 = some (r, mat) →
        r < n → checkMatrix n mat = true →
      ∃ r2 : Reg, r2.ok = true ∧
        ExecB parseAndCheckMatrixProg (r1, S1) (80 * (L + 1) ^ 4 + 35 * L + 80)
          (r2, fun k => if k = .nStk then List.replicate n true
                        else if k = .rStk then List.replicate r true
                        else if k = .mat then mat
                        else if k = .inp then y else [])) ∧
    ((¬ ∃ n x1 r mat, parseUnary x = some (n, x1) ∧ parseUnary x1 = some (r, mat) ∧
        r < n ∧ checkMatrix n mat = true) →
      ∃ r2 S2, r2.ok = false ∧ S2 .out = [] ∧ (∀ k, (S2 k).length ≤ L) ∧
        ExecB parseAndCheckMatrixProg (r1, S1) (80 * (L + 1) ^ 4 + 35 * L + 80) (r2, S2)) := by
  intro S1 L
  have hxL : x.length ≤ L := by
    simp only [L, paired, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hyL : y.length ≤ L := by
    simp only [L, paired, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hS1_x : S1 .xStk = x := rfl
  unfold parseAndCheckMatrixProg; simp only [seqList]
  -- Run the first popUnaryTo .xStk .nStk unconditionally
  cases hpn : parseUnary x with
  | none =>
    refine ⟨(fun _ _ _ _ h => by cases h), (fun _ => ?_)⟩
    have h1 := popUnaryTo_none (src := .xStk) (dst := .nStk) (by decide) r1 S1 rfl (by simpa [hS1_x] using hpn)
    let Sa := Function.update (Function.update S1 .xStk []) .nStk (List.replicate x.length true)
    have hld1 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ r1 with flag := false, opt := none }) Sa
    let Ra := { r1 with ok := false, flag := false, opt := none }
    have hRa : ({ r1 with flag := false, opt := none, ok := r1.ok && false }) = Ra := by simp [Ra]
    rw [hRa] at hld1
    have hw1 := eb_whenOk_false (p := seqList [popUnaryTo .xStk .rStk, .load (fun r => { r with ok := r.ok && r.flag })])
      (r := Ra) rfl (S := Sa)
    have hw2 := eb_whenOk_false (p := seqList [cmpLen .rStk .nStk .s1 .s2, .load (fun r => { r with ok := r.ok && r.b1 })])
      (r := Ra) rfl (S := Sa)
    have hw3 := eb_whenOk_false (p := seqList [copyStk .xStk .mat .s1, clearStk .xStk, checkMatrixProg])
      (r := Ra) rfl (S := Sa)
    have htot := eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 hw3)))
    refine ⟨Ra, Sa, rfl, by simp [Sa, S1], fun k => ?_, eb_mono htot ?_⟩
    · cases k <;> simp [Sa, S1, hxL, hyL]
    · simp only [hS1_x]; omega
  | some p1 =>
    rcases p1 with ⟨n, x1⟩
    have hx_eq : x = unary n ++ x1 := parseUnary_eq_some hpn
    have hn_x : n + x1.length ≤ x.length := by
      have := congrArg List.length hx_eq; simp [unary] at this; omega
    have h1 := popUnaryTo_some (src := .xStk) (dst := .nStk) (by decide) r1 S1 rfl (by simpa [hS1_x] using hpn)
    let Sa := Function.update (Function.update S1 .xStk x1) .nStk (List.replicate n true)
    have hld1 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ r1 with flag := true, opt := none }) Sa
    let Ra := { r1 with ok := true, flag := true, opt := none }
    have hRa : ({ r1 with flag := true, opt := none, ok := r1.ok && true }) = Ra := by simp [Ra, hok1]
    rw [hRa] at hld1
    have hSa_x : Sa .xStk = x1 := by simp [Sa]
    have hSa_r : Sa .rStk = [] := by simp [Sa, S1]
    cases hpr : parseUnary x1 with
    | none =>
      refine ⟨(fun _ _ _ _ h1' h2' => by cases h1'; rw [hpr] at h2'; cases h2'), (fun _ => ?_)⟩
      have h2 := popUnaryTo_none (src := .xStk) (dst := .rStk) (by decide) Ra Sa hSa_r (by simpa [hSa_x] using hpr)
      let Sb := Function.update (Function.update Sa .xStk []) .rStk (List.replicate x1.length true)
      have hld2 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ Ra with flag := false, opt := none }) Sb
      let Rb := { Ra with ok := false, flag := false, opt := none }
      have hRb : ({ Ra with flag := false, opt := none, ok := Ra.ok && false }) = Rb := by simp [Rb]
      rw [hRb] at hld2
      have hw1 := eb_whenOk_true (r := Ra) rfl (eb_seq h2 hld2)
      have hw2 := eb_whenOk_false (p := seqList [cmpLen .rStk .nStk .s1 .s2, .load (fun r => { r with ok := r.ok && r.b1 })])
        (r := Rb) rfl (S := Sb)
      have hw3 := eb_whenOk_false (p := seqList [copyStk .xStk .mat .s1, clearStk .xStk, checkMatrixProg])
        (r := Rb) rfl (S := Sb)
      have htot := eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 hw3)))
      refine ⟨Rb, Sb, rfl, by simp [Sb, Sa, S1], fun k => ?_, eb_mono htot ?_⟩
      · cases k <;> simp [Sb, Sa, S1] <;> omega
      · simp only [hS1_x, hSa_x]; omega
    | some p2 =>
      rcases p2 with ⟨r, mat⟩
      have hx1_eq : x1 = unary r ++ mat := parseUnary_eq_some hpr
      have hr_x1 : r + mat.length ≤ x1.length := by
        have := congrArg List.length hx1_eq; simp [unary] at this; omega
      have h2 := popUnaryTo_some (src := .xStk) (dst := .rStk) (by decide) Ra Sa hSa_r (by simpa [hSa_x] using hpr)
      let Sb := Function.update (Function.update Sa .xStk mat) .rStk (List.replicate r true)
      have hld2 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ Ra with flag := true, opt := none }) Sb
      let Rb := { Ra with ok := true, flag := true, opt := none }
      have hRb : ({ Ra with flag := true, opt := none, ok := Ra.ok && true }) = Rb := by simp [Rb, Ra]
      rw [hRb] at hld2
      have hw1 := eb_whenOk_true (r := Ra) rfl (eb_seq h2 hld2)
      have hcmp := cmpLen_spec (a := .rStk) (b := .nStk) (t1 := .s1) (t2 := .s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Rb Sb (by simp [Sb, Sa, S1]) (by simp [Sb, Sa, S1])
      have hSb_r : Sb .rStk = List.replicate r true := by simp [Sb]
      have hSb_n : Sb .nStk = List.replicate n true := by simp [Sb, Sa]
      rw [hSb_r, hSb_n, List.length_replicate, List.length_replicate] at hcmp
      let Rc := { Rb with b1 := decide (r < n), b2 := decide (r = n), opt := none }
      have hld3 := eb_load (fun r => { r with ok := r.ok && r.b1 }) Rc Sb
      let Rc' := { Rc with ok := decide (r < n) }
      have hRc' : ({ Rc with ok := Rc.ok && Rc.b1 }) = Rc' := by simp [Rc, Rc', Rb]
      rw [hRc'] at hld3
      have hw2 := eb_whenOk_true (r := Rb) rfl (eb_seq hcmp hld3)
      by_cases hrn : r < n
      · have hok_c : Rc'.ok = true := by simp [Rc', hrn]
        have hcp := copyStk_spec (src := .xStk) (dst := .mat) (tmp := .s1)
          (by decide) (by decide) (by decide) Rc' Sb (by simp [Sb, Sa, S1])
        have hSb_x : Sb .xStk = mat := by simp [Sb]
        have hSb_m : Sb .mat = [] := by simp [Sb, Sa, S1]
        rw [hSb_x, hSb_m, List.append_nil] at hcp
        let Sc := Function.update Sb .mat mat
        have hclrX := clearStk_spec .xStk ({ Rc' with opt := none }) Sc
        have hSc_x : Sc .xStk = mat := by simp [Sc, Sb]
        rw [hSc_x] at hclrX
        let S2 : Stk → Bits := fun k =>
          if k = .nStk then List.replicate n true
          else if k = .rStk then List.replicate r true
          else if k = .mat then mat
          else if k = .inp then y else []
        have hS2_eq : Function.update Sc .xStk [] = S2 := by
          funext k; cases k <;> simp [Sc, Sb, Sa, S1, S2]
        rw [hS2_eq] at hclrX
        rcases checkMatrixProg_spec ({ Rc' with opt := none }) S2 n hok_c rfl rfl rfl rfl rfl rfl rfl rfl
          with ⟨r2, hok2, hcm⟩
        have hS2_mat : S2 .mat = mat := rfl
        rw [hS2_mat] at hok2 hcm
        have hw3 := eb_whenOk_true hok_c (eb_seq hcp (eb_seq hclrX hcm))
        have htot := eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 hw3)))
        have hbd :
            3 * (S1 .xStk).length + 4 + (1 + (1 + (3 * (Sa .xStk).length + 4 + 1) +
              (1 + (13 * min r n + 9 + 1) +
                (1 + (7 * mat.length + 4 + (2 * mat.length + 2 +
                  (80 * (n + 1) ^ 4 + 13 * mat.length + 50))))))) ≤
            80 * (L + 1) ^ 4 + 35 * L + 80 := by
          rw [hS1_x, hSa_x]
          have hpow : (n + 1) ^ 4 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have hmin : min r n ≤ L := le_trans (min_le_right _ _) (by omega)
          omega
        have htot' := eb_mono htot hbd
        by_cases hmat : checkMatrix n mat = true
        · refine ⟨(fun n' x1' r' mat' h1' h2' _ _ => ?_),
            (fun hneg => absurd ⟨n, x1, r, mat, rfl, hpr, hrn, hmat⟩ hneg)⟩
          cases h1'; rw [hpr] at h2'; cases h2'
          exact ⟨r2, by rw [hok2, hmat], htot'⟩
        · have hmatf : checkMatrix n mat = false := Bool.eq_false_iff.mpr hmat
          refine ⟨(fun n' x1' r' mat' h1' h2' _ hcm' => ?_), (fun _ => ?_)⟩
          · cases h1'; rw [hpr] at h2'; cases h2'; exact absurd hcm' hmat
          · refine ⟨r2, S2, by rw [hok2, hmatf], rfl, fun k => ?_, htot'⟩
            cases k <;> simp [S2] <;> omega
      · have hok_c : Rc'.ok = false := by simp [Rc', hrn]
        have hw3 := eb_whenOk_false (p := seqList [copyStk .xStk .mat .s1, clearStk .xStk, checkMatrixProg])
          (r := Rc') hok_c (S := Sb)
        have htot := eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 hw3)))
        refine ⟨(fun n' x1' r' mat' h1' h2' hrn' _ => ?_), (fun _ => ?_)⟩
        · cases h1'; rw [hpr] at h2'; cases h2'; exact absurd hrn' hrn
        · refine ⟨Rc', Sb, hok_c, by simp [Sb, Sa, S1], fun k => ?_, eb_mono htot ?_⟩
          · cases k <;> simp [Sb, Sa, S1] <;> omega
          · rw [hS1_x, hSa_x]
            have hmin : min r n ≤ L := le_trans (min_le_right _ _) (by omega)
            omega

-- Helper: initVisProg idxStk (builds vis = initVis n |idxStk|, assuming vis = visNext = iIdx = iRem = s1 = s2 = [])
private def initVisProg (idxStk : Stk) : MProg :=
  seqList [
    forRange .iIdx .iRem
      (seqList [
        cmpLen .iIdx idxStk .s1 .s2,
        .push .visNext (fun r => r.b2)
      ]),
    revMove .visNext .vis
  ]

private lemma initVisProg_spec {idxStk : Stk}
    (hu : idxStk ≠ .vis ∧ idxStk ≠ .visNext ∧ idxStk ≠ .nStk ∧ idxStk ≠ .iIdx ∧ idxStk ≠ .iRem ∧ idxStk ≠ .s1 ∧ idxStk ≠ .s2)
    (r : Reg) (S : Stk → Bits) (n : ℕ)
    (hn : S .nStk = List.replicate n true)
    (hvis : S .vis = []) (hvn : S .visNext = [])
    (hiI : S .iIdx = []) (hiR : S .iRem = [])
    (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB (initVisProg idxStk) (r, S) (13 * (n + 1) ^ 2 + 20 * (n + 1) + 15)
        (r', Function.update S .vis (initVis n (S idxStk).length)) := by
  unfold initVisProg; simp only [seqList]
  let f : ℕ → Bool := fun i => decide (i = (S idxStk).length)
  rcases forRange_map (idx := .iIdx) (rem := .iRem) (dst := .visNext)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    r S n (13 * n + 10) f hn hiI hiR hvn hs1 (fun i hi rcur => by
      let Si := Function.update (Function.update (Function.update S
        .visNext ((List.range i).map f).reverse) .iIdx (List.replicate i true)) .iRem (List.replicate (n - i) true)
      have hcmp := cmpLen_spec (a := .iIdx) (b := idxStk) (t1 := .s1) (t2 := .s2)
        hu.2.2.2.1.symm (by decide) (by decide) hu.2.2.2.2.2.1 hu.2.2.2.2.2.2 (by decide)
        rcur Si (by simp [Si, hs1]) (by simp [Si, hs2])
      have hSi_i : Si .iIdx = List.replicate i true := by simp [Si]
      have hSi_u : Si idxStk = S idxStk := by simp [Si, hu.2.1, hu.2.2.2.1, hu.2.2.2.2.1]
      rw [hSi_i, hSi_u, List.length_replicate] at hcmp
      let R1 := { rcur with b1 := decide (i < (S idxStk).length), b2 := f i, opt := none }
      have hp := eb_push .visNext (fun r => r.b2) R1 Si
      refine ⟨R1, rfl, eb_mono (eb_seq hcmp hp) ?_⟩
      have hmin : min i (S idxStk).length ≤ n := le_trans (min_le_left _ _) (Nat.le_of_lt hi)
      omega) with ⟨r1, hok1, hfor⟩
  let S1 := Function.update S .visNext ((List.range n).map f).reverse
  have hrev := revMove_spec (src := .visNext) (dst := .vis) (by decide) r1 S1
  have hS1_vn : S1 .visNext = ((List.range n).map f).reverse := by simp [S1]
  have hS1_vis : S1 .vis = [] := by simp [S1, hvis]
  have hSfin : Function.update (Function.update S1 .visNext []) .vis ((S1 .visNext).reverse ++ S1 .vis) =
      Function.update S .vis (initVis n (S idxStk).length) := by
    rw [hS1_vn, hS1_vis, List.reverse_reverse, List.append_nil]
    funext k
    by_cases h1 : k = .vis
    · subst h1; rfl
    · by_cases h2 : k = .visNext
      · subst h2; simp [h1, hvn]
      · simp [S1, h1, h2]
  rw [hSfin] at hrev
  have htot := eb_seq hfor hrev
  rw [hS1_vn, List.length_reverse, List.length_map, List.length_range] at htot
  refine ⟨{ r1 with opt := none }, hok1, eb_mono htot ?_⟩
  have h1 : 13 * (n + 1) ^ 2 + 20 * (n + 1) + 15 = 13 * n ^ 2 + 46 * n + 48 := by ring
  have h2 : n * (13 * n + 10 + 4) + 9 * n + 8 + (3 * n + 2) = 13 * n ^ 2 + 26 * n + 10 := by ring
  omega

-- Helper: bfsStepProg (updates vis := bfsStep n mat vis)
private def bfsStepProg : MProg :=
  seqList [
    forRange .iIdx .iRem
      (seqList [
        readBitAt .vis .iIdx .s1 .s2,
        .load (fun r => { r with b2 := r.b1 }),
        forRange .jIdx .jRem
          (seqList [
            readBitAt .vis .jIdx .s1 .s2,
            .ite (fun r => r.b1)
              (seqList [
                readMatBit .jIdx .iIdx,
                .load (fun r => { r with b2 := r.b2 || r.b1 })
              ])
              .nop
          ]),
        .push .visNext (fun r => r.b2)
      ]),
    clearStk .vis,
    revMove .visNext .vis
  ]

private lemma bfsStepProg_spec (r : Reg) (S : Stk → Bits) (n : ℕ)
    (hn : S .nStk = List.replicate n true)
    (hvis_len : (S .vis).length ≤ n)
    (hvn : S .visNext = [])
    (hiI : S .iIdx = []) (hiR : S .iRem = [])
    (hjI : S .jIdx = []) (hjR : S .jRem = [])
    (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB bfsStepProg (r, S) (50 * (n + 1) ^ 4 + 30)
        (r', Function.update S .vis (bfsStep n (S .mat) (S .vis))) := by
  unfold bfsStepProg; simp only [seqList]
  let f : ℕ → Bool := fun j =>
    (S .vis).getD j false || (List.range n).any fun i =>
      (S .vis).getD i false && matGet n (S .mat) i j
  let innerStepB : ℕ := 23 * n * n + 48 * n + 30
  let outerStepB : ℕ := n * (innerStepB + 4) + 23 * n + 19
  rcases forRange_map (idx := .iIdx) (rem := .iRem) (dst := .visNext)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    r S n outerStepB f hn hiI hiR hvn hs1 (fun j hj rcur => by
      let Sj := Function.update (Function.update (Function.update S
        .visNext ((List.range j).map f).reverse) .iIdx (List.replicate j true))
        .iRem (List.replicate (n - j) true)
      have hrb0 := readBitAt_spec (arr := .vis) (idx := .iIdx) (t1 := .s1) (t2 := .s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rcur Sj (by simp [Sj, hs1]) (by simp [Sj, hs2])
      have hSj_vis : Sj .vis = S .vis := by simp [Sj]
      have hSj_i : Sj .iIdx = List.replicate j true := by simp [Sj]
      have hSj_n : Sj .nStk = List.replicate n true := by simp [Sj, hn]
      rw [hSj_vis, hSj_i, List.length_replicate] at hrb0
      let R0 := { rcur with flag := false, b1 := (S .vis).getD j false, opt := none }
      have hld0 := eb_load (fun r => { r with b2 := r.b1 }) R0 Sj
      let R1 := { R0 with b2 := (S .vis).getD j false }
      let Pinner : ℕ → Bool := fun i => (S .vis).getD i false && matGet n (S .mat) i j
      rcases forRange_any (idx := .jIdx) (rem := .jRem)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        R1 Sj n innerStepB Pinner hSj_n (by simp [Sj, hjI]) (by simp [Sj, hjR]) (by simp [Sj, hs1])
        (fun i hi ri => by
          let Sji := Function.update (Function.update Sj .jIdx (List.replicate i true))
            .jRem (List.replicate (n - i) true)
          have hrb1 := readBitAt_spec (arr := .vis) (idx := .jIdx) (t1 := .s1) (t2 := .s2)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ri Sji (by simp [Sji, Sj, hs1]) (by simp [Sji, Sj, hs2])
          have hSji_vis : Sji .vis = S .vis := by simp [Sji, Sj]
          have hSji_j : Sji .jIdx = List.replicate i true := by simp [Sji]
          have hSji_i : Sji .iIdx = List.replicate j true := by simp [Sji, Sj]
          have hSji_n : Sji .nStk = List.replicate n true := by simp [Sji, Sj, hn]
          have hSji_m : Sji .mat = S .mat := by simp [Sji, Sj]
          rw [hSji_vis, hSji_j, List.length_replicate] at hrb1
          let Ri1 := { ri with flag := false, b1 := (S .vis).getD i false, opt := none }
          cases hvi : (S .vis).getD i false with
          | false =>
            have hite := eb_ite_false (c := fun r => r.b1) (p := seqList [readMatBit .jIdx .iIdx,
              .load (fun r => { r with b2 := r.b2 || r.b1 })]) (q := .nop)
              (by dsimp only [Ri1]; exact hvi) (eb_nop (Ri1, Sji))
            refine ⟨Ri1, rfl, by dsimp only [Ri1, Pinner]; rw [hvi]; simp, eb_mono (eb_seq hrb1 hite) ?_⟩
            dsimp only [innerStepB]; omega
          | true =>
            have hrm := readMatBit_spec (iStk := .jIdx) (jStk := .iIdx)
              (by decide) (by decide) Ri1 Sji
              (by simp [Sji, Sj, haddr]) (by simp [Sji, Sj, hs1]) (by simp [Sji, Sj, hs2])
            rw [hSji_n, hSji_m, hSji_j, hSji_i, List.length_replicate, List.length_replicate,
                List.length_replicate] at hrm
            let Ri2 := { Ri1 with flag := false, b1 := matGet n (S .mat) i j, opt := none }
            have hld := eb_load (fun r => { r with b2 := r.b2 || r.b1 }) Ri2 Sji
            have hite := eb_ite_true (c := fun r => r.b1) (q := .nop)
              (by dsimp only [Ri1]; exact hvi) (eb_seq hrm hld)
            refine ⟨{ Ri2 with b2 := Ri2.b2 || Ri2.b1 }, rfl,
              by dsimp only [Ri2, Ri1, Pinner]; rw [hvi]; simp,
              eb_mono (eb_seq hrb1 hite) ?_⟩
            have h1 : i * (23 * n + 11) ≤ n * (23 * n + 11) := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
            have h2 : n * (23 * n + 11) = 23 * (n * n) + 11 * n := by ring
            have h3 : 23 * n * n = 23 * (n * n) := by ring
            dsimp only [innerStepB]; omega) with ⟨r_after, hok_a, hb2_a, hinner⟩
      have hp := eb_push .visNext (fun r => r.b2) r_after Sj
      have hpush_val : r_after.b2 = f j := by simp [hb2_a, R1, Pinner, f]
      rw [hpush_val] at hp
      refine ⟨r_after, hok_a, eb_mono (eb_seq hrb0 (eb_seq hld0 (eb_seq hinner hp))) ?_⟩
      dsimp only [outerStepB]; omega) with ⟨r1, hok1, hfor⟩
  let S1 := Function.update S .visNext ((List.range n).map f).reverse
  have hclr := clearStk_spec .vis r1 S1
  have hS1_vis : S1 .vis = S .vis := by simp [S1]
  rw [hS1_vis] at hclr
  let S2 := Function.update S1 .vis []
  have hrev := revMove_spec (src := .visNext) (dst := .vis) (by decide) ({ r1 with opt := none }) S2
  have hS2_vn : S2 .visNext = ((List.range n).map f).reverse := by simp [S2, S1]
  have hS2_vis : S2 .vis = [] := by simp [S2]
  have hSfin : Function.update (Function.update S2 .visNext []) .vis ((S2 .visNext).reverse ++ S2 .vis) =
      Function.update S .vis (bfsStep n (S .mat) (S .vis)) := by
    rw [hS2_vn, hS2_vis, List.reverse_reverse, List.append_nil]
    funext k
    by_cases h1 : k = .vis
    · subst h1; rfl
    · by_cases h2 : k = .visNext
      · subst h2; simp [h1, hvn]
      · simp [S2, S1, h1, h2]
  rw [hSfin] at hrev
  have htot := eb_seq hfor (eb_seq hclr hrev)
  rw [hS2_vn, List.length_reverse, List.length_map, List.length_range] at htot
  refine ⟨{ r1 with opt := none }, hok1, eb_mono htot ?_⟩
  have h1 : 50 * (n + 1) ^ 4 + 30 = 50 * n ^ 4 + 200 * n ^ 3 + 300 * n ^ 2 + 200 * n + 80 := by ring
  have h2 : n * (outerStepB + 4) + 9 * n + 8 + (2 * (S .vis).length + 2 + (3 * n + 2)) =
      23 * n ^ 4 + 48 * n ^ 3 + 57 * n ^ 2 + 35 * n + 2 * (S .vis).length + 12 := by
    dsimp only [outerStepB, innerStepB]; ring
  omega

-- Helper: bfsIterProg (runs k = |kRem| steps of bfsStepProg, consuming kRem to [])
private def bfsIterProg : MProg :=
  seqList [
    .peek .kRem (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop .kRem (fun r _ => r),
        bfsStepProg,
        .peek .kRem (fun r o => { r with flag := o.isSome })
      ])
  ]

private lemma bfsIterProg_spec (r : Reg) (S : Stk → Bits) (n k : ℕ)
    (hn : S .nStk = List.replicate n true)
    (hk : S .kRem = List.replicate k true)
    (hvis_len : (S .vis).length ≤ n)
    (hvn : S .visNext = [])
    (hiI : S .iIdx = []) (hiR : S .iRem = [])
    (hjI : S .jIdx = []) (hjR : S .jRem = [])
    (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB bfsIterProg (r, S) (k * (50 * (n + 1) ^ 4 + 33) + 2)
        (r', Function.update (Function.update S .kRem []) .vis (bfsIter n (S .mat) k (S .vis))) := by
  classical
  unfold bfsIterProg; simp only [seqList]
  have hp0 := eb_peek .kRem (fun r o => { r with flag := o.isSome }) r S
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  rw [hk, hisSome] at hp0
  let stepB : ℕ := 50 * (n + 1) ^ 4 + 30
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update S .kRem (List.replicate (k - j) true))
      .vis (bfsIter n (S .mat) j (S .vis))
  have hvis_iter_len : ∀ j, (bfsIter n (S .mat) j (S .vis)).length ≤ n := by
    intro j; induction j with
    | zero => exact hvis_len
    | succ j _ =>
      have : ∀ (m : ℕ) (v : Bits), (bfsIter n (S .mat) (m + 1) v).length = n := by
        intro m; induction m with
        | zero => intro v; simp [bfsIter, bfsStep]
        | succ m ih => intro v; simp only [bfsIter]; exact ih _
      rw [this j (S .vis)]
  have hstep_ex : ∀ j < k, ∀ rcur : Reg,
      ∃ r', r'.ok = rcur.ok ∧
        ExecB bfsStepProg (rcur, Function.update (mkS j) .kRem (List.replicate (k - (j + 1)) true))
          stepB (r', mkS (j + 1)) := by
    intro j hj rcur
    let Sj1 := Function.update (mkS j) .kRem (List.replicate (k - (j + 1)) true)
    rcases bfsStepProg_spec rcur Sj1 n
      (by simp [Sj1, mkS, hn]) (by simp [Sj1, mkS, hvis_iter_len j])
      (by simp [Sj1, mkS, hvn]) (by simp [Sj1, mkS, hiI]) (by simp [Sj1, mkS, hiR])
      (by simp [Sj1, mkS, hjI]) (by simp [Sj1, mkS, hjR])
      (by simp [Sj1, mkS, haddr]) (by simp [Sj1, mkS, hs1]) (by simp [Sj1, mkS, hs2])
      with ⟨r', hok', hbfs⟩
    have hSj1_mat : Sj1 .mat = S .mat := by simp [Sj1, mkS]
    have hSj1_vis : Sj1 .vis = bfsIter n (S .mat) j (S .vis) := by simp [Sj1, mkS]
    have hiter_succ : bfsStep n (S .mat) (bfsIter n (S .mat) j (S .vis)) =
        bfsIter n (S .mat) (j + 1) (S .vis) := by
      clear hbfs; induction j with
      | zero => rfl
      | succ j ih =>
        have hstep_comm : ∀ m v, bfsIter n (S .mat) (m + 1) v = bfsStep n (S .mat) (bfsIter n (S .mat) m v) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih2 => intro v; simp only [bfsIter]; exact ih2 _
        rw [hstep_comm (j + 1)]
    have hSfin : Function.update Sj1 .vis (bfsStep n (Sj1 .mat) (Sj1 .vis)) = mkS (j + 1) := by
      rw [hSj1_mat, hSj1_vis, hiter_succ]
      funext x
      by_cases h1 : x = .vis
      · subst h1; simp [mkS]
      · by_cases h2 : x = .kRem
        · subst h2; simp [Sj1, mkS, h1]
        · simp [Sj1, mkS, h1, h2]
    rw [hSfin] at hbfs
    exact ⟨r', hok', hbfs⟩
  let nextR : ℕ → Reg → Reg := fun j rcur =>
    if h : j < k then { (Classical.choose (hstep_ex j h rcur)) with flag := decide (j + 1 < k) }
    else rcur
  let invR : ℕ → Reg := Nat.rec { r with flag := decide (0 < k) } nextR
  have hinv_ok : ∀ j ≤ k, (invR j).ok = r.ok := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; have hlt : j < k := by omega
      have hspec := Classical.choose_spec (hstep_ex j hlt (invR j))
      change (nextR j (invR j)).ok = r.ok
      dsimp only [nextR]; rw [dif_pos hlt]; dsimp only
      rw [hspec.1, ih (Nat.le_of_lt hlt)]
  let inv : ℕ → MState := fun m => (invR (k - m), mkS (k - m))
  have hinit : inv k = ({ r with flag := decide (0 < k) }, S) := by
    simp only [inv, Nat.sub_self, invR, mkS, Nat.sub_zero, bfsIter]
    congr 1; funext x
    by_cases h1 : x = .vis
    · subst h1; simp
    · by_cases h2 : x = .kRem
      · subst h2; simp [h1, hk]
      · simp [h1, h2]
  have hfalse : (inv 0).1.flag = false := by
    cases k with
    | zero => simp [inv, invR]
    | succ k' =>
      change (nextR k' (invR k')).flag = false
      simp [nextR]
  have hloop := eb_while_fn (fun r => r.flag) (stepB + 2) inv k hfalse (fun m hm => by
    let j := k - (m + 1)
    have hj : j < k := by omega
    have hj1 : k - m = j + 1 := by omega
    have hc : (inv (m + 1)).1.flag = true := by
      cases hj_eq : j with
      | zero =>
        have h0' : k - (m + 1) = 0 := hj_eq
        simp [inv, h0', invR]; omega
      | succ j' =>
        have hlt : j' < k := by omega
        have hfl : (invR (j' + 1)).flag = true := by
          change (nextR j' (invR j')).flag = true; simp [nextR, hlt, show j' + 1 < k by omega]
        have hs' : k - (m + 1) = j' + 1 := hj_eq
        simpa [inv, hs'] using hfl
    refine ⟨hc, ?_⟩
    have hpop := eb_pop .kRem (fun r _ => r) (invR j) (mkS j)
    have hkv : mkS j .kRem = List.replicate (k - j) true := by simp [mkS]
    have htail : (List.replicate (k - j) true).tail = List.replicate (k - (j + 1)) true := by
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this, List.replicate_succ, List.tail_cons]
    rw [hkv, htail] at hpop
    have hspec := Classical.choose_spec (hstep_ex j hj (invR j))
    let r' := Classical.choose (hstep_ex j hj (invR j))
    have hpk := eb_peek .kRem (fun r o => { r with flag := o.isSome }) r' (mkS (j + 1))
    have hk_next : mkS (j + 1) .kRem = List.replicate (k - (j + 1)) true := by simp [mkS]
    have hdec : decide (0 < k - (j + 1)) = decide (j + 1 < k) := by
      by_cases h : j + 1 < k <;> simp [h]
    rw [hk_next, hisSome, hdec] at hpk
    have hr_next : ({ r' with flag := decide (j + 1 < k) }) = invR (j + 1) := by
      change _ = nextR j (invR j); simp [nextR, hj, r']
    rw [hr_next] at hpk
    have hbody := eb_seq hpop (eb_seq hspec.2 hpk)
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have htot := eb_seq hp0 hloop
  have hSfin : inv 0 = ((inv 0).1,
      Function.update (Function.update S .kRem []) .vis (bfsIter n (S .mat) k (S .vis))) :=
    Prod.ext rfl (by simp [inv, mkS])
  rw [hSfin] at htot
  refine ⟨(inv 0).1, hinv_ok k le_rfl, eb_mono htot ?_⟩
  have : 1 + (stepB + 2) = 50 * (n + 1) ^ 4 + 33 := by dsimp only [stepB]; omega
  rw [this]; omega

-- Phase 3: checkTreeProg (counts trues in mat == 2*(n-1) AND n-step BFS from 0 reaches all)
private def countTrueMatProg : MProg :=
  seqList [
    .pop .mat (fun r o => { r with opt := o }),
    .while (fun r => r.opt.isSome)
      (seqList [
        .ite (fun r => r.opt == some true) (.push .iIdx fun _ => true) .nop,
        .push .s1 (fun r => r.opt.getD false),
        .pop .mat (fun r o => { r with opt := o })
      ]),
    revMove .s1 .mat
  ]

private lemma countTrueMatProg_spec (r : Reg) (S : Stk → Bits)
    (hiI : S .iIdx = []) (hs1 : S .s1 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB countTrueMatProg (r, S) (8 * (S .mat).length + 5)
        (r', Function.update S .iIdx (List.replicate (countTrue (S .mat)) true)) := by
  unfold countTrueMatProg; simp only [seqList]
  let L := S .mat
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update (Function.update S
      .mat (L.drop j)) .s1 (L.take j).reverse)
      .iIdx (List.replicate (countTrue (L.take j)) true)
  let inv : ℕ → MState := fun m =>
    match m with
    | 0 => ({ r with opt := none }, mkS L.length)
    | m + 1 =>
      let j := L.length - 1 - m
      ({ r with opt := some (L.getD j false) },
       Function.update (Function.update (Function.update S
         .mat (L.drop (j + 1))) .s1 (L.take j).reverse)
         .iIdx (List.replicate (countTrue (L.take j)) true))
  have hpop0 := eb_pop .mat (fun r o => { r with opt := o }) r S
  cases hL : L with
  | nil =>
    have hS : S .mat = [] := hL
    have hloop : ExecB (.while (fun r => r.opt.isSome)
        (.seq (.ite (fun r => r.opt == some true) (.push .iIdx fun _ => true) .nop)
          (.seq (.push .s1 fun r => r.opt.getD false)
            (.pop .mat fun r o => { r with opt := o }))))
        ({ r with opt := none }, Function.update S .mat []) 1
        ({ r with opt := none }, Function.update S .mat []) :=
      ⟨1, le_rfl, Exec.while_false rfl⟩
    have hrev := revMove_spec (src := .s1) (dst := .mat) (by decide) ({ r with opt := none }) (Function.update S .mat [])
    have hs1v : (Function.update S .mat []) .s1 = [] := by simp [hs1]
    have hSfin : Function.update (Function.update (Function.update S .mat []) .s1 []) .mat
        (((Function.update S .mat []) .s1).reverse ++ (Function.update S .mat []) .mat) =
        Function.update S .iIdx (List.replicate (countTrue (S .mat)) true) := by
      rw [hs1v, hS]; funext k
      by_cases h1 : k = .mat
      · subst h1; simp [hS]
      · by_cases h2 : k = .s1
        · subst h2; simp [h1, hs1]
        · by_cases h3 : k = .iIdx
          · subst h3; simp [countTrue, hiI]
          · simp [h1, h2, h3]
    rw [hSfin] at hrev
    have htot := eb_seq (by simpa [hS] using hpop0) (eb_seq hloop hrev)
    rw [hs1v] at htot
    exact ⟨{ r with opt := none }, rfl, eb_mono htot (by simp [hS])⟩
  | cons hd tl =>
    have hS : S .mat = hd :: tl := hL
    have hlen : L.length = tl.length + 1 := by simp [hL]
    have hinit : inv L.length = ({ r with opt := some hd }, Function.update S .mat tl) := by
      rw [hlen]
      have h0 : tl.length + 1 - 1 - tl.length = 0 := by omega
      have hdrop : L.drop 1 = tl := by simp [hL]
      have hget : L.getD 0 false = hd := by simp [hL]
      dsimp only [inv]
      rw [hlen, h0, hget, hdrop]
      simp only [List.take_zero, List.reverse_nil, countTrue, List.count_nil, List.replicate_zero]
      congr 1; funext k
      by_cases h1 : k = .iIdx
      · subst h1; simp [hiI]
      · by_cases h2 : k = .s1
        · subst h2; simp [h1, hs1]
        · simp [h1, h2]
    have hloop := eb_while_fn (fun r => r.opt.isSome) 4 inv L.length rfl (fun m hm => by
      refine ⟨rfl, ?_⟩
      let j := L.length - 1 - m
      have hj : j < L.length := by omega
      let b := L.getD j false
      let rcur := { r with opt := some b }
      let Scur := Function.update (Function.update (Function.update S
        .mat (L.drop (j + 1))) .s1 (L.take j).reverse)
        .iIdx (List.replicate (countTrue (L.take j)) true)
      have hct_succ : countTrue (L.take (j + 1)) = countTrue (L.take j) + if b = true then 1 else 0 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
        simp only [countTrue, List.count_append, List.count_singleton]
        have hb : b = L[j] := List.getD_eq_getElem _ _ hj
        rw [← hb]; cases b <;> simp
      have h1 : ExecB (.ite (fun r => r.opt == some true) (.push .iIdx fun _ => true) .nop)
          (rcur, Scur) 2
          (rcur, Function.update Scur .iIdx (List.replicate (countTrue (L.take (j + 1))) true)) := by
        cases hb : b with
        | false =>
          have hcf : (rcur.opt == some true) = false := by simp [rcur, hb]
          have hS_eq : Function.update Scur .iIdx (List.replicate (countTrue (L.take (j + 1))) true) = Scur := by
            rw [hct_succ, hb]; simp [Scur]
          rw [hS_eq]
          exact eb_mono (eb_ite_false hcf (eb_nop (rcur, Scur))) (by omega)
        | true =>
          have hct : (rcur.opt == some true) = true := by simp [rcur, hb]
          have hp := eb_push .iIdx (fun _ => true) rcur Scur
          have hS_eq : Function.update Scur .iIdx (true :: Scur .iIdx) =
              Function.update Scur .iIdx (List.replicate (countTrue (L.take (j + 1))) true) := by
            rw [hct_succ, hb]; simp [Scur, List.replicate_succ]
          rw [hS_eq] at hp
          exact eb_ite_true hct hp
      let S1 := Function.update Scur .iIdx (List.replicate (countTrue (L.take (j + 1))) true)
      have h2 := eb_push .s1 (fun r => r.opt.getD false) rcur S1
      have htk : b :: (L.take j).reverse = (L.take (j + 1)).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            ← List.getD_eq_getElem _ _ hj]
      let S2 := Function.update (Function.update (Function.update S
        .mat (L.drop (j + 1))) .s1 (L.take (j + 1)).reverse)
        .iIdx (List.replicate (countTrue (L.take (j + 1))) true)
      have hS2 : Function.update S1 .s1 (rcur.opt.getD false :: S1 .s1) = S2 := by
        have hs1v : S1 .s1 = (L.take j).reverse := by simp [S1, Scur]
        rw [hs1v]
        simp only [rcur, Option.getD_some, htk]
        funext k
        by_cases h1 : k = .s1
        · subst h1; simp [S2]
        · by_cases h2 : k = .iIdx
          · subst h2; simp [S1, S2]
          · simp [S1, Scur, S2, h1, h2]
      rw [hS2] at h2
      have h3 := eb_pop .mat (fun r o => { r with opt := o }) rcur S2
      have hmv : S2 .mat = L.drop (j + 1) := by simp [S2]
      rw [hmv] at h3
      have hstep := eb_seq h1 (eb_seq h2 h3)
      have hupd_mat : ∀ newM, Function.update S2 .mat newM =
          Function.update (Function.update (Function.update S
            .mat newM) .s1 (L.take (j + 1)).reverse)
            .iIdx (List.replicate (countTrue (L.take (j + 1))) true) := by
        intro newM; funext k
        by_cases h1 : k = .mat
        · subst h1; simp
        · by_cases h2 : k = .iIdx
          · subst h2; simp [S2]
          · by_cases h3 : k = .s1
            · subst h3; simp [S2]
            · simp [S2, h1, h2, h3]
      cases m with
      | zero =>
        have hjeq : j + 1 = L.length := by omega
        have hdnil : L.drop (j + 1) = [] := by rw [hjeq, List.drop_length]
        have htkall : L.take (j + 1) = L := by rw [hjeq, List.take_length]
        have hhd : (L.drop (j + 1)).head? = none := by rw [hdnil]; rfl
        have htl : (L.drop (j + 1)).tail = [] := by rw [hdnil]; rfl
        rw [hhd, htl, hupd_mat, htkall] at hstep
        simpa [inv, mkS, j, b, rcur, Scur, List.drop_length, List.take_length] using hstep
      | succ m =>
        have hjnext : L.length - 1 - m = j + 1 := by omega
        have hjlt : j + 1 < L.length := by omega
        have hdcons : L.drop (j + 1) = L.getD (j + 1) false :: L.drop (j + 1 + 1) := by
          rw [List.getD_eq_getElem _ _ hjlt]; exact List.drop_eq_getElem_cons hjlt
        have hhd : (L.drop (j + 1)).head? = some (L.getD (j + 1) false) := by rw [hdcons]; rfl
        have htl : (L.drop (j + 1)).tail = L.drop (j + 1 + 1) := by rw [hdcons]; rfl
        rw [hhd, htl, hupd_mat] at hstep
        simpa [inv, j, b, hjnext, rcur, Scur] using hstep)
    rw [hinit] at hloop
    have hrev := revMove_spec (src := .s1) (dst := .mat) (by decide) (inv 0).1 (inv 0).2
    have hs1_fin : (inv 0).2 .s1 = L.reverse := by simp [inv, mkS, List.take_length]
    have hmat_fin : (inv 0).2 .mat = [] := by simp [inv, mkS, List.drop_length]
    have hSfin : Function.update (Function.update (inv 0).2 .s1 []) .mat
        (((inv 0).2 .s1).reverse ++ (inv 0).2 .mat) =
        Function.update S .iIdx (List.replicate (countTrue (S .mat)) true) := by
      rw [hs1_fin, hmat_fin, List.reverse_reverse, List.append_nil]
      funext k
      by_cases h1 : k = .mat
      · subst h1; simp [L]
      · by_cases h2 : k = .s1
        · subst h2; simp [h1, hs1]
        · by_cases h3 : k = .iIdx
          · subst h3; simp [inv, mkS, List.take_length, L]
          · simp [inv, mkS, h1, h2, h3]
    rw [hSfin] at hrev
    have htot := eb_seq (by simpa [hS] using hpop0) (eb_seq hloop hrev)
    rw [hs1_fin, List.length_reverse] at htot
    exact ⟨{ (inv 0).1 with opt := none }, by simp [inv],
      eb_mono htot (by change 1 + (L.length * (1 + 4) + 1 + (3 * L.length + 2)) ≤ 8 * L.length + 5; omega)⟩

private def checkAllVisProg : MProg :=
  seqList [
    .pop .vis (fun r o => { r with opt := o }),
    .while (fun r => r.opt.isSome)
      (seqList [
        .load (fun r => { r with ok := r.ok && r.opt.getD false }),
        .pop .vis (fun r o => { r with opt := o })
      ])
  ]

private lemma checkAllVisProg_spec (r : Reg) (S : Stk → Bits) :
    ∃ r', r'.ok = (r.ok && (S .vis).all id) ∧
      ExecB checkAllVisProg (r, S) (3 * (S .vis).length + 2)
        (r', Function.update S .vis []) := by
  unfold checkAllVisProg; simp only [seqList]
  let L := S .vis
  have hpop0 := eb_pop .vis (fun r o => { r with opt := o }) r S
  cases hL : L with
  | nil =>
    have hS : S .vis = [] := hL
    have hloop : ExecB (.while (fun r => r.opt.isSome)
        (.seq (.load fun r => { r with ok := r.ok && r.opt.getD false })
          (.pop .vis fun r o => { r with opt := o })))
        ({ r with opt := none }, Function.update S .vis []) 1
        ({ r with opt := none }, Function.update S .vis []) :=
      ⟨1, le_rfl, Exec.while_false rfl⟩
    exact ⟨{ r with opt := none }, by simp [hS],
      eb_mono (eb_seq (by simpa [hS] using hpop0) hloop) (by simp [hS])⟩
  | cons hd tl =>
    have hS : S .vis = hd :: tl := hL
    have hlen : L.length = tl.length + 1 := by simp [hL]
    let inv : ℕ → MState := fun m =>
      match m with
      | 0 => ({ r with ok := r.ok && L.all id, opt := none }, Function.update S .vis [])
      | m + 1 =>
        let j := L.length - 1 - m
        ({ r with ok := r.ok && (L.take j).all id, opt := some (L.getD j false) },
         Function.update S .vis (L.drop (j + 1)))
    have hinit : inv L.length = ({ r with opt := some hd }, Function.update S .vis tl) := by
      rw [hlen]
      have h0 : tl.length + 1 - 1 - tl.length = 0 := by omega
      have hdrop : L.drop 1 = tl := by simp [hL]
      have hget : L.getD 0 false = hd := by simp [hL]
      dsimp only [inv]; rw [hlen, h0, hget, hdrop]; simp
    have hloop := eb_while_fn (fun r => r.opt.isSome) 2 inv L.length rfl (fun m hm => by
      refine ⟨rfl, ?_⟩
      let j := L.length - 1 - m
      have hj : j < L.length := by omega
      let rcur := { r with ok := r.ok && (L.take j).all id, opt := some (L.getD j false) }
      let Scur := Function.update S .vis (L.drop (j + 1))
      have h1 := eb_load (fun r => { r with ok := r.ok && r.opt.getD false }) rcur Scur
      have hall_succ : (L.take (j + 1)).all id = ((L.take j).all id && L.getD j false) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
            List.all_append, List.all_cons, List.all_nil, Bool.and_true, id_eq,
            List.getD_eq_getElem _ _ hj]
      let R1 := { r with ok := r.ok && (L.take (j + 1)).all id, opt := some (L.getD j false) }
      have hR1 : ({ rcur with ok := rcur.ok && rcur.opt.getD false }) = R1 := by
        simp [rcur, R1, hall_succ, Bool.and_assoc]
      rw [hR1] at h1
      have h2 := eb_pop .vis (fun r o => { r with opt := o }) R1 Scur
      have hv : Scur .vis = L.drop (j + 1) := by simp [Scur]
      rw [hv] at h2
      have hstep := eb_seq h1 h2
      cases m with
      | zero =>
        have hjeq : j + 1 = L.length := by omega
        have hdnil : L.drop (j + 1) = [] := by rw [hjeq, List.drop_length]
        have hhd : (L.drop (j + 1)).head? = none := by rw [hdnil]; rfl
        have htl : (L.drop (j + 1)).tail = [] := by rw [hdnil]; rfl
        have htk : L.take (j + 1) = L := by rw [hjeq, List.take_length]
        rw [hhd, htl] at hstep
        dsimp only [R1] at hstep
        rw [htk] at hstep
        simpa [inv, j, rcur, Scur] using hstep
      | succ m =>
        have hjnext : L.length - 1 - m = j + 1 := by omega
        have hjlt : j + 1 < L.length := by omega
        have hdcons : L.drop (j + 1) = L.getD (j + 1) false :: L.drop (j + 1 + 1) := by
          rw [List.getD_eq_getElem _ _ hjlt]; exact List.drop_eq_getElem_cons hjlt
        have hhd : (L.drop (j + 1)).head? = some (L.getD (j + 1) false) := by rw [hdcons]; rfl
        have htl : (L.drop (j + 1)).tail = L.drop (j + 1 + 1) := by rw [hdcons]; rfl
        rw [hhd, htl] at hstep
        simpa [inv, j, hjnext, rcur, Scur, R1] using hstep)
    rw [hinit] at hloop
    have htot := eb_seq (by simpa [hS] using hpop0) hloop
    exact ⟨(inv 0).1, by simp [inv, L],
      eb_mono htot (by change 1 + (L.length * (1 + 2) + 1) ≤ 3 * L.length + 2; omega)⟩

private def checkTreeProg : MProg :=
  whenOk (seqList [
    countTrueMatProg,
    copyStk .nStk .jIdx .s1,
    .pop .jIdx (fun r _ => r),
    copyStk .nStk .jRem .s1,
    .pop .jRem (fun r _ => r),
    copyStk .jRem .jIdx .s1,
    clearStk .jRem,
    cmpLen .iIdx .jIdx .s1 .s2,
    .load (fun r => { r with ok := r.ok && r.b2 }),
    clearStk .iIdx,
    clearStk .jIdx,
    initVisProg .uStk,
    copyStk .nStk .kRem .s1,
    bfsIterProg,
    checkAllVisProg
  ])

private lemma checkTreeProg_spec (r : Reg) (S : Stk → Bits) (n : ℕ)
    (hok : r.ok = true) (hn0 : 0 < n)
    (hn : S .nStk = List.replicate n true)
    (hmat_len : (S .mat).length = n * n)
    (hvis : S .vis = []) (hvn : S .visNext = []) (hkR : S .kRem = [])
    (hiI : S .iIdx = []) (hiR : S .iRem = [])
    (hjI : S .jIdx = []) (hjR : S .jRem = [])
    (hu : S .uStk = []) (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = checkTree n (S .mat) ∧
      ExecB checkTreeProg (r, S) (50 * (n + 1) ^ 5 + 100 * (n + 1) ^ 2 + 100) (r', S) := by
  unfold checkTreeProg; simp only [seqList]
  rcases countTrueMatProg_spec r S hiI hs1 with ⟨r1, hok1, hct⟩
  let S1 := Function.update S .iIdx (List.replicate (countTrue (S .mat)) true)
  have hc1 := copyStk_spec (src := .nStk) (dst := .jIdx) (tmp := .s1)
    (by decide) (by decide) (by decide) r1 S1 (by simp [S1, hs1])
  have hS1_n : S1 .nStk = List.replicate n true := by simp [S1, hn]
  have hS1_j : S1 .jIdx = [] := by simp [S1, hjI]
  rw [hS1_n, hS1_j, List.append_nil, List.length_replicate] at hc1
  let S2 := Function.update S1 .jIdx (List.replicate n true)
  have hp1 := eb_pop .jIdx (fun r _ => r) ({ r1 with opt := none }) S2
  have htail_n : (List.replicate n true).tail = List.replicate (n - 1) true := by
    cases n with | zero => omega | succ n' => simp [List.replicate_succ]
  have hS2_j : S2 .jIdx = List.replicate n true := by simp [S2]
  rw [hS2_j, htail_n] at hp1
  let S3 := Function.update S1 .jIdx (List.replicate (n - 1) true)
  have hS3_eq : Function.update S2 .jIdx (List.replicate (n - 1) true) = S3 := by simp [S2, S3]
  rw [hS3_eq] at hp1
  have hc2 := copyStk_spec (src := .nStk) (dst := .jRem) (tmp := .s1)
    (by decide) (by decide) (by decide) ({ r1 with opt := none }) S3 (by simp [S3, S1, hs1])
  have hS3_n : S3 .nStk = List.replicate n true := by simp [S3, S1, hn]
  have hS3_jr : S3 .jRem = [] := by simp [S3, S1, hjR]
  rw [hS3_n, hS3_jr, List.append_nil, List.length_replicate] at hc2
  let S4 := Function.update S3 .jRem (List.replicate n true)
  have hp2 := eb_pop .jRem (fun r _ => r) ({ r1 with opt := none }) S4
  have hS4_jr : S4 .jRem = List.replicate n true := by simp [S4]
  rw [hS4_jr, htail_n] at hp2
  let S5 := Function.update S3 .jRem (List.replicate (n - 1) true)
  have hS5_eq : Function.update S4 .jRem (List.replicate (n - 1) true) = S5 := by simp [S4, S5]
  rw [hS5_eq] at hp2
  have hc3 := copyStk_spec (src := .jRem) (dst := .jIdx) (tmp := .s1)
    (by decide) (by decide) (by decide) ({ r1 with opt := none }) S5 (by simp [S5, S3, S1, hs1])
  have hS5_jr : S5 .jRem = List.replicate (n - 1) true := by simp [S5]
  have hS5_j : S5 .jIdx = List.replicate (n - 1) true := by simp [S5, S3]
  have hdup : List.replicate (n - 1) true ++ List.replicate (n - 1) true = List.replicate (2 * (n - 1)) true := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hS5_jr, hS5_j, hdup, List.length_replicate] at hc3
  let S6 := Function.update S5 .jIdx (List.replicate (2 * (n - 1)) true)
  have hclrJr := clearStk_spec .jRem ({ r1 with opt := none }) S6
  have hS6_jr : S6 .jRem = List.replicate (n - 1) true := by simp [S6, S5]
  rw [hS6_jr, List.length_replicate] at hclrJr
  let S7 := Function.update (Function.update S .iIdx (List.replicate (countTrue (S .mat)) true))
    .jIdx (List.replicate (2 * (n - 1)) true)
  have hS7_eq : Function.update S6 .jRem [] = S7 := by
    funext k; by_cases h1 : k = .jRem
    · subst h1; simp [S7, hjR]
    · by_cases h2 : k = .jIdx
      · subst h2; simp [S6, S7]
      · by_cases h3 : k = .iIdx
        · subst h3; simp [S6, S5, S3, S1, S7]
        · simp [S6, S5, S3, S1, S7, h1, h2, h3]
  rw [hS7_eq] at hclrJr
  have hcmp := cmpLen_spec (a := .iIdx) (b := .jIdx) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ({ r1 with opt := none }) S7 (by simp [S7, hs1]) (by simp [S7, hs2])
  have hS7_i : S7 .iIdx = List.replicate (countTrue (S .mat)) true := by simp [S7]
  have hS7_j : S7 .jIdx = List.replicate (2 * (n - 1)) true := by simp [S7]
  rw [hS7_i, hS7_j, List.length_replicate, List.length_replicate] at hcmp
  let Rcmp := { r1 with b1 := decide (countTrue (S .mat) < 2 * (n - 1)),
                        b2 := decide (countTrue (S .mat) = 2 * (n - 1)), opt := none }
  have hld := eb_load (fun r => { r with ok := r.ok && r.b2 }) Rcmp S7
  let R2 := { Rcmp with ok := decide (countTrue (S .mat) = 2 * (n - 1)) }
  have hR2 : ({ Rcmp with ok := Rcmp.ok && Rcmp.b2 }) = R2 := by simp [Rcmp, R2, hok1, hok]
  rw [hR2] at hld
  have hclrI := clearStk_spec .iIdx R2 S7
  rw [hS7_i, List.length_replicate] at hclrI
  let S8 := Function.update S .jIdx (List.replicate (2 * (n - 1)) true)
  have hS8_eq : Function.update S7 .iIdx [] = S8 := by
    funext k; by_cases h1 : k = .iIdx
    · subst h1; simp [S8, hiI]
    · by_cases h2 : k = .jIdx
      · subst h2; simp [S7, S8]
      · simp [S7, S8, h1, h2]
  rw [hS8_eq] at hclrI
  have hclrJ := clearStk_spec .jIdx ({ R2 with opt := none }) S8
  have hS8_j : S8 .jIdx = List.replicate (2 * (n - 1)) true := by simp [S8]
  rw [hS8_j, List.length_replicate] at hclrJ
  have hS9_eq : Function.update S8 .jIdx [] = S := by
    funext k; by_cases h1 : k = .jIdx
    · subst h1; simp [hjI]
    · simp [S8, h1]
  rw [hS9_eq] at hclrJ
  rcases initVisProg_spec (idxStk := .uStk) (by decide) ({ R2 with opt := none }) S n
    hn hvis hvn hiI hiR hs1 hs2 with ⟨r3, hok3, hinitV⟩
  rw [hu, List.length_nil] at hinitV
  let S9 := Function.update S .vis (initVis n 0)
  have hcK := copyStk_spec (src := .nStk) (dst := .kRem) (tmp := .s1)
    (by decide) (by decide) (by decide) r3 S9 (by simp [S9, hs1])
  have hS9_n : S9 .nStk = List.replicate n true := by simp [S9, hn]
  have hS9_k : S9 .kRem = [] := by simp [S9, hkR]
  rw [hS9_n, hS9_k, List.append_nil, List.length_replicate] at hcK
  let S10 := Function.update S9 .kRem (List.replicate n true)
  rcases bfsIterProg_spec ({ r3 with opt := none }) S10 n n
    (by simp [S10, S9, hn]) (by simp [S10])
    (by simp [S10, S9, initVis]) (by simp [S10, S9, hvn])
    (by simp [S10, S9, hiI]) (by simp [S10, S9, hiR])
    (by simp [S10, S9, hjI]) (by simp [S10, S9, hjR])
    (by simp [S10, S9, haddr]) (by simp [S10, S9, hs1]) (by simp [S10, S9, hs2])
    with ⟨r4, hok4, hbfs⟩
  have hS10_mat : S10 .mat = S .mat := by simp [S10, S9]
  have hS10_vis : S10 .vis = initVis n 0 := by simp [S10, S9]
  let S11 := Function.update S .vis (bfsIter n (S .mat) n (initVis n 0))
  have hS11_eq : Function.update (Function.update S10 .kRem []) .vis
      (bfsIter n (S10 .mat) n (S10 .vis)) = S11 := by
    rw [hS10_mat, hS10_vis]
    funext k; by_cases h1 : k = .vis
    · subst h1; simp [S11]
    · by_cases h2 : k = .kRem
      · subst h2; simp [S11, hkR]
      · simp [S10, S9, S11, h1, h2]
  rw [hS11_eq] at hbfs
  rcases checkAllVisProg_spec r4 S11 with ⟨r5, hok5, hall⟩
  have hS11_vis : S11 .vis = bfsIter n (S .mat) n (initVis n 0) := by simp [S11]
  have hS11_len : (S11 .vis).length = n := by
    rw [hS11_vis]
    cases n with
    | zero => omega
    | succ n' =>
      have : ∀ (m : ℕ) (v : Bits), (bfsIter (n' + 1) (S .mat) (m + 1) v).length = n' + 1 := by
        intro m; induction m with
        | zero => intro _; simp [bfsIter, bfsStep]
        | succ m ih => intro v; simp only [bfsIter]; exact ih _
      exact this n' (initVis (n' + 1) 0)
  have hSfin : Function.update S11 .vis [] = S := by
    funext k; by_cases h : k = .vis
    · subst h; simp [hvis]
    · simp [S11, h]
  rw [hSfin, hS11_len] at hall
  have hbody := eb_seq hct (eb_seq hc1 (eb_seq hp1 (eb_seq hc2 (eb_seq hp2
    (eb_seq hc3 (eb_seq hclrJr (eb_seq hcmp (eb_seq hld (eb_seq hclrI
      (eb_seq hclrJ (eb_seq hinitV (eb_seq hcK (eb_seq hbfs hall)))))))))))))
  have hwhen := eb_whenOk_true hok hbody
  refine ⟨r5, by simp [hok5, hok4, hok3, R2, hS11_vis, checkTree], eb_mono hwhen ?_⟩
  have hct_le : countTrue (S .mat) ≤ n * n := by
    rw [← hmat_len]; exact List.count_le_length
  have hmin_le : min (countTrue (S .mat)) (2 * (n - 1)) ≤ 2 * n :=
    le_trans (min_le_right _ _) (by omega)
  have h1 : n * (50 * (n + 1) ^ 4 + 33) ≤ 50 * (n + 1) ^ 5 + 33 * n := by
    have : 50 * (n + 1) ^ 5 = 50 * n * (n + 1) ^ 4 + 50 * (n + 1) ^ 4 := by ring
    have : n * (50 * (n + 1) ^ 4 + 33) = 50 * n * (n + 1) ^ 4 + 33 * n := by ring
    omega
  have h2 : 100 * (n + 1) ^ 2 = 100 * (n * n) + 200 * n + 100 := by ring
  have h3 : 13 * (n + 1) ^ 2 + 20 * (n + 1) + 15 = 13 * (n * n) + 46 * n + 48 := by ring
  rw [hmat_len]
  omega

-- ============================================================================
-- Phase 4 & 5: Fused Move Parsing, Simulation, Goal Check, and Full Verifier
-- ============================================================================

private def parseAndSim (n : ℕ) (mat : Bits) : ℕ → List ℕ → Bits → Option (List ℕ)
  | 0, frogs, [] => some frogs
  | 0, _, _ :: _ => none
  | k + 1, frogs, b =>
    match parseUnary b with
    | none => none
    | some (u, b1) =>
      match parseUnary b1 with
      | none => none
      | some (v, b2) =>
        if u < n ∧ v < n then
          let fu := frogs.getD u 0
          let fv := frogs.getD v 0
          if u ≠ v ∧ 0 < fu ∧ 0 < fv ∧ checkDistEq n mat u v fu = true then
            parseAndSim n mat k ((frogs.set u 0).set v (fu + fv)) b2
          else none
        else none

private lemma parseAndSim_eq (n k : ℕ) (mat : Bits) (frogs : List ℕ) (y : Bits) :
    parseAndSim n mat k frogs y =
      match parseMoves n k y with
      | none => none
      | some ws => simMoves n mat frogs ws := by
  induction k generalizing frogs y with
  | zero =>
    cases y <;> rfl
  | succ k ih =>
    simp only [parseAndSim, parseMoves]
    cases h1 : parseUnary y with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨u, b1⟩
      dsimp only
      cases h2 : parseUnary b1 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨v, b2⟩
        dsimp only
        by_cases hu : u < n
        · by_cases hv : v < n
          · simp only [hu, hv, and_self, ↓reduceIte, ↓reduceDIte]
            by_cases hleg : u ≠ v ∧ 0 < frogs.getD u 0 ∧ 0 < frogs.getD v 0 ∧
                checkDistEq n mat u v (frogs.getD u 0) = true
            · rw [if_pos hleg, ih]
              cases hpm : parseMoves n k b2 with
              | none => rfl
              | some ws =>
                simp only [simMoves]
                have hne : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := fun h => hleg.1 (congrArg Fin.val h)
                rw [if_pos ⟨hne, hleg.2.1, hleg.2.2.1, hleg.2.2.2⟩]
            · rw [if_neg hleg]
              cases hpm : parseMoves n k b2 with
              | none => rfl
              | some ws =>
                simp only [simMoves]
                have hneg : ¬ ((⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ ∧ 0 < frogs.getD u 0 ∧ 0 < frogs.getD v 0 ∧
                    checkDistEq n mat u v (frogs.getD u 0) = true) := by
                  rintro ⟨hne, h2, h3, h4⟩
                  exact hleg ⟨fun h => hne (Fin.ext h), h2, h3, h4⟩
                rw [if_neg hneg]
          · simp [hu, hv]
        · simp [hu]

private lemma list_sum_set (F : List ℕ) (i v : ℕ) (hi : i < F.length) :
    (F.set i v).sum + F.getD i 0 = F.sum + v := by
  induction F generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp; omega
    | succ i' =>
      simp only [List.length_cons] at hi
      have h1 := ih i' (by omega)
      simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
      omega

private lemma frogs_move_sum {F : List ℕ} {n u v : ℕ}
    (hlen : F.length = n) (hsum : F.sum = n)
    (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    let fu := F.getD u 0
    let fv := F.getD v 0
    ((F.set u 0).set v (fu + fv)).length = n ∧ ((F.set u 0).set v (fu + fv)).sum = n := by
  intro fu fv
  refine ⟨by simp [hlen], ?_⟩
  have hu' : u < F.length := by omega
  have hv' : v < (F.set u 0).length := by simp [hlen, hv]
  have h1 := list_sum_set F u 0 hu'
  have h2 := list_sum_set (F.set u 0) v (fu + fv) hv'
  have hget : (F.set u 0).getD v 0 = fv := by
    rw [List.getD_eq_getElem _ _ hv', List.getElem_set_ne huv,
        ← List.getD_eq_getElem _ _ (by omega : v < F.length)]
  rw [hget] at h2
  change (F.set u 0).sum + fu = F.sum + 0 at h1
  omega

-- Helper: initFrogsProg (builds frogs = (List.replicate n 1).flatMap unary)
private def initFrogsProg : MProg :=
  seqList [
    copyStk .nStk .iRem .s1,
    .peek .iRem (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag)
      (seqList [
        .pop .iRem (fun r _ => r),
        .push .frogs (fun _ => false),
        .push .frogs (fun _ => true),
        .peek .iRem (fun r o => { r with flag := o.isSome })
      ])
  ]

private lemma initFrogsProg_spec (r : Reg) (S : Stk → Bits) (n : ℕ)
    (hn : S .nStk = List.replicate n true) (hf : S .frogs = []) (hiR : S .iRem = []) (hs1 : S .s1 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB initFrogsProg (r, S) (12 * n + 6)
        (r', Function.update S .frogs ((List.replicate n 1).flatMap unary)) := by
  unfold initFrogsProg; simp only [seqList]
  have hcp := copyStk_spec (src := .nStk) (dst := .iRem) (tmp := .s1)
    (by decide) (by decide) (by decide) r S hs1
  rw [hn, List.length_replicate, hiR, List.append_nil] at hcp
  let S0 := Function.update S .iRem (List.replicate n true)
  have hp0 := eb_peek .iRem (fun r o => { r with flag := o.isSome }) ({ r with opt := none }) S0
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  have hS0_rem : S0 .iRem = List.replicate n true := by simp [S0]
  rw [hS0_rem, hisSome] at hp0
  let mkS : ℕ → Stk → Bits := fun j =>
    Function.update (Function.update S .iRem (List.replicate (n - j) true))
      .frogs ((List.replicate j 1).flatMap unary)
  let mkR : ℕ → Reg := fun j => { r with flag := decide (j < n), opt := none }
  let inv : ℕ → MState := fun m => (mkR (n - m), mkS (n - m))
  have hinit : inv n = ({ r with flag := decide (0 < n), opt := none }, S0) := by
    simp only [inv, Nat.sub_self, mkR, mkS, Nat.sub_zero, List.replicate_zero, List.flatMap_nil]
    congr 1; funext k
    by_cases h1 : k = .frogs
    · subst h1; simp [S0, hf]
    · by_cases h2 : k = .iRem
      · subst h2; simp [S0]
      · simp [S0, h1, h2]
  have hfalse : (inv 0).1.flag = false := by simp [inv, mkR]
  have hloop := eb_while_fn (fun r => r.flag) 4 inv n hfalse (fun m hm => by
    let j := n - (m + 1)
    have hj : j < n := by omega
    have hj1 : n - m = j + 1 := by omega
    refine ⟨by simp [inv, mkR, j, hj], ?_⟩
    have h1 := eb_pop .iRem (fun r _ => r) (mkR j) (mkS j)
    have hremv : mkS j .iRem = List.replicate (n - j) true := by simp [mkS]
    have htail : (List.replicate (n - j) true).tail = List.replicate (n - (j + 1)) true := by
      have : n - j = (n - (j + 1)) + 1 := by omega
      rw [this, List.replicate_succ, List.tail_cons]
    rw [hremv, htail] at h1
    let S1 := Function.update (mkS j) .iRem (List.replicate (n - (j + 1)) true)
    have h2 := eb_push .frogs (fun _ => false) (mkR j) S1
    let S2 := Function.update S1 .frogs (false :: S1 .frogs)
    have h3 := eb_push .frogs (fun _ => true) (mkR j) S2
    have hS3 : Function.update S2 .frogs (true :: S2 .frogs) = mkS (j + 1) := by
      have hfv : S1 .frogs = (List.replicate j 1).flatMap unary := by simp [S1, mkS]
      have hstep_f : true :: false :: (List.replicate j 1).flatMap unary =
          (List.replicate (j + 1) 1).flatMap unary := by
        simp [List.replicate_succ, unary]
      funext k
      by_cases hk1 : k = .frogs
      · subst hk1; simp [S2, hfv, hstep_f, mkS]
      · by_cases hk2 : k = .iRem
        · subst hk2; simp [S2, S1, mkS, hk1]
        · simp [S2, S1, mkS, hk1, hk2]
    rw [hS3] at h3
    have h4 := eb_peek .iRem (fun r o => { r with flag := o.isSome }) (mkR j) (mkS (j + 1))
    have hrem2 : mkS (j + 1) .iRem = List.replicate (n - (j + 1)) true := by simp [mkS]
    have hdec : decide (0 < n - (j + 1)) = decide (j + 1 < n) := by
      by_cases h : j + 1 < n <;> simp [h]
    rw [hrem2, hisSome, hdec] at h4
    have hR4 : ({ mkR j with flag := decide (j + 1 < n) }) = mkR (j + 1) := rfl
    rw [hR4] at h4
    have hbody := eb_seq h1 (eb_seq h2 (eb_seq h3 h4))
    exact eb_mono (by simpa [inv, j, hj1] using hbody) (by omega))
  rw [hinit] at hloop
  have hSfin : inv 0 = (mkR n, Function.update S .frogs ((List.replicate n 1).flatMap unary)) := by
    refine Prod.ext (by simp [inv]) ?_
    funext k
    by_cases h1 : k = .frogs
    · subst h1; simp [inv, mkS]
    · by_cases h2 : k = .iRem
      · subst h2; simp [inv, mkS, h1, hiR]
      · simp [inv, mkS, h1, h2]
  rw [hSfin] at hloop
  have htot := eb_seq hcp (eb_seq hp0 hloop)
  exact ⟨mkR n, rfl, eb_mono htot (by omega)⟩

-- Helper sub-programs of simOneMoveProg (modular for fast typechecking)
private def checkDistStepProg : MProg :=
  seqList [
    initVisProg .uStk,
    copyStk .fuStk .kRem .s1,
    .pop .kRem (fun r _ => r),
    bfsIterProg,
    readBitAt .vis .vStk .s1 .s2,
    .load (fun r => { r with ok := r.ok && !r.b1 }),
    bfsStepProg,
    readBitAt .vis .vStk .s1 .s2,
    .load (fun r => { r with ok := r.ok && r.b1 }),
    clearStk .vis
  ]

private lemma checkDistStepProg_spec (r : Reg) (S : Stk → Bits) (n u v fu : ℕ)
    (hok : r.ok = true) (hfu0 : 0 < fu) (hfu_le : fu ≤ n) (hv : v < n)
    (hn : S .nStk = List.replicate n true)
    (hu : S .uStk = List.replicate u true) (hvS : S .vStk = List.replicate v true)
    (hfuS : S .fuStk = List.replicate fu true)
    (hvis : S .vis = []) (hvn : S .visNext = []) (hkR : S .kRem = [])
    (hiI : S .iIdx = []) (hiR : S .iRem = []) (hjI : S .jIdx = []) (hjR : S .jRem = [])
    (haddr : S .addr = []) (hs1 : S .s1 = []) (hs2 : S .s2 = []) :
    ∃ r', r'.ok = checkDistEq n (S .mat) u v fu ∧
      ExecB checkDistStepProg (r, S) (50 * (n + 1) ^ 5 + 50 * (n + 1) ^ 4 + 13 * (n + 1) ^ 2 + 100 * n + 100)
        (r', S) := by
  unfold checkDistStepProg; simp only [seqList]
  rcases initVisProg_spec (idxStk := .uStk) (by decide) r S n hn hvis hvn hiI hiR hs1 hs2 with ⟨r5a, hok5a, hiv⟩
  rw [hu, List.length_replicate] at hiv
  let S4a := Function.update S .vis (initVis n u)
  have hcpK := copyStk_spec (src := .fuStk) (dst := .kRem) (tmp := .s1)
    (by decide) (by decide) (by decide) r5a S4a (by simp [S4a, hs1])
  have hS4a_fu : S4a .fuStk = List.replicate fu true := by simp [S4a, hfuS]
  have hS4a_k : S4a .kRem = [] := by simp [S4a, hkR]
  rw [hS4a_fu, hS4a_k, List.append_nil, List.length_replicate] at hcpK
  let S4b := Function.update S4a .kRem (List.replicate fu true)
  have hpopK := eb_pop .kRem (fun r _ => r) ({ r5a with opt := none }) S4b
  have htail_fu : (List.replicate fu true).tail = List.replicate (fu - 1) true := by
    cases fu with | zero => omega | succ m' => simp [List.replicate_succ]
  have hS4b_k : S4b .kRem = List.replicate fu true := by simp [S4b]
  rw [hS4b_k, htail_fu] at hpopK
  let S4c := Function.update S4a .kRem (List.replicate (fu - 1) true)
  have hS4c_eq : Function.update S4b .kRem (List.replicate (fu - 1) true) = S4c := by simp [S4b, S4c]
  rw [hS4c_eq] at hpopK
  rcases bfsIterProg_spec ({ r5a with opt := none }) S4c n (fu - 1)
    (by simp [S4c, S4a, hn]) (by simp [S4c]) (by simp [S4c, S4a, initVis])
    (by simp [S4c, S4a, hvn]) (by simp [S4c, S4a, hiI]) (by simp [S4c, S4a, hiR])
    (by simp [S4c, S4a, hjI]) (by simp [S4c, S4a, hjR])
    (by simp [S4c, S4a, haddr]) (by simp [S4c, S4a, hs1]) (by simp [S4c, S4a, hs2])
    with ⟨r5b, hok5b, hbfsi⟩
  let prev := bfsIter n (S .mat) (fu - 1) (initVis n u)
  have hS4c_mat : S4c .mat = S .mat := by simp [S4c, S4a]
  have hS4c_vis : S4c .vis = initVis n u := by simp [S4c, S4a]
  let S4d := Function.update S .vis prev
  have hS4d_eq : Function.update (Function.update S4c .kRem []) .vis
      (bfsIter n (S4c .mat) (fu - 1) (S4c .vis)) = S4d := by
    rw [hS4c_mat, hS4c_vis]
    funext k; by_cases h1 : k = .vis
    · subst h1; simp [S4d, prev]
    · by_cases h2 : k = .kRem
      · subst h2; simp [S4d, hkR]
      · simp [S4c, S4a, S4d, h1, h2]
  rw [hS4d_eq] at hbfsi
  have hrb1 := readBitAt_spec (arr := .vis) (idx := .vStk) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    r5b S4d (by simp [S4d, hs1]) (by simp [S4d, hs2])
  have hS4d_vis : S4d .vis = prev := by simp [S4d]
  have hS4d_v : S4d .vStk = List.replicate v true := by simp [S4d, hvS]
  rw [hS4d_vis, hS4d_v, List.length_replicate] at hrb1
  let R5c := { r5b with flag := false, b1 := prev.getD v false, opt := none }
  have hld5a := eb_load (fun r => { r with ok := r.ok && !r.b1 }) R5c S4d
  let R5d := { R5c with ok := !prev.getD v false }
  have hR5d : ({ R5c with ok := R5c.ok && !R5c.b1 }) = R5d := by
    simp [R5c, R5d, hok5b, hok5a, hok]
  rw [hR5d] at hld5a
  have hprev_len : prev.length ≤ n := by
    dsimp only [prev]
    cases hfu1 : fu - 1 with
    | zero => simp [bfsIter, initVis]
    | succ m' =>
      have : ∀ (k' : ℕ) (vs : Bits), (bfsIter n (S .mat) (k' + 1) vs).length = n := by
        intro k'; induction k' with
        | zero => intro _; simp [bfsIter, bfsStep]
        | succ k' ih => intro vs; simp only [bfsIter]; exact ih _
      rw [this m' (initVis n u)]
  rcases bfsStepProg_spec R5d S4d n
    (by simp [S4d, hn]) (by rw [hS4d_vis]; exact hprev_len)
    (by simp [S4d, hvn]) (by simp [S4d, hiI]) (by simp [S4d, hiR])
    (by simp [S4d, hjI]) (by simp [S4d, hjR])
    (by simp [S4d, haddr]) (by simp [S4d, hs1]) (by simp [S4d, hs2]) with ⟨r5e, hok5e, hbfss⟩
  let curr := bfsStep n (S .mat) prev
  have hS4d_mat : S4d .mat = S .mat := by simp [S4d]
  let S4e := Function.update S .vis curr
  have hS4e_eq : Function.update S4d .vis (bfsStep n (S4d .mat) (S4d .vis)) = S4e := by
    rw [hS4d_mat, hS4d_vis]; simp [S4d, S4e, curr]
  rw [hS4e_eq] at hbfss
  have hrb2 := readBitAt_spec (arr := .vis) (idx := .vStk) (t1 := .s1) (t2 := .s2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    r5e S4e (by simp [S4e, hs1]) (by simp [S4e, hs2])
  have hS4e_vis : S4e .vis = curr := by simp [S4e]
  have hS4e_v : S4e .vStk = List.replicate v true := by simp [S4e, hvS]
  rw [hS4e_vis, hS4e_v, List.length_replicate] at hrb2
  let R5f := { r5e with flag := false, b1 := curr.getD v false, opt := none }
  have hld5b := eb_load (fun r => { r with ok := r.ok && r.b1 }) R5f S4e
  let R5g := { R5f with ok := checkDistEq n (S .mat) u v fu }
  have hR5g : ({ R5f with ok := R5f.ok && R5f.b1 }) = R5g := by
    have hfu_ne : fu ≠ 0 := Nat.ne_of_gt hfu0
    simp [R5f, R5g, hok5e, R5d, checkDistEq, hfu_ne, prev, curr]
  rw [hR5g] at hld5b
  have hclrV := clearStk_spec .vis R5g S4e
  have hcurr_len : (S4e .vis).length = n := by rw [hS4e_vis]; simp [curr, bfsStep]
  rw [hcurr_len] at hclrV
  have hS_back : Function.update S4e .vis [] = S := by
    funext k; by_cases h : k = .vis
    · subst h; simp [hvis]
    · simp [S4e, h]
  rw [hS_back] at hclrV
  have htot := eb_seq hiv (eb_seq hcpK (eb_seq hpopK (eb_seq hbfsi (eb_seq hrb1
    (eb_seq hld5a (eb_seq hbfss (eb_seq hrb2 (eb_seq hld5b hclrV))))))))
  refine ⟨{ R5g with opt := none }, rfl, eb_mono htot ?_⟩
  have hmul : (fu - 1) * (50 * (n + 1) ^ 4 + 33) ≤ n * (50 * (n + 1) ^ 4 + 33) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpow5 : n * (50 * (n + 1) ^ 4 + 33) ≤ 50 * (n + 1) ^ 5 + 33 * n := by
    have h1 : 50 * (n + 1) ^ 5 = 50 * n * (n + 1) ^ 4 + 50 * (n + 1) ^ 4 := by ring
    have h2 : n * (50 * (n + 1) ^ 4 + 33) = 50 * n * (n + 1) ^ 4 + 33 * n := by ring
    omega
  omega

private def writeMoveProg : MProg :=
  seqList [
    copyStk .fuStk .fvStk .s1,
    clearStk .fuStk,
    writeUnaryAt .uStk .fuStk,
    writeUnaryAt .vStk .fvStk,
    clearStk .fvStk,
    clearStk .uStk,
    clearStk .vStk
  ]

private lemma writeMoveProg_spec (r : Reg) (S : Stk → Bits) (n u v fu fv : ℕ) (F : List ℕ)
    (hu : u < n) (hv : v < n) (hfu_le : fu ≤ n) (hfv_le : fv ≤ n)
    (hFlen : F.length = n) (hFsum : F.sum = n)
    (hfrogs : S .frogs = F.flatMap unary)
    (huS : S .uStk = List.replicate u true) (hvS : S .vStk = List.replicate v true)
    (hfuS : S .fuStk = List.replicate fu true) (hfvS : S .fvStk = List.replicate fv true)
    (hs1 : S .s1 = []) (hs2 : S .s2 = []) (hs3 : S .s3 = []) :
    ∃ r', r'.ok = r.ok ∧
      ExecB writeMoveProg (r, S) (6 * (n * n) + 100 * n + 80)
        (r', Function.update (Function.update (Function.update (Function.update (Function.update S
          .frogs (((F.set u 0).set v (fu + fv)).flatMap unary))
          .fuStk []) .fvStk []) .uStk []) .vStk []) := by
  unfold writeMoveProg; simp only [seqList]
  have hadd := copyStk_spec (src := .fuStk) (dst := .fvStk) (tmp := .s1)
    (by decide) (by decide) (by decide) r S hs1
  rw [hfuS, hfvS, List.length_replicate, ← List.replicate_add] at hadd
  let S5a := Function.update S .fvStk (List.replicate (fu + fv) true)
  have hclrFu := clearStk_spec .fuStk ({ r with opt := none }) S5a
  have hS5a_fu : S5a .fuStk = List.replicate fu true := by simp [S5a, hfuS]
  rw [hS5a_fu, List.length_replicate] at hclrFu
  let S5b := Function.update S5a .fuStk []
  have hwu := writeUnaryAt_spec (idx := .uStk) (val := .fuStk)
    (by decide) (by decide) (by decide) ({ r with opt := none }) S5b F 0
    (by simp [S5b, S5a, hfrogs]) (by simp [S5b])
    (by simp [S5b, S5a, hs1]) (by simp [S5b, S5a, hs2]) (by simp [S5b, S5a, hs3])
    (by simp [S5b, S5a, huS, hFlen, hu])
  have hS5b_u : S5b .uStk = List.replicate u true := by simp [S5b, S5a, huS]
  rw [hS5b_u, List.length_replicate, hFlen, hFsum] at hwu
  let F1 := F.set u 0
  have hF1_len : F1.length = n := by simp [F1, hFlen]
  have hF1_sum : F1.sum ≤ n := by
    dsimp only [F1]; have := list_sum_set F u 0 (by omega : u < F.length); omega
  let S5c := Function.update S5b .frogs (F1.flatMap unary)
  have hwv := writeUnaryAt_spec (idx := .vStk) (val := .fvStk)
    (by decide) (by decide) (by decide) ({ r with flag := false, opt := none }) S5c F1 (fu + fv)
    (by simp [S5c]) (by simp [S5c, S5b, S5a])
    (by simp [S5c, S5b, S5a, hs1]) (by simp [S5c, S5b, S5a, hs2]) (by simp [S5c, S5b, S5a, hs3])
    (by simp [S5c, S5b, S5a, hvS, hF1_len, hv])
  have hS5c_v : S5c .vStk = List.replicate v true := by simp [S5c, S5b, S5a, hvS]
  rw [hS5c_v, List.length_replicate, hF1_len] at hwv
  let F2 := F1.set v (fu + fv)
  let S5d := Function.update S5c .frogs (F2.flatMap unary)
  have hclrFv := clearStk_spec .fvStk ({ r with flag := false, opt := none }) S5d
  have hS5d_fv : S5d .fvStk = List.replicate (fu + fv) true := by simp [S5d, S5c, S5b, S5a]
  rw [hS5d_fv, List.length_replicate] at hclrFv
  let S5e := Function.update S5d .fvStk []
  have hclrU := clearStk_spec .uStk ({ r with flag := false, opt := none }) S5e
  have hS5e_u : S5e .uStk = List.replicate u true := by simp [S5e, S5d, S5c, hS5b_u]
  rw [hS5e_u, List.length_replicate] at hclrU
  let S5f := Function.update S5e .uStk []
  have hclrV2 := clearStk_spec .vStk ({ r with flag := false, opt := none }) S5f
  have hS5f_v : S5f .vStk = List.replicate v true := by simp [S5f, S5e, S5d, hS5c_v]
  rw [hS5f_v, List.length_replicate] at hclrV2
  have hSfin : Function.update S5f .vStk [] =
      Function.update (Function.update (Function.update (Function.update (Function.update S
        .frogs (F2.flatMap unary)) .fuStk []) .fvStk []) .uStk []) .vStk [] := by
    funext k; by_cases h1 : k = .vStk
    · subst h1; simp
    · by_cases h2 : k = .uStk
      · subst h2; simp [S5f, h1]
      · by_cases h3 : k = .fvStk
        · subst h3; simp [S5f, S5e, h1, h2]
        · by_cases h4 : k = .fuStk
          · subst h4; simp [S5f, S5e, S5d, S5c, S5b, h1, h2, h3]
          · by_cases h5 : k = .frogs
            · subst h5; simp [S5f, S5e, S5d, h1, h2, h3, h4]
            · simp [S5f, S5e, S5d, S5c, S5b, S5a, h1, h2, h3, h4, h5]
  rw [hSfin] at hclrV2
  have htot := eb_seq hadd (eb_seq hclrFu (eb_seq hwu (eb_seq hwv (eb_seq hclrFv (eb_seq hclrU hclrV2)))))
  refine ⟨{ r with flag := false, opt := none }, rfl, eb_mono htot ?_⟩
  have hq1 : u * (3 * n + 10) ≤ n * (3 * n + 10) := Nat.mul_le_mul_right _ (Nat.le_of_lt hu)
  have hq2 : v * (3 * F1.sum + 10) ≤ n * (3 * n + 10) := Nat.mul_le_mul (Nat.le_of_lt hv) (by omega)
  have hq3 : n * (3 * n + 10) = 3 * (n * n) + 10 * n := by ring
  omega

-- Helper: simOneMoveProg (parses and simulates one move if ok = true)
private def simOneMoveProg : MProg :=
  whenOk (seqList [
    popUnaryTo .inp .uStk,
    .load (fun r => { r with ok := r.ok && r.flag }),
    whenOk (seqList [
      popUnaryTo .inp .vStk,
      .load (fun r => { r with ok := r.ok && r.flag })
    ]),
    whenOk (seqList [
      cmpLen .uStk .nStk .s1 .s2,
      .load (fun r => { r with ok := r.ok && r.b1 }),
      cmpLen .vStk .nStk .s1 .s2,
      .load (fun r => { r with ok := r.ok && r.b1 }),
      cmpLen .uStk .vStk .s1 .s2,
      .load (fun r => { r with ok := r.ok && !r.b2 })
    ]),
    whenOk (seqList [
      readUnaryAt .uStk .fuStk,
      readUnaryAt .vStk .fvStk,
      .peek .fuStk (fun r o => { r with ok := r.ok && o.isSome }),
      .peek .fvStk (fun r o => { r with ok := r.ok && o.isSome })
    ]),
    whenOk checkDistStepProg,
    whenOk writeMoveProg
  ])

private lemma simOneMoveProg_false (r : Reg) (S : Stk → Bits) (L : ℕ) (hok : r.ok = false) :
    ExecB simOneMoveProg (r, S) (110 * (L + 1) ^ 5 + 500 * (L + 1) ^ 2 + 300) (r, S) :=
  eb_mono (eb_whenOk_false hok) (by omega)

private lemma simOneMoveProg_spec (r : Reg) (n rv m L : ℕ) (mat b : Bits) (F : List ℕ)
    (hok : r.ok = true)
    (hnL : n ≤ L) (hrL : rv ≤ L) (hmatL : mat.length ≤ L) (hbL : b.length ≤ L) (hmL : m ≤ L)
    (hFlen : F.length = n) (hFsum : F.sum = n) :
    let S : Stk → Bits := fun k =>
      if k = .nStk then List.replicate n true
      else if k = .rStk then List.replicate rv true
      else if k = .mat then mat
      else if k = .frogs then F.flatMap unary
      else if k = .inp then b
      else if k = .mRem then List.replicate m true
      else []
    let B := 110 * (L + 1) ^ 5 + 500 * (L + 1) ^ 2 + 300
    (∀ u b1 v b2, parseUnary b = some (u, b1) → parseUnary b1 = some (v, b2) →
      u < n → v < n → u ≠ v → 0 < F.getD u 0 → 0 < F.getD v 0 →
      checkDistEq n mat u v (F.getD u 0) = true →
      ∃ r', r'.ok = true ∧
        ExecB simOneMoveProg (r, S) B
          (r', Function.update (Function.update S .inp b2) .frogs
            (((F.set u 0).set v (F.getD u 0 + F.getD v 0)).flatMap unary))) ∧
    ((¬ ∃ u b1 v b2, parseUnary b = some (u, b1) ∧ parseUnary b1 = some (v, b2) ∧
      u < n ∧ v < n ∧ u ≠ v ∧ 0 < F.getD u 0 ∧ 0 < F.getD v 0 ∧
      checkDistEq n mat u v (F.getD u 0) = true) →
      ∃ r' S', r'.ok = false ∧ S' .out = [] ∧ S' .mRem = S .mRem ∧
        (∀ k, (S' k).length ≤ 2 * L) ∧ ExecB simOneMoveProg (r, S) B (r', S')) := by
  intro S B
  have hF_flat_len : (F.flatMap unary).length = 2 * n := by
    rw [flatMap_unary_length, hFlen, hFsum]; omega
  have hS_inp_eq : S .inp = b := rfl
  have hL1_2 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) (L + 1)
  have hL2_5 : (L + 1) ^ 2 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL4_5 : (L + 1) ^ 4 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold simOneMoveProg; simp only [seqList]
  let pV := seqList [popUnaryTo .inp .vStk, .load (fun r => { r with ok := r.ok && r.flag })]
  let pBounds := seqList [
    cmpLen .uStk .nStk .s1 .s2, .load (fun r => { r with ok := r.ok && r.b1 }),
    cmpLen .vStk .nStk .s1 .s2, .load (fun r => { r with ok := r.ok && r.b1 }),
    cmpLen .uStk .vStk .s1 .s2, .load (fun r => { r with ok := r.ok && !r.b2 })]
  let pRead := seqList [
    readUnaryAt .uStk .fuStk, readUnaryAt .vStk .fvStk,
    .peek .fuStk (fun r o => { r with ok := r.ok && o.isSome }),
    .peek .fvStk (fun r o => { r with ok := r.ok && o.isSome })]
  cases hpu : parseUnary b with
  | none =>
    refine ⟨(fun _ _ _ _ h => by cases h), (fun _ => ?_)⟩
    have h1 := popUnaryTo_none (src := .inp) (dst := .uStk) (by decide) r S rfl (by rw [hS_inp_eq]; exact hpu)
    rw [hS_inp_eq] at h1
    let S1 := Function.update (Function.update S .inp []) .uStk (List.replicate b.length true)
    have hld1 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ r with flag := false, opt := none }) S1
    let R1 := { r with ok := false, flag := false, opt := none }
    have hR1 : ({ r with flag := false, opt := none, ok := r.ok && false }) = R1 := by simp [R1]
    rw [hR1] at hld1
    have htot := eb_whenOk_true hok (eb_seq h1 (eb_seq hld1
      (eb_seq (eb_whenOk_false (p := pV) rfl)
        (eb_seq (eb_whenOk_false (p := pBounds) rfl)
          (eb_seq (eb_whenOk_false (p := pRead) rfl)
            (eb_seq (eb_whenOk_false (p := checkDistStepProg) rfl)
              (eb_whenOk_false (p := writeMoveProg) rfl)))))))
    refine ⟨R1, S1, rfl, by simp [S1, S], by simp [S1, S], fun k => ?_, eb_mono htot ?_⟩
    · cases k <;> simp [S1, S, hF_flat_len] <;> omega
    · dsimp only [B]; omega
  | some p1 =>
    rcases p1 with ⟨u, b1⟩
    have hb_eq : b = unary u ++ b1 := parseUnary_eq_some hpu
    have hu_b : u + b1.length ≤ b.length := by
      have := congrArg List.length hb_eq; simp [unary] at this; omega
    have h1 := popUnaryTo_some (src := .inp) (dst := .uStk) (by decide) r S rfl (by rw [hS_inp_eq]; exact hpu)
    rw [hS_inp_eq] at h1
    let S1 := Function.update (Function.update S .inp b1) .uStk (List.replicate u true)
    have hld1 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ r with flag := true, opt := none }) S1
    let R1 := { r with ok := true, flag := true, opt := none }
    have hR1 : ({ r with flag := true, opt := none, ok := r.ok && true }) = R1 := by simp [R1, hok]
    rw [hR1] at hld1
    have hS1_inp : S1 .inp = b1 := by simp [S1]
    cases hpv : parseUnary b1 with
    | none =>
      refine ⟨(fun _ _ _ _ h1' h2' => by cases h1'; rw [hpv] at h2'; cases h2'), (fun _ => ?_)⟩
      have h2 := popUnaryTo_none (src := .inp) (dst := .vStk) (by decide) R1 S1
        (by simp [S1, S]) (by rw [hS1_inp]; exact hpv)
      rw [hS1_inp] at h2
      let S2 := Function.update (Function.update S1 .inp []) .vStk (List.replicate b1.length true)
      have hld2 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ R1 with flag := false, opt := none }) S2
      let R2 := { R1 with ok := false, flag := false, opt := none }
      have hR2 : ({ R1 with flag := false, opt := none, ok := R1.ok && false }) = R2 := by simp [R2]
      rw [hR2] at hld2
      have hw1 := eb_whenOk_true (r := R1) rfl (eb_seq h2 hld2)
      have htot := eb_whenOk_true hok (eb_seq h1 (eb_seq hld1 (eb_seq hw1
        (eb_seq (eb_whenOk_false (p := pBounds) rfl)
          (eb_seq (eb_whenOk_false (p := pRead) rfl)
            (eb_seq (eb_whenOk_false (p := checkDistStepProg) rfl)
              (eb_whenOk_false (p := writeMoveProg) rfl)))))))
      refine ⟨R2, S2, rfl, by simp [S2, S1, S], by simp [S2, S1, S], fun k => ?_, eb_mono htot ?_⟩
      · cases k <;> simp [S2, S1, S, hF_flat_len] <;> omega
      · dsimp only [B]; omega
    | some p2 =>
      rcases p2 with ⟨v, b2⟩
      have hb1_eq : b1 = unary v ++ b2 := parseUnary_eq_some hpv
      have hv_b1 : v + b2.length ≤ b1.length := by
        have := congrArg List.length hb1_eq; simp [unary] at this; omega
      have h2 := popUnaryTo_some (src := .inp) (dst := .vStk) (by decide) R1 S1
        (by simp [S1, S]) (by rw [hS1_inp]; exact hpv)
      rw [hS1_inp] at h2
      let S2 := Function.update (Function.update S1 .inp b2) .vStk (List.replicate v true)
      have hld2 := eb_load (fun r => { r with ok := r.ok && r.flag }) ({ R1 with flag := true, opt := none }) S2
      let R2 := { R1 with ok := true, flag := true, opt := none }
      have hR2 : ({ R1 with flag := true, opt := none, ok := R1.ok && true }) = R2 := by simp [R2, R1]
      rw [hR2] at hld2
      have hw1 := eb_whenOk_true (r := R1) rfl (eb_seq h2 hld2)
      -- Bounds check: u < n, v < n, u ≠ v
      have hc1 := cmpLen_spec (a := .uStk) (b := .nStk) (t1 := .s1) (t2 := .s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        R2 S2 (by simp [S2, S1, S]) (by simp [S2, S1, S])
      have hS2_u : S2 .uStk = List.replicate u true := by simp [S2, S1]
      have hS2_v : S2 .vStk = List.replicate v true := by simp [S2]
      have hS2_n : S2 .nStk = List.replicate n true := by simp [S2, S1, S]
      rw [hS2_u, hS2_n, List.length_replicate, List.length_replicate] at hc1
      let R3a := { R2 with b1 := decide (u < n), b2 := decide (u = n), opt := none }
      have hld3a := eb_load (fun r => { r with ok := r.ok && r.b1 }) R3a S2
      let R3b := { R3a with ok := decide (u < n) }
      have hR3b : ({ R3a with ok := R3a.ok && R3a.b1 }) = R3b := by simp [R3a, R3b, R2]
      rw [hR3b] at hld3a
      have hc2 := cmpLen_spec (a := .vStk) (b := .nStk) (t1 := .s1) (t2 := .s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        R3b S2 (by simp [S2, S1, S]) (by simp [S2, S1, S])
      rw [hS2_v, hS2_n, List.length_replicate, List.length_replicate] at hc2
      let R3c := { R3b with b1 := decide (v < n), b2 := decide (v = n), opt := none }
      have hld3b := eb_load (fun r => { r with ok := r.ok && r.b1 }) R3c S2
      let R3d := { R3c with ok := decide (u < n) && decide (v < n) }
      have hR3d : ({ R3c with ok := R3c.ok && R3c.b1 }) = R3d := by simp [R3c, R3d, R3b]
      rw [hR3d] at hld3b
      have hc3 := cmpLen_spec (a := .uStk) (b := .vStk) (t1 := .s1) (t2 := .s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        R3d S2 (by simp [S2, S1, S]) (by simp [S2, S1, S])
      rw [hS2_u, hS2_v, List.length_replicate, List.length_replicate] at hc3
      let R3e := { R3d with b1 := decide (u < v), b2 := decide (u = v), opt := none }
      have hld3c := eb_load (fun r => { r with ok := r.ok && !r.b2 }) R3e S2
      let R3 := { R3e with ok := decide (u < n) && decide (v < n) && !decide (u = v) }
      have hR3 : ({ R3e with ok := R3e.ok && !R3e.b2 }) = R3 := by simp [R3e, R3, R3d]
      rw [hR3] at hld3c
      have hw2 := eb_whenOk_true (r := R2) rfl
        (eb_seq hc1 (eb_seq hld3a (eb_seq hc2 (eb_seq hld3b (eb_seq hc3 hld3c)))))
      have hmin1 : min u n ≤ L := le_trans (min_le_right _ _) hnL
      have hmin2 : min v n ≤ L := le_trans (min_le_right _ _) hnL
      have hmin3 : min u v ≤ L := le_trans (min_le_left _ _) (by omega)
      by_cases hbounds : u < n ∧ v < n ∧ u ≠ v
      · rcases hbounds with ⟨hu, hv, huv⟩
        have hok3 : R3.ok = true := by simp [R3, hu, hv, huv]
        let fu := F.getD u 0
        let fv := F.getD v 0
        have hfu_le : fu ≤ n := by
          have hmem : fu ∈ F := by
            have huF : u < F.length := by omega
            rw [show fu = F[u] from List.getD_eq_getElem _ _ huF]
            exact List.getElem_mem huF
          rw [← hFsum]; exact List.le_sum_of_mem hmem
        have hfv_le : fv ≤ n := by
          have hmem : fv ∈ F := by
            have hvF : v < F.length := by omega
            rw [show fv = F[v] from List.getD_eq_getElem _ _ hvF]
            exact List.getElem_mem hvF
          rw [← hFsum]; exact List.le_sum_of_mem hmem
        have hr1 := readUnaryAt_spec (idx := .uStk) (dst := .fuStk)
          (by decide) (by decide) (by decide) R3 S2 F
          (by simp [S2, S1, S]) (by simp [S2, S1, S]) (by simp [S2, S1, S]) (by simp [S2, S1, S])
          (by rw [hS2_u, List.length_replicate, hFlen]; exact hu)
        rw [hS2_u, List.length_replicate, hFlen, hFsum] at hr1
        let S3a := Function.update S2 .fuStk (List.replicate fu true)
        have hr2 := readUnaryAt_spec (idx := .vStk) (dst := .fvStk)
          (by decide) (by decide) (by decide) ({ R3 with flag := false, opt := none }) S3a F
          (by simp [S3a, S2, S1, S]) (by simp [S3a, S2, S1, S]) (by simp [S3a, S2, S1, S])
          (by simp [S3a, S2, S1, S]) (by simp [S3a, hS2_v, hFlen, hv])
        have hS3a_v : S3a .vStk = List.replicate v true := by simp [S3a, hS2_v]
        rw [hS3a_v, List.length_replicate, hFlen, hFsum] at hr2
        let S3 := Function.update S3a .fvStk (List.replicate fv true)
        have hpk1 := eb_peek .fuStk (fun r o => { r with ok := r.ok && o.isSome })
          ({ R3 with flag := false, opt := none }) S3
        have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
          intro m; cases m <;> rfl
        have hS3_fu : S3 .fuStk = List.replicate fu true := by simp [S3, S3a]
        have hS3_fv : S3 .fvStk = List.replicate fv true := by simp [S3]
        rw [hS3_fu, hisSome] at hpk1
        let R4a := { R3 with ok := decide (0 < fu), flag := false, opt := none }
        have hR4a : ({ R3 with flag := false, opt := none, ok := R3.ok && decide (0 < fu) }) = R4a := by
          simp [R4a, hok3]
        rw [hR4a] at hpk1
        have hpk2 := eb_peek .fvStk (fun r o => { r with ok := r.ok && o.isSome }) R4a S3
        rw [hS3_fv, hisSome] at hpk2
        let R4 := { R4a with ok := decide (0 < fu) && decide (0 < fv) }
        have hR4 : ({ R4a with ok := R4a.ok && decide (0 < fv) }) = R4 := by simp [R4, R4a]
        rw [hR4] at hpk2
        have hw3 := eb_whenOk_true hok3 (eb_seq hr1 (eb_seq hr2 (eb_seq hpk1 hpk2)))
        have hq_u : u * (3 * n + 10) ≤ 3 * (L + 1) ^ 2 + 10 * L := by
          have h1' : u * (3 * n + 10) ≤ L * (3 * L + 10) := Nat.mul_le_mul (by omega) (by omega)
          have h2' : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
          have h3' : L * (3 * L + 10) = 3 * L ^ 2 + 10 * L := by ring
          omega
        have hq_v : v * (3 * n + 10) ≤ 3 * (L + 1) ^ 2 + 10 * L := by
          have h1' : v * (3 * n + 10) ≤ L * (3 * L + 10) := Nat.mul_le_mul (by omega) (by omega)
          have h2' : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
          have h3' : L * (3 * L + 10) = 3 * L ^ 2 + 10 * L := by ring
          omega
        by_cases hpos : 0 < fu ∧ 0 < fv
        · rcases hpos with ⟨hfu0, hfv0⟩
          have hok4 : R4.ok = true := by simp [R4, hfu0, hfv0]
          rcases checkDistStepProg_spec R4 S3 n u v fu hok4 hfu0 hfu_le hv
            (by simp [S3, S3a, hS2_n]) (by simp [S3, S3a, hS2_u]) (by simp [S3, S3a, hS2_v]) hS3_fu
            (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S])
            (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S])
            (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S])
            (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S])
            with ⟨r5, hok5_eq, hdist_eb⟩
          have hS3_mat : S3 .mat = mat := by simp [S3, S3a, S2, S1, S]
          rw [hS3_mat] at hok5_eq
          have hw4 := eb_whenOk_true hok4 hdist_eb
          have hpow5n : (n + 1) ^ 5 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          have hpow4n : (n + 1) ^ 4 ≤ (L + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (by omega) 4) hL4_5
          have hpow2n : (n + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          by_cases hdist : checkDistEq n mat u v fu = true
          · have hok5 : r5.ok = true := by rw [hok5_eq, hdist]
            rcases writeMoveProg_spec r5 S3 n u v fu fv F hu hv hfu_le hfv_le hFlen hFsum
              (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, hS2_u]) (by simp [S3, S3a, hS2_v])
              hS3_fu hS3_fv (by simp [S3, S3a, S2, S1, S]) (by simp [S3, S3a, S2, S1, S])
              (by simp [S3, S3a, S2, S1, S]) with ⟨r6, hok6, hwr⟩
            have hSfin :
                Function.update (Function.update (Function.update (Function.update (Function.update S3
                  .frogs (((F.set u 0).set v (fu + fv)).flatMap unary))
                  .fuStk []) .fvStk []) .uStk []) .vStk [] =
                Function.update (Function.update S .inp b2) .frogs
                  (((F.set u 0).set v (fu + fv)).flatMap unary) := by
              funext k; cases k <;> simp [S3, S3a, S2, S1, S]
            rw [hSfin] at hwr
            have hw5 := eb_whenOk_true hok5 hwr
            have htot := eb_whenOk_true hok
              (eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 (eb_seq hw3 (eb_seq hw4 hw5))))))
            have hnn_le : n * n ≤ (L + 1) ^ 2 := by
              have : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
              have : n * n ≤ L * L := Nat.mul_le_mul hnL hnL
              omega
            refine ⟨(fun u' b1' v' b2' h1' h2' _ _ _ _ _ _ => ?_),
              (fun hneg => absurd ⟨u, b1, v, b2, rfl, hpv, hu, hv, huv, hfu0, hfv0, hdist⟩ hneg)⟩
            cases h1'; rw [hpv] at h2'; cases h2'
            exact ⟨r6, by rw [hok6, hok5], eb_mono htot (by dsimp only [B]; omega)⟩
          · have hdistf : checkDistEq n mat u v fu = false := Bool.eq_false_iff.mpr hdist
            have hok5 : r5.ok = false := by rw [hok5_eq, hdistf]
            have hw5 := eb_whenOk_false (p := writeMoveProg) hok5 (S := S3)
            have htot := eb_whenOk_true hok
              (eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 (eb_seq hw3 (eb_seq hw4 hw5))))))
            refine ⟨(fun u' b1' v' b2' h1' h2' _ _ _ _ _ hd' => ?_), (fun _ => ?_)⟩
            · cases h1'; rw [hpv] at h2'; cases h2'; exact absurd hd' hdist
            · refine ⟨r5, S3, hok5, by simp [S3, S3a, S2, S1, S], by simp [S3, S3a, S2, S1, S],
                fun k => ?_, eb_mono htot (by dsimp only [B]; omega)⟩
              cases k <;> simp [S3, S3a, S2, S1, S, hF_flat_len] <;> omega
        · have hok4 : R4.ok = false := by
            by_cases h1' : 0 < fu <;> by_cases h2' : 0 < fv <;> simp [R4, h1', h2'] at hpos ⊢
          have htot := eb_whenOk_true hok
            (eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2 (eb_seq hw3
              (eb_seq (eb_whenOk_false (p := checkDistStepProg) hok4)
                (eb_whenOk_false (p := writeMoveProg) hok4)))))))
          refine ⟨(fun u' b1' v' b2' h1' h2' _ _ _ hfu' hfv' _ => ?_), (fun _ => ?_)⟩
          · cases h1'; rw [hpv] at h2'; cases h2'; exact absurd ⟨hfu', hfv'⟩ hpos
          · refine ⟨R4, S3, hok4, by simp [S3, S3a, S2, S1, S], by simp [S3, S3a, S2, S1, S],
              fun k => ?_, eb_mono htot (by dsimp only [B]; omega)⟩
            cases k <;> simp [S3, S3a, S2, S1, S, hF_flat_len] <;> omega
      · have hok3 : R3.ok = false := by
          by_cases h1' : u < n <;> by_cases h2' : v < n <;> by_cases h3' : u = v <;>
            simp [R3, h1', h2', h3'] at hbounds ⊢
        have htot := eb_whenOk_true hok
          (eb_seq h1 (eb_seq hld1 (eb_seq hw1 (eb_seq hw2
            (eb_seq (eb_whenOk_false (p := pRead) hok3)
              (eb_seq (eb_whenOk_false (p := checkDistStepProg) hok3)
                (eb_whenOk_false (p := writeMoveProg) hok3)))))))
        refine ⟨(fun u' b1' v' b2' h1' h2' hu' hv' huv' _ _ _ => ?_), (fun _ => ?_)⟩
        · cases h1'; rw [hpv] at h2'; cases h2'; exact absurd ⟨hu', hv', huv'⟩ hbounds
        · refine ⟨R3, S2, hok3, by simp [S2, S1, S], by simp [S2, S1, S],
            fun k => ?_, eb_mono htot (by dsimp only [B]; omega)⟩
          cases k <;> simp [S2, S1, S, hF_flat_len] <;> omega

-- Helper: checkGoalProg (checks inp = [] and checkGoal n r F)
private def checkGoalProg : MProg :=
  whenOk (seqList [
    .peek .inp (fun r o => { r with ok := r.ok && o.isNone }),
    whenOk (
      forRange .iIdx .iRem
        (seqList [
          readUnaryAt .iIdx .fuStk,
          cmpLen .iIdx .rStk .s1 .s2,
          .ite (fun r => r.b2) (cmpLen .fuStk .nStk .s1 .s2) (cmpLen .fuStk .fvStk .s1 .s2),
          .load (fun r => { r with ok := r.ok && r.b2 }),
          clearStk .fuStk
        ])
    )
  ])

private lemma checkGoalProg_spec (r : Reg) (n rv : ℕ) (mat b : Bits) (F : List ℕ)
    (hok : r.ok = true) (hFlen : F.length = n) (hFsum : F.sum = n) :
    let S : Stk → Bits := fun k =>
      if k = .nStk then List.replicate n true
      else if k = .rStk then List.replicate rv true
      else if k = .mat then mat
      else if k = .frogs then F.flatMap unary
      else if k = .inp then b
      else []
    ∃ r', r'.ok = (b.isEmpty && checkGoal n rv F) ∧
      ExecB checkGoalProg (r, S) (100 * (n + 1) ^ 3 + 50) (r', S) := by
  intro S
  unfold checkGoalProg; simp only [seqList]
  have hpk := eb_peek .inp (fun r o => { r with ok := r.ok && o.isNone }) r S
  have hS_inp : S .inp = b := rfl
  rw [hS_inp] at hpk
  let R1 := { r with ok := b.head?.isNone }
  have hR1 : ({ r with ok := r.ok && b.head?.isNone }) = R1 := by simp [R1, hok]
  rw [hR1] at hpk
  cases hb : b with
  | nil =>
    have hok1 : R1.ok = true := by simp [R1, hb]
    let P : ℕ → Bool := fun i => decide (F.getD i 0 = if i = rv then n else 0)
    let stepB : ℕ := 3 * (n * n) + 48 * n + 35
    rcases forRange_ok (idx := .iIdx) (rem := .iRem)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      R1 S n stepB P rfl rfl rfl rfl (fun i hi rcur => by
        let Si := Function.update (Function.update S .iIdx (List.replicate i true))
          .iRem (List.replicate (n - i) true)
        let fi := F.getD i 0
        have hfi_le : fi ≤ n := by
          have hmem : fi ∈ F := by
            have hiF : i < F.length := by omega
            rw [show fi = F[i] from List.getD_eq_getElem _ _ hiF]
            exact List.getElem_mem hiF
          rw [← hFsum]; exact List.le_sum_of_mem hmem
        have hru := readUnaryAt_spec (idx := .iIdx) (dst := .fuStk)
          (by decide) (by decide) (by decide) rcur Si F
          (by simp [Si, S]) (by simp [Si, S]) (by simp [Si, S]) (by simp [Si, S])
          (by simp [Si, hFlen, hi])
        have hSi_i : Si .iIdx = List.replicate i true := by simp [Si]
        rw [hSi_i, List.length_replicate, hFlen, hFsum] at hru
        let S1 := Function.update Si .fuStk (List.replicate fi true)
        have hcmpR := cmpLen_spec (a := .iIdx) (b := .rStk) (t1 := .s1) (t2 := .s2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ({ rcur with flag := false, opt := none }) S1 (by simp [S1, Si, S]) (by simp [S1, Si, S])
        have hS1_i : S1 .iIdx = List.replicate i true := by simp [S1, hSi_i]
        have hS1_r : S1 .rStk = List.replicate rv true := by simp [S1, Si, S]
        rw [hS1_i, hS1_r, List.length_replicate, List.length_replicate] at hcmpR
        let R2 := { rcur with flag := false, b1 := decide (i < rv), b2 := decide (i = rv), opt := none }
        have hite : ∃ R3 : Reg, R3.ok = rcur.ok ∧ R3.b2 = P i ∧
            ExecB (.ite (fun r => r.b2) (cmpLen .fuStk .nStk .s1 .s2) (cmpLen .fuStk .fvStk .s1 .s2))
              (R2, S1) (13 * n + 10) (R3, S1) := by
          by_cases hir : i = rv
          · have hcmpN := cmpLen_spec (a := .fuStk) (b := .nStk) (t1 := .s1) (t2 := .s2)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              R2 S1 (by simp [S1, Si, S]) (by simp [S1, Si, S])
            have hS1_fu : S1 .fuStk = List.replicate fi true := by simp [S1]
            have hS1_n : S1 .nStk = List.replicate n true := by simp [S1, Si, S]
            rw [hS1_fu, hS1_n, List.length_replicate, List.length_replicate] at hcmpN
            refine ⟨{ R2 with b1 := decide (fi < n), b2 := decide (fi = n), opt := none },
              rfl, by simp [P, hir, fi],
              eb_mono (eb_ite_true (by simp [R2, hir]) hcmpN) ?_⟩
            have : min fi n ≤ n := min_le_right _ _
            omega
          · have hcmp0 := cmpLen_spec (a := .fuStk) (b := .fvStk) (t1 := .s1) (t2 := .s2)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              R2 S1 (by simp [S1, Si, S]) (by simp [S1, Si, S])
            have hS1_fu : S1 .fuStk = List.replicate fi true := by simp [S1]
            have hS1_fv : S1 .fvStk = [] := by simp [S1, Si, S]
            rw [hS1_fu, hS1_fv, List.length_replicate, List.length_nil] at hcmp0
            refine ⟨{ R2 with b1 := decide (fi < 0), b2 := decide (fi = 0), opt := none },
              rfl, by simp [P, hir, fi],
              eb_mono (eb_ite_false (by simp [R2, hir]) hcmp0) ?_⟩
            omega
        rcases hite with ⟨R3, hok3, hb2_3, hite_eb⟩
        have hld := eb_load (fun r => { r with ok := r.ok && r.b2 }) R3 S1
        have hclr := clearStk_spec .fuStk ({ R3 with ok := R3.ok && R3.b2 }) S1
        have hS1_fu : S1 .fuStk = List.replicate fi true := by simp [S1]
        rw [hS1_fu, List.length_replicate] at hclr
        have hSback : Function.update S1 .fuStk [] = Si := by
          funext k; by_cases h : k = .fuStk
          · subst h; simp [Si, S]
          · simp [S1, h]
        rw [hSback] at hclr
        refine ⟨{ R3 with ok := R3.ok && R3.b2, opt := none }, by simp [hok3, hb2_3],
          eb_mono (eb_seq hru (eb_seq hcmpR (eb_seq hite_eb (eb_seq hld hclr)))) ?_⟩
        have h1 : i * (3 * n + 10) ≤ n * (3 * n + 10) := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
        have h2 : n * (3 * n + 10) = 3 * (n * n) + 10 * n := by ring
        have h3 : min i rv ≤ n := le_trans (min_le_left _ _) (Nat.le_of_lt hi)
        dsimp only [stepB]; omega) with ⟨r_fin, hok_fin, hfor⟩
    have htot := eb_whenOk_true hok (eb_seq hpk (eb_whenOk_true hok1 hfor))
    refine ⟨r_fin, by simp [hok_fin, hok1, checkGoal, hFlen, P], eb_mono htot ?_⟩
    have h1 : 100 * (n + 1) ^ 3 + 50 = 100 * n ^ 3 + 300 * n ^ 2 + 300 * n + 150 := by ring
    have h2 : n * (stepB + 4) + 9 * n + 8 = 3 * n ^ 3 + 48 * n ^ 2 + 48 * n + 8 := by
      dsimp only [stepB]; ring
    omega
  | cons hd tl =>
    have hok1 : R1.ok = false := by simp [R1, hb]
    have htot := eb_whenOk_true hok (eb_seq hpk (eb_whenOk_false
      (p := forRange .iIdx .iRem
        (seqList [
          readUnaryAt .iIdx .fuStk,
          cmpLen .iIdx .rStk .s1 .s2,
          .ite (fun r => r.b2) (cmpLen .fuStk .nStk .s1 .s2) (cmpLen .fuStk .fvStk .s1 .s2),
          .load (fun r => { r with ok := r.ok && r.b2 }),
          clearStk .fuStk
        ])) hok1))
    exact ⟨R1, by simp [R1, hb], eb_mono htot (by omega)⟩

-- Helper lemma for the move simulation loop (pulled out for fast typechecking)
private def moveLoopBody : MProg :=
  seqList [
    .pop .mRem (fun r _ => r),
    simOneMoveProg,
    .peek .mRem (fun r o => { r with flag := o.isSome })
  ]

private def mkMoveS (n rv : ℕ) (mat : Bits) (m : ℕ) (F : List ℕ) (b : Bits) : Stk → Bits := fun k =>
  if k = .nStk then List.replicate n true
  else if k = .rStk then List.replicate rv true
  else if k = .mat then mat
  else if k = .frogs then F.flatMap unary
  else if k = .inp then b
  else if k = .mRem then List.replicate m true
  else []

private lemma moveLoop_spec (n rv L : ℕ) (mat : Bits)
    (hnL : n ≤ L) (hrL : rv ≤ L) (hmatL : mat.length ≤ L) :
    let loopB := 110 * (L + 1) ^ 5 + 500 * (L + 1) ^ 2 + 300
    ∀ (m : ℕ) (rc : Reg) (Sc : Stk → Bits), m ≤ n - 1 →
      rc.flag = decide (0 < m) →
      Sc .mRem = List.replicate m true →
      ((rc.ok = false ∧ Sc .out = [] ∧ ∀ k, (Sc k).length ≤ 2 * L) →
        ∃ r' S', r'.ok = false ∧ S' .out = [] ∧ (∀ k, (S' k).length ≤ 2 * L) ∧
          ExecB (.while (fun r => r.flag) moveLoopBody) (rc, Sc) (m * (loopB + 3) + 1) (r', S')) ∧
      (∀ F b, rc.ok = true → Sc = mkMoveS n rv mat m F b → F.length = n → F.sum = n → b.length ≤ L →
        (∀ Ff, parseAndSim n mat m F b = some Ff →
          ∃ r', r'.ok = true ∧ Ff.length = n ∧ Ff.sum = n ∧
            ExecB (.while (fun r => r.flag) moveLoopBody) (rc, Sc) (m * (loopB + 3) + 1)
              (r', mkMoveS n rv mat 0 Ff [])) ∧
        (parseAndSim n mat m F b = none →
          (∃ r' S', r'.ok = false ∧ S' .out = [] ∧ (∀ k, (S' k).length ≤ 2 * L) ∧
            ExecB (.while (fun r => r.flag) moveLoopBody) (rc, Sc) (m * (loopB + 3) + 1) (r', S')) ∨
          (∃ r' Ff b', r'.ok = true ∧ b' ≠ [] ∧ b'.length ≤ L ∧ Ff.length = n ∧ Ff.sum = n ∧
            ExecB (.while (fun r => r.flag) moveLoopBody) (rc, Sc) (m * (loopB + 3) + 1)
              (r', mkMoveS n rv mat 0 Ff b')))) := by
  intro loopB m
  have hisSome : ∀ k : ℕ, (List.replicate k true).head?.isSome = decide (0 < k) := by
    intro k; cases k <;> rfl
  induction m with
  | zero =>
    intro rc Sc _ hfl _
    have hw0 : ExecB (.while (fun r => r.flag) moveLoopBody) (rc, Sc) (0 * (loopB + 3) + 1) (rc, Sc) :=
      ⟨1, by simp, Exec.while_false (by simpa using hfl)⟩
    refine ⟨fun ⟨hokf, hout, hbd⟩ => ⟨rc, Sc, hokf, hout, hbd, hw0⟩,
      fun F b hokt hSc hFlen hFsum hbL => ?_⟩
    subst hSc
    cases b with
    | nil =>
      refine ⟨fun Ff h => by simp [parseAndSim] at h; subst h; exact ⟨rc, hokt, hFlen, hFsum, hw0⟩,
        fun h => by simp [parseAndSim] at h⟩
    | cons hd tl =>
      refine ⟨fun Ff h => by simp [parseAndSim] at h,
        fun _ => Or.inr ⟨rc, F, hd :: tl, hokt, List.cons_ne_nil _ _, hbL, hFlen, hFsum, hw0⟩⟩
  | succ m ih =>
    intro rc Sc hm hfl hmR
    have hfl_t : rc.flag = true := by simpa using hfl
    have hpop := eb_pop .mRem (fun r _ => r) rc Sc
    rw [hmR, List.replicate_succ, List.tail_cons] at hpop
    let Spop := Function.update Sc .mRem (List.replicate m true)
    refine ⟨fun ⟨hokf, hout, hbd⟩ => ?_, fun F b hokt hSc hFlen hFsum hbL => ?_⟩
    · have hsim := simOneMoveProg_false rc Spop L hokf
      have hpk := eb_peek .mRem (fun r o => { r with flag := o.isSome }) rc Spop
      have hSpop_m : Spop .mRem = List.replicate m true := by simp [Spop]
      rw [hSpop_m, hisSome] at hpk
      have hbody : ExecB moveLoopBody (rc, Sc) (1 + (loopB + 1)) ({ rc with flag := decide (0 < m) }, Spop) :=
        eb_seq hpop (eb_seq hsim hpk)
      have hSpop_bd : ∀ k, (Spop k).length ≤ 2 * L := by
        intro k; by_cases h : k = .mRem
        · subst h; simp [Spop]; omega
        · simp [Spop, h, hbd k]
      rcases (ih ({ rc with flag := decide (0 < m) }) Spop (by omega) rfl hSpop_m).1
        ⟨hokf, by simp [Spop, hout], hSpop_bd⟩ with ⟨r', S', hok', hout', hbd', hrest⟩
      refine ⟨r', S', hok', hout', hbd', ?_⟩
      rcases hbody with ⟨t1, ht1, e1⟩; rcases hrest with ⟨t2, ht2, e2⟩
      refine ⟨1 + t1 + t2, ?_, Exec.while_true hfl_t e1 e2⟩
      have : (m + 1) * (loopB + 3) + 1 = 1 + (1 + (loopB + 1)) + (m * (loopB + 3) + 1) := by ring
      omega
    · subst hSc
      have hpop' : ExecB (.pop .mRem (fun r _ => r)) (rc, mkMoveS n rv mat (m + 1) F b) 1
          (rc, mkMoveS n rv mat m F b) := by
        have hEq : Function.update (mkMoveS n rv mat (m + 1) F b) .mRem (List.replicate m true) =
            mkMoveS n rv mat m F b := by
          funext k; cases k <;> simp [mkMoveS]
        rwa [hEq] at hpop
      have hspec := simOneMoveProg_spec rc n rv m L mat b F hokt hnL hrL hmatL hbL (by omega) hFlen hFsum
      by_cases hgood : ∃ u b1 v b2, parseUnary b = some (u, b1) ∧ parseUnary b1 = some (v, b2) ∧
          u < n ∧ v < n ∧ u ≠ v ∧ 0 < F.getD u 0 ∧ 0 < F.getD v 0 ∧
          checkDistEq n mat u v (F.getD u 0) = true
      · rcases hgood with ⟨u, b1, v, b2, h1', h2', hu, hv, huv, hfu0, hfv0, hdist⟩
        rcases hspec.1 u b1 v b2 h1' h2' hu hv huv hfu0 hfv0 hdist with ⟨r_mid, hok_mid, hsim⟩
        let F2 := (F.set u 0).set v (F.getD u 0 + F.getD v 0)
        have hF2 : F2.length = n ∧ F2.sum = n := frogs_move_sum hFlen hFsum hu hv huv
        have hSmid_eq : Function.update (Function.update (mkMoveS n rv mat m F b) .inp b2)
            .frogs (F2.flatMap unary) = mkMoveS n rv mat m F2 b2 := by
          funext k; cases k <;> simp [mkMoveS]
        change ExecB simOneMoveProg (rc, mkMoveS n rv mat m F b) loopB
          (r_mid, Function.update (Function.update (mkMoveS n rv mat m F b) .inp b2) .frogs (F2.flatMap unary))
          at hsim
        rw [hSmid_eq] at hsim
        have hpk := eb_peek .mRem (fun r o => { r with flag := o.isSome }) r_mid (mkMoveS n rv mat m F2 b2)
        have hm_mid : mkMoveS n rv mat m F2 b2 .mRem = List.replicate m true := rfl
        rw [hm_mid, hisSome] at hpk
        have hbody : ExecB moveLoopBody (rc, mkMoveS n rv mat (m + 1) F b) (1 + (loopB + 1))
            ({ r_mid with flag := decide (0 < m) }, mkMoveS n rv mat m F2 b2) :=
          eb_seq hpop' (eb_seq hsim hpk)
        have hb2L : b2.length ≤ L := by
          have h1len := congrArg List.length (parseUnary_eq_some h1')
          have h2len := congrArg List.length (parseUnary_eq_some h2')
          simp [unary] at h1len h2len; omega
        have hstep_pas : parseAndSim n mat (m + 1) F b = parseAndSim n mat m F2 b2 := by
          dsimp only [parseAndSim]
          rw [h1']
          dsimp only
          rw [h2']
          dsimp only
          rw [if_pos ⟨hu, hv⟩, if_pos ⟨huv, hfu0, hfv0, hdist⟩]
        have hih := (ih ({ r_mid with flag := decide (0 < m) }) (mkMoveS n rv mat m F2 b2) (by omega) rfl rfl).2
          F2 b2 hok_mid rfl hF2.1 hF2.2 hb2L
        rw [hstep_pas]
        refine ⟨fun Ff h => ?_, fun h => ?_⟩
        · rcases hih.1 Ff h with ⟨r', hok', hlen', hsum', hrest⟩
          refine ⟨r', hok', hlen', hsum', ?_⟩
          rcases hbody with ⟨t1, ht1, e1⟩; rcases hrest with ⟨t2, ht2, e2⟩
          refine ⟨1 + t1 + t2, ?_, Exec.while_true hfl_t e1 e2⟩
          have : (m + 1) * (loopB + 3) + 1 = 1 + (1 + (loopB + 1)) + (m * (loopB + 3) + 1) := by ring
          omega
        · rcases hih.2 h with ⟨r', S', hok', hout', hbd', hrest⟩ | ⟨r', Ff, b', hok', hbne, hb'L, hlen', hsum', hrest⟩
          · left; refine ⟨r', S', hok', hout', hbd', ?_⟩
            rcases hbody with ⟨t1, ht1, e1⟩; rcases hrest with ⟨t2, ht2, e2⟩
            refine ⟨1 + t1 + t2, ?_, Exec.while_true hfl_t e1 e2⟩
            have : (m + 1) * (loopB + 3) + 1 = 1 + (1 + (loopB + 1)) + (m * (loopB + 3) + 1) := by ring
            omega
          · right; refine ⟨r', Ff, b', hok', hbne, hb'L, hlen', hsum', ?_⟩
            rcases hbody with ⟨t1, ht1, e1⟩; rcases hrest with ⟨t2, ht2, e2⟩
            refine ⟨1 + t1 + t2, ?_, Exec.while_true hfl_t e1 e2⟩
            have : (m + 1) * (loopB + 3) + 1 = 1 + (1 + (loopB + 1)) + (m * (loopB + 3) + 1) := by ring
            omega
      · have hpas_none : parseAndSim n mat (m + 1) F b = none := by
          simp only [parseAndSim]
          cases h1' : parseUnary b with
          | none => rfl
          | some p1 =>
            rcases p1 with ⟨u, b1⟩
            dsimp only
            cases h2' : parseUnary b1 with
            | none => rfl
            | some p2 =>
              rcases p2 with ⟨v, b2⟩
              dsimp only
              split_ifs with h1 h2
              · exact absurd ⟨u, b1, v, b2, h1', h2', h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩ hgood
              · rfl
              · rfl
        rw [hpas_none]
        rcases hspec.2 hgood with ⟨r_mid, S_mid, hok_mid, hout_mid, hm_mid, hbd_mid, hsim⟩
        change ExecB simOneMoveProg (rc, mkMoveS n rv mat m F b) loopB (r_mid, S_mid) at hsim
        have hpk := eb_peek .mRem (fun r o => { r with flag := o.isSome }) r_mid S_mid
        have hSm_m : S_mid .mRem = List.replicate m true := hm_mid
        rw [hSm_m, hisSome] at hpk
        have hbody : ExecB moveLoopBody (rc, mkMoveS n rv mat (m + 1) F b) (1 + (loopB + 1))
            ({ r_mid with flag := decide (0 < m) }, S_mid) :=
          eb_seq hpop' (eb_seq hsim hpk)
        rcases (ih ({ r_mid with flag := decide (0 < m) }) S_mid (by omega) rfl hSm_m).1
          ⟨hok_mid, hout_mid, hbd_mid⟩ with ⟨r', S', hok', hout', hbd', hrest⟩
        refine ⟨(fun _ h => by cases h), (fun _ => Or.inl ⟨r', S', hok', hout', hbd', ?_⟩)⟩
        rcases hbody with ⟨t1, ht1, e1⟩; rcases hrest with ⟨t2, ht2, e2⟩
        refine ⟨1 + t1 + t2, ?_, Exec.while_true hfl_t e1 e2⟩
        have : (m + 1) * (loopB + 3) + 1 = 1 + (1 + (loopB + 1)) + (m * (loopB + 3) + 1) := by ring
        omega

-- Phase 4 & 5 combined: parseAndSimMovesProg
private def parseAndSimMovesProg : MProg :=
  whenOk (seqList [
    initFrogsProg,
    copyStk .nStk .mRem .s1,
    .pop .mRem (fun r _ => r),
    .peek .mRem (fun r o => { r with flag := o.isSome }),
    .while (fun r => r.flag) moveLoopBody,
    checkGoalProg
  ])

private lemma parseAndSimMovesProg_spec (r : Reg) (n rv L : ℕ) (mat y : Bits)
    (hok : r.ok = true) (hn0 : 0 < n)
    (hnL : n ≤ L) (hrL : rv ≤ L) (hmatL : mat.length ≤ L) (hyL : y.length ≤ L) :
    let S : Stk → Bits := fun k =>
      if k = .nStk then List.replicate n true
      else if k = .rStk then List.replicate rv true
      else if k = .mat then mat
      else if k = .inp then y
      else []
    let ans := match parseAndSim n mat (n - 1) (List.replicate n 1) y with
      | none => false
      | some frogsFinal => checkGoal n rv frogsFinal
    ∃ r' S', r'.ok = ans ∧ S' .out = [] ∧ (∀ k, (S' k).length ≤ 2 * L) ∧
      ExecB parseAndSimMovesProg (r, S) (1200 * (L + 1) ^ 6) (r', S') := by
  intro S ans
  unfold parseAndSimMovesProg; simp only [seqList]
  rcases initFrogsProg_spec r S n rfl rfl rfl rfl with ⟨r1, hok1, hif⟩
  let S1 := Function.update S .frogs ((List.replicate n 1).flatMap unary)
  have hcp := copyStk_spec (src := .nStk) (dst := .mRem) (tmp := .s1)
    (by decide) (by decide) (by decide) r1 S1 (by simp [S1, S])
  have hS1_n : S1 .nStk = List.replicate n true := by simp [S1, S]
  have hS1_m : S1 .mRem = [] := by simp [S1, S]
  rw [hS1_n, hS1_m, List.append_nil, List.length_replicate] at hcp
  let S2 := Function.update S1 .mRem (List.replicate n true)
  have hpopM := eb_pop .mRem (fun r _ => r) ({ r1 with opt := none }) S2
  have htail_n : (List.replicate n true).tail = List.replicate (n - 1) true := by
    cases n with | zero => omega | succ n' => simp [List.replicate_succ]
  have hS2_m : S2 .mRem = List.replicate n true := by simp [S2]
  rw [hS2_m, htail_n] at hpopM
  let S3 := Function.update S1 .mRem (List.replicate (n - 1) true)
  have hS3_eq : Function.update S2 .mRem (List.replicate (n - 1) true) = S3 := by simp [S2, S3]
  rw [hS3_eq] at hpopM
  have hp0 := eb_peek .mRem (fun r o => { r with flag := o.isSome }) ({ r1 with opt := none }) S3
  have hisSome : ∀ m : ℕ, (List.replicate m true).head?.isSome = decide (0 < m) := by
    intro m; cases m <;> rfl
  have hS3_m : S3 .mRem = List.replicate (n - 1) true := by simp [S3]
  rw [hS3_m, hisSome] at hp0
  let loopB : ℕ := 110 * (L + 1) ^ 5 + 500 * (L + 1) ^ 2 + 300
  have hS3_good : S3 = mkMoveS n rv mat (n - 1) (List.replicate n 1) y := by
    funext k; cases k <;> simp [S3, S1, S, mkMoveS]
  have hF0_len : (List.replicate n 1).length = n := List.length_replicate
  have hF0_sum : (List.replicate n 1).sum = n := by simp
  have hloop_inst := (moveLoop_spec n rv L mat hnL hrL hmatL (n - 1)
    ({ r1 with flag := decide (0 < n - 1), opt := none }) S3 le_rfl rfl hS3_m).2
    (List.replicate n 1) y (by rw [hok1, hok]) hS3_good hF0_len hF0_sum hyL
  have hpre_bd : 1 + (12 * n + 6 + (7 * n + 4 + (1 + (1 + ((n - 1) * (loopB + 3) + 1 +
      (100 * (n + 1) ^ 3 + 50)))))) ≤ 1200 * (L + 1) ^ 6 := by
    have hmul : (n - 1) * (loopB + 3) ≤ L * (loopB + 3) := Nat.mul_le_mul_right _ (by omega)
    have hpow3 : (n + 1) ^ 3 ≤ (L + 1) ^ 6 :=
      le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have hL3_6 : (L + 1) ^ 3 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hL1_6 : L + 1 ≤ (L + 1) ^ 6 := Nat.le_self_pow (by omega) (L + 1)
    have hL6 : L * (loopB + 3) ≤ 110 * (L + 1) ^ 6 + 500 * (L + 1) ^ 3 + 303 * L := by
      dsimp only [loopB]
      have h1 : L * (110 * (L + 1) ^ 5 + 500 * (L + 1) ^ 2 + 300 + 3) =
          110 * L * (L + 1) ^ 5 + 500 * L * (L + 1) ^ 2 + 303 * L := by ring
      have h2 : 110 * (L + 1) ^ 6 = 110 * L * (L + 1) ^ 5 + 110 * (L + 1) ^ 5 := by ring
      have h3 : 500 * (L + 1) ^ 3 = 500 * L * (L + 1) ^ 2 + 500 * (L + 1) ^ 2 := by ring
      rw [h1, h2, h3]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)) le_rfl
    omega
  cases hpas : parseAndSim n mat (n - 1) (List.replicate n 1) y with
  | some Ff =>
    rcases hloop_inst.1 Ff hpas with ⟨r_lp, hok_lp, hFflen, hFfsum, hloop⟩
    have hgood0 : mkMoveS n rv mat 0 Ff [] = fun k =>
        if k = .nStk then List.replicate n true
        else if k = .rStk then List.replicate rv true
        else if k = .mat then mat
        else if k = .frogs then Ff.flatMap unary
        else if k = .inp then []
        else [] := by
      funext k; cases k <;> simp [mkMoveS]
    rw [hgood0] at hloop
    rcases checkGoalProg_spec r_lp n rv mat [] Ff hok_lp hFflen hFfsum with ⟨r_fin, hok_fin, hcg⟩
    have htot := eb_whenOk_true hok (eb_seq hif (eb_seq hcp (eb_seq hpopM (eb_seq hp0 (eb_seq hloop hcg)))))
    have hFf_flat : (Ff.flatMap unary).length = 2 * n := by
      rw [flatMap_unary_length, hFflen, hFfsum]; omega
    refine ⟨r_fin, _, by simp [hok_fin, ans, hpas], rfl, fun k => ?_, eb_mono htot hpre_bd⟩
    cases k <;> simp [hFf_flat] <;> omega
  | none =>
    rcases hloop_inst.2 hpas with ⟨r_lp, S_lp, hok_lp, hout_lp, hbd_lp, hloop⟩ |
        ⟨r_lp, Ff, b', hok_lp, hbne, hb'L, hFflen, hFfsum, hloop⟩
    · have hcg : ExecB checkGoalProg (r_lp, S_lp) 1 (r_lp, S_lp) :=
        eb_whenOk_false hok_lp
      have htot := eb_whenOk_true hok (eb_seq hif (eb_seq hcp (eb_seq hpopM (eb_seq hp0 (eb_seq hloop hcg)))))
      exact ⟨r_lp, S_lp, by simp [hok_lp, ans, hpas], hout_lp, hbd_lp,
        eb_mono htot (by dsimp only [loopB] at hpre_bd; omega)⟩
    · have hgood0 : mkMoveS n rv mat 0 Ff b' = fun k =>
          if k = .nStk then List.replicate n true
          else if k = .rStk then List.replicate rv true
          else if k = .mat then mat
          else if k = .frogs then Ff.flatMap unary
          else if k = .inp then b'
          else [] := by
        funext k; cases k <;> simp [mkMoveS]
      rw [hgood0] at hloop
      rcases checkGoalProg_spec r_lp n rv mat b' Ff hok_lp hFflen hFfsum with ⟨r_fin, hok_fin, hcg⟩
      have htot := eb_whenOk_true hok (eb_seq hif (eb_seq hcp (eb_seq hpopM (eb_seq hp0 (eb_seq hloop hcg)))))
      have hFf_flat : (Ff.flatMap unary).length = 2 * n := by
        rw [flatMap_unary_length, hFflen, hFfsum]; omega
      have hb'empty : b'.isEmpty = false := by cases b' with | nil => exact absurd rfl hbne | cons _ _ => rfl
      refine ⟨r_fin, _, by simp [hok_fin, hb'empty, ans, hpas], rfl, fun k => ?_, eb_mono htot hpre_bd⟩
      cases k <;> simp [hFf_flat] <;> omega

-- Full verifier program
private def verifyProg : MProg :=
  seqList [
    splitPairedProg,
    parseAndCheckMatrixProg,
    checkTreeProg,
    parseAndSimMovesProg,
    cleanupAndOutputProg
  ]

private lemma verifyProg_outputs (p : Bits × Bits) :
    Nonempty (TM2OutputsInTime (compileProg Stk.inp Stk.out r0 verifyProg)
      (paired p) (some [verifyBool p])
      (Polynomial.eval (paired p).length (Polynomial.C 2000 * (Polynomial.X + 1) ^ 6))) := by
  rcases p with ⟨x, y⟩
  let L := (paired (x, y)).length
  have hxL : x.length ≤ L := by
    simp only [L, paired, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hyL : y.length ≤ L := by
    simp only [L, paired, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have heval : Polynomial.eval L (Polynomial.C 2000 * (Polynomial.X + 1) ^ 6) = 2000 * (L + 1) ^ 6 := by
    simp
  rw [heval]
  -- Run Phase 1
  rcases splitPaired_spec x y with ⟨r1, hok1, hp1⟩
  change ExecB splitPairedProg (r0, fun k : Stk => if k = .inp then paired (x, y) else [])
    (11 * L + 10) (r1, fun k : Stk => if k = .xStk then x else if k = .inp then y else []) at hp1
  have hp2_all := parseAndCheckMatrix_spec r1 x y hok1
  have hbound_exec : ∃ t, t + 1 ≤ 2000 * (L + 1) ^ 6 ∧
      Exec verifyProg (r0, fun k : Stk => if k = .inp then paired (x, y) else []) t
        (r0, fun k : Stk => if k = .out then [verifyBool (x, y)] else []) := by
    suffices h : ExecB verifyProg
        (r0, fun k : Stk => if k = .inp then paired (x, y) else [])
        (2000 * (L + 1) ^ 6 - 1)
        (r0, fun k : Stk => if k = .out then [verifyBool (x, y)] else []) by
      rcases h with ⟨t, ht, hex⟩
      have hpos : 1 ≤ 2000 * (L + 1) ^ 6 := by
        have : 1 ≤ (L + 1) ^ 6 := Nat.one_le_pow _ _ (by omega); omega
      exact ⟨t, by omega, hex⟩
    unfold verifyProg; simp only [seqList]
    have hpow_le : ∀ k ≤ 6, (L + 1) ^ k ≤ (L + 1) ^ 6 := fun k hk =>
      Nat.pow_le_pow_right (by omega) hk
    have hL1 : L + 1 ≤ (L + 1) ^ 6 := Nat.le_self_pow (by omega) (L + 1)
    have hL2 := hpow_le 2 (by omega)
    have hL4 := hpow_le 4 (by omega)
    have hL5 := hpow_le 5 (by omega)
    by_cases hvalid : ∃ n x1 r mat, parseUnary x = some (n, x1) ∧ parseUnary x1 = some (r, mat) ∧
        r < n ∧ checkMatrix n mat = true
    · rcases hvalid with ⟨n, x1, rv, mat, hpn, hpr, hrn, hmat⟩
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hrn
      have hx_eq := parseUnary_eq_some hpn
      have hx1_eq := parseUnary_eq_some hpr
      have hnL : n ≤ L := by
        have := congrArg List.length hx_eq; simp [unary] at this; omega
      have hrL : rv ≤ L := by omega
      have hmatL : mat.length ≤ L := by
        have h1 := congrArg List.length hx_eq
        have h2 := congrArg List.length hx1_eq
        simp [unary] at h1 h2; omega
      have hmat_len : mat.length = n * n := by
        simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat
        exact hmat.1
      rcases hp2_all.1 n x1 rv mat hpn hpr hrn hmat with ⟨r2, hok2, hp2⟩
      change ExecB parseAndCheckMatrixProg _ (80 * (L + 1) ^ 4 + 35 * L + 80) _ at hp2
      let S2 : Stk → Bits := fun k =>
        if k = .nStk then List.replicate n true
        else if k = .rStk then List.replicate rv true
        else if k = .mat then mat
        else if k = .inp then y else []
      rcases checkTreeProg_spec r2 S2 n hok2 hn0 rfl hmat_len rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        with ⟨r3, hok3, hp3⟩
      have hS2_mat : S2 .mat = mat := rfl
      rw [hS2_mat] at hok3
      by_cases htree : checkTree n mat = true
      · have hok3t : r3.ok = true := by rw [hok3, htree]
        rcases parseAndSimMovesProg_spec r3 n rv L mat y hok3t hn0 hnL hrL hmatL hyL
          with ⟨r4, S4, hok4, hout4, hbd4, hp4⟩
        have hp5 := cleanupAndOutput_spec r4 S4 (2 * L) hout4 hbd4
        have hvb : verifyBool (x, y) = r4.ok := by
          simp only [verifyBool, hpn, hpr, hrn, hmat, htree, decide_true, Bool.and_self, ↓reduceIte]
          rw [hok4, parseAndSim_eq]
          cases parseMoves n (n - 1) y <;> rfl
        rw [← hvb] at hp5
        have htot := eb_seq hp1 (eb_seq hp2 (eb_seq hp3 (eb_seq hp4 hp5)))
        refine eb_mono htot ?_
        have hpow5n : (n + 1) ^ 5 ≤ (L + 1) ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) 5) hL5
        have hpow2n : (n + 1) ^ 2 ≤ (L + 1) ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) 2) hL2
        omega
      · have htreef : checkTree n mat = false := Bool.eq_false_iff.mpr htree
        have hok3f : r3.ok = false := by rw [hok3, htreef]
        have hp4 : ExecB parseAndSimMovesProg (r3, S2) 1 (r3, S2) :=
          eb_whenOk_false hok3f
        have hbd2 : ∀ k, (S2 k).length ≤ 2 * L := by
          intro k; cases k <;> simp [S2] <;> omega
        have hp5 := cleanupAndOutput_spec r3 S2 (2 * L) rfl hbd2
        have hvb : verifyBool (x, y) = r3.ok := by
          simp only [verifyBool, hpn, hpr, hrn, hmat, htreef, hok3f]; simp
        rw [← hvb] at hp5
        have htot := eb_seq hp1 (eb_seq hp2 (eb_seq hp3 (eb_seq hp4 hp5)))
        refine eb_mono htot ?_
        have hpow5n : (n + 1) ^ 5 ≤ (L + 1) ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) 5) hL5
        have hpow2n : (n + 1) ^ 2 ≤ (L + 1) ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) 2) hL2
        omega
    · rcases hp2_all.2 hvalid with ⟨r2, S2, hok2, hout2, hbd2, hp2⟩
      change ExecB parseAndCheckMatrixProg _ (80 * (L + 1) ^ 4 + 35 * L + 80) _ at hp2
      have hp3 : ExecB checkTreeProg (r2, S2) 1 (r2, S2) := eb_whenOk_false hok2
      have hp4 : ExecB parseAndSimMovesProg (r2, S2) 1 (r2, S2) := eb_whenOk_false hok2
      have hp5 := cleanupAndOutput_spec r2 S2 L hout2 hbd2
      have hvb : verifyBool (x, y) = r2.ok := by
        rw [hok2]
        unfold verifyBool
        cases hpn : parseUnary x with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨n, x1⟩
          dsimp only
          cases hpr : parseUnary x1 with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨rv, mat⟩
            dsimp only
            by_cases hc : (decide (rv < n) && checkMatrix n mat && checkTree n mat) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact absurd ⟨n, x1, rv, mat, hpn, hpr, hc.1.1, hc.1.2⟩ hvalid
            · simp [hc]
      rw [← hvb] at hp5
      have htot := eb_seq hp1 (eb_seq hp2 (eb_seq hp3 (eb_seq hp4 hp5)))
      exact eb_mono htot (by omega)
  rcases hbound_exec with ⟨t, ht, hex⟩
  exact compileProg_outputs Stk.inp Stk.out r0 verifyProg (paired (x, y)) [verifyBool (x, y)]
    t (2000 * (L + 1) ^ 6) ht hex

private noncomputable def verifyTM2 :
    TM2ComputableInPolyTime paired (fun b => [b]) verifyBool where
  tm := compileProg Stk.inp Stk.out r0 verifyProg
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2000 * (Polynomial.X + 1) ^ 6
  outputsFun := fun p => by
    let F : List Bool → List Bool → Type := fun a b =>
      TM2OutputsInTime (compileProg Stk.inp Stk.out r0 verifyProg) a (some b)
        (Polynomial.eval (paired p).length (Polynomial.C 2000 * (Polynomial.X + 1) ^ 6))
    change F (List.map (Equiv.refl Bool).invFun (paired p)) (List.map (Equiv.refl Bool).invFun [verifyBool p])
    have hm1 : List.map (Equiv.refl Bool).invFun (paired p) = paired p := by simp
    have hm2 : List.map (Equiv.refl Bool).invFun [verifyBool p] = [verifyBool p] := by simp
    rw [hm1, hm2]
    exact Classical.choice (verifyProg_outputs p)

end StackPrimitives

lemma solution_proof : OMA.R_mo_432689_R1.H2 := by
  refine ⟨verifyBool, ⟨verifyTM2, fun _ => Finite.of_fintype Bool⟩, ?_⟩
  exact verifyBool_eq_true_iff

end OMA.P_mo_432689_R1_H2

theorem OMA.solution : OMA.R_mo_432689_R1.H2 :=
  OMA.P_mo_432689_R1_H2.solution_proof
