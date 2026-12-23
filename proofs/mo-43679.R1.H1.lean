import OMAReductions.R_mo_43679_R1
import Mathlib

/-!
# Polynomial-time NP verifier for the edge-triple partition problem on cubic graphs

This file proves `OMA.R_mo_43679_R1.H1` (`inNP yesInstances`) by constructing a
polynomial-time multi-stack Turing machine (`Turing.TM2ComputableInPolyTime`)
over a finite `Bool` stack alphabet that verifies edge-triple partition witnesses
for cubic graphs.
-/

namespace OMA.P_mo_43679_R1_H1

open OMA.S_mo_43679 Turing StateTransition

-- ============================================================================
-- PART 1: Structured Stack-Program DSL Compiled to Turing.FinTM2
-- ============================================================================

section TM2Compiler

private inductive Prog (K σ : Type) where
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
  | ite_true {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {t : ℕ}
      {s' : σ × (K → List Bool)}
      (hc : c v = true) (hp : Exec p (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | ite_false {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {t : ℕ}
      {s' : σ × (K → List Bool)}
      (hc : c v = false) (hq : Exec q (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | while_false {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool}
      (hc : c v = false) :
      Exec (.while c body) (v, S) 1 (v, S)
  | while_true {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool}
      {s₁ s₂ : σ × (K → List Bool)} {t₁ t₂ : ℕ}
      (hc : c v = true) (hb : Exec body (v, S) t₁ s₁) (hw : Exec (.while c body) s₁ t₂ s₂) :
      Exec (.while c body) (v, S) (1 + t₁ + t₂) s₂

private def ExecBound {K σ : Type} [DecidableEq K]
    (p : Prog K σ) (s₀ : σ × (K → List Bool)) (B : ℕ) (s₁ : σ × (K → List Bool)) : Prop :=
  ∃ t, t ≤ B ∧ Exec p s₀ t s₁

private lemma eb_mono {K σ : Type} [DecidableEq K]
    {p : Prog K σ} {s₀ s₁ : σ × (K → List Bool)} {B₁ B₂ : ℕ}
    (h : ExecBound p s₀ B₁ s₁) (hle : B₁ ≤ B₂) : ExecBound p s₀ B₂ s₁ :=
  let ⟨t, ht, hex⟩ := h; ⟨t, ht.trans hle, hex⟩

private lemma eb_nop {K σ : Type} [DecidableEq K] (v : σ) (S : K → List Bool) :
    ExecBound (.nop : Prog K σ) (v, S) 0 (v, S) := ⟨0, le_rfl, .nop v S⟩

private lemma eb_push {K σ : Type} [DecidableEq K] (k : K) (f : σ → Bool) (v : σ) (S : K → List Bool) :
    ExecBound (.push k f) (v, S) 1 (v, Function.update S k (f v :: S k)) := ⟨1, le_rfl, .push k f v S⟩

private lemma eb_pop {K σ : Type} [DecidableEq K] (k : K) (f : σ → Option Bool → σ) (v : σ) (S : K → List Bool) :
    ExecBound (.pop k f) (v, S) 1 (f v (S k).head?, Function.update S k (S k).tail) := ⟨1, le_rfl, .pop k f v S⟩

private lemma eb_peek {K σ : Type} [DecidableEq K] (k : K) (f : σ → Option Bool → σ) (v : σ) (S : K → List Bool) :
    ExecBound (.peek k f) (v, S) 1 (f v (S k).head?, S) := ⟨1, le_rfl, .peek k f v S⟩

private lemma eb_load {K σ : Type} [DecidableEq K] (f : σ → σ) (v : σ) (S : K → List Bool) :
    ExecBound (.load f) (v, S) 1 (f v, S) := ⟨1, le_rfl, .load f v S⟩

private lemma eb_seq {K σ : Type} [DecidableEq K]
    {p q : Prog K σ} {s₀ s₁ s₂ : σ × (K → List Bool)} {B₁ B₂ : ℕ}
    (hp : ExecBound p s₀ B₁ s₁) (hq : ExecBound q s₁ B₂ s₂) :
    ExecBound (.seq p q) s₀ (B₁ + B₂) s₂ := by
  obtain ⟨t₁, h₁, e₁⟩ := hp; obtain ⟨t₂, h₂, e₂⟩ := hq
  exact ⟨t₁ + t₂, Nat.add_le_add h₁ h₂, .seq e₁ e₂⟩

private lemma eb_ite_true {K σ : Type} [DecidableEq K]
    {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {B : ℕ}
    {s' : σ × (K → List Bool)} (hc : c v = true) (hp : ExecBound p (v, S) B s') :
    ExecBound (.ite c p q) (v, S) (1 + B) s' := by
  obtain ⟨t, ht, hex⟩ := hp; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_true hc hex⟩

private lemma eb_ite_false {K σ : Type} [DecidableEq K]
    {c : σ → Bool} {p q : Prog K σ} {v : σ} {S : K → List Bool} {B : ℕ}
    {s' : σ × (K → List Bool)} (hc : c v = false) (hq : ExecBound q (v, S) B s') :
    ExecBound (.ite c p q) (v, S) (1 + B) s' := by
  obtain ⟨t, ht, hex⟩ := hq; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_false hc hex⟩

private lemma eb_while_false {K σ : Type} [DecidableEq K]
    {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool} (hc : c v = false) :
    ExecBound (.while c body) (v, S) 1 (v, S) := ⟨1, le_rfl, .while_false hc⟩

private lemma eb_while_true {K σ : Type} [DecidableEq K]
    {c : σ → Bool} {body : Prog K σ} {v : σ} {S : K → List Bool}
    {s₁ s₂ : σ × (K → List Bool)} {B₁ B₂ : ℕ}
    (hc : c v = true) (hb : ExecBound body (v, S) B₁ s₁)
    (hw : ExecBound (.while c body) s₁ B₂ s₂) :
    ExecBound (.while c body) (v, S) (1 + B₁ + B₂) s₂ := by
  obtain ⟨t₁, h₁, e₁⟩ := hb; obtain ⟨t₂, h₂, e₂⟩ := hw
  exact ⟨1 + t₁ + t₂, by omega, .while_true hc e₁ e₂⟩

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
-- PART 2: Pure Boolean Verifier and Exact Equivalence with `yesInstances`
-- ============================================================================

section PureVerify

private def takeTrues : Bits → ℕ × Bits
  | true :: rest => let p := takeTrues rest; (p.1 + 1, p.2)
  | rest => (0, rest)

private lemma takeTrues_replicate (k : ℕ) (r : Bits) :
    takeTrues (List.replicate k true ++ false :: r) = (k, false :: r) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, takeTrues, ih]

private lemma takeTrues_spec (s : Bits) :
    s = List.replicate (takeTrues s).1 true ++ (takeTrues s).2 := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [takeTrues, List.replicate_succ, List.cons_append]
      exact congrArg (List.cons true) ih

private def parseFrame (s : Bits) : Option (Bits × Bits) :=
  match takeTrues s with
  | (k, false :: rest) =>
      if k ≤ rest.length then some (rest.take k, rest.drop k) else none
  | _ => none

private lemma parseFrame_frame (a b : Bits) :
    parseFrame (frame a ++ b) = some (a, b) := by
  unfold parseFrame frame
  rw [List.append_assoc, List.append_assoc, List.singleton_append, takeTrues_replicate]
  simp

private lemma parseFrame_eq_some {s a b : Bits} (h : parseFrame s = some (a, b)) :
    s = frame a ++ b := by
  unfold parseFrame at h
  have hsp := takeTrues_spec s
  rcases htr : takeTrues s with ⟨k, r⟩
  rw [htr] at h hsp
  cases r with
  | nil => simp at h
  | cons c rest =>
    cases c with
    | true => simp at h
    | false =>
      simp only at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold frame
      rw [hsp, List.length_take, Nat.min_eq_left hle]
      simp [List.append_assoc]

private def isCanonBits (bs : Bits) : Bool :=
  bs.getLast? != some false

private def bitsVal (bs : Bits) : ℕ :=
  bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

private lemma bitsVal_cons (b : Bool) (bs : Bits) :
    bitsVal (b :: bs) = 2 * bitsVal bs + if b then 1 else 0 := rfl

private lemma bitsVal_eq_zero_of_all_false {bs : Bits} (h : bs.all (fun b => !b) = true) :
    bitsVal bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [bitsVal_cons, h.1, ih h.2]; rfl

private lemma bitsVal_nat_bits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; rfl
    · have hb : m ≠ 0 ∨ b = true := by cases b <;> simp_all
      rw [Nat.bits_append_bit m b (fun hm => by rcases hb with h1 | h2; exact absurd hm h1; exact h2)]
      rw [bitsVal_cons, ih]
      cases b <;> simp [Nat.bit]

private lemma isCanonBits_nat_bits (n : ℕ) : isCanonBits n.bits = true := by
  induction n using Nat.binaryRec with
  | zero => simp [isCanonBits]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp [isCanonBits]
    · have hb : m ≠ 0 ∨ b = true := by
        cases b <;> simp_all
      rw [Nat.bits_append_bit m b (fun hm => by rcases hb with h1 | h2; exact absurd hm h1; exact h2)]
      cases hm : m.bits with
      | nil =>
        have hm0 : m = 0 := by
          by_contra hne
          have hnz : m.bits ≠ [] := by
            intro he
            have : bitsVal m.bits = bitsVal [] := congrArg bitsVal he
            rw [bitsVal_nat_bits] at this
            exact hne this
          exact hnz hm
        have hbt : b = true := by rcases hb with h1 | h2; exact absurd hm0 h1; exact h2
        subst hbt; simp [isCanonBits]
      | cons c cs =>
        unfold isCanonBits at ih ⊢
        rw [hm] at ih
        simpa [List.getLast?_cons_cons] using ih

private lemma nat_bits_bitsVal {bs : Bits} (hc : isCanonBits bs = true) :
    (bitsVal bs).bits = bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases t with
    | nil =>
      cases b
      · simp [isCanonBits] at hc
      · decide
    | cons c cs =>
      have hct : isCanonBits (c :: cs) = true := by
        unfold isCanonBits at hc ⊢
        simpa [List.getLast?_cons_cons] using hc
      have hrec := ih hct
      have hnz : bitsVal (c :: cs) ≠ 0 := by
        intro h0
        rw [h0] at hrec
        simp at hrec
      have heq : bitsVal (b :: c :: cs) = Nat.bit b (bitsVal (c :: cs)) := by
        rw [bitsVal_cons]; cases b <;> simp [Nat.bit]
      rw [heq, Nat.bits_append_bit _ _ (fun h0 => absurd h0 hnz), hrec]

private def adjBits (n : ℕ) (edges : Finset (Edge n)) : Bits :=
  (List.ofFn (fun i : Fin n =>
    List.ofFn (fun j : Fin n => decide ((i, j) ∈ edges)))).flatten

private def edgesOf (n : ℕ) (M : Bits) : Finset (Edge n) :=
  (Finset.univ : Finset (Edge n)).filter (fun e => M.getD (e.1.val * n + e.2.val) false = true)

private lemma adjBits_length (n : ℕ) (edges : Finset (Edge n)) :
    (adjBits n edges).length = n * n := by
  unfold adjBits
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def]

private lemma adjBits_getD (n : ℕ) (edges : Finset (Edge n)) (i j : Fin n) :
    (adjBits n edges).getD (i.val * n + j.val) false = decide ((i, j) ∈ edges) := by
  unfold adjBits
  have hrow : ∀ r : Fin n,
      (List.ofFn (fun j : Fin n => decide ((r, j) ∈ edges))).length = n := fun _ => List.length_ofFn
  have hfl : ∀ (k : ℕ) (f : Fin k → List Bool) (hf : ∀ r, (f r).length = n)
      (a : Fin k) (b : Fin n),
      ((List.ofFn f).flatten).getD (a.val * n + b.val) false = (f a).getD b.val false := by
    intro k
    induction k with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ k ih =>
      intro f hf a b
      rw [List.ofFn_succ, List.flatten_cons]
      cases a using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        have hlt : b.val < (f 0).length := by rw [hf 0]; exact b.isLt
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hlt,
            List.getD_eq_getElem _ _ hlt]
      | succ a' =>
        simp only [Fin.val_succ, Nat.succ_mul]
        have hlen0 : (f 0).length = n := hf 0
        have hge : (f 0).length ≤ a'.val * n + n + b.val := by omega
        have hsub : a'.val * n + n + b.val - (f 0).length = a'.val * n + b.val := by omega
        have hlt2 : a'.val * n + b.val < ((List.ofFn (fun r : Fin k => f r.succ)).flatten).length := by
          rw [List.length_flatten, List.map_ofFn]
          have hsum : (List.ofFn (List.length ∘ fun r : Fin k => f r.succ)).sum = k * n := by
            simp [Function.comp_def, hf]
          rw [hsum]
          have ha : a'.val + 1 ≤ k := a'.isLt
          have h1 : (a'.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n ha
          have h2 : a'.val * n + b.val < (a'.val + 1) * n := by
            rw [Nat.succ_mul]; omega
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_right hge]
        simp only [hsub]
        rw [← List.getD_eq_getElem _ _ hlt2]
        exact ih (fun r => f r.succ) (fun r => hf r.succ) a' b
  rw [hfl n _ hrow i j]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma edgesOf_adjBits (n : ℕ) (edges : Finset (Edge n)) :
    edgesOf n (adjBits n edges) = edges := by
  ext ⟨i, j⟩
  simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, adjBits_getD, decide_eq_true_eq]

private lemma adjBits_edgesOf {n : ℕ} {M : Bits} (hM : M.length = n * n) :
    adjBits n (edgesOf n M) = M := by
  apply List.ext_getElem
  · rw [adjBits_length, hM]
  · intro idx h1 h2
    have hidx : idx < n * n := by rwa [adjBits_length] at h1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hidx
      · exact hp
    let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
    have hij : i.val * n + j.val = idx := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
    have hg1 : (adjBits n (edgesOf n M)).getD (i.val * n + j.val) false =
        (adjBits n (edgesOf n M))[idx] := by
      rw [hij, List.getD_eq_getElem _ _ h1]
    have hg2 : M.getD (i.val * n + j.val) false = M[idx] := by
      rw [hij, List.getD_eq_getElem _ _ h2]
    rw [← hg1, adjBits_getD, edgesOf]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg2]
    cases M[idx] <;> rfl

private def parseX (x : Bits) : Option (ℕ × Bits × Bits) :=
  match parseFrame x with
  | none => none
  | some (nbits, rest) =>
      if isCanonBits nbits then
        let n := bitsVal nbits
        if n * n ≤ rest.length then
          let M := rest.take (n * n)
          let tbits := rest.drop (n * n)
          if isCanonBits tbits then some (n, M, tbits) else none
        else none
      else none

private lemma parseX_encode (n : ℕ) (edges : Finset (Edge n)) (t : ℕ) :
    parseX (encode n edges t) = some (n, adjBits n edges, t.bits) := by
  unfold parseX encode
  change (match parseFrame (frame n.bits ++ adjBits n edges ++ t.bits) with
    | none => none
    | some (nbits, rest) =>
        if isCanonBits nbits then
          let n := bitsVal nbits
          if n * n ≤ rest.length then
            let M := rest.take (n * n)
            let tbits := rest.drop (n * n)
            if isCanonBits tbits then some (n, M, tbits) else none
          else none
        else none) = some (n, adjBits n edges, t.bits)
  rw [List.append_assoc, parseFrame_frame]
  dsimp only
  rw [isCanonBits_nat_bits, bitsVal_nat_bits]
  have hlen : (adjBits n edges).length = n * n := adjBits_length n edges
  have hle : n * n ≤ (adjBits n edges ++ t.bits).length := by rw [List.length_append, hlen]; omega
  have htake : (adjBits n edges ++ t.bits).take (n * n) = adjBits n edges := by
    rw [← hlen]; exact List.take_left
  have hdrop : (adjBits n edges ++ t.bits).drop (n * n) = t.bits := by
    rw [← hlen]; exact List.drop_left
  rw [if_pos rfl, if_pos hle, htake, hdrop, isCanonBits_nat_bits, if_pos rfl]

private lemma parseX_eq_some {x : Bits} {n : ℕ} {M tbits : Bits}
    (h : parseX x = some (n, M, tbits)) :
    M.length = n * n ∧ isCanonBits tbits = true ∧ x = encode n (edgesOf n M) (bitsVal tbits) := by
  unfold parseX at h
  cases hf : parseFrame x with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨nbits, rest⟩
    simp only [hf] at h
    split_ifs at h with hcn hle hct
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hMlen : (rest.take (bitsVal nbits * bitsVal nbits)).length = bitsVal nbits * bitsVal nbits := by
      rw [List.length_take, Nat.min_eq_left hle]
    refine ⟨hMlen, hct, ?_⟩
    have hx := parseFrame_eq_some hf
    unfold encode
    change x = frame (bitsVal nbits).bits ++ adjBits (bitsVal nbits) (edgesOf (bitsVal nbits) _) ++ (bitsVal _).bits
    rw [nat_bits_bitsVal hcn, nat_bits_bitsVal hct, adjBits_edgesOf hMlen, hx, List.append_assoc]
    simp

private def checkUpperTriAux (n : ℕ) : ℕ → Bits → Bool
  | 0, _ => true
  | rem + 1, bs =>
      let i := n - (rem + 1)
      (bs.take (i + 1)).all (fun b => !b) && checkUpperTriAux n rem (bs.drop n)

private def checkUpperTri (n : ℕ) (M : Bits) : Bool :=
  checkUpperTriAux n n M

private lemma checkUpperTriAux_iff (n : ℕ) :
    ∀ (rem : ℕ) (_ : rem ≤ n) (bs : Bits) (_ : bs.length = rem * n),
      checkUpperTriAux n rem bs = true ↔
        ∀ (r : ℕ) (_ : r < rem) (j : ℕ) (_ : j ≤ n - rem + r),
          bs.getD (r * n + j) false = false := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _; simp [checkUpperTriAux]
  | succ rem ih =>
    intro hrem bs hlen
    simp only [checkUpperTriAux, Bool.and_eq_true]
    have hdrop : (bs.drop n).length = rem * n := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih (by omega) (bs.drop n) hdrop]
    have hfirst : (bs.take (n - (rem + 1) + 1)).all (fun b => !b) = true ↔
        ∀ j ≤ n - (rem + 1), bs.getD j false = false := by
      rw [List.all_eq_true]
      constructor
      · intro h j hj
        have hlt1 : j < n - (rem + 1) + 1 := by omega
        have hlt2 : j < bs.length := by
          rw [hlen, Nat.succ_mul]
          have : n - (rem + 1) + 1 ≤ n := by omega
          omega
        have hlt3 : j < (bs.take (n - (rem + 1) + 1)).length := by
          rw [List.length_take]; omega
        have hmem : bs[j] ∈ bs.take (n - (rem + 1) + 1) := by
          have : (bs.take (n - (rem + 1) + 1))[j] = bs[j] := List.getElem_take
          rw [← this]; exact List.getElem_mem hlt3
        have hb := h bs[j] hmem
        rw [List.getD_eq_getElem _ _ hlt2]
        simpa using hb
      · intro h x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlt1 : j < n - (rem + 1) + 1 := by
          rw [List.length_take] at hj; omega
        have hlt2 : j < bs.length := by
          rw [List.length_take] at hj; omega
        have hget : (bs.take (n - (rem + 1) + 1))[j] = bs[j] := List.getElem_take
        rw [hget]
        have := h j (by omega)
        rw [List.getD_eq_getElem _ _ hlt2] at this
        simp [this]
    rw [hfirst]
    constructor
    · rintro ⟨h0, hrest⟩ r hr j hj
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        exact h0 j (by omega)
      | succ r' =>
        have h1 := hrest r' (by omega) j (by omega)
        have hidx : n + (r' * n + j) = (r' + 1) * n + j := by rw [Nat.succ_mul]; omega
        rw [← hidx]
        have h1' : (r' + 1) * n ≤ rem * n := Nat.mul_le_mul_right n (by omega)
        have hjlt : j < n := by omega
        have hlt : n + (r' * n + j) < bs.length := by
          rw [hlen, Nat.succ_mul]; rw [Nat.succ_mul] at h1'; omega
        have hlt' : r' * n + j < (bs.drop n).length := by
          rw [hdrop]; rw [Nat.succ_mul] at h1'; omega
        rw [List.getD_eq_getElem _ _ hlt'] at h1
        rw [List.getD_eq_getElem _ _ hlt]
        simpa [List.getElem_drop] using h1
    · intro h
      refine ⟨fun j hj => by simpa using h 0 (Nat.zero_lt_succ _) j (by omega), fun r hr j hj => ?_⟩
      have h1 := h (r + 1) (Nat.succ_lt_succ hr) j (by omega)
      have hidx : n + (r * n + j) = (r + 1) * n + j := by rw [Nat.succ_mul]; omega
      have h1' : (r + 1) * n ≤ rem * n := Nat.mul_le_mul_right n (by omega)
      have hjlt : j < n := by omega
      have hlt : n + (r * n + j) < bs.length := by
        rw [hlen, Nat.succ_mul]; rw [Nat.succ_mul] at h1'; omega
      have hlt' : r * n + j < (bs.drop n).length := by
        rw [hdrop]; rw [Nat.succ_mul] at h1'; omega
      rw [hidx] at hlt
      rw [List.getD_eq_getElem _ _ hlt] at h1
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_drop]
      simpa [hidx] using h1

private lemma checkUpperTri_iff {n : ℕ} {M : Bits} (hM : M.length = n * n) :
    checkUpperTri n M = true ↔ ∀ e ∈ edgesOf n M, e.1 < e.2 := by
  unfold checkUpperTri
  rw [checkUpperTriAux_iff n n le_rfl M hM]
  simp only [Nat.sub_self, Nat.zero_add]
  constructor
  · intro h ⟨i, j⟩ he
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_contra hle
    have hj : j.val ≤ i.val := by
      change ¬ (i.val < j.val) at hle; omega
    have hf := h i.val i.isLt j.val hj
    rw [hf] at he; exact Bool.noConfusion he
  · intro h r hr j hj
    have hjlt : j < n := by omega
    by_cases he : M.getD (r * n + j) false = true
    · have hmem : (⟨r, hr⟩, ⟨j, hjlt⟩) ∈ edgesOf n M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hlt := h _ hmem
      change r < j at hlt
      omega
    · cases hval : M.getD (r * n + j) false <;> simp_all

private def inc4 (c : ℕ) (b : Bool) : ℕ := if b then min 4 (c + 1) else c

private lemma inc4_min4 (c : ℕ) (b : Bool) :
    inc4 (min 4 c) b = min 4 (c + if b then 1 else 0) := by
  cases b
  · simp [inc4]
  · simp [inc4]; omega

private def scanRowsCol (n v : ℕ) : ℕ → Bits → ℕ → ℕ
  | 0, _, c => c
  | r + 1, bs, c => scanRowsCol n v r (bs.drop n) (inc4 c (bs.getD v false))

private def scanFullRow : ℕ → Bits → ℕ → ℕ
  | 0, _, c => c
  | r + 1, b :: bs, c => scanFullRow r bs (inc4 c b)
  | _ + 1, [], c => c

private def scanVertex (n v : ℕ) (M : Bits) : ℕ :=
  let c1 := scanRowsCol n v v M 0
  let c2 := scanFullRow n (M.drop (v * n)) c1
  scanRowsCol n v (n - 1 - v) (M.drop ((v + 1) * n)) c2

private lemma scanRowsCol_eq (n v : ℕ) :
    ∀ (r : ℕ) (bs : Bits) (c : ℕ),
      scanRowsCol n v r bs (min 4 c) =
        min 4 (c + ((Finset.range r).filter (fun i => bs.getD (i * n + v) false = true)).card) := by
  intro r
  induction r with
  | zero => intro bs c; simp [scanRowsCol]
  | succ r ih =>
    intro bs c
    simp only [scanRowsCol, inc4_min4]
    rw [ih (bs.drop n) (c + if bs.getD v false then 1 else 0)]
    congr 1
    have hsplit : ((Finset.range (r + 1)).filter (fun i => bs.getD (i * n + v) false = true)).card =
        (if bs.getD v false then 1 else 0) +
        ((Finset.range r).filter (fun i => (bs.drop n).getD (i * n + v) false = true)).card := by
      rw [Finset.range_eq_Ico]
      have hcard :
          ((Finset.range (r + 1)).filter (fun i => bs.getD (i * n + v) false = true)).card =
          ((Finset.range (r + 1)).filter (fun i => bs.getD (i * n + v) false = true)).card := rfl
      rw [← Finset.range_eq_Ico]
      have hbij : ((Finset.range (r + 1)).filter (fun i => bs.getD (i * n + v) false = true)) =
          (if bs.getD v false = true then {0} else ∅) ∪
          ((Finset.range r).filter (fun i => (bs.drop n).getD (i * n + v) false = true)).image (· + 1) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_lt_succ, true_and, Nat.succ_ne_zero, and_false,
            exists_false, or_false]
          split_ifs with h0
          · simp only [Finset.mem_singleton, iff_true]; exact h0
          · simp only [Finset.notMem_empty, iff_false]; exact h0
        | succ i' =>
          have hdisj : ¬ (i' + 1 ∈ (if bs.getD v false = true then ({0} : Finset ℕ) else ∅)) := by
            split_ifs <;> simp
          simp only [hdisj, false_or, Nat.add_right_cancel_iff, exists_eq_right, Nat.succ_lt_succ_iff]
          have hget : bs.getD ((i' + 1) * n + v) false = (bs.drop n).getD (i' * n + v) false := by
            have hidx : (i' + 1) * n + v = n + (i' * n + v) := by rw [Nat.succ_mul]; omega
            rw [hidx]
            by_cases hlt : n + (i' * n + v) < bs.length
            · have hlt' : i' * n + v < (bs.drop n).length := by rw [List.length_drop]; omega
              rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt', List.getElem_drop]
            · have hlt' : ¬ (i' * n + v < (bs.drop n).length) := by rw [List.length_drop]; omega
              rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
                  List.getD_eq_default _ _ (Nat.le_of_not_lt hlt')]
          rw [hget]
      rw [hbij, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro x hx hy
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
        split_ifs at hx <;> simp at hx
    rw [hsplit]; omega

private lemma scanFullRow_eq :
    ∀ (r : ℕ) (bs : Bits) (c : ℕ),
      scanFullRow r bs (min 4 c) =
        min 4 (c + ((Finset.range r).filter (fun j => bs.getD j false = true)).card) := by
  intro r
  induction r with
  | zero => intro bs c; simp [scanFullRow]
  | succ r ih =>
    intro bs c
    cases bs with
    | nil =>
      simp only [scanFullRow]
      have hempty : ((Finset.range (r + 1)).filter (fun j => ([] : Bits).getD j false = true)) = ∅ := by
        ext j; simp
      rw [hempty, Finset.card_empty, Nat.add_zero]
    | cons b t =>
      simp only [scanFullRow, inc4_min4]
      rw [ih t (c + if b then 1 else 0)]
      congr 1
      have hbij : ((Finset.range (r + 1)).filter (fun j => (b :: t).getD j false = true)) =
          (if b = true then {0} else ∅) ∪
          ((Finset.range r).filter (fun j => t.getD j false = true)).image (· + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, Nat.zero_lt_succ, true_and, Nat.succ_ne_zero, and_false,
            exists_false, or_false]
          split_ifs with hb <;> simp [hb]
        | succ j' =>
          have hdisj : ¬ (j' + 1 ∈ (if b = true then ({0} : Finset ℕ) else ∅)) := by
            split_ifs <;> simp
          simp [hdisj]
      rw [hbij, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      · cases b <;> (simp; try omega)
      · rw [Finset.disjoint_left]; intro x hx hy
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
        split_ifs at hx <;> simp at hx

private lemma scanVertex_eq {n : ℕ} (v : Fin n) {M : Bits} (hM : M.length = n * n) :
    scanVertex n v.val M =
      min 4 (((edgesOf n M).filter (fun e => e.1 = v ∨ e.2 = v)).card) := by
  unfold scanVertex
  dsimp only
  have h0 : (0 : ℕ) = min 4 0 := rfl
  rw [h0, scanRowsCol_eq, scanFullRow_eq, scanRowsCol_eq]
  congr 1
  simp only [Nat.zero_add]
  let S := (edgesOf n M).filter (fun e => e.1 = v ∨ e.2 = v)
  let S1 := S.filter (fun e => e.1.val < v.val)
  let S2 := S.filter (fun e => e.1.val = v.val)
  let S3 := S.filter (fun e => v.val < e.1.val)
  have hpart : S = S1 ∪ S2 ∪ S3 := by
    ext e; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases lt_trichotomy e.1.val v.val with hlt | heq | hgt
      · left; left; exact ⟨h, hlt⟩
      · left; right; exact ⟨h, heq⟩
      · right; exact ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun e h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega)
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr (fun e h1 h2 => by
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · have a := (Finset.mem_filter.mp h1').2; omega
    · have b := (Finset.mem_filter.mp h1').2; omega)
  have hScard : S.card = S1.card + S2.card + S3.card := by
    rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hc1 : ((Finset.range v.val).filter (fun i => M.getD (i * n + v.val) false = true)).card = S1.card := by
    apply Finset.card_bij (fun i hi => (⟨i, lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) v.isLt⟩, v))
    · intro i hi
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩,
        Or.inr rfl⟩, Finset.mem_range.mp hr⟩
    · intro i₁ _ i₂ _ h; exact congrArg (fun p : Edge n => p.1.val) h
    · intro ⟨a, b⟩ h
      simp only [S1, S, edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨⟨hm, hor⟩, hlt⟩ := h
      have hbv : b = v := by
        rcases hor with ha | hb
        · exfalso; rw [ha] at hlt; omega
        · exact hb
      subst hbv
      exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hm⟩, rfl⟩
  have hc2 : ((Finset.range n).filter (fun j => (M.drop (v.val * n)).getD j false = true)).card = S2.card := by
    apply Finset.card_bij (fun j hj => (v, ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩))
    · intro j hj
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hj
      have hjlt : j < n := Finset.mem_range.mp hr
      have hidx : v.val * n + j < M.length := by
        rw [hM]
        have hv1 : v.val + 1 ≤ n := v.isLt
        have h1 : (v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv1
        rw [Nat.succ_mul] at h1; omega
      have hlt' : j < (M.drop (v.val * n)).length := by rw [List.length_drop]; omega
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_drop] at hm
      simp only [S2, S, edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, true_or, and_true]
      rw [List.getD_eq_getElem _ _ hidx]; exact hm
    · intro j₁ _ j₂ _ h; exact congrArg (fun p : Edge n => p.2.val) h
    · intro ⟨a, b⟩ h
      simp only [S2, S, edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨⟨hm, _⟩, hav⟩ := h
      have ha : a = v := Fin.ext hav
      cases ha
      have hidx : v.val * n + b.val < M.length := by
        rw [hM]
        have hv1 : v.val + 1 ≤ n := v.isLt
        have h1 : (v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv1
        rw [Nat.succ_mul] at h1; omega
      have hlt' : b.val < (M.drop (v.val * n)).length := by rw [List.length_drop]; omega
      refine ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.isLt, ?_⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_drop]
      rwa [List.getD_eq_getElem _ _ hidx] at hm
  have hc3 : ((Finset.range (n - 1 - v.val)).filter
      (fun i => (M.drop ((v.val + 1) * n)).getD (i * n + v.val) false = true)).card = S3.card := by
    apply Finset.card_bij (fun i hi =>
      (⟨v.val + 1 + i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩, v))
    · intro i hi
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hi
      have hilt : i < n - 1 - v.val := Finset.mem_range.mp hr
      have hidx_eq : (v.val + 1) * n + (i * n + v.val) = (v.val + 1 + i) * n + v.val := by
        calc (v.val + 1) * n + (i * n + v.val) = ((v.val + 1) * n + i * n) + v.val := by omega
          _ = (v.val + 1 + i) * n + v.val := by rw [← Nat.add_mul]
      have hidx : (v.val + 1 + i) * n + v.val < M.length := by
        rw [hM]
        have h1 : (v.val + 1 + i + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.succ_mul] at h1; omega
      have hlt' : i * n + v.val < (M.drop ((v.val + 1) * n)).length := by
        rw [List.length_drop]; omega
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_drop] at hm
      simp only [S3, S, edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, or_true, and_true]
      refine ⟨?_, by omega⟩
      rw [List.getD_eq_getElem _ _ hidx]
      convert hm using 2
      exact hidx_eq.symm
    · intro i₁ _ i₂ _ h
      have := congrArg (fun p : Edge n => p.1.val) h; dsimp at this; omega
    · intro ⟨a, b⟩ h
      simp only [S3, S, edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨⟨hm, hor⟩, hgt⟩ := h
      have hbv : b = v := by
        rcases hor with ha | hb
        · exfalso; rw [ha] at hgt; omega
        · exact hb
      cases hbv
      let i := a.val - (v.val + 1)
      have ha_eq : v.val + 1 + i = a.val := by omega
      have hilt : i < n - 1 - v.val := by omega
      have hidx_eq : (v.val + 1) * n + (i * n + v.val) = a.val * n + v.val := by
        calc (v.val + 1) * n + (i * n + v.val) = ((v.val + 1) * n + i * n) + v.val := by omega
          _ = (v.val + 1 + i) * n + v.val := by rw [← Nat.add_mul]
          _ = a.val * n + v.val := by rw [ha_eq]
      have hidx : a.val * n + v.val < M.length := by
        rw [hM]
        have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
        rw [Nat.succ_mul] at h1; omega
      have hlt' : i * n + v.val < (M.drop ((v.val + 1) * n)).length := by
        rw [List.length_drop]; omega
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hlt', List.getElem_drop]
        rw [List.getD_eq_getElem _ _ hidx] at hm
        convert hm using 2
      · exact Prod.ext (Fin.ext ha_eq) rfl
  rw [hScard, hc1, hc2, hc3]

private def checkCubic (n : ℕ) (M : Bits) : Bool :=
  (List.range n).all (fun v => decide (scanVertex n v M = 3))

private lemma checkCubic_iff {n : ℕ} {M : Bits} (hM : M.length = n * n) :
    checkCubic n M = true ↔
      ∀ v : Fin n, ((edgesOf n M).filter (fun e => e.1 = v ∨ e.2 = v)).card = 3 := by
  unfold checkCubic
  rw [List.all_eq_true]
  constructor
  · intro h v
    have hv := h v.val (List.mem_range.mpr v.isLt)
    simp only [decide_eq_true_eq] at hv
    rw [scanVertex_eq v hM] at hv
    omega
  · intro h v hv
    simp only [decide_eq_true_eq]
    have hvlt := List.mem_range.mp hv
    rw [scanVertex_eq ⟨v, hvlt⟩ hM, h ⟨v, hvlt⟩]
    rfl

private def incidentCount (n : ℕ) (P : Bits) : ℕ :=
  (List.range n).countP (fun v => decide (0 < scanVertex n v P))

private lemma incidentCount_eq {n : ℕ} {P : Bits} (hP : P.length = n * n) :
    incidentCount n P = (incidentVertices (edgesOf n P)).card := by
  unfold incidentCount
  rw [List.countP_eq_length_filter]
  have hcard :
      ((List.range n).filter (fun v => decide (0 < scanVertex n v P))).length =
      ((Finset.range n).filter (fun v => 0 < scanVertex n v P)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext v; simp
  rw [hcard]
  apply Finset.card_bij (fun v hv => ⟨v, Finset.mem_range.mp (Finset.mem_filter.mp hv).1⟩)
  · intro v hv
    obtain ⟨hr, hpos⟩ := Finset.mem_filter.mp hv
    have hvlt := Finset.mem_range.mp hr
    rw [scanVertex_eq ⟨v, hvlt⟩ hP] at hpos
    have hne : ((edgesOf n P).filter (fun e => e.1 = ⟨v, hvlt⟩ ∨ e.2 = ⟨v, hvlt⟩)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    obtain ⟨hem, hor⟩ := Finset.mem_filter.mp he
    unfold incidentVertices
    rcases hor with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, hem, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, hem, h2⟩)
  · intro v₁ _ v₂ _ h; exact congrArg Fin.val h
  · intro v hv
    refine ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, ?_⟩, rfl⟩
    rw [scanVertex_eq v hP]
    unfold incidentVertices at hv
    have hex : ∃ e ∈ edgesOf n P, e.1 = v ∨ e.2 = v := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨e, he, h1⟩ := Finset.mem_image.mp h1; exact ⟨e, he, Or.inl h1⟩
      · obtain ⟨e, he, h2⟩ := Finset.mem_image.mp h2; exact ⟨e, he, Or.inr h2⟩
    obtain ⟨e, he, hor⟩ := hex
    have hpos : 0 < ((edgesOf n P).filter (fun e => e.1 = v ∨ e.2 = v)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hor⟩⟩
    omega

private def subMatrixAux : Bits → Bits → ℕ → Bits → Option (ℕ × Bits)
  | [], [], c, acc => some (c, acc.reverse)
  | bp :: ps, br :: rs, c, acc =>
      if bp then
        if br then subMatrixAux ps rs (min 4 (c + 1)) (false :: acc)
        else none
      else subMatrixAux ps rs c (br :: acc)
  | _, _, _, _ => none

private def subMatrix3 (P R : Bits) : Option Bits :=
  match subMatrixAux P R 0 [] with
  | some (3, R') => some R'
  | _ => none

private lemma subMatrixAux_spec :
    ∀ (P R : Bits) (c : ℕ) (acc : Bits),
      subMatrixAux P R (min 4 c) acc =
        if P.length = R.length ∧ ∀ k < P.length, P.getD k false = true → R.getD k false = true then
          some (min 4 (c + P.count true), acc.reverse ++ List.zipWith (fun bp br => br && !bp) P R)
        else none := by
  intro P
  induction P with
  | nil =>
    intro R c acc
    cases R with
    | nil => simp [subMatrixAux]
    | cons _ _ => simp [subMatrixAux]
  | cons bp ps ih =>
    intro R c acc
    cases R with
    | nil => simp [subMatrixAux]
    | cons br rs =>
      simp only [subMatrixAux]
      have hcond : ((bp :: ps).length = (br :: rs).length ∧
          ∀ k < (bp :: ps).length, (bp :: ps).getD k false = true → (br :: rs).getD k false = true) ↔
          ((bp = true → br = true) ∧
            (ps.length = rs.length ∧ ∀ k < ps.length, ps.getD k false = true → rs.getD k false = true)) := by
        constructor
        · rintro ⟨hlen, hall⟩
          refine ⟨fun h => hall 0 (by simp) (by simpa using h), by simpa using hlen, fun k hk hp => ?_⟩
          have := hall (k + 1) (by simp; omega) (by simpa using hp)
          simpa using this
        · rintro ⟨h0, hlen, hall⟩
          refine ⟨by simp [hlen], fun k hk hp => ?_⟩
          cases k with
          | zero => simpa using h0 (by simpa using hp)
          | succ k' => simpa using hall k' (by simp at hk; omega) (by simpa using hp)
      cases bp with
      | true =>
        cases br with
        | true =>
          have h1 : min 4 (min 4 c + 1) = min 4 (c + 1) := by omega
          rw [if_pos rfl, if_pos rfl, h1, ih rs (c + 1) (false :: acc)]
          simp only [hcond, forall_true_left, true_and, List.count_cons_self,
            List.reverse_cons, List.zipWith_cons_cons, Bool.not_true, Bool.and_false, List.append_assoc,
            List.singleton_append]
          split_ifs with h
          · congr 2; omega
          · rfl
        | false =>
          rw [if_pos rfl, if_neg (by decide)]
          have hnot : ¬ ((true :: ps).length = (false :: rs).length ∧
              ∀ k < (true :: ps).length, (true :: ps).getD k false = true → (false :: rs).getD k false = true) := by
            rw [hcond]; simp
          rw [if_neg hnot]
      | false =>
        rw [if_neg (by decide), ih rs c (br :: acc)]
        simp only [hcond, Bool.false_eq_true, IsEmpty.forall_iff, true_and,
          List.count_cons_of_ne (by decide : false ≠ true),
          List.reverse_cons, List.zipWith_cons_cons, Bool.not_false, Bool.and_true,
          List.append_assoc, List.singleton_append]

private lemma edgesOf_card_eq_count {n : ℕ} {P : Bits} (hP : P.length = n * n) :
    (edgesOf n P).card = P.count true := by
  have h1 : P.count true = ((Finset.range (n * n)).filter (fun idx => P.getD idx false = true)).card := by
    have hgen : ∀ (L : Bits), L.count true = ((Finset.range L.length).filter (fun idx => L.getD idx false = true)).card := by
      intro L
      induction L with
      | nil => simp
      | cons b t ih =>
        have hbij : ((Finset.range (t.length + 1)).filter (fun idx => (b :: t).getD idx false = true)) =
            (if b = true then {0} else ∅) ∪
            ((Finset.range t.length).filter (fun idx => t.getD idx false = true)).image (· + 1) := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          cases j with
          | zero =>
            simp only [List.getD_cons_zero, Nat.zero_lt_succ, true_and, Nat.succ_ne_zero, and_false,
              exists_false, or_false]
            split_ifs with hb <;> simp [hb]
          | succ j' =>
            have hdisj : ¬ (j' + 1 ∈ (if b = true then ({0} : Finset ℕ) else ∅)) := by
              split_ifs <;> simp
            simp [hdisj]
        rw [List.length_cons, hbij, Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), ← ih]
        · cases b <;> simp [Nat.add_comm]
        · rw [Finset.disjoint_left]; intro x hx hy
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
          split_ifs at hx <;> simp at hx
    rw [← hP]; exact hgen P
  rw [h1]
  apply Finset.card_bij (fun e _ => e.1.val * n + e.2.val)
  · intro ⟨i, j⟩ he
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hlt : i.val * n + j.val < n * n := by
      have h1' : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
      rw [Nat.succ_mul] at h1'; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, he⟩
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i₁)
    have hmod : (i₁.val * n + j₁.val) % n = j₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt]
    have hmod2 : (i₂.val * n + j₂.val) % n = j₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
    have hj : j₁ = j₂ := Fin.ext (by rw [← hmod, h, hmod2])
    have hi : i₁ = i₂ := Fin.ext (by
      have := congrArg (· / n) h
      rw [Nat.mul_comm i₁.val n, Nat.mul_comm i₂.val n,
          Nat.mul_add_div hn, Nat.mul_add_div hn,
          Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt] at this
      omega)
    exact Prod.ext hi hj
  · intro idx hidx
    obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hidx
    have hlt := Finset.mem_range.mp hr
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hlt
      · exact hp
    let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
    have hij : i.val * n + j.val = idx := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hij]; exact hm⟩, hij⟩

private lemma subMatrix3_eq_some {n : ℕ} {P R R' : Bits}
    (hP : P.length = n * n) (hR : R.length = n * n) (h : subMatrix3 P R = some R') :
    R'.length = n * n ∧ (edgesOf n P).card = 3 ∧
      edgesOf n P ⊆ edgesOf n R ∧ edgesOf n R' = edgesOf n R \ edgesOf n P := by
  unfold subMatrix3 at h
  have h0 : (0 : ℕ) = min 4 0 := rfl
  rw [h0, subMatrixAux_spec] at h
  split_ifs at h with hcond
  · simp only [Nat.zero_add, List.reverse_nil, List.nil_append] at h
    rcases hc : min 4 (P.count true) with _ | _ | _ | _ | c4
    · simp [hc] at h
    · simp [hc] at h
    · simp [hc] at h
    · simp only [hc, Option.some.injEq] at h
      subst h
      have hcnt : P.count true = 3 := by omega
      have hlen' : (List.zipWith (fun bp br => br && !bp) P R).length = n * n := by
        simp [hP, hR]
      refine ⟨hlen', by rw [edgesOf_card_eq_count hP, hcnt], ?_, ?_⟩
      · intro ⟨i, j⟩ he
        simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have hlt : i.val * n + j.val < P.length := by
          rw [hP]
          have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
          rw [Nat.succ_mul] at h1; omega
        exact hcond.2 _ hlt he
      · ext ⟨i, j⟩
        simp only [edgesOf, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : i.val * n + j.val < n * n := by
          have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
          rw [Nat.succ_mul] at h1; omega
        rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hlt),
            List.getElem_zipWith,
            List.getD_eq_getElem _ _ (by rw [hR]; exact hlt),
            List.getD_eq_getElem _ _ (by rw [hP]; exact hlt)]
        cases R[i.val * n + j.val] <;> cases P[i.val * n + j.val] <;> simp
    · rw [hc] at h; simp at h

private lemma subMatrix3_of_subset {n : ℕ} {p E : Finset (Edge n)}
    (hp3 : p.card = 3) (hsub : p ⊆ E) :
    subMatrix3 (adjBits n p) (adjBits n E) = some (adjBits n (E \ p)) := by
  unfold subMatrix3
  have h0 : (0 : ℕ) = min 4 0 := rfl
  rw [h0, subMatrixAux_spec]
  have hlenP := adjBits_length n p
  have hlenE := adjBits_length n E
  have hcond : (adjBits n p).length = (adjBits n E).length ∧
      ∀ k < (adjBits n p).length, (adjBits n p).getD k false = true → (adjBits n E).getD k false = true := by
    refine ⟨by rw [hlenP, hlenE], fun k hk hp => ?_⟩
    rw [hlenP] at hk
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hk
      · exact hpos
    let i : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    have hij : i.val * n + j.val = k := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    rw [← hij, adjBits_getD] at hp ⊢
    simp only [decide_eq_true_eq] at hp ⊢
    exact hsub hp
  rw [if_pos hcond]
  have hcnt : (adjBits n p).count true = 3 := by
    rw [← edgesOf_card_eq_count hlenP, edgesOf_adjBits, hp3]
  simp only [Nat.zero_add, hcnt, List.reverse_nil, List.nil_append]
  have hmin : min 4 3 = 3 := rfl
  rw [hmin]
  change some (List.zipWith (fun bp br => br && !bp) (adjBits n p) (adjBits n E)) = some (adjBits n (E \ p))
  congr 1
  apply List.ext_getElem
  · simp [hlenP, hlenE, adjBits_length]
  · intro k hk1 hk2
    have hlt : k < n * n := by rwa [adjBits_length] at hk2
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hlt
      · exact hpos
    let i : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    have hij : i.val * n + j.val = k := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    rw [List.getElem_zipWith]
    have hp' : (adjBits n p)[k]'(by rw [hlenP]; exact hlt) = decide ((i, j) ∈ p) := by
      rw [← List.getD_eq_getElem _ _ (by rw [hlenP]; exact hlt), ← hij, adjBits_getD]
    have hE' : (adjBits n E)[k]'(by rw [hlenE]; exact hlt) = decide ((i, j) ∈ E) := by
      rw [← List.getD_eq_getElem _ _ (by rw [hlenE]; exact hlt), ← hij, adjBits_getD]
    have hD' : (adjBits n (E \ p))[k]'hk2 = decide ((i, j) ∈ E \ p) := by
      rw [← List.getD_eq_getElem _ _ hk2, ← hij, adjBits_getD]
    rw [hp', hE', hD']
    by_cases h1 : (i, j) ∈ E <;> by_cases h2 : (i, j) ∈ p <;> simp [h1, h2]

private def checkWitnessAux (n : ℕ) (hn : 0 < n) : Bits → ℕ → Bits → Bool
  | R, _, [] => R.all (fun b => !b)
  | R, t, w =>
      if hlen : n * n ≤ w.length then
        let P := w.take (n * n)
        let w' := w.drop (n * n)
        match subMatrix3 P R with
        | none => false
        | some R' =>
            let cost := incidentCount n P
            if cost ≤ t then
              have : w'.length < w.length := by
                simp only [w', List.length_drop]
                have hnn : 0 < n * n := Nat.mul_pos hn hn
                omega
              checkWitnessAux n hn R' (t - cost) w'
            else false
      else false
termination_by _ _ w => w.length

private def checkWitness (n : ℕ) (R : Bits) (t : ℕ) (w : Bits) : Bool :=
  if hn : 0 < n then checkWitnessAux n hn R t w else w.isEmpty

private lemma edgesOf_eq_empty_of_all_false {n : ℕ} {R : Bits} (hR : R.length = n * n)
    (hall : R.all (fun b => !b) = true) : edgesOf n R = ∅ := by
  ext ⟨i, j⟩
  simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have hlt : i.val * n + j.val < R.length := by
    rw [hR]
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h1; omega
  rw [List.getD_eq_getElem _ _ hlt]
  have hmem := List.all_eq_true.mp hall _ (List.getElem_mem hlt)
  simp at hmem; simp [hmem]

private lemma checkWitness_sound {n : ℕ} {R w : Bits} {t : ℕ}
    (hR : R.length = n * n) (h : checkWitness n R t w = true) :
    admitsPartition (edgesOf n R) t := by
  unfold checkWitness at h
  split_ifs at h with hn
  · generalize hlenw : w.length = L
    induction L using Nat.strong_induction_on generalizing R t w with
    | h L ih =>
      cases w with
      | nil =>
        simp only [checkWitnessAux] at h
        refine ⟨∅, by simp, by simp, ?_, by simp⟩
        simp [edgesOf_eq_empty_of_all_false hR h]
      | cons b ws =>
        unfold checkWitnessAux at h
        split_ifs at h with hle
        · cases hs : subMatrix3 ((b :: ws).take (n * n)) R with
          | none => simp [hs] at h
          | some R' =>
            simp only [hs] at h
            split_ifs at h with hcost
            · have hPlen : ((b :: ws).take (n * n)).length = n * n := by
                rw [List.length_take, Nat.min_eq_left hle]
              obtain ⟨hR'len, hP3, hPsub, hR'eq⟩ := subMatrix3_eq_some hPlen hR hs
              have hnn : 0 < n * n := Nat.mul_pos hn hn
              have hdrop_lt : ((b :: ws).drop (n * n)).length < L := by
                rw [← hlenw, List.length_drop]; omega
              obtain ⟨parts', hcard', hdisj', hbi', hsum'⟩ :=
                ih _ hdrop_lt hR'len h rfl
              let Pset := edgesOf n ((b :: ws).take (n * n))
              have hPnotmem : Pset ∉ parts' := by
                intro hmem
                have hPne : Pset.Nonempty := Finset.card_pos.mp (by change 0 < (edgesOf n _).card; omega)
                obtain ⟨e, he⟩ := hPne
                have heR' : e ∈ edgesOf n R' := by
                  rw [← hbi']; exact Finset.mem_biUnion.mpr ⟨Pset, hmem, he⟩
                rw [hR'eq] at heR'
                exact (Finset.mem_sdiff.mp heR').2 he
              refine ⟨insert Pset parts', ?_, ?_, ?_, ?_⟩
              · intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq'
                · exact hP3
                · exact hcard' q hq'
              · intro p hp q hq hpq
                rcases Finset.mem_insert.mp hp with rfl | hp' <;>
                rcases Finset.mem_insert.mp hq with rfl | hq'
                · exact absurd rfl hpq
                · rw [Finset.disjoint_left]
                  intro e heP heq
                  have heR' : e ∈ edgesOf n R' := by
                    rw [← hbi']; exact Finset.mem_biUnion.mpr ⟨q, hq', heq⟩
                  rw [hR'eq] at heR'
                  exact (Finset.mem_sdiff.mp heR').2 heP
                · rw [Finset.disjoint_right]
                  intro e heP hep
                  have heR' : e ∈ edgesOf n R' := by
                    rw [← hbi']; exact Finset.mem_biUnion.mpr ⟨p, hp', hep⟩
                  rw [hR'eq] at heR'
                  exact (Finset.mem_sdiff.mp heR').2 heP
                · exact hdisj' p hp' q hq' hpq
              · rw [Finset.biUnion_insert, id, hbi', hR'eq, Finset.union_sdiff_of_subset hPsub]
              · have hle_t : incidentCount n ((b :: ws).take (n * n)) ≤ t := hcost
                have hPeq : incidentCount n ((b :: ws).take (n * n)) = (incidentVertices Pset).card :=
                  incidentCount_eq hPlen
                rw [Finset.sum_insert hPnotmem]
                omega
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨∅, by simp, by simp, ?_, by simp⟩
    ext ⟨i, _⟩; exact Fin.elim0 i

private lemma checkWitness_complete {n : ℕ} {E : Finset (Edge n)} {t : ℕ}
    (hadm : admitsPartition E t) :
    ∃ w : Bits, w.length ≤ (n * n) * (n * n) ∧ checkWitness n (adjBits n E) t w = true := by
  by_cases hn : 0 < n
  · obtain ⟨parts, hcard, hdisj, hbi, hsum⟩ := hadm
    have hparts_le : parts.card ≤ n * n := by
      have hsub : parts.card ≤ E.card := by
        rw [← hbi]
        have hbu : (parts.biUnion id).card = ∑ p ∈ parts, p.card :=
          Finset.card_biUnion (fun p hp q hq hpq => hdisj p hp q hq hpq)
        rw [hbu]
        have h1 : ∀ p ∈ parts, 1 ≤ p.card := fun p hp => by have := hcard p hp; omega
        calc parts.card = ∑ _p ∈ parts, 1 := by simp
          _ ≤ ∑ p ∈ parts, p.card := Finset.sum_le_sum h1
      have hE : E.card ≤ n * n := by
        calc E.card ≤ (Finset.univ : Finset (Edge n)).card := Finset.card_le_univ E
          _ = n * n := by simp
      exact hsub.trans hE
    have hbuild : ∀ (m : ℕ) (ps : Finset (Finset (Edge n))) (E' : Finset (Edge n)) (t' : ℕ),
        ps.card = m →
        (∀ p ∈ ps, p.card = 3) →
        (∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint p q) →
        ps.biUnion id = E' →
        (∑ p ∈ ps, (incidentVertices p).card) ≤ t' →
        ∃ w : Bits, w.length = m * (n * n) ∧ checkWitnessAux n hn (adjBits n E') t' w = true := by
      intro m
      induction m with
      | zero =>
        intro ps E' t' hm _ _ hbi' _
        have hps : ps = ∅ := Finset.card_eq_zero.mp hm
        subst hps
        have hE' : E' = ∅ := by simpa using hbi'.symm
        subst hE'
        refine ⟨[], by simp, ?_⟩
        simp only [checkWitnessAux, List.all_eq_true]
        intro b hb
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
        have hlt : k < n * n := by rwa [adjBits_length] at hk
        let i : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
        have hij : i.val * n + j.val = k := by
          dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
        have hg : (adjBits n ∅)[k]'hk = decide ((i, j) ∈ (∅ : Finset (Edge n))) := by
          rw [← List.getD_eq_getElem _ _ hk, ← hij, adjBits_getD]
        simp [hg]
      | succ m ih =>
        intro ps E' t' hm hcard' hdisj' hbi' hsum'
        have hne : ps.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hp⟩ := hne
        let ps' := ps.erase p
        have hm' : ps'.card = m := by rw [Finset.card_erase_of_mem hp, hm]; omega
        have hpsub : p ⊆ E' := by
          rw [← hbi']; intro e he; exact Finset.mem_biUnion.mpr ⟨p, hp, he⟩
        have hbi_rest : ps'.biUnion id = E' \ p := by
          ext e
          simp only [ps', Finset.mem_biUnion, Finset.mem_erase, id, Finset.mem_sdiff]
          rw [← hbi', Finset.mem_biUnion]
          constructor
          · rintro ⟨q, ⟨hqp, hq⟩, heq⟩
            refine ⟨⟨q, hq, heq⟩, fun hep => ?_⟩
            exact Finset.disjoint_left.mp (hdisj' p hp q hq hqp.symm) hep heq
          · rintro ⟨⟨q, hq, heq⟩, hnep⟩
            exact ⟨q, ⟨fun hqp => hnep (hqp ▸ heq), hq⟩, heq⟩
        have hsum_split : (incidentVertices p).card + ∑ q ∈ ps', (incidentVertices q).card =
            ∑ q ∈ ps, (incidentVertices q).card :=
          Finset.add_sum_erase ps (fun q => (incidentVertices q).card) hp
        have hcost_le : (incidentVertices p).card ≤ t' := by omega
        obtain ⟨w', hw'len, hw'ok⟩ := ih ps' (E' \ p) (t' - (incidentVertices p).card) hm'
          (fun q hq => hcard' q (Finset.mem_of_mem_erase hq))
          (fun q hq r hr hqr => hdisj' q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr) hqr)
          hbi_rest (by omega)
        let w := adjBits n p ++ w'
        have hwlen : w.length = (m + 1) * (n * n) := by
          simp only [w, List.length_append, adjBits_length, hw'len, Nat.succ_mul]; omega
        have hwne : w ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [hwlen, List.length_nil] at this
          have hnn : 0 < n * n := Nat.mul_pos hn hn
          nlinarith
        refine ⟨w, hwlen, ?_⟩
        cases hw : w with
        | nil => exact absurd hw hwne
        | cons b bs =>
          have hle : n * n ≤ (b :: bs).length := by rw [← hw, hwlen, Nat.succ_mul]; omega
          unfold checkWitnessAux
          rw [dif_pos hle]
          have htake : (b :: bs).take (n * n) = adjBits n p := by
            rw [← hw]; simp only [w]; rw [← adjBits_length n p]; exact List.take_left
          have hdrop : (b :: bs).drop (n * n) = w' := by
            rw [← hw]; simp only [w]; rw [← adjBits_length n p]; exact List.drop_left
          rw [htake]; dsimp only
          rw [subMatrix3_of_subset (hcard' p hp) hpsub]
          dsimp only
          have hic : incidentCount n (adjBits n p) = (incidentVertices p).card := by
            rw [incidentCount_eq (adjBits_length n p), edgesOf_adjBits]
          rw [hic, if_pos hcost_le, hdrop]
          exact hw'ok
    obtain ⟨w, hwlen, hwok⟩ := hbuild parts.card parts E t rfl hcard hdisj hbi hsum
    refine ⟨w, ?_, ?_⟩
    · rw [hwlen]; exact Nat.mul_le_mul_right (n * n) hparts_le
    · unfold checkWitness; rw [dif_pos hn]; exact hwok
  · refine ⟨[], by simp, ?_⟩
    unfold checkWitness; rw [dif_neg hn]; rfl

private def verifyBool (p : Bits × Bits) : Bool :=
  match parseX p.1 with
  | none => false
  | some (n, M, tbits) =>
      checkUpperTri n M && checkCubic n M && checkWitness n M (bitsVal tbits) p.2

private theorem verifyBool_spec (x : Bits) :
    x ∈ yesInstances ↔ ∃ w : Bits, w.length ≤ 1 * (x.length + 1) ^ 2 ∧ verifyBool (x, w) = true := by
  constructor
  · rintro ⟨n, edges, t, rfl, hcub, hadm⟩
    obtain ⟨w, hwlen, hwok⟩ := checkWitness_complete hadm
    have hnn_le : n * n ≤ (encode n edges t).length := by
      unfold encode
      simp only [List.length_append]
      have := adjBits_length n edges
      change _ ≤ _ + (adjBits n edges).length + _
      omega
    refine ⟨w, ?_, ?_⟩
    · have h1 : (n * n) * (n * n) ≤ ((encode n edges t).length + 1) ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    · unfold verifyBool
      rw [parseX_encode]
      dsimp only
      rw [bitsVal_nat_bits]
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, hwok⟩
      · rw [checkUpperTri_iff (adjBits_length n edges), edgesOf_adjBits]; exact hcub.1
      · rw [checkCubic_iff (adjBits_length n edges), edgesOf_adjBits]; exact hcub.2
  · rintro ⟨w, _, hv⟩
    unfold verifyBool at hv
    cases hp : parseX x with
    | none => simp [hp] at hv
    | some q =>
      rcases q with ⟨n, M, tbits⟩
      simp only [hp, Bool.and_eq_true] at hv
      obtain ⟨⟨hut, hcu⟩, hwi⟩ := hv
      obtain ⟨hMlen, _, hx⟩ := parseX_eq_some hp
      refine ⟨n, edgesOf n M, bitsVal tbits, hx, ?_, ?_⟩
      · exact ⟨(checkUpperTri_iff hMlen).mp hut, (checkCubic_iff hMlen).mp hcu⟩
      · exact checkWitness_sound hMlen hwi

end PureVerify

-- ============================================================================
-- PART 3: Stack Machine Primitives and Subroutines
-- ============================================================================

section StackMachine

private inductive Stk where
  | inp | out | sx | sw | sn | sn2 | sM | sT | sP | sbak | uA | uB | uC | uD | uE
  deriving DecidableEq

private def stkToFin : Stk → Fin 15
  | .inp => 0 | .out => 1 | .sx => 2 | .sw => 3 | .sn => 4
  | .sn2 => 5 | .sM => 6 | .sT => 7 | .sP => 8 | .sbak => 9
  | .uA => 10 | .uB => 11 | .uC => 12 | .uD => 13 | .uE => 14

private def finToStk : Fin 15 → Stk
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .out | ⟨2, _⟩ => .sx | ⟨3, _⟩ => .sw | ⟨4, _⟩ => .sn
  | ⟨5, _⟩ => .sn2 | ⟨6, _⟩ => .sM | ⟨7, _⟩ => .sT | ⟨8, _⟩ => .sP | ⟨9, _⟩ => .sbak
  | ⟨10, _⟩ => .uA | ⟨11, _⟩ => .uB | ⟨12, _⟩ => .uC | ⟨13, _⟩ => .uD | ⟨14, _⟩ => .uE

private local instance : Fintype Stk :=
  Fintype.ofEquiv (Fin 15)
    { toFun := finToStk
      invFun := stkToFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private structure Reg where
  b1 : Bool
  b2 : Bool
  flag : Bool
  ok : Bool
  cnt : Fin 5
  deriving DecidableEq

private local instance : Fintype Reg :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Fin 5)
    { toFun := fun ⟨b1, b2, f, o, c⟩ => ⟨b1, b2, f, o, c⟩
      invFun := fun r => ⟨r.b1, r.b2, r.flag, r.ok, r.cnt⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

private def r0 : Reg := ⟨false, false, false, true, 0⟩

private abbrev MProg := Prog Stk Reg
private abbrev Stks := Stk → List Bool

private def incFin5 (c : Fin 5) (b : Bool) : Fin 5 :=
  if b then
    if h : c.val + 1 < 5 then ⟨c.val + 1, h⟩ else ⟨4, by decide⟩
  else c

private lemma incFin5_val (c : Fin 5) (b : Bool) :
    (incFin5 c b).val = inc4 c.val b := by
  unfold incFin5 inc4
  cases b
  · rfl
  · simp only [↓reduceIte]
    split_ifs with h <;> dsimp only <;> omega

private lemma update_other {S : Stks} {a b : Stk} (hab : a ≠ b) (v : List Bool) :
    Function.update S a v b = S b := Function.update_of_ne hab.symm v S

private lemma update_self (S : Stks) (a : Stk) (v : List Bool) :
    Function.update S a v a = v := Function.update_self a v S

private lemma update_comm {S : Stks} {a b : Stk} (hab : a ≠ b) (va vb : List Bool) :
    Function.update (Function.update S a va) b vb =
    Function.update (Function.update S b vb) a va :=
  Function.update_comm hab va vb S

private lemma update_idem (S : Stks) (a : Stk) (v1 v2 : List Bool) :
    Function.update (Function.update S a v1) a v2 = Function.update S a v2 := by
  ext k; by_cases h : k = a <;> simp [h]

private lemma update_eq_self (S : Stks) (a : Stk) :
    Function.update S a (S a) = S := Function.update_eq_self a S

-- 1. Peek non-empty into `flag`
private def peekNE (k : Stk) : MProg :=
  .peek k (fun r ob => { r with flag := ob.isSome })

-- 2. Clear stack `k`
private def clearStk (k : Stk) : MProg :=
  .seq (peekNE k)
    (.while (fun r => r.flag)
      (.seq (.pop k (fun r _ => r)) (peekNE k)))

private lemma clearStk_exec (k : Stk) :
    ∀ (L : List Bool) (r : Reg) (S : Stks),
      S k = L →
      ExecBound (clearStk k) (r, S) (3 * L.length + 2)
        ({ r with flag := false }, Function.update S k []) := by
  intro L
  have hloop : ∀ (L : List Bool) (r : Reg) (S : Stks),
      S k = L → r.flag = L.head?.isSome →
      ExecBound (.while (fun r => r.flag) (.seq (.pop k (fun r _ => r)) (peekNE k)))
        (r, S) (3 * L.length + 1)
        ({ r with flag := false }, Function.update S k []) := by
    intro L
    induction L with
    | nil =>
      intro r S hSk hrf
      have hrf0 : r.flag = false := by simpa using hrf
      have hreq : ({ r with flag := false } : Reg) = r := by cases r; simp_all
      have hSeq : Function.update S k [] = S := by rw [← hSk, update_eq_self]
      rw [hreq, hSeq]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons b bs ih =>
      intro r S hSk hrf
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop k (fun r _ => r) r S
      rw [hSk] at h1
      simp only [List.tail_cons] at h1
      have h2 := eb_peek k (fun r ob => { r with flag := ob.isSome }) r (Function.update S k bs)
      rw [update_self] at h2
      have h3 := ih { r with flag := bs.head?.isSome } (Function.update S k bs) (update_self _ _ _) rfl
      rw [update_idem] at h3
      exact eb_mono (eb_while_true hrf1 (eb_seq h1 h2) h3) (by simp; omega)
  intro r S hSk
  have h0 := eb_peek k (fun r ob => { r with flag := ob.isSome }) r S
  rw [hSk] at h0
  exact eb_mono (eb_seq h0 (hloop L { r with flag := L.head?.isSome } S hSk rfl)) (by omega)

-- 3. Reverse-move `a` onto `b` (requires `a ≠ b`)
private def revMove (a b : Stk) : MProg :=
  .seq (peekNE a)
    (.while (fun r => r.flag)
      (.seq (.pop a (fun r ob => { r with b1 := ob.getD false }))
        (.seq (.push b (fun r => r.b1)) (peekNE a))))

private lemma revMove_exec {a b : Stk} (hab : a ≠ b) :
    ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L →
      ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.b2 = r.b2 ∧ r'.flag = false ∧
        ExecBound (revMove a b) (r, S) (4 * L.length + 2)
          (r', Function.update (Function.update S a []) b (L.reverse ++ S b)) := by
  have hloop : ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L → r.flag = L.head?.isSome →
      ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.b2 = r.b2 ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop a (fun r ob => { r with b1 := ob.getD false }))
            (.seq (.push b (fun r => r.b1)) (peekNE a))))
          (r, S) (4 * L.length + 1)
          (r', Function.update (Function.update S a []) b (L.reverse ++ S b)) := by
    intro L
    induction L with
    | nil =>
      intro r S hSa hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, rfl, rfl, rfl, hrf0, ?_⟩
      simp only [List.reverse_nil, List.nil_append]
      rw [← hSa, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons x xs ih =>
      intro r S hSa hrf
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop a (fun r ob => { r with b1 := ob.getD false }) r S
      rw [hSa] at h1
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
      let r1 : Reg := { r with b1 := x }
      let S1 : Stks := Function.update S a xs
      have h2 := eb_push b (fun r => r.b1) r1 S1
      let S2 : Stks := Function.update S1 b (x :: S1 b)
      have hS2a : S2 a = xs := by
        simp only [S2, S1]; rw [update_other hab.symm, update_self]
      have h3 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r1 S2
      rw [hS2a] at h3
      obtain ⟨r', hok, hcnt, hb2, hfl, hrest⟩ := ih { r1 with flag := xs.head?.isSome } S2 hS2a rfl
      refine ⟨r', hok, hcnt, hb2, hfl, ?_⟩
      have hSeq : Function.update (Function.update S2 a []) b (xs.reverse ++ S2 b) =
          Function.update (Function.update S a []) b ((x :: xs).reverse ++ S b) := by
        have hS2b : S2 b = x :: S b := by
          simp only [S2, S1]; rw [update_self, update_other hab]
        rw [hS2b, List.reverse_cons, List.append_assoc, List.singleton_append]
        ext k
        by_cases hkb : k = b
        · subst hkb; simp
        · by_cases hka : k = a
          · subst hka; simp [hab]
          · simp [S2, S1, hkb, hka]
      rw [← hSeq]
      exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 h3)) hrest) (by simp; omega)
  intro L r S hSa
  have h0 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r S
  rw [hSa] at h0
  obtain ⟨r', hok, hcnt, hb2, hfl, h1⟩ := hloop L { r with flag := L.head?.isSome } S hSa rfl
  exact ⟨r', hok, hcnt, hb2, hfl, eb_mono (eb_seq h0 h1) (by omega)⟩

-- 4. Copy-move `a` into both `b` and `c` (reversing onto both; `a, b, c` pairwise distinct)
private def copyMove (a b c : Stk) : MProg :=
  .seq (peekNE a)
    (.while (fun r => r.flag)
      (.seq (.pop a (fun r ob => { r with b1 := ob.getD false }))
        (.seq (.push b (fun r => r.b1))
          (.seq (.push c (fun r => r.b1)) (peekNE a)))))

private lemma copyMove_exec {a b c : Stk} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L →
      ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (copyMove a b c) (r, S) (5 * L.length + 2)
          (r', Function.update (Function.update (Function.update S a []) b (L.reverse ++ S b))
                c (L.reverse ++ S c)) := by
  have hloop : ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L → r.flag = L.head?.isSome →
      ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop a (fun r ob => { r with b1 := ob.getD false }))
            (.seq (.push b (fun r => r.b1))
              (.seq (.push c (fun r => r.b1)) (peekNE a)))))
          (r, S) (5 * L.length + 1)
          (r', Function.update (Function.update (Function.update S a []) b (L.reverse ++ S b))
                c (L.reverse ++ S c)) := by
    intro L
    induction L with
    | nil =>
      intro r S hSa hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, rfl, rfl, hrf0, ?_⟩
      simp only [List.reverse_nil, List.nil_append]
      rw [← hSa, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons x xs ih =>
      intro r S hSa hrf
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop a (fun r ob => { r with b1 := ob.getD false }) r S
      rw [hSa] at h1
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
      let r1 : Reg := { r with b1 := x }
      let S1 := Function.update S a xs
      have h2 := eb_push b (fun r => r.b1) r1 S1
      let S2 := Function.update S1 b (x :: S1 b)
      have h3 := eb_push c (fun r => r.b1) r1 S2
      let S3 := Function.update S2 c (x :: S2 c)
      have hS3a : S3 a = xs := by
        simp only [S3, S2, S1]
        rw [update_other hac.symm, update_other hab.symm, update_self]
      have h4 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r1 S3
      rw [hS3a] at h4
      obtain ⟨r', hok, hcnt, hfl, hrest⟩ := ih { r1 with flag := xs.head?.isSome } S3 hS3a rfl
      refine ⟨r', hok, hcnt, hfl, ?_⟩
      have hSeq :
          Function.update (Function.update (Function.update S3 a []) b (xs.reverse ++ S3 b))
            c (xs.reverse ++ S3 c) =
          Function.update (Function.update (Function.update S a []) b ((x :: xs).reverse ++ S b))
            c ((x :: xs).reverse ++ S c) := by
        have hS3b : S3 b = x :: S b := by
          simp only [S3, S2, S1]; rw [update_other hbc.symm, update_self, update_other hab]
        have hS3c : S3 c = x :: S c := by
          simp only [S3, S2, S1]; rw [update_self, update_other hbc, update_other hac]
        rw [hS3b, hS3c, List.reverse_cons, List.append_assoc, List.append_assoc,
            List.singleton_append, List.singleton_append]
        ext k
        by_cases hkc : k = c
        · subst hkc; simp
        · by_cases hkb : k = b
          · subst hkb; simp [hbc]
          · by_cases hka : k = a
            · subst hka; simp [hab, hac]
            · simp [S3, S2, S1, hkc, hkb, hka]
      rw [← hSeq]
      exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) hrest) (by simp; omega)
  intro L r S hSa
  have h0 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r S
  rw [hSa] at h0
  obtain ⟨r', hok, hcnt, hfl, h1⟩ := hloop L { r with flag := L.head?.isSome } S hSa rfl
  exact ⟨r', hok, hcnt, hfl, eb_mono (eb_seq h0 h1) (by omega)⟩

-- 5. Copy `a` onto `b` preserving `a` (requires `S tmp = []`, `a, b, tmp` pairwise distinct)
private def copyPreserve (a b tmp : Stk) : MProg :=
  .seq (revMove a tmp) (copyMove tmp a b)

private lemma copyPreserve_exec {a b tmp : Stk} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (r : Reg) (S : Stks) (htmp : S tmp = []) :
    ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (copyPreserve a b tmp) (r, S) (9 * (S a).length + 4)
        (r', Function.update S b (S a ++ S b)) := by
  obtain ⟨r1, hok1, hcnt1, _, _, h1⟩ := revMove_exec hat (S a) r S rfl
  let S1 := Function.update (Function.update S a []) tmp ((S a).reverse ++ S tmp)
  have hS1t : S1 tmp = (S a).reverse := by simp [S1, htmp]
  obtain ⟨r2, hok2, hcnt2, hfl2, h2⟩ := copyMove_exec hat.symm hbt.symm hab (S a).reverse r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, hcnt2.trans hcnt1, hfl2, ?_⟩
  have hSeq :
      Function.update (Function.update (Function.update S1 tmp []) a ((S a).reverse.reverse ++ S1 a))
        b ((S a).reverse.reverse ++ S1 b) =
      Function.update S b (S a ++ S b) := by
    have hS1a : S1 a = [] := by simp [S1, hat]
    have hS1b : S1 b = S b := by simp [S1, hbt, hab.symm]
    rw [hS1a, hS1b, List.reverse_reverse, List.append_nil]
    ext k
    by_cases hkb : k = b
    · subst hkb; simp
    · by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkt : k = tmp
        · subst hkt; simp [hat.symm, hbt.symm, htmp]
        · simp [S1, hkb, hka, hkt]
  rw [← hSeq]
  have hlen : (S a).reverse.length = (S a).length := List.length_reverse
  exact eb_mono (eb_seq h1 h2) (by omega)

-- 6. Move `k` items from `src` to `dst` (reversing onto `dst`), guided by `cntStk` (preserved via `tmp`).
--    Requires `|S cntStk| ≤ |S src|`, `S tmp = []`, pairwise distinct `src, dst, cntStk, tmp`.
private def moveExactRev (src dst cntStk tmp : Stk) : MProg :=
  .seq (peekNE cntStk)
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop cntStk (fun r _ => r))
          (.seq (.push tmp (fun _ => true))
            (.seq (.pop src (fun r ob => { r with b1 := ob.getD false }))
              (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
      (revMove tmp cntStk))

private lemma moveExactRev_exec {src dst cntStk tmp : Stk}
    (hsd : src ≠ dst) (hsc : src ≠ cntStk) (hst : src ≠ tmp)
    (hdc : dst ≠ cntStk) (hdt : dst ≠ tmp) (hct : cntStk ≠ tmp)
    (r : Reg) (S : Stks) (hcnt : S cntStk = List.replicate k true) (htmp : S tmp = [])
    (hle : k ≤ (S src).length) :
    ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (moveExactRev src dst cntStk tmp) (r, S) (10 * k + 5)
        (r', Function.update (Function.update S src ((S src).drop k))
              dst (((S src).take k).reverse ++ S dst)) := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S cntStk = List.replicate m true → r.flag = (List.replicate m true).head?.isSome →
      m ≤ (S src).length →
      ∃ r', r'.ok = r.ok ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop cntStk (fun r _ => r))
            (.seq (.push tmp (fun _ => true))
              (.seq (.pop src (fun r ob => { r with b1 := ob.getD false }))
                (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
          (r, S) (6 * m + 1)
          (r', Function.update
            (Function.update (Function.update (Function.update S cntStk []) tmp (List.replicate m true ++ S tmp))
              src ((S src).drop m))
            dst (((S src).take m).reverse ++ S dst)) := by
    intro m
    induction m with
    | zero =>
      intro r S hc hrf _
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, rfl, rfl, hrf0, ?_⟩
      simp only [List.replicate_zero] at hc
      simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
      rw [← hc, update_eq_self, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ m ih =>
      intro r S hc hrf hle'
      cases hs : S src with
      | nil => rw [hs] at hle'; simp at hle'
      | cons x xs =>
        have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
        have h1 := eb_pop cntStk (fun r _ => r) r S
        rw [hc, List.replicate_succ] at h1
        simp only [List.tail_cons] at h1
        let S1 := Function.update S cntStk (List.replicate m true)
        have h2 := eb_push tmp (fun _ => true) r S1
        let S2 := Function.update S1 tmp (true :: S1 tmp)
        have hS2s : S2 src = x :: xs := by
          simp only [S2, S1]; rw [update_other hst.symm, update_other hsc.symm, hs]
        have h3 := eb_pop src (fun r ob => { r with b1 := ob.getD false }) r S2
        rw [hS2s] at h3
        simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h3
        let r1 : Reg := { r with b1 := x }
        let S3 := Function.update S2 src xs
        have h4 := eb_push dst (fun r => r.b1) r1 S3
        let S4 := Function.update S3 dst (x :: S3 dst)
        have hS4c : S4 cntStk = List.replicate m true := by
          simp only [S4, S3, S2, S1]
          rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
        have h5 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r1 S4
        rw [hS4c] at h5
        have hS4s : S4 src = xs := by
          simp only [S4, S3]; rw [update_other hsd.symm, update_self]
        have hle_xs : m ≤ (S4 src).length := by rw [hS4s]; rw [hs] at hle'; simp at hle'; omega
        obtain ⟨r', hok, hcnt', hfl, hrest⟩ :=
          ih { r1 with flag := (List.replicate m true).head?.isSome } S4 hS4c rfl hle_xs
        refine ⟨r', hok, hcnt', hfl, ?_⟩
        have hSeq :
            Function.update (Function.update (Function.update (Function.update S4 cntStk [])
              tmp (List.replicate m true ++ S4 tmp)) src ((S4 src).drop m))
              dst (((S4 src).take m).reverse ++ S4 dst) =
            Function.update (Function.update (Function.update (Function.update S cntStk [])
              tmp (List.replicate (m + 1) true ++ S tmp)) src ((S src).drop (m + 1)))
              dst (((S src).take (m + 1)).reverse ++ S dst) := by
          have hS4t : S4 tmp = true :: S tmp := by
            simp only [S4, S3, S2, S1]
            rw [update_other hdt, update_other hst, update_self, update_other hct]
          have hS4d : S4 dst = x :: S dst := by
            simp only [S4, S3, S2, S1]
            rw [update_self, update_other hsd, update_other hdt.symm, update_other hdc.symm]
          rw [hS4s, hS4t, hS4d, hs, List.drop_succ_cons, List.take_succ_cons,
              List.reverse_cons, List.append_assoc, List.singleton_append]
          have hrep : List.replicate m true ++ true :: S tmp = List.replicate (m + 1) true ++ S tmp := by
            rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
          rw [hrep]
          ext q
          by_cases hqd : q = dst
          · subst hqd; simp
          · by_cases hqs : q = src
            · subst hqs; simp [hsd]
            · by_cases hqt : q = tmp
              · subst hqt; simp [hst.symm, hdt.symm]
              · by_cases hqc : q = cntStk
                · subst hqc; simp [hsc.symm, hdc.symm, hct]
                · simp [S4, S3, S2, S1, hqd, hqs, hqt, hqc]
        rw [← hs, ← hSeq]
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest)
          (by omega)
  have h0 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r S
  rw [hcnt] at h0
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop k { r with flag := (List.replicate k true).head?.isSome } S hcnt rfl hle
  let S1 := Function.update (Function.update (Function.update (Function.update S cntStk [])
    tmp (List.replicate k true ++ S tmp)) src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst)
  have hS1t : S1 tmp = List.replicate k true := by
    simp only [S1, htmp, List.append_nil]; rw [update_other hdt, update_other hst, update_self]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hct.symm (List.replicate k true) r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, hcnt2.trans hcnt1, hfl2, ?_⟩
  have hSeq :
      Function.update (Function.update S1 tmp []) cntStk ((List.replicate k true).reverse ++ S1 cntStk) =
      Function.update (Function.update S src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst) := by
    have hS1c : S1 cntStk = [] := by
      simp only [S1]; rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
    rw [hS1c, List.reverse_replicate, List.append_nil]
    ext q
    by_cases hqc : q = cntStk
    · subst hqc; simp [hsc.symm, hdc.symm, hcnt]
    · by_cases hqt : q = tmp
      · subst hqt; simp [hst.symm, hdt.symm, hct.symm, htmp]
      · by_cases hqd : q = dst
        · subst hqd; simp [S1, hqc, hqt]
        · by_cases hqs : q = src
          · subst hqs; simp [S1, hqc, hqt, hsd]
          · simp [S1, hqc, hqt, hqd, hqs]
  rw [← hSeq]
  have hrl : (List.replicate k true).length = k := List.length_replicate
  exact eb_mono (eb_seq h0 (eb_seq h1 h2)) (by omega)

-- 7. Check all false on `a` (preserving `a`, using `tmp` empty), sets `r.ok := r.ok && (S a).all (!·)`
private def checkAllFalse (a tmp : Stk) : MProg :=
  .seq (peekNE a)
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop a (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }))
          (.seq (.push tmp (fun r => r.b1)) (peekNE a))))
      (revMove tmp a))

private lemma checkAllFalse_exec {a tmp : Stk} (hat : a ≠ tmp)
    (r : Reg) (S : Stks) (htmp : S tmp = []) :
    ∃ r', r'.ok = (r.ok && (S a).all (fun b => !b)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (checkAllFalse a tmp) (r, S) (8 * (S a).length + 5) (r', S) := by
  have hloop : ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L → r.flag = L.head?.isSome →
      ∃ r', r'.ok = (r.ok && L.all (fun b => !b)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop a (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }))
            (.seq (.push tmp (fun r => r.b1)) (peekNE a))))
          (r, S) (4 * L.length + 1)
          (r', Function.update (Function.update S a []) tmp (L.reverse ++ S tmp)) := by
    intro L
    induction L with
    | nil =>
      intro r S hSa hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, by simp, rfl, hrf0, ?_⟩
      simp only [List.reverse_nil, List.nil_append]
      rw [← hSa, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons x xs ih =>
      intro r S hSa hrf
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop a (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }) r S
      rw [hSa] at h1
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
      let r1 : Reg := { r with b1 := x, ok := r.ok && !x }
      let S1 := Function.update S a xs
      have h2 := eb_push tmp (fun r => r.b1) r1 S1
      let S2 := Function.update S1 tmp (x :: S1 tmp)
      have hS2a : S2 a = xs := by simp [S2, S1, hat]
      have h3 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r1 S2
      rw [hS2a] at h3
      obtain ⟨r', hok, hcnt, hfl, hrest⟩ := ih { r1 with flag := xs.head?.isSome } S2 hS2a rfl
      refine ⟨r', ?_, hcnt, hfl, ?_⟩
      · simp only [r1, List.all_cons, Bool.and_assoc] at hok ⊢; exact hok
      · have hSeq : Function.update (Function.update S2 a []) tmp (xs.reverse ++ S2 tmp) =
            Function.update (Function.update S a []) tmp ((x :: xs).reverse ++ S tmp) := by
          have hS2t : S2 tmp = x :: S tmp := by simp [S2, S1, hat.symm]
          rw [hS2t, List.reverse_cons, List.append_assoc, List.singleton_append]
          ext q
          by_cases hqt : q = tmp
          · subst hqt; simp
          · by_cases hqa : q = a
            · subst hqa; simp [hat]
            · simp [S2, S1, hqt, hqa]
        rw [← hSeq]
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 h3)) hrest) (by simp; omega)
  have h0 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r S
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop (S a) { r with flag := (S a).head?.isSome } S rfl rfl
  let S1 := Function.update (Function.update S a []) tmp ((S a).reverse ++ S tmp)
  have hS1t : S1 tmp = (S a).reverse := by simp [S1, htmp]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hat.symm (S a).reverse r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, hcnt2.trans hcnt1, hfl2, ?_⟩
  have hSeq : Function.update (Function.update S1 tmp []) a ((S a).reverse.reverse ++ S1 a) = S := by
    have hS1a : S1 a = [] := by simp [S1, hat]
    rw [hS1a, List.reverse_reverse, List.append_nil]
    ext q
    by_cases hqa : q = a
    · subst hqa; simp
    · by_cases hqt : q = tmp
      · subst hqt; simp [hat.symm, htmp]
      · simp [S1, hqa, hqt]
  rw [hSeq] at h2
  have hrl : (S a).reverse.length = (S a).length := List.length_reverse
  exact eb_mono (eb_seq h0 (eb_seq h1 h2)) (by omega)

-- 8. Check `isCanonBits (S a)` (preserving `a`, using `tmp` empty), sets `r.ok := isCanonBits (S a)`
private def checkCanon (a tmp : Stk) : MProg :=
  .seq (.load (fun r => { r with ok := true }))
    (.seq (peekNE a)
      (.seq
        (.while (fun r => r.flag)
          (.seq (.pop a (fun r ob => { r with b1 := ob.getD false, ok := ob.getD true }))
            (.seq (.push tmp (fun r => r.b1)) (peekNE a))))
        (revMove tmp a)))

private lemma checkCanon_exec {a tmp : Stk} (hat : a ≠ tmp)
    (r : Reg) (S : Stks) (htmp : S tmp = []) :
    ∃ r', r'.ok = isCanonBits (S a) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (checkCanon a tmp) (r, S) (8 * (S a).length + 6) (r', S) := by
  have hloop : ∀ (L : List Bool) (r : Reg) (S : Stks),
      S a = L → r.flag = L.head?.isSome →
      ∃ r', r'.ok = (L.getLast?.getD r.ok) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop a (fun r ob => { r with b1 := ob.getD false, ok := ob.getD true }))
            (.seq (.push tmp (fun r => r.b1)) (peekNE a))))
          (r, S) (4 * L.length + 1)
          (r', Function.update (Function.update S a []) tmp (L.reverse ++ S tmp)) := by
    intro L
    induction L with
    | nil =>
      intro r S hSa hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, by simp, rfl, hrf0, ?_⟩
      simp only [List.reverse_nil, List.nil_append]
      rw [← hSa, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons x xs ih =>
      intro r S hSa hrf
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop a (fun r ob => { r with b1 := ob.getD false, ok := ob.getD true }) r S
      rw [hSa] at h1
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
      let r1 : Reg := { r with b1 := x, ok := x }
      let S1 := Function.update S a xs
      have h2 := eb_push tmp (fun r => r.b1) r1 S1
      let S2 := Function.update S1 tmp (x :: S1 tmp)
      have hS2a : S2 a = xs := by simp [S2, S1, hat]
      have h3 := eb_peek a (fun r ob => { r with flag := ob.isSome }) r1 S2
      rw [hS2a] at h3
      obtain ⟨r', hok, hcnt, hfl, hrest⟩ := ih { r1 with flag := xs.head?.isSome } S2 hS2a rfl
      refine ⟨r', ?_, hcnt, hfl, ?_⟩
      · cases xs with
        | nil => simpa [r1] using hok
        | cons y ys =>
          have hne : (y :: ys).getLast?.isSome := by simp
          cases hl : (y :: ys).getLast? with
          | none => simp [hl] at hne
          | some z =>
            simp only [List.getLast?_cons_cons, hl, Option.getD_some] at hok ⊢
            exact hok
      · have hSeq : Function.update (Function.update S2 a []) tmp (xs.reverse ++ S2 tmp) =
            Function.update (Function.update S a []) tmp ((x :: xs).reverse ++ S tmp) := by
          have hS2t : S2 tmp = x :: S tmp := by simp [S2, S1, hat.symm]
          rw [hS2t, List.reverse_cons, List.append_assoc, List.singleton_append]
          ext q
          by_cases hqt : q = tmp
          · subst hqt; simp
          · by_cases hqa : q = a
            · subst hqa; simp [hat]
            · simp [S2, S1, hqt, hqa]
        rw [← hSeq]
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 h3)) hrest) (by simp; omega)
  have hload := eb_load (fun r : Reg => { r with ok := true }) r S
  have h0 := eb_peek a (fun r ob => { r with flag := ob.isSome }) { r with ok := true } S
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop (S a) { r with ok := true, flag := (S a).head?.isSome } S rfl rfl
  let S1 := Function.update (Function.update S a []) tmp ((S a).reverse ++ S tmp)
  have hS1t : S1 tmp = (S a).reverse := by simp [S1, htmp]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hat.symm (S a).reverse r1 S1 hS1t
  refine ⟨r2, ?_, hcnt2.trans hcnt1, hfl2, ?_⟩
  · rw [hok2, hok1]
    unfold isCanonBits
    cases (S a).getLast? with
    | none => rfl
    | some b => cases b <;> rfl
  · have hSeq : Function.update (Function.update S1 tmp []) a ((S a).reverse.reverse ++ S1 a) = S := by
      have hS1a : S1 a = [] := by simp [S1, hat]
      rw [hS1a, List.reverse_reverse, List.append_nil]
      ext q
      by_cases hqa : q = a
      · subst hqa; simp
      · by_cases hqt : q = tmp
        · subst hqt; simp [hat.symm, htmp]
        · simp [S1, hqa, hqt]
    rw [hSeq] at h2
    have hrl : (S a).reverse.length = (S a).length := List.length_reverse
    exact eb_mono (eb_seq hload (eb_seq h0 (eb_seq h1 h2))) (by omega)

-- 9. Checked exact move: moves up to `k` bits from `src` to `dst` (reversing onto `dst`),
--    preserving `cntStk = replicate k true` (via `tmp = []`), and updating
--    `r.ok := r.ok && decide (k ≤ (S src).length)`.
private def moveExactRevChecked (src dst cntStk tmp : Stk) : MProg :=
  .seq (peekNE cntStk)
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop cntStk (fun r _ => r))
          (.seq (.push tmp (fun _ => true))
            (.seq (peekNE src)
              (.seq
                (.ite (fun r => r.flag)
                  (.seq (.pop src (fun r ob => { r with b1 := ob.getD false }))
                    (.push dst (fun r => r.b1)))
                  (.load (fun r => { r with ok := false })))
                (peekNE cntStk))))))
      (revMove tmp cntStk))

private lemma moveExactRevChecked_exec {src dst cntStk tmp : Stk}
    (hsd : src ≠ dst) (hsc : src ≠ cntStk) (hst : src ≠ tmp)
    (hdc : dst ≠ cntStk) (hdt : dst ≠ tmp) (hct : cntStk ≠ tmp)
    (r : Reg) (S : Stks) (hcnt : S cntStk = List.replicate k true) (htmp : S tmp = []) :
    ∃ r', r'.ok = (r.ok && decide (k ≤ (S src).length)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (moveExactRevChecked src dst cntStk tmp) (r, S) (13 * k + 5)
        (r', Function.update (Function.update S src ((S src).drop k))
              dst (((S src).take k).reverse ++ S dst)) := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S cntStk = List.replicate m true → r.flag = (List.replicate m true).head?.isSome →
      ∃ r', r'.ok = (r.ok && decide (m ≤ (S src).length)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop cntStk (fun r _ => r))
            (.seq (.push tmp (fun _ => true))
              (.seq (peekNE src)
                (.seq
                  (.ite (fun r => r.flag)
                    (.seq (.pop src (fun r ob => { r with b1 := ob.getD false }))
                      (.push dst (fun r => r.b1)))
                    (.load (fun r => { r with ok := false })))
                  (peekNE cntStk))))))
          (r, S) (9 * m + 1)
          (r', Function.update
            (Function.update (Function.update (Function.update S cntStk []) tmp (List.replicate m true ++ S tmp))
              src ((S src).drop m))
            dst (((S src).take m).reverse ++ S dst)) := by
    intro m
    induction m with
    | zero =>
      intro r S hc hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, by simp, rfl, hrf0, ?_⟩
      simp only [List.replicate_zero] at hc
      simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
      rw [← hc, update_eq_self, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ m ih =>
      intro r S hc hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop cntStk (fun r _ => r) r S
      rw [hc, List.replicate_succ] at h1
      simp only [List.tail_cons] at h1
      let S1 := Function.update S cntStk (List.replicate m true)
      have h2 := eb_push tmp (fun _ => true) r S1
      let S2 := Function.update S1 tmp (true :: S1 tmp)
      have hS2s : S2 src = S src := by
        simp only [S2, S1]; rw [update_other hst.symm, update_other hsc.symm]
      have h3 := eb_peek src (fun r ob => { r with flag := ob.isSome }) r S2
      rw [hS2s] at h3
      cases hs : S src with
      | nil =>
        rw [hs] at h3
        simp only [List.head?_nil, Option.isSome_none] at h3
        let r1 : Reg := { r with flag := false }
        have h4 := eb_ite_false (c := fun r : Reg => r.flag)
          (p := .seq (.pop src (fun r ob => { r with b1 := ob.getD false })) (.push dst (fun r => r.b1)))
          (q := .load (fun r => { r with ok := false }))
          rfl (eb_load (fun r : Reg => { r with ok := false }) r1 S2)
        let r2 : Reg := { r1 with ok := false }
        have hS2c : S2 cntStk = List.replicate m true := by
          simp only [S2, S1]; rw [update_other hct.symm, update_self]
        have h5 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r2 S2
        rw [hS2c] at h5
        obtain ⟨r', hok, hcnt', hfl, hrest⟩ :=
          ih { r2 with flag := (List.replicate m true).head?.isSome } S2 hS2c rfl
        refine ⟨r', ?_, hcnt', hfl, ?_⟩
        · simp [r2] at hok; simp [hok]
        · have hSeq :
              Function.update (Function.update (Function.update (Function.update S2 cntStk [])
                tmp (List.replicate m true ++ S2 tmp)) src ((S2 src).drop m))
                dst (((S2 src).take m).reverse ++ S2 dst) =
              Function.update (Function.update (Function.update (Function.update S cntStk [])
                tmp (List.replicate (m + 1) true ++ S tmp)) src ((S src).drop (m + 1)))
                dst (((S src).take (m + 1)).reverse ++ S dst) := by
            have hS2t : S2 tmp = true :: S tmp := by
              simp only [S2, S1]; rw [update_self, update_other hct]
            have hS2d : S2 dst = S dst := by
              simp only [S2, S1]; rw [update_other hdt.symm, update_other hdc.symm]
            rw [hS2s, hs, hS2t, hS2d]
            simp only [List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append]
            have hrep : List.replicate m true ++ true :: S tmp = List.replicate (m + 1) true ++ S tmp := by
              rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
            rw [hrep]
            ext q
            by_cases hqd : q = dst
            · subst hqd; simp
            · by_cases hqs : q = src
              · subst hqs; simp [hsd]
              · by_cases hqt : q = tmp
                · subst hqt; simp [hst.symm, hdt.symm]
                · by_cases hqc : q = cntStk
                  · subst hqc; simp [hsc.symm, hdc.symm, hct]
                  · simp [S2, S1, hqd, hqs, hqt, hqc]
          rw [hs] at hSeq
          rw [← hSeq]
          exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest) (by omega)
      | cons x xs =>
        rw [hs] at h3
        simp only [List.head?_cons, Option.isSome_some] at h3
        let r1 : Reg := { r with flag := true }
        have hp1 := eb_pop src (fun r ob => { r with b1 := ob.getD false }) r1 S2
        rw [hS2s, hs] at hp1
        simp only [List.head?_cons, Option.getD_some, List.tail_cons] at hp1
        let r2 : Reg := { r1 with b1 := x }
        let S3 := Function.update S2 src xs
        have hp2 := eb_push dst (fun r => r.b1) r2 S3
        let S4 := Function.update S3 dst (x :: S3 dst)
        have h4 := eb_ite_true (c := fun r : Reg => r.flag)
          (p := .seq (.pop src (fun r ob => { r with b1 := ob.getD false })) (.push dst (fun r => r.b1)))
          (q := .load (fun r => { r with ok := false }))
          rfl (eb_seq hp1 hp2)
        have hS4c : S4 cntStk = List.replicate m true := by
          simp only [S4, S3, S2, S1]
          rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
        have h5 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r2 S4
        rw [hS4c] at h5
        have hS4s : S4 src = xs := by
          simp only [S4, S3]; rw [update_other hsd.symm, update_self]
        obtain ⟨r', hok, hcnt', hfl, hrest⟩ :=
          ih { r2 with flag := (List.replicate m true).head?.isSome } S4 hS4c rfl
        refine ⟨r', ?_, hcnt', hfl, ?_⟩
        · rw [hS4s] at hok; simp only [r2, r1] at hok; simp [List.length_cons, hok]
        · have hSeq :
              Function.update (Function.update (Function.update (Function.update S4 cntStk [])
                tmp (List.replicate m true ++ S4 tmp)) src ((S4 src).drop m))
                dst (((S4 src).take m).reverse ++ S4 dst) =
              Function.update (Function.update (Function.update (Function.update S cntStk [])
                tmp (List.replicate (m + 1) true ++ S tmp)) src ((S src).drop (m + 1)))
                dst (((S src).take (m + 1)).reverse ++ S dst) := by
            have hS4t : S4 tmp = true :: S tmp := by
              simp only [S4, S3, S2, S1]
              rw [update_other hdt, update_other hst, update_self, update_other hct]
            have hS4d : S4 dst = x :: S dst := by
              simp only [S4, S3, S2, S1]
              rw [update_self, update_other hsd, update_other hdt.symm, update_other hdc.symm]
            rw [hS4s, hS4t, hS4d, hs, List.drop_succ_cons, List.take_succ_cons,
                List.reverse_cons, List.append_assoc, List.singleton_append]
            have hrep : List.replicate m true ++ true :: S tmp = List.replicate (m + 1) true ++ S tmp := by
              rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
            rw [hrep]
            ext q
            by_cases hqd : q = dst
            · subst hqd; simp
            · by_cases hqs : q = src
              · subst hqs; simp [hsd]
              · by_cases hqt : q = tmp
                · subst hqt; simp [hst.symm, hdt.symm]
                · by_cases hqc : q = cntStk
                  · subst hqc; simp [hsc.symm, hdc.symm, hct]
                  · simp [S4, S3, S2, S1, hqd, hqs, hqt, hqc]
          rw [hs] at hSeq
          rw [← hSeq]
          exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest) (by omega)
  have h0 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r S
  rw [hcnt] at h0
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop k { r with flag := (List.replicate k true).head?.isSome } S hcnt rfl
  let S1 := Function.update (Function.update (Function.update (Function.update S cntStk [])
    tmp (List.replicate k true ++ S tmp)) src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst)
  have hS1t : S1 tmp = List.replicate k true := by
    simp only [S1, htmp, List.append_nil]; rw [update_other hdt, update_other hst, update_self]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hct.symm (List.replicate k true) r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, hcnt2.trans hcnt1, hfl2, ?_⟩
  have hSeq :
      Function.update (Function.update S1 tmp []) cntStk ((List.replicate k true).reverse ++ S1 cntStk) =
      Function.update (Function.update S src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst) := by
    have hS1c : S1 cntStk = [] := by
      simp only [S1]; rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
    rw [hS1c, List.reverse_replicate, List.append_nil]
    ext q
    by_cases hqc : q = cntStk
    · subst hqc; simp [hsc.symm, hdc.symm, hcnt]
    · by_cases hqt : q = tmp
      · subst hqt; simp [hst.symm, hdt.symm, hct.symm, htmp]
      · by_cases hqd : q = dst
        · subst hqd; simp [S1, hqc, hqt]
        · by_cases hqs : q = src
          · subst hqs; simp [S1, hqc, hqt, hsd]
          · simp [S1, hqc, hqt, hqd, hqs]
  rw [← hSeq]
  have hrl : (List.replicate k true).length = k := List.length_replicate
  exact eb_mono (eb_seq h0 (eb_seq h1 h2)) (by omega)

-- 10. Exact move checking all moved bits are false (for `checkUpperTriProg`)
private def moveExactRevAllFalse (src dst cntStk tmp : Stk) : MProg :=
  .seq (peekNE cntStk)
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop cntStk (fun r _ => r))
          (.seq (.push tmp (fun _ => true))
            (.seq (.pop src (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }))
              (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
      (revMove tmp cntStk))

private lemma moveExactRevAllFalse_exec {src dst cntStk tmp : Stk}
    (hsd : src ≠ dst) (hsc : src ≠ cntStk) (hst : src ≠ tmp)
    (hdc : dst ≠ cntStk) (hdt : dst ≠ tmp) (hct : cntStk ≠ tmp)
    (r : Reg) (S : Stks) (hcnt : S cntStk = List.replicate k true) (htmp : S tmp = [])
    (hle : k ≤ (S src).length) :
    ∃ r', r'.ok = (r.ok && ((S src).take k).all (fun b => !b)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
      ExecBound (moveExactRevAllFalse src dst cntStk tmp) (r, S) (10 * k + 5)
        (r', Function.update (Function.update S src ((S src).drop k))
              dst (((S src).take k).reverse ++ S dst)) := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S cntStk = List.replicate m true → r.flag = (List.replicate m true).head?.isSome →
      m ≤ (S src).length →
      ∃ r', r'.ok = (r.ok && ((S src).take m).all (fun b => !b)) ∧ r'.cnt = r.cnt ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop cntStk (fun r _ => r))
            (.seq (.push tmp (fun _ => true))
              (.seq (.pop src (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }))
                (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
          (r, S) (6 * m + 1)
          (r', Function.update
            (Function.update (Function.update (Function.update S cntStk []) tmp (List.replicate m true ++ S tmp))
              src ((S src).drop m))
            dst (((S src).take m).reverse ++ S dst)) := by
    intro m
    induction m with
    | zero =>
      intro r S hc hrf _
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, by simp, rfl, hrf0, ?_⟩
      simp only [List.replicate_zero] at hc
      simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
      rw [← hc, update_eq_self, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ m ih =>
      intro r S hc hrf hle'
      cases hs : S src with
      | nil => rw [hs] at hle'; simp at hle'
      | cons x xs =>
        have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
        have h1 := eb_pop cntStk (fun r _ => r) r S
        rw [hc, List.replicate_succ] at h1
        simp only [List.tail_cons] at h1
        let S1 := Function.update S cntStk (List.replicate m true)
        have h2 := eb_push tmp (fun _ => true) r S1
        let S2 := Function.update S1 tmp (true :: S1 tmp)
        have hS2s : S2 src = x :: xs := by
          simp only [S2, S1]; rw [update_other hst.symm, update_other hsc.symm, hs]
        have h3 := eb_pop src (fun r ob => { r with b1 := ob.getD false, ok := r.ok && !(ob.getD false) }) r S2
        rw [hS2s] at h3
        simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h3
        let r1 : Reg := { r with b1 := x, ok := r.ok && !x }
        let S3 := Function.update S2 src xs
        have h4 := eb_push dst (fun r => r.b1) r1 S3
        let S4 := Function.update S3 dst (x :: S3 dst)
        have hS4c : S4 cntStk = List.replicate m true := by
          simp only [S4, S3, S2, S1]
          rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
        have h5 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r1 S4
        rw [hS4c] at h5
        have hS4s : S4 src = xs := by
          simp only [S4, S3]; rw [update_other hsd.symm, update_self]
        have hle_xs : m ≤ (S4 src).length := by rw [hS4s]; rw [hs] at hle'; simp at hle'; omega
        obtain ⟨r', hok, hcnt', hfl, hrest⟩ :=
          ih { r1 with flag := (List.replicate m true).head?.isSome } S4 hS4c rfl hle_xs
        refine ⟨r', ?_, hcnt', hfl, ?_⟩
        · rw [hS4s] at hok; simp only [r1, List.take_succ_cons, List.all_cons, Bool.and_assoc] at hok ⊢
          exact hok
        · have hSeq :
              Function.update (Function.update (Function.update (Function.update S4 cntStk [])
                tmp (List.replicate m true ++ S4 tmp)) src ((S4 src).drop m))
                dst (((S4 src).take m).reverse ++ S4 dst) =
              Function.update (Function.update (Function.update (Function.update S cntStk [])
                tmp (List.replicate (m + 1) true ++ S tmp)) src ((S src).drop (m + 1)))
                dst (((S src).take (m + 1)).reverse ++ S dst) := by
            have hS4t : S4 tmp = true :: S tmp := by
              simp only [S4, S3, S2, S1]
              rw [update_other hdt, update_other hst, update_self, update_other hct]
            have hS4d : S4 dst = x :: S dst := by
              simp only [S4, S3, S2, S1]
              rw [update_self, update_other hsd, update_other hdt.symm, update_other hdc.symm]
            rw [hS4s, hS4t, hS4d, hs, List.drop_succ_cons, List.take_succ_cons,
                List.reverse_cons, List.append_assoc, List.singleton_append]
            have hrep : List.replicate m true ++ true :: S tmp = List.replicate (m + 1) true ++ S tmp := by
              rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
            rw [hrep]
            ext q
            by_cases hqd : q = dst
            · subst hqd; simp
            · by_cases hqs : q = src
              · subst hqs; simp [hsd]
              · by_cases hqt : q = tmp
                · subst hqt; simp [hst.symm, hdt.symm]
                · by_cases hqc : q = cntStk
                  · subst hqc; simp [hsc.symm, hdc.symm, hct]
                  · simp [S4, S3, S2, S1, hqd, hqs, hqt, hqc]
          rw [hs] at hSeq
          rw [← hSeq]
          exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest) (by omega)
  have h0 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r S
  rw [hcnt] at h0
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop k { r with flag := (List.replicate k true).head?.isSome } S hcnt rfl hle
  let S1 := Function.update (Function.update (Function.update (Function.update S cntStk [])
    tmp (List.replicate k true ++ S tmp)) src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst)
  have hS1t : S1 tmp = List.replicate k true := by
    simp only [S1, htmp, List.append_nil]; rw [update_other hdt, update_other hst, update_self]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hct.symm (List.replicate k true) r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, hcnt2.trans hcnt1, hfl2, ?_⟩
  have hSeq :
      Function.update (Function.update S1 tmp []) cntStk ((List.replicate k true).reverse ++ S1 cntStk) =
      Function.update (Function.update S src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst) := by
    have hS1c : S1 cntStk = [] := by
      simp only [S1]; rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
    rw [hS1c, List.reverse_replicate, List.append_nil]
    ext q
    by_cases hqc : q = cntStk
    · subst hqc; simp [hsc.symm, hdc.symm, hcnt]
    · by_cases hqt : q = tmp
      · subst hqt; simp [hst.symm, hdt.symm, hct.symm, htmp]
      · by_cases hqd : q = dst
        · subst hqd; simp [S1, hqc, hqt]
        · by_cases hqs : q = src
          · subst hqs; simp [S1, hqc, hqt, hsd]
          · simp [S1, hqc, hqt, hqd, hqs]
  rw [← hSeq]
  have hrl : (List.replicate k true).length = k := List.length_replicate
  exact eb_mono (eb_seq h0 (eb_seq h1 h2)) (by omega)

-- 11. Exact move counting true bits into `r.cnt` (for `scanFullRow` in `scanVertexProg`)
private def moveExactRevCount (src dst cntStk tmp : Stk) : MProg :=
  .seq (peekNE cntStk)
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop cntStk (fun r _ => r))
          (.seq (.push tmp (fun _ => true))
            (.seq (.pop src (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }))
              (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
      (revMove tmp cntStk))

private lemma moveExactRevCount_exec {src dst cntStk tmp : Stk}
    (hsd : src ≠ dst) (hsc : src ≠ cntStk) (hst : src ≠ tmp)
    (hdc : dst ≠ cntStk) (hdt : dst ≠ tmp) (hct : cntStk ≠ tmp)
    (r : Reg) (S : Stks) (hcnt : S cntStk = List.replicate k true) (htmp : S tmp = [])
    (hle : k ≤ (S src).length) :
    ∃ r', r'.ok = r.ok ∧ r'.cnt.val = scanFullRow k (S src) r.cnt.val ∧ r'.flag = false ∧
      ExecBound (moveExactRevCount src dst cntStk tmp) (r, S) (10 * k + 5)
        (r', Function.update (Function.update S src ((S src).drop k))
              dst (((S src).take k).reverse ++ S dst)) := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S cntStk = List.replicate m true → r.flag = (List.replicate m true).head?.isSome →
      m ≤ (S src).length →
      ∃ r', r'.ok = r.ok ∧ r'.cnt.val = scanFullRow m (S src) r.cnt.val ∧ r'.flag = false ∧
        ExecBound (.while (fun r => r.flag)
          (.seq (.pop cntStk (fun r _ => r))
            (.seq (.push tmp (fun _ => true))
              (.seq (.pop src (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }))
                (.seq (.push dst (fun r => r.b1)) (peekNE cntStk))))))
          (r, S) (6 * m + 1)
          (r', Function.update
            (Function.update (Function.update (Function.update S cntStk []) tmp (List.replicate m true ++ S tmp))
              src ((S src).drop m))
            dst (((S src).take m).reverse ++ S dst)) := by
    intro m
    induction m with
    | zero =>
      intro r S hc hrf _
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, rfl, rfl, hrf0, ?_⟩
      simp only [List.replicate_zero] at hc
      simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
      rw [← hc, update_eq_self, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ m ih =>
      intro r S hc hrf hle'
      cases hs : S src with
      | nil => rw [hs] at hle'; simp at hle'
      | cons x xs =>
        have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
        have h1 := eb_pop cntStk (fun r _ => r) r S
        rw [hc, List.replicate_succ] at h1
        simp only [List.tail_cons] at h1
        let S1 := Function.update S cntStk (List.replicate m true)
        have h2 := eb_push tmp (fun _ => true) r S1
        let S2 := Function.update S1 tmp (true :: S1 tmp)
        have hS2s : S2 src = x :: xs := by
          simp only [S2, S1]; rw [update_other hst.symm, update_other hsc.symm, hs]
        have h3 := eb_pop src (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }) r S2
        rw [hS2s] at h3
        simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h3
        let r1 : Reg := { r with b1 := x, cnt := incFin5 r.cnt x }
        let S3 := Function.update S2 src xs
        have h4 := eb_push dst (fun r => r.b1) r1 S3
        let S4 := Function.update S3 dst (x :: S3 dst)
        have hS4c : S4 cntStk = List.replicate m true := by
          simp only [S4, S3, S2, S1]
          rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
        have h5 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r1 S4
        rw [hS4c] at h5
        have hS4s : S4 src = xs := by
          simp only [S4, S3]; rw [update_other hsd.symm, update_self]
        have hle_xs : m ≤ (S4 src).length := by rw [hS4s]; rw [hs] at hle'; simp at hle'; omega
        obtain ⟨r', hok, hcnt', hfl, hrest⟩ :=
          ih { r1 with flag := (List.replicate m true).head?.isSome } S4 hS4c rfl hle_xs
        refine ⟨r', hok, ?_, hfl, ?_⟩
        · rw [hS4s] at hcnt'
          simp only [r1, incFin5_val] at hcnt'
          exact hcnt'
        · have hSeq :
              Function.update (Function.update (Function.update (Function.update S4 cntStk [])
                tmp (List.replicate m true ++ S4 tmp)) src ((S4 src).drop m))
                dst (((S4 src).take m).reverse ++ S4 dst) =
              Function.update (Function.update (Function.update (Function.update S cntStk [])
                tmp (List.replicate (m + 1) true ++ S tmp)) src ((S src).drop (m + 1)))
                dst (((S src).take (m + 1)).reverse ++ S dst) := by
            have hS4t : S4 tmp = true :: S tmp := by
              simp only [S4, S3, S2, S1]
              rw [update_other hdt, update_other hst, update_self, update_other hct]
            have hS4d : S4 dst = x :: S dst := by
              simp only [S4, S3, S2, S1]
              rw [update_self, update_other hsd, update_other hdt.symm, update_other hdc.symm]
            rw [hS4s, hS4t, hS4d, hs, List.drop_succ_cons, List.take_succ_cons,
                List.reverse_cons, List.append_assoc, List.singleton_append]
            have hrep : List.replicate m true ++ true :: S tmp = List.replicate (m + 1) true ++ S tmp := by
              rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
            rw [hrep]
            ext q
            by_cases hqd : q = dst
            · subst hqd; simp
            · by_cases hqs : q = src
              · subst hqs; simp [hsd]
              · by_cases hqt : q = tmp
                · subst hqt; simp [hst.symm, hdt.symm]
                · by_cases hqc : q = cntStk
                  · subst hqc; simp [hsc.symm, hdc.symm, hct]
                  · simp [S4, S3, S2, S1, hqd, hqs, hqt, hqc]
          rw [hs] at hSeq
          rw [← hSeq]
          exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest) (by omega)
  have h0 := eb_peek cntStk (fun r ob => { r with flag := ob.isSome }) r S
  rw [hcnt] at h0
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := hloop k { r with flag := (List.replicate k true).head?.isSome } S hcnt rfl hle
  let S1 := Function.update (Function.update (Function.update (Function.update S cntStk [])
    tmp (List.replicate k true ++ S tmp)) src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst)
  have hS1t : S1 tmp = List.replicate k true := by
    simp only [S1, htmp, List.append_nil]; rw [update_other hdt, update_other hst, update_self]
  obtain ⟨r2, hok2, hcnt2, _, hfl2, h2⟩ := revMove_exec hct.symm (List.replicate k true) r1 S1 hS1t
  refine ⟨r2, hok2.trans hok1, ?_, hfl2, ?_⟩
  · rw [hcnt2]; exact hcnt1
  · have hSeq :
        Function.update (Function.update S1 tmp []) cntStk ((List.replicate k true).reverse ++ S1 cntStk) =
        Function.update (Function.update S src ((S src).drop k)) dst (((S src).take k).reverse ++ S dst) := by
      have hS1c : S1 cntStk = [] := by
        simp only [S1]; rw [update_other hdc, update_other hsc, update_other hct.symm, update_self]
      rw [hS1c, List.reverse_replicate, List.append_nil]
      ext q
      by_cases hqc : q = cntStk
      · subst hqc; simp [hsc.symm, hdc.symm, hcnt]
      · by_cases hqt : q = tmp
        · subst hqt; simp [hst.symm, hdt.symm, hct.symm, htmp]
        · by_cases hqd : q = dst
          · subst hqd; simp [S1, hqc, hqt]
          · by_cases hqs : q = src
            · subst hqs; simp [S1, hqc, hqt, hsd]
            · simp [S1, hqc, hqt, hqd, hqs]
    rw [← hSeq]
    have hrl : (List.replicate k true).length = k := List.length_replicate
    exact eb_mono (eb_seq h0 (eb_seq h1 h2)) (by omega)

-- 12. Parse a framed prefix from `src`: `parseFrame (S src)`
private def parseFrameProg (src dst cnt tmp : Stk) : MProg :=
  .seq (.peek src (fun r ob => { r with flag := ob == some true }))
    (.seq
      (.while (fun r => r.flag)
        (.seq (.pop src (fun r _ => r))
          (.seq (.push cnt (fun _ => true))
            (.peek src (fun r ob => { r with flag := ob == some true })))))
      (.seq (.peek src (fun r ob => { r with flag := ob == some false }))
        (.ite (fun r => r.flag)
          (.seq (.pop src (fun r _ => { r with ok := true }))
            (.seq (moveExactRevChecked src tmp cnt dst)
              (.seq (clearStk cnt) (revMove tmp dst))))
          (.seq (.load (fun r => { r with ok := false })) (clearStk cnt)))))

private lemma parseFrameProg_exec {src dst cnt tmp : Stk}
    (hsd : src ≠ dst) (hsc : src ≠ cnt) (hst : src ≠ tmp)
    (hdc : dst ≠ cnt) (hdt : dst ≠ tmp) (hct : cnt ≠ tmp)
    (r : Reg) (S : Stks) (hdst : S dst = []) (hcnt : S cnt = []) (htmp : S tmp = []) :
    ∃ r' S',
      ExecBound (parseFrameProg src dst cnt tmp) (r, S) (25 * (S src).length + 25) (r', S') ∧
      (∀ q, q ≠ src → q ≠ dst → q ≠ cnt → q ≠ tmp → S' q = S q) ∧
      S' cnt = [] ∧ S' tmp = [] ∧
      (S' src).length ≤ (S src).length ∧ (S' dst).length ≤ (S src).length ∧
      match parseFrame (S src) with
      | some (a, b) => r'.ok = true ∧ S' dst = a ∧ S' src = b
      | none => r'.ok = false := by
  -- Phase 1: consume leading trues into cnt
  have htr : ∀ (L : Bits) (r : Reg) (S : Stks),
      S src = L → r.flag = (L.head? == some true) →
      ExecBound
        (.while (fun r => r.flag)
          (.seq (.pop src (fun r _ => r))
            (.seq (.push cnt (fun _ => true))
              (.peek src (fun r ob => { r with flag := ob == some true })))))
        (r, S) (4 * (takeTrues L).1 + 1)
        ({ r with flag := false },
          Function.update (Function.update S src (takeTrues L).2)
            cnt (List.replicate (takeTrues L).1 true ++ S cnt)) := by
    intro L
    induction L with
    | nil =>
      intro r S hS hrf
      have hrf0 : r.flag = false := by simpa using hrf
      have hreq : ({ r with flag := false } : Reg) = r := by cases r; simp_all
      simp only [takeTrues, List.replicate_zero, List.nil_append]
      rw [hreq, ← hS, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | cons b bs ih =>
      intro r S hS hrf
      cases b with
      | false =>
        have hrf0 : r.flag = false := by simpa using hrf
        have hreq : ({ r with flag := false } : Reg) = r := by cases r; simp_all
        simp only [takeTrues, List.replicate_zero, List.nil_append]
        rw [hreq, ← hS, update_eq_self, update_eq_self]
        exact eb_mono (eb_while_false hrf0) (by omega)
      | true =>
        have hrf1 : r.flag = true := by simpa using hrf
        have h1 := eb_pop src (fun r _ => r) r S
        rw [hS] at h1; simp only [List.tail_cons] at h1
        let S1 := Function.update S src bs
        have h2 := eb_push cnt (fun _ => true) r S1
        let S2 := Function.update S1 cnt (true :: S1 cnt)
        have hS2s : S2 src = bs := by simp [S2, S1, hsc]
        have h3 := eb_peek src (fun r ob => { r with flag := ob == some true }) r S2
        rw [hS2s] at h3
        have hrest := ih { r with flag := bs.head? == some true } S2 hS2s rfl
        have hSeq :
            Function.update (Function.update S2 src (takeTrues bs).2)
              cnt (List.replicate (takeTrues bs).1 true ++ S2 cnt) =
            Function.update (Function.update S src (takeTrues (true :: bs)).2)
              cnt (List.replicate (takeTrues (true :: bs)).1 true ++ S cnt) := by
          have hS2c : S2 cnt = true :: S cnt := by simp [S2, S1, hsc.symm]
          simp only [takeTrues]
          rw [hS2c, ← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
          ext q
          by_cases hqc : q = cnt
          · subst hqc; simp
          · by_cases hqs : q = src
            · subst hqs; simp [hsc]
            · simp [S2, S1, hqc, hqs]
        rw [hSeq] at hrest
        have htr1 : (takeTrues (true :: bs)).1 = (takeTrues bs).1 + 1 := rfl
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 h3)) hrest) (by omega)
  have h0 := eb_peek src (fun r ob => { r with flag := ob == some true }) r S
  have h1 := htr (S src) { r with flag := (S src).head? == some true } S rfl rfl
  let k := (takeTrues (S src)).1
  let rem := (takeTrues (S src)).2
  have hk_le : k + rem.length = (S src).length := by
    have hsp := congrArg List.length (takeTrues_spec (S src))
    simp only [List.length_append, List.length_replicate] at hsp
    exact hsp.symm
  let r1 : Reg := { r with flag := false }
  let S1 := Function.update (Function.update S src rem) cnt (List.replicate k true ++ S cnt)
  have hS1s : S1 src = rem := by simp [S1, hsc]
  have hS1c : S1 cnt = List.replicate k true := by simp [S1, hcnt]
  have hS1d : S1 dst = [] := by simp [S1, hdc, hsd.symm, hdst]
  have hS1t : S1 tmp = [] := by simp [S1, hct.symm, hst.symm, htmp]
  have h2 := eb_peek src (fun r ob => { r with flag := ob == some false }) r1 S1
  rw [hS1s] at h2
  cases hrem : rem with
  | nil =>
    rw [hrem] at h2
    simp only [List.head?_nil] at h2
    let r2 : Reg := { r1 with flag := false }
    have h3 := eb_load (fun r : Reg => { r with ok := false }) r2 S1
    have h4 := clearStk_exec cnt (List.replicate k true) { r2 with ok := false } S1 hS1c
    refine ⟨_, _, eb_mono (eb_seq h0 (eb_seq h1 (eb_seq h2 (eb_ite_false rfl (eb_seq h3 h4))))) (by simp; omega),
      ?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro q hqs hqd hqc hqt; simp [S1, hqs, hqc]
    · simp [S1, hct.symm, hst.symm, htmp]
    · simp [S1, hsc, hrem]
    · simp [S1, hdc, hsd.symm, hdst]
    · unfold parseFrame
      have htr_eq : takeTrues (S src) = (k, rem) := Prod.mk.eta.symm
      rw [htr_eq, hrem]
  | cons c rest =>
    cases c with
    | true =>
      rw [hrem] at h2
      simp only [List.head?_cons] at h2
      let r2 : Reg := { r1 with flag := false }
      have h3 := eb_load (fun r : Reg => { r with ok := false }) r2 S1
      have h4 := clearStk_exec cnt (List.replicate k true) { r2 with ok := false } S1 hS1c
      refine ⟨_, _, eb_mono (eb_seq h0 (eb_seq h1 (eb_seq h2 (eb_ite_false rfl (eb_seq h3 h4))))) (by simp; omega),
        ?_, by simp, ?_, ?_, ?_, ?_⟩
      · intro q hqs hqd hqc hqt; simp [S1, hqs, hqc]
      · simp [S1, hct.symm, hst.symm, htmp]
      · simp [S1, hsc, hrem]; rw [hrem] at hk_le; simp at hk_le; omega
      · simp [S1, hdc, hsd.symm, hdst]
      · unfold parseFrame
        have htr_eq : takeTrues (S src) = (k, rem) := Prod.mk.eta.symm
        rw [htr_eq, hrem]
    | false =>
      rw [hrem] at h2
      simp only [List.head?_cons, beq_self_eq_true] at h2
      let r2 : Reg := { r1 with flag := true }
      have h3 := eb_pop src (fun r _ => { r with ok := true }) r2 S1
      rw [hS1s, hrem] at h3; simp only [List.tail_cons] at h3
      let r3 : Reg := { r2 with ok := true }
      let S2 := Function.update S1 src rest
      have hS2c : S2 cnt = List.replicate k true := by simp [S2, hsc.symm, hS1c]
      have hS2d : S2 dst = [] := by simp [S2, hsd.symm, hS1d]
      have hS2t : S2 tmp = [] := by simp [S2, hst.symm, hS1t]
      have hS2s : S2 src = rest := by simp [S2]
      obtain ⟨r4, hok4, _, _, h4⟩ := moveExactRevChecked_exec hst hsc hsd hct.symm hdt.symm hdc.symm r3 S2 hS2c hS2d
      let S3 := Function.update (Function.update S2 src ((S2 src).drop k)) tmp (((S2 src).take k).reverse ++ S2 tmp)
      have hS3c : S3 cnt = List.replicate k true := by simp [S3, hct, hsc.symm, hS2c]
      have h5 := clearStk_exec cnt (List.replicate k true) r4 S3 hS3c
      let S4 := Function.update S3 cnt []
      have hS4t : S4 tmp = (rest.take k).reverse := by
        simp [S4, S3, hct.symm, hS2s, hS2t]
      obtain ⟨r5, hok5, _, _, _, h6⟩ := revMove_exec hdt.symm (rest.take k).reverse { r4 with flag := false } S4 hS4t
      let S5 := Function.update (Function.update S4 tmp []) dst ((rest.take k).reverse.reverse ++ S4 dst)
      have hlen_rk : (rest.take k).reverse.length ≤ k := by rw [List.length_reverse, List.length_take]; omega
      have hS4d : S4 dst = [] := by simp [S4, S3, hdc, hdt, hsd.symm, hS2d]
      have hS5d : S5 dst = rest.take k := by simp [S5, hS4d]
      have hS5s : S5 src = rest.drop k := by simp [S5, S4, S3, hsd, hst, hsc, hS2s]
      have hS5c : S5 cnt = [] := by simp [S5, S4, hdc.symm, hct]
      have hS5t : S5 tmp = [] := by simp [S5, hdt.symm]
      refine ⟨r5, S5,
        eb_mono (eb_seq h0 (eb_seq h1 (eb_seq h2 (eb_ite_true rfl (eb_seq h3 (eb_seq h4 (eb_seq h5 h6)))))))
          (by simp; omega),
        ?_, hS5c, hS5t, ?_, ?_, ?_⟩
      · intro q hqs hqd hqc hqt
        simp [S5, S4, S3, S2, S1, hqs, hqd, hqc, hqt]
      · rw [hS5s, List.length_drop]; rw [hrem] at hk_le; simp at hk_le; omega
      · rw [hS5d, List.length_take]; rw [hrem] at hk_le; simp at hk_le; omega
      · unfold parseFrame
        have htr_eq : takeTrues (S src) = (k, rem) := Prod.mk.eta.symm
        rw [htr_eq, hrem]; dsimp only
        have hok5' : r5.ok = decide (k ≤ rest.length) := by
          rw [hok5, hok4, hS2s]; simp [r3]
        split_ifs with hle
        · exact ⟨by rw [hok5']; exact decide_eq_true hle, hS5d, hS5s⟩
        · rw [hok5']; exact decide_eq_false hle

-- 13. Budgeted +1 onto unary `dst` consuming 1 token from `budget`
private def addOneBounded (dst budget : Stk) : MProg :=
  .ite (fun r => r.ok)
    (.seq (peekNE budget)
      (.ite (fun r => r.flag)
        (.seq (.pop budget (fun r _ => r)) (.push dst (fun _ => true)))
        (.load (fun r => { r with ok := false }))))
    .nop

private lemma addOneBounded_exec {dst budget : Stk} (hdb : dst ≠ budget)
    (r : Reg) (S : Stks) :
    ∃ r' S',
      ExecBound (addOneBounded dst budget) (r, S) 6 (r', S') ∧
      (∀ q, q ≠ dst → q ≠ budget → S' q = S q) ∧
      r'.b2 = r.b2 ∧ r'.cnt = r.cnt ∧
      (S' dst).length + (S' budget).length = (S dst).length + (S budget).length ∧
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (r.ok = true →
        if 1 ≤ (S budget).length then
          r'.ok = true ∧ S' dst = true :: S dst ∧ (S' budget).length = (S budget).length - 1
        else
          r'.ok = false ∧ S' = S) := by
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, eb_mono (eb_ite_false hok (eb_nop r S)) (by omega),
      fun _ _ _ => rfl, rfl, rfl, rfl, fun _ => ⟨hok, rfl⟩, fun h => absurd h (by decide)⟩
  | true =>
    have h0 := eb_peek budget (fun r ob => { r with flag := ob.isSome }) r S
    cases hb : S budget with
    | nil =>
      rw [hb] at h0; simp only [List.head?_nil, Option.isSome_none] at h0
      let r1 : Reg := { r with flag := false }
      refine ⟨{ r1 with ok := false }, S,
        eb_mono (eb_ite_true hok (eb_seq h0 (eb_ite_false rfl (eb_load (fun r : Reg => { r with ok := false }) r1 S))))
          (by omega),
        fun _ _ _ => rfl, rfl, rfl, by rw [hb], fun h => Bool.noConfusion h, ?_⟩
      intro _
      simp
    | cons x xs =>
      rw [hb] at h0; simp only [List.head?_cons, Option.isSome_some] at h0
      let r1 : Reg := { r with flag := true }
      have hp1 := eb_pop budget (fun r _ => r) r1 S
      rw [hb] at hp1; simp only [List.tail_cons] at hp1
      let S1 := Function.update S budget xs
      have hp2 := eb_push dst (fun _ => true) r1 S1
      let S2 := Function.update S1 dst (true :: S1 dst)
      have hS2d : S2 dst = true :: S dst := by simp [S2, S1, hdb]
      have hS2b : S2 budget = xs := by simp [S2, S1, hdb.symm]
      refine ⟨r1, S2,
        eb_mono (eb_ite_true hok (eb_seq h0 (eb_ite_true rfl (eb_seq hp1 hp2)))) (by omega),
        ?_, rfl, rfl, ?_, fun h => Bool.noConfusion h, ?_⟩
      · intro q hqd hqb; simp [S2, S1, hqd, hqb]
      · rw [hS2d, hS2b]; simp; omega
      · intro _
        simp [r1, hok, hS2d, hS2b]

-- 14. Budgeted doubling of unary `dst` (using `tmp = []`, consuming `|dst|` tokens from `budget`)
private def doubleBounded (dst budget tmp : Stk) : MProg :=
  .ite (fun r => r.ok)
    (.seq (revMove dst tmp)
      (.seq (peekNE tmp)
        (.while (fun r => r.flag)
          (.seq (.pop tmp (fun r _ => r))
            (.seq (.push dst (fun _ => true))
              (.seq (addOneBounded dst budget) (peekNE tmp)))))))
    .nop

private lemma doubleBounded_exec {dst budget tmp : Stk}
    (hdb : dst ≠ budget) (hdt : dst ≠ tmp) (hbt : budget ≠ tmp)
    (r : Reg) (S : Stks) (htmp : S tmp = []) :
    ∃ r' S',
      ExecBound (doubleBounded dst budget tmp) (r, S) (14 * (S dst).length + 10) (r', S') ∧
      (∀ q, q ≠ dst → q ≠ budget → q ≠ tmp → S' q = S q) ∧
      r'.b2 = r.b2 ∧ r'.cnt = r.cnt ∧ S' tmp = [] ∧
      (S' dst).length + (S' budget).length = (S dst).length + (S budget).length ∧
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ a, r.ok = true → S dst = List.replicate a true →
        if a ≤ (S budget).length then
          r'.ok = true ∧ S' dst = List.replicate (2 * a) true ∧ (S' budget).length = (S budget).length - a
        else
          r'.ok = false) := by
  have hloop : ∀ (m : ℕ) (L : Bits) (r : Reg) (S : Stks),
      S tmp = L → L.length = m → r.flag = L.head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop tmp (fun r _ => r))
              (.seq (.push dst (fun _ => true))
                (.seq (addOneBounded dst budget) (peekNE tmp)))))
          (r, S) (10 * m + 1) (r', S') ∧
        (∀ q, q ≠ dst → q ≠ budget → q ≠ tmp → S' q = S q) ∧
        r'.b2 = r.b2 ∧ r'.cnt = r.cnt ∧ S' tmp = [] ∧
        (S' dst).length + (S' budget).length = (S dst).length + m + (S budget).length ∧
        (r.ok = false → r'.ok = false) ∧
        (∀ d, r.ok = true → S dst = List.replicate d true →
          if m ≤ (S budget).length then
            r'.ok = true ∧ S' dst = List.replicate (d + 2 * m) true ∧ (S' budget).length = (S budget).length - m
          else
            r'.ok = false) := by
    intro m
    induction m with
    | zero =>
      intro L r S hSt hlen hrf
      cases L with
      | cons _ _ => simp at hlen
      | nil =>
        have hrf0 : r.flag = false := by simpa using hrf
        refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
          fun _ _ _ _ => rfl, rfl, rfl, hSt, by omega, fun h => h, ?_⟩
        intro d hok hSd
        rw [if_pos (Nat.zero_le _)]
        exact ⟨hok, by simpa using hSd, by omega⟩
    | succ m ih =>
      intro L r S hSt hlen hrf
      cases L with
      | nil => simp at hlen
      | cons x xs =>
        have hrf1 : r.flag = true := by simpa using hrf
        have h1 := eb_pop tmp (fun r _ => r) r S
        rw [hSt] at h1; simp only [List.tail_cons] at h1
        let S1 := Function.update S tmp xs
        have h2 := eb_push dst (fun _ => true) r S1
        let S2 := Function.update S1 dst (true :: S1 dst)
        obtain ⟨r3, S3, h3, h3oth, h3b2, h3cnt, h3cons, h3f, h3t⟩ := addOneBounded_exec hdb r S2
        have hS2t : S2 tmp = xs := by simp [S2, S1, hdt.symm]
        have hS3t : S3 tmp = xs := by rw [h3oth tmp hdt.symm hbt.symm, hS2t]
        have h4 := eb_peek tmp (fun r ob => { r with flag := ob.isSome }) r3 S3
        rw [hS3t] at h4
        have hxlen : xs.length = m := by simp at hlen; omega
        obtain ⟨r', S', hrest, hroth, hrb2, hrcnt, hrtmp, hrcons, hrf', hrt'⟩ :=
          ih xs { r3 with flag := xs.head?.isSome } S3 hS3t hxlen rfl
        have hS2d : S2 dst = true :: S dst := by simp [S2, S1, hdt]
        have hS2b : S2 budget = S budget := by simp [S2, S1, hdb.symm, hbt]
        refine ⟨r', S',
          eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) hrest) (by omega),
          ?_, hrb2.trans h3b2, hrcnt.trans h3cnt, hrtmp, ?_, ?_, ?_⟩
        · intro q hqd hqb hqt
          rw [hroth q hqd hqb hqt, h3oth q hqd hqb]; simp [S2, S1, hqd, hqt]
        · rw [hS2d, hS2b] at h3cons; simp only [List.length_cons] at h3cons; omega
        · intro hok0
          have ⟨h3ok, _⟩ := h3f hok0
          exact hrf' h3ok
        · intro d hok1 hSd
          have h3spec := h3t hok1
          rw [hS2b] at h3spec
          by_cases h1b : 1 ≤ (S budget).length
          · rw [if_pos h1b] at h3spec
            obtain ⟨h3ok, h3d, h3b⟩ := h3spec
            have h3d' : S3 dst = List.replicate (d + 2) true := by
              rw [h3d, hS2d, hSd, List.replicate_succ, List.replicate_succ]
            have hrec := hrt' (d + 2) h3ok h3d'
            rw [h3b] at hrec
            by_cases hle : m + 1 ≤ (S budget).length
            · rw [if_pos hle]
              rw [if_pos (by omega)] at hrec
              obtain ⟨hok', hd', hb'⟩ := hrec
              refine ⟨hok', ?_, by omega⟩
              rw [hd']; congr 1; omega
            · rw [if_neg hle]
              rw [if_neg (by omega)] at hrec
              exact hrec
          · rw [if_neg h1b] at h3spec
            rw [if_neg (by omega)]
            exact hrf' h3spec.1
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, eb_mono (eb_ite_false hok (eb_nop r S)) (by omega),
      fun _ _ _ _ => rfl, rfl, rfl, htmp, rfl, fun _ => ⟨hok, rfl⟩,
      fun _ h => absurd h (by decide)⟩
  | true =>
    obtain ⟨r1, hok1, hcnt1, hb21, _, h1⟩ := revMove_exec hdt (S dst) r S rfl
    let S1 := Function.update (Function.update S dst []) tmp ((S dst).reverse ++ S tmp)
    have hS1t : S1 tmp = (S dst).reverse := by simp [S1, htmp]
    have hS1d : S1 dst = [] := by simp [S1, hdt]
    have hS1b : S1 budget = S budget := by simp [S1, hbt, hdb.symm]
    have h2 := eb_peek tmp (fun r ob => { r with flag := ob.isSome }) r1 S1
    rw [hS1t] at h2
    obtain ⟨r', S', h3, h3oth, h3b2, h3cnt, h3tmp, h3cons, _, h3t⟩ :=
      hloop (S dst).length (S dst).reverse { r1 with flag := (S dst).reverse.head?.isSome } S1
        hS1t List.length_reverse rfl
    refine ⟨r', S', eb_mono (eb_ite_true hok (eb_seq h1 (eb_seq h2 h3))) (by omega),
      ?_, h3b2.trans hb21, h3cnt.trans hcnt1, h3tmp, ?_,
      fun h => Bool.noConfusion h, ?_⟩
    · intro q hqd hqb hqt
      rw [h3oth q hqd hqb hqt]; simp [S1, hqd, hqt]
    · rw [h3cons, hS1d, hS1b]; simp
    · intro a _ hSd
      have hlen : (S dst).length = a := by rw [hSd, List.length_replicate]
      have hrec := h3t 0 (hok1.trans hok) hS1d
      rw [hS1b, hlen] at hrec
      simpa using hrec

-- 15. Decode LSB-first binary `src` to unary `dst` bounded by `|S budget|`
private def decodeNatBounded (src dst budget revSrc tmp : Stk) : MProg :=
  .seq (revMove src revSrc)
    (.seq (.load (fun r => { r with ok := true }))
      (.seq (peekNE revSrc)
        (.while (fun r => r.flag)
          (.seq (.pop revSrc (fun r ob => { r with b2 := ob.getD false }))
            (.seq (doubleBounded dst budget tmp)
              (.seq (.ite (fun r => r.b2) (addOneBounded dst budget) .nop)
                (peekNE revSrc)))))))

private lemma foldl_bitsVal (bs : Bits) :
    bs.reverse.foldl (fun a b => 2 * a + if b then 1 else 0) 0 = bitsVal bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, bitsVal_cons]

private lemma decodeNatBounded_exec {src dst budget revSrc tmp : Stk}
    (hsd : src ≠ dst) (hsb : src ≠ budget) (hsr : src ≠ revSrc) (hst : src ≠ tmp)
    (hdb : dst ≠ budget) (hdr : dst ≠ revSrc) (hdt : dst ≠ tmp)
    (hbr : budget ≠ revSrc) (hbt : budget ≠ tmp) (hrt : revSrc ≠ tmp)
    (r : Reg) (S : Stks) (hdst : S dst = []) (hrev : S revSrc = []) (htmp : S tmp = []) :
    ∃ r' S',
      ExecBound (decodeNatBounded src dst budget revSrc tmp) (r, S)
        ((14 * (S budget).length + 25) * (S src).length + 4 * (S src).length + 10) (r', S') ∧
      (∀ q, q ≠ src → q ≠ dst → q ≠ budget → q ≠ revSrc → q ≠ tmp → S' q = S q) ∧
      S' src = [] ∧ S' revSrc = [] ∧ S' tmp = [] ∧
      (S' dst).length + (S' budget).length = (S budget).length ∧
      if bitsVal (S src) ≤ (S budget).length then
        r'.ok = true ∧ S' dst = List.replicate (bitsVal (S src)) true
      else
        r'.ok = false := by
  let B := (S budget).length
  have hloop : ∀ (L : Bits) (r : Reg) (S : Stks),
      S revSrc = L → S tmp = [] → r.flag = L.head?.isSome →
      (S dst).length + (S budget).length = B →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop revSrc (fun r ob => { r with b2 := ob.getD false }))
              (.seq (doubleBounded dst budget tmp)
                (.seq (.ite (fun r => r.b2) (addOneBounded dst budget) .nop)
                  (peekNE revSrc)))))
          (r, S) ((14 * B + 25) * L.length + 1) (r', S') ∧
        (∀ q, q ≠ dst → q ≠ budget → q ≠ revSrc → q ≠ tmp → S' q = S q) ∧
        S' revSrc = [] ∧ S' tmp = [] ∧
        (S' dst).length + (S' budget).length = B ∧
        (r.ok = false → r'.ok = false) ∧
        (∀ a, r.ok = true → S dst = List.replicate a true →
          if L.foldl (fun acc b => 2 * acc + if b then 1 else 0) a ≤ B then
            r'.ok = true ∧ S' dst = List.replicate (L.foldl (fun acc b => 2 * acc + if b then 1 else 0) a) true
          else
            r'.ok = false) := by
    intro L
    induction L with
    | nil =>
      intro r S hSr hSt hrf hcons
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
        fun _ _ _ _ _ => rfl, hSr, hSt, hcons, fun h => h, ?_⟩
      intro a hok hSd
      have haB : a ≤ B := by rw [hSd, List.length_replicate] at hcons; omega
      simp only [List.foldl_nil, haB, ↓reduceIte]
      exact ⟨hok, hSd⟩
    | cons x xs ih =>
      intro r S hSr hSt hrf hcons
      have hrf1 : r.flag = true := by simpa using hrf
      have h1 := eb_pop revSrc (fun r ob => { r with b2 := ob.getD false }) r S
      rw [hSr] at h1; simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
      let r1 : Reg := { r with b2 := x }
      let S1 := Function.update S revSrc xs
      have hS1t : S1 tmp = [] := by simp [S1, hrt.symm, hSt]
      have hS1d : S1 dst = S dst := by simp [S1, hdr]
      have hS1b : S1 budget = S budget := by simp [S1, hbr]
      obtain ⟨r2, S2, h2, h2oth, h2b2, _, h2tmp, h2cons, h2f, h2t⟩ :=
        doubleBounded_exec hdb hdt hbt r1 S1 hS1t
      have h2b2x : r2.b2 = x := h2b2
      -- Step 3: conditional addOneBounded
      have h3ex : ∃ r3 S3,
          ExecBound (.ite (fun r => r.b2) (addOneBounded dst budget) .nop) (r2, S2) 8 (r3, S3) ∧
          (∀ q, q ≠ dst → q ≠ budget → S3 q = S2 q) ∧
          (S3 dst).length + (S3 budget).length = (S2 dst).length + (S2 budget).length ∧
          (r2.ok = false → r3.ok = false) ∧
          (∀ a2, r2.ok = true → S2 dst = List.replicate a2 true →
            if (if x then 1 else 0) ≤ (S2 budget).length then
              r3.ok = true ∧ S3 dst = List.replicate (a2 + if x then 1 else 0) true
            else
              r3.ok = false) := by
        cases hx : x with
        | false =>
          refine ⟨r2, S2, eb_mono (eb_ite_false (h2b2x.trans hx) (eb_nop r2 S2)) (by omega),
            fun _ _ _ => rfl, rfl, fun h => h, ?_⟩
          intro a2 hok2 hS2d
          simp [hok2, hS2d]
        | true =>
          obtain ⟨r3, S3, ha, haoth, _, _, hacons, haf, hat⟩ := addOneBounded_exec hdb r2 S2
          refine ⟨r3, S3, eb_mono (eb_ite_true (h2b2x.trans hx) ha) (by omega),
            haoth, hacons, fun h => (haf h).1, ?_⟩
          intro a2 hok2 hS2d
          have hs := hat hok2
          simp only [↓reduceIte]
          split_ifs at hs ⊢ with hle
          · exact ⟨hs.1, by rw [hs.2.1, hS2d, List.replicate_succ]⟩
          · exact hs.1
      obtain ⟨r3, S3, h3, h3oth, h3cons, h3f, h3t⟩ := h3ex
      have hS2r : S2 revSrc = xs := by rw [h2oth revSrc hdr.symm hbr.symm hrt]; simp [S1]
      have hS3r : S3 revSrc = xs := by rw [h3oth revSrc hdr.symm hbr.symm, hS2r]
      have hS3t : S3 tmp = [] := by rw [h3oth tmp hdt.symm hbt.symm, h2tmp]
      have h4 := eb_peek revSrc (fun r ob => { r with flag := ob.isSome }) r3 S3
      rw [hS3r] at h4
      have hcons3 : (S3 dst).length + (S3 budget).length = B := by
        rw [h3cons, h2cons, hS1d, hS1b, hcons]
      obtain ⟨r', S', hrest, hroth, hrr, hrtmp, hrcons, hrf', hrt'⟩ :=
        ih { r3 with flag := xs.head?.isSome } S3 hS3r hS3t rfl hcons3
      have hdleB : (S1 dst).length ≤ B := by rw [hS1d]; omega
      refine ⟨r', S',
        eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) hrest)
          (by simp only [List.length_cons]; nlinarith),
        ?_, hrr, hrtmp, hrcons, ?_, ?_⟩
      · intro q hqd hqb hqr hqt
        rw [hroth q hqd hqb hqr hqt, h3oth q hqd hqb, h2oth q hqd hqb hqt]; simp [S1, hqr]
      · intro hok0
        exact hrf' (h3f (h2f hok0).1)
      · intro a hok1 hSd
        have haB : a + (S budget).length = B := by rw [hSd, List.length_replicate] at hcons; exact hcons
        have h2spec := h2t a hok1 (by rw [hS1d, hSd])
        rw [hS1b] at h2spec
        have hstep_le : ∀ (L' : Bits) (u : ℕ), u ≤ L'.foldl (fun acc b => 2 * acc + if b then 1 else 0) u := by
          intro L'
          induction L' with
          | nil => intro u; simp
          | cons c cs ihc =>
            intro u; simp only [List.foldl_cons]
            exact le_trans (by omega) (ihc _)
        simp only [List.foldl_cons]
        by_cases h2a : a ≤ (S budget).length
        · rw [if_pos h2a] at h2spec
          obtain ⟨h2ok, h2d, h2b⟩ := h2spec
          have h3spec := h3t (2 * a) h2ok h2d
          rw [h2b] at h3spec
          by_cases h3a : (if x then 1 else 0) ≤ (S budget).length - a
          · rw [if_pos h3a] at h3spec
            exact hrt' (2 * a + if x then 1 else 0) h3spec.1 h3spec.2
          · rw [if_neg h3a] at h3spec
            have hgt : ¬ (xs.foldl (fun acc b => 2 * acc + if b then 1 else 0) (2 * a + if x then 1 else 0) ≤ B) := by
              have := hstep_le xs (2 * a + if x then 1 else 0); omega
            simp only [hgt, ↓reduceIte]
            exact hrf' h3spec
        · rw [if_neg h2a] at h2spec
          have hgt : ¬ (xs.foldl (fun acc b => 2 * acc + if b then 1 else 0) (2 * a + if x then 1 else 0) ≤ B) := by
            have := hstep_le xs (2 * a + if x then 1 else 0); omega
          simp only [hgt, ↓reduceIte]
          exact hrf' (h3f h2spec)
  obtain ⟨r1, _, _, _, _, h1⟩ := revMove_exec hsr (S src) r S rfl
  let S1 := Function.update (Function.update S src []) revSrc ((S src).reverse ++ S revSrc)
  have h2 := eb_load (fun r : Reg => { r with ok := true }) r1 S1
  let r2 : Reg := { r1 with ok := true }
  have hS1r : S1 revSrc = (S src).reverse := by simp [S1, hrev]
  have hS1t : S1 tmp = [] := by simp [S1, hrt.symm, hst.symm, htmp]
  have hS1d : S1 dst = [] := by simp [S1, hdr, hsd.symm, hdst]
  have hS1b : S1 budget = S budget := by simp [S1, hbr, hsb.symm]
  have h3 := eb_peek revSrc (fun r ob => { r with flag := ob.isSome }) r2 S1
  rw [hS1r] at h3
  have hcons1 : (S1 dst).length + (S1 budget).length = B := by rw [hS1d, hS1b]; simp [B]
  obtain ⟨r', S', h4, h4oth, h4r, h4t, h4cons, _, h4t_spec⟩ :=
    hloop (S src).reverse { r2 with flag := (S src).reverse.head?.isSome } S1 hS1r hS1t rfl hcons1
  have hS'src : S' src = [] := by
    rw [h4oth src hsd hsb hsr hst]; simp [S1, hsr]
  have hlenrev : (S src).reverse.length = (S src).length := List.length_reverse
  refine ⟨r', S',
    eb_mono (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) (by rw [hlenrev]; dsimp only [B]; omega),
    ?_, hS'src, h4r, h4t, h4cons, ?_⟩
  · intro q hqs hqd hqb hqr hqt
    rw [h4oth q hqd hqb hqr hqt]; simp [S1, hqs, hqr]
  · have hspec := h4t_spec 0 rfl hS1d
    rw [foldl_bitsVal] at hspec
    exact hspec

-- 16. Compute `sn2 = replicate (n * n) true` bounded by `|S budget|`
private def addSnBounded (un dst budget tmp : Stk) : MProg :=
  .ite (fun r => r.ok)
    (.seq (peekNE un)
      (.seq
        (.while (fun r => r.flag)
          (.seq (.pop un (fun r _ => r))
            (.seq (.push tmp (fun _ => true))
              (.seq (addOneBounded dst budget) (peekNE un)))))
        (revMove tmp un)))
    .nop

private lemma addSnBounded_exec {un dst budget tmp : Stk}
    (hsd : un ≠ dst) (hsb : un ≠ budget) (hst : un ≠ tmp)
    (hdb : dst ≠ budget) (hdt : dst ≠ tmp) (hbt : budget ≠ tmp)
    (r : Reg) (S : Stks) (hun : S un = List.replicate n true) (htmp : S tmp = []) :
    ∃ r' S',
      ExecBound (addSnBounded un dst budget tmp) (r, S) (14 * n + 10) (r', S') ∧
      (∀ q, q ≠ dst → q ≠ budget → S' q = S q) ∧
      (S' dst).length + (S' budget).length = (S dst).length + (S budget).length ∧
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ d, r.ok = true → S dst = List.replicate d true →
        if n ≤ (S budget).length then
          r'.ok = true ∧ S' dst = List.replicate (d + n) true ∧ (S' budget).length = (S budget).length - n
        else
          r'.ok = false) := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S un = List.replicate m true → r.flag = (List.replicate m true).head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop un (fun r _ => r))
              (.seq (.push tmp (fun _ => true))
                (.seq (addOneBounded dst budget) (peekNE un)))))
          (r, S) (10 * m + 1) (r', S') ∧
        (∀ q, q ≠ un → q ≠ dst → q ≠ budget → q ≠ tmp → S' q = S q) ∧
        S' un = [] ∧ S' tmp = List.replicate m true ++ S tmp ∧
        (S' dst).length + (S' budget).length = (S dst).length + (S budget).length ∧
        (r.ok = false → r'.ok = false) ∧
        (∀ d, r.ok = true → S dst = List.replicate d true →
          if m ≤ (S budget).length then
            r'.ok = true ∧ S' dst = List.replicate (d + m) true ∧ (S' budget).length = (S budget).length - m
          else
            r'.ok = false) := by
    intro m
    induction m with
    | zero =>
      intro r S hSn hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
        fun _ _ _ _ _ => rfl, hSn, by simp, rfl, fun h => h, ?_⟩
      intro d hok hSd
      simp [hok, hSd]
    | succ m ih =>
      intro r S hSn hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop un (fun r _ => r) r S
      rw [hSn, List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S un (List.replicate m true)
      have h2 := eb_push tmp (fun _ => true) r S1
      let S2 := Function.update S1 tmp (true :: S1 tmp)
      obtain ⟨r3, S3, h3, h3oth, _, _, h3cons, h3f, h3t⟩ := addOneBounded_exec hdb r S2
      have hS2s : S2 un = List.replicate m true := by simp [S2, S1, hst]
      have hS3s : S3 un = List.replicate m true := by rw [h3oth un hsd hsb, hS2s]
      have h4 := eb_peek un (fun r ob => { r with flag := ob.isSome }) r3 S3
      rw [hS3s] at h4
      obtain ⟨r', S', hrest, hroth, hrsn, hrtmp, hrcons, hrf', hrt'⟩ :=
        ih { r3 with flag := (List.replicate m true).head?.isSome } S3 hS3s rfl
      have hS2d : S2 dst = S dst := by simp [S2, S1, hdt, hsd.symm]
      have hS2b : S2 budget = S budget := by simp [S2, S1, hbt, hsb.symm]
      have hS3t : S3 tmp = true :: S tmp := by
        rw [h3oth tmp hdt.symm hbt.symm]; simp [S2, S1, hst.symm]
      refine ⟨r', S',
        eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) hrest) (by omega),
        ?_, hrsn, ?_, ?_, ?_, ?_⟩
      · intro q hqs hqd hqb hqt
        rw [hroth q hqs hqd hqb hqt, h3oth q hqd hqb]; simp [S2, S1, hqs, hqt]
      · rw [hrtmp, hS3t, ← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      · rw [hrcons, h3cons, hS2d, hS2b]
      · intro hok0; exact hrf' (h3f hok0).1
      · intro d hok1 hSd
        have h3spec := h3t hok1
        rw [hS2b] at h3spec
        by_cases h1b : 1 ≤ (S budget).length
        · rw [if_pos h1b] at h3spec
          obtain ⟨h3ok, h3d, h3b⟩ := h3spec
          have h3d' : S3 dst = List.replicate (d + 1) true := by
            rw [h3d, hS2d, hSd, List.replicate_succ]
          have hrec := hrt' (d + 1) h3ok h3d'
          rw [h3b] at hrec
          by_cases hle : m + 1 ≤ (S budget).length
          · rw [if_pos hle]
            rw [if_pos (by omega)] at hrec
            refine ⟨hrec.1, ?_, by omega⟩
            rw [hrec.2.1]; congr 1; omega
          · rw [if_neg hle]
            rw [if_neg (by omega)] at hrec
            exact hrec
        · rw [if_neg h1b] at h3spec
          rw [if_neg (by omega)]
          exact hrf' h3spec.1
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, eb_mono (eb_ite_false hok (eb_nop r S)) (by omega),
      fun _ _ _ => rfl, rfl, fun _ => ⟨hok, rfl⟩, fun _ h => absurd h (by decide)⟩
  | true =>
    have h0 := eb_peek un (fun r ob => { r with flag := ob.isSome }) r S
    rw [hun] at h0
    obtain ⟨r1, S1, h1, h1oth, h1sn, h1tmp, h1cons, _, h1t⟩ :=
      hloop n { r with flag := (List.replicate n true).head?.isSome } S hun rfl
    have hS1tmp : S1 tmp = List.replicate n true := by rw [h1tmp, htmp, List.append_nil]
    obtain ⟨r2, h2ok, _, _, _, h2⟩ := revMove_exec hst.symm (List.replicate n true) r1 S1 hS1tmp
    let S2 := Function.update (Function.update S1 tmp []) un ((List.replicate n true).reverse ++ S1 un)
    have hS2sn : S2 un = List.replicate n true := by simp [S2, h1sn]
    have hS2tmp : S2 tmp = [] := by simp [S2, hst.symm]
    have hS2d : S2 dst = S1 dst := by simp [S2, hsd.symm, hdt]
    have hS2b : S2 budget = S1 budget := by simp [S2, hsb.symm, hbt]
    refine ⟨r2, S2, eb_mono (eb_ite_true hok (eb_seq h0 (eb_seq h1 h2))) (by simp; omega),
      ?_, ?_, fun h => Bool.noConfusion h, ?_⟩
    · intro q hqd hqb
      by_cases hqs : q = un
      · subst hqs; rw [hS2sn, hun]
      · by_cases hqt : q = tmp
        · subst hqt; rw [hS2tmp, htmp]
        · simp only [S2, update_other (Ne.symm hqs), update_other (Ne.symm hqt)]
          exact h1oth q hqs hqd hqb hqt
    · rw [hS2d, hS2b, h1cons]
    · intro d _ hSd
      have hspec := h1t d hok hSd
      split_ifs at hspec ⊢ with hle
      · exact ⟨h2ok.trans hspec.1, by rw [hS2d]; exact hspec.2.1, by rw [hS2b]; exact hspec.2.2⟩
      · exact h2ok.trans hspec

private def mulSquareBounded (un dst budget outer tmp1 tmp2 : Stk) : MProg :=
  .seq (copyPreserve un outer tmp1)
    (.seq (.load (fun r => { r with ok := true }))
      (.seq (peekNE outer)
        (.while (fun r => r.flag)
          (.seq (.pop outer (fun r _ => r))
            (.seq (addSnBounded un dst budget tmp2) (peekNE outer))))))

private lemma mulSquareBounded_exec {un dst budget outer tmp1 tmp2 : Stk}
    (hsd : un ≠ dst) (hsb : un ≠ budget) (hso : un ≠ outer) (hst1 : un ≠ tmp1) (hst2 : un ≠ tmp2)
    (hdb : dst ≠ budget) (hdo : dst ≠ outer) (hdt2 : dst ≠ tmp2)
    (hbo : budget ≠ outer) (hbt2 : budget ≠ tmp2) (hot1 : outer ≠ tmp1) (hot2 : outer ≠ tmp2)
    (r : Reg) (S : Stks) (hun : S un = List.replicate n true)
    (hdst : S dst = []) (houter : S outer = []) (htmp1 : S tmp1 = []) (htmp2 : S tmp2 = []) :
    ∃ r' S',
      ExecBound (mulSquareBounded un dst budget outer tmp1 tmp2) (r, S)
        ((14 * n + 15) * n + 9 * n + 10) (r', S') ∧
      (∀ q, q ≠ dst → q ≠ budget → S' q = S q) ∧
      (S' dst).length + (S' budget).length = (S budget).length ∧
      if n * n ≤ (S budget).length then
        r'.ok = true ∧ S' dst = List.replicate (n * n) true
      else
        r'.ok = false := by
  have hloop : ∀ (m : ℕ) (r : Reg) (S : Stks),
      S un = List.replicate n true → S outer = List.replicate m true → S tmp2 = [] →
      r.flag = (List.replicate m true).head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop outer (fun r _ => r))
              (.seq (addSnBounded un dst budget tmp2) (peekNE outer))))
          (r, S) ((14 * n + 15) * m + 1) (r', S') ∧
        (∀ q, q ≠ dst → q ≠ budget → q ≠ outer → S' q = S q) ∧
        S' outer = [] ∧
        (S' dst).length + (S' budget).length = (S dst).length + (S budget).length ∧
        (r.ok = false → r'.ok = false) ∧
        (∀ d, r.ok = true → S dst = List.replicate d true →
          if m * n ≤ (S budget).length then
            r'.ok = true ∧ S' dst = List.replicate (d + m * n) true
          else
            r'.ok = false) := by
    intro m
    induction m with
    | zero =>
      intro r S _ ho _ hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
        fun _ _ _ _ => rfl, ho, rfl, fun h => h, ?_⟩
      intro d hok hSd
      simp [hok, hSd]
    | succ m ih =>
      intro r S hSn ho ht2 hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop outer (fun r _ => r) r S
      rw [ho, List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S outer (List.replicate m true)
      have hS1sn : S1 un = List.replicate n true := by simp [S1, hso, hSn]
      have hS1t2 : S1 tmp2 = [] := by simp [S1, hot2.symm, ht2]
      obtain ⟨r2, S2, h2, h2oth, h2cons, h2f, h2t⟩ :=
        addSnBounded_exec hsd hsb hst2 hdb hdt2 hbt2 r S1 hS1sn hS1t2
      have hS2o : S2 outer = List.replicate m true := by rw [h2oth outer hdo.symm hbo.symm]; simp [S1]
      have h3 := eb_peek outer (fun r ob => { r with flag := ob.isSome }) r2 S2
      rw [hS2o] at h3
      have hS2sn : S2 un = List.replicate n true := by rw [h2oth un hsd hsb, hS1sn]
      have hS2t2 : S2 tmp2 = [] := by rw [h2oth tmp2 hdt2.symm hbt2.symm, hS1t2]
      obtain ⟨r', S', hrest, hroth, hro, hrcons, hrf', hrt'⟩ :=
        ih { r2 with flag := (List.replicate m true).head?.isSome } S2 hS2sn hS2o hS2t2 rfl
      have hS1d : S1 dst = S dst := by simp [S1, hdo]
      have hS1b : S1 budget = S budget := by simp [S1, hbo]
      refine ⟨r', S',
        eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 h3)) hrest)
          (by rw [Nat.mul_succ]; omega),
        ?_, hro, ?_, ?_, ?_⟩
      · intro q hqd hqb hqo
        rw [hroth q hqd hqb hqo, h2oth q hqd hqb]; simp [S1, hqo]
      · rw [hrcons, h2cons, hS1d, hS1b]
      · intro hok0; exact hrf' (h2f hok0).1
      · intro d hok1 hSd
        have h2spec := h2t d hok1 (by rw [hS1d, hSd])
        rw [hS1b] at h2spec
        by_cases hn_le : n ≤ (S budget).length
        · rw [if_pos hn_le] at h2spec
          obtain ⟨h2ok, h2d, h2b⟩ := h2spec
          have hrec := hrt' (d + n) h2ok h2d
          rw [h2b] at hrec
          by_cases hmn : (m + 1) * n ≤ (S budget).length
          · rw [if_pos hmn]
            rw [if_pos (by rw [Nat.succ_mul] at hmn; omega)] at hrec
            refine ⟨hrec.1, ?_⟩
            rw [hrec.2]; congr 1; rw [Nat.succ_mul]; omega
          · rw [if_neg hmn]
            rw [if_neg (by rw [Nat.succ_mul] at hmn; omega)] at hrec
            exact hrec
        · rw [if_neg hn_le] at h2spec
          have hgt : ¬ ((m + 1) * n ≤ (S budget).length) := by rw [Nat.succ_mul]; omega
          rw [if_neg hgt]
          exact hrf' h2spec
  obtain ⟨r1, _, _, _, h1⟩ := copyPreserve_exec hso hst1 hot1 r S htmp1
  let S1 := Function.update S outer (S un ++ S outer)
  have h2 := eb_load (fun r : Reg => { r with ok := true }) r1 S1
  let r2 : Reg := { r1 with ok := true }
  have hS1o : S1 outer = List.replicate n true := by simp [S1, hun, houter]
  have hS1sn : S1 un = List.replicate n true := by simp [S1, hso, hun]
  have hS1t2 : S1 tmp2 = [] := by simp [S1, hot2.symm, htmp2]
  have h3 := eb_peek outer (fun r ob => { r with flag := ob.isSome }) r2 S1
  rw [hS1o] at h3
  obtain ⟨r', S', h4, h4oth, h4o, h4cons, _, h4t⟩ :=
    hloop n { r2 with flag := (List.replicate n true).head?.isSome } S1 hS1sn hS1o hS1t2 rfl
  have hS1d : S1 dst = [] := by simp [S1, hdo, hdst]
  have hS1b : S1 budget = S budget := by simp [S1, hbo]
  have hsnlen : (S un).length = n := by rw [hun, List.length_replicate]
  refine ⟨r', S',
    eb_mono (eb_seq h1 (eb_seq h2 (eb_seq h3 h4))) (by rw [hsnlen]; omega),
    ?_, ?_, ?_⟩
  · intro q hqd hqb
    by_cases hqo : q = outer
    · subst hqo; rw [h4o, houter]
    · rw [h4oth q hqd hqb hqo]; simp [S1, hqo]
  · rw [h4cons, hS1d, hS1b]; simp
  · have hspec := h4t 0 rfl hS1d
    rw [hS1b] at hspec
    simpa using hspec

-- 17. Check upper-triangularity: matches `checkUpperTri n M`, preserves all stacks
private def checkUpperTriProg : MProg :=
  .seq (copyPreserve .sn .uA .uC)
    (.seq (.load (fun r => { r with ok := true }))
      (.seq (peekNE .uA)
        (.seq
          (.while (fun r => r.flag)
            (.seq (.pop .uA (fun r _ => r))
              (.seq (.push .uB (fun _ => true))
                (.seq (moveExactRevAllFalse .sM .sbak .uB .uC)
                  (.seq (moveExactRev .sM .sbak .uA .uC)
                    (peekNE .uA))))))
          (.seq (clearStk .uB) (revMove .sbak .sM)))))

private lemma checkUpperTriProg_exec (n : ℕ) (M : Bits) (r : Reg) (S : Stks)
    (hsn : S .sn = List.replicate n true) (hM : S .sM = M) (hMlen : M.length = n * n)
    (hbak : S .sbak = []) (huA : S .uA = []) (huB : S .uB = []) (huC : S .uC = []) :
    ∃ r', r'.ok = checkUpperTri n M ∧
      ExecBound checkUpperTriProg (r, S) (14 * n * n + 30 * n + 20) (r', S) := by
  have hloop : ∀ (rem : ℕ) (r : Reg) (S : Stks),
      rem ≤ n → S .uA = List.replicate rem true → S .uB = List.replicate (n - rem) true →
      S .uC = [] → (S .sM).length = rem * n → r.flag = (List.replicate rem true).head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop .uA (fun r _ => r))
              (.seq (.push .uB (fun _ => true))
                (.seq (moveExactRevAllFalse .sM .sbak .uB .uC)
                  (.seq (moveExactRev .sM .sbak .uA .uC)
                    (peekNE .uA))))))
          (r, S) ((10 * n + 16) * rem + 1) (r', S') ∧
        r'.ok = (r.ok && checkUpperTriAux n rem (S .sM)) ∧
        (∀ q, q ≠ .sM → q ≠ .sbak → q ≠ .uA → q ≠ .uB → S' q = S q) ∧
        S' .sM = [] ∧ S' .sbak = (S .sM).reverse ++ S .sbak ∧
        S' .uA = [] ∧ S' .uB = List.replicate n true := by
    intro rem
    induction rem with
    | zero =>
      intro r S _ huA' huB' _ hlen hrf
      have hrf0 : r.flag = false := by simpa using hrf
      have hM0 : S .sM = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
        by simp [checkUpperTriAux], fun _ _ _ _ _ => rfl, hM0, by simp [hM0], huA', by simpa using huB'⟩
    | succ rem ih =>
      intro r S hle huA' huB' huC' hlen hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop .uA (fun r _ => r) r S
      rw [huA', List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S .uA (List.replicate rem true)
      have h2 := eb_push .uB (fun _ => true) r S1
      let S2 := Function.update S1 .uB (true :: S1 .uB)
      let i := n - (rem + 1)
      have hS2B : S2 .uB = List.replicate (i + 1) true := by
        have hsub : n - (rem + 1) + 1 = n - rem := by omega
        simp only [S2, S1, update_self, update_other (by decide : Stk.uA ≠ .uB), huB', i]
        rw [← List.replicate_succ, hsub]
      have hS2A : S2 .uA = List.replicate rem true := by simp [S2, S1]
      have hS2C : S2 .uC = [] := by simp [S2, S1, huC']
      have hS2M : S2 .sM = S .sM := by simp [S2, S1]
      have hS2bak : S2 .sbak = S .sbak := by simp [S2, S1]
      have hle1 : i + 1 ≤ (S2 .sM).length := by
        rw [hS2M, hlen, Nat.succ_mul]
        have : i + 1 ≤ n := by omega
        omega
      obtain ⟨r3, hok3, _, _, h3⟩ := moveExactRevAllFalse_exec (dst := .sbak)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        r S2 hS2B hS2C hle1
      let S3 := Function.update (Function.update S2 .sM ((S2 .sM).drop (i + 1)))
        .sbak (((S2 .sM).take (i + 1)).reverse ++ S2 .sbak)
      have hS3A : S3 .uA = List.replicate rem true := by simp [S3, hS2A]
      have hS3C : S3 .uC = [] := by simp [S3, hS2C]
      have hS3M : S3 .sM = (S .sM).drop (i + 1) := by simp [S3, hS2M]
      have hle2 : rem ≤ (S3 .sM).length := by
        rw [hS3M, List.length_drop, hlen, Nat.succ_mul]
        have : i + 1 + rem = n := by omega
        omega
      obtain ⟨r4, hok4, _, _, h4⟩ := moveExactRev_exec (dst := .sbak)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        r3 S3 hS3A hS3C hle2
      let S4 := Function.update (Function.update S3 .sM ((S3 .sM).drop rem))
        .sbak (((S3 .sM).take rem).reverse ++ S3 .sbak)
      have hS4A : S4 .uA = List.replicate rem true := by simp [S4, hS3A]
      have h5 := eb_peek .uA (fun r ob => { r with flag := ob.isSome }) r4 S4
      rw [hS4A] at h5
      have hS4B : S4 .uB = List.replicate (n - rem) true := by
        have hsub : i + 1 = n - rem := by omega
        simp [S4, S3, hS2B, hsub]
      have hS4C : S4 .uC = [] := by simp [S4, hS3C]
      have hS4M : S4 .sM = (S .sM).drop n := by
        have hsum : i + 1 + rem = n := by omega
        simp only [S4, update_other (by decide : Stk.sbak ≠ .sM), update_self, hS3M, List.drop_drop, hsum]
      have hS4Mlen : (S4 .sM).length = rem * n := by
        rw [hS4M, List.length_drop, hlen, Nat.succ_mul]; omega
      have hS4bak : S4 .sbak = ((S .sM).take n).reverse ++ S .sbak := by
        have hsum : i + 1 + rem = n := by omega
        simp only [S4, update_self, hS3M]
        simp only [S3, update_self, hS2M, hS2bak]
        rw [← List.append_assoc, ← List.reverse_append]
        have htake_split : (S .sM).take (i + 1) ++ ((S .sM).drop (i + 1)).take rem = (S .sM).take n := by
          rw [← List.take_add, hsum]
        rw [htake_split]
      obtain ⟨r', S', hrest, hrok, hroth, hrM, hrbak, hrA, hrB⟩ :=
        ih { r4 with flag := (List.replicate rem true).head?.isSome } S4
          (by omega) hS4A hS4B hS4C hS4Mlen rfl
      have hstep : 10 * (i + 1) + 10 * rem = 10 * n := by dsimp only [i]; omega
      have hmul_s : (10 * n + 16) * (rem + 1) = (10 * n + 16) * rem + (10 * n + 16) := by
        rw [Nat.mul_add, Nat.mul_one]
      refine ⟨r', S',
        eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest)
          (by rw [hmul_s]; omega),
        ?_, ?_, hrM, ?_, hrA, hrB⟩
      · rw [hrok, hS4M]; dsimp only
        rw [hok4, hok3, hS2M]
        simp only [checkUpperTriAux, i, Bool.and_assoc]
      · intro q hqM hqbak hqA hqB
        rw [hroth q hqM hqbak hqA hqB]
        simp [S4, S3, S2, S1, hqM, hqbak, hqA, hqB]
      · rw [hrbak, hS4M, hS4bak, ← List.append_assoc, ← List.reverse_append, List.take_append_drop]
  obtain ⟨r1, _, _, _, h1⟩ := copyPreserve_exec (by decide : Stk.sn ≠ .uA) (by decide) (by decide) r S huC
  let S1 := Function.update S .uA (S .sn ++ S .uA)
  have h2 := eb_load (fun r : Reg => { r with ok := true }) r1 S1
  let r2 : Reg := { r1 with ok := true }
  have hS1A : S1 .uA = List.replicate n true := by simp [S1, hsn, huA]
  have hS1B : S1 .uB = List.replicate (n - n) true := by simp [S1, huB]
  have hS1C : S1 .uC = [] := by simp [S1, huC]
  have hS1M : S1 .sM = M := by simp [S1, hM]
  have hS1bak : S1 .sbak = [] := by simp [S1, hbak]
  have h3 := eb_peek .uA (fun r ob => { r with flag := ob.isSome }) r2 S1
  rw [hS1A] at h3
  obtain ⟨r3, S3, h4, h4ok, h4oth, h4M, h4bak, h4A, h4B⟩ :=
    hloop n { r2 with flag := (List.replicate n true).head?.isSome } S1 le_rfl hS1A hS1B hS1C
      (by rw [hS1M]; exact hMlen) rfl
  have h5 := clearStk_exec .uB (List.replicate n true) r3 S3 h4B
  let S4 := Function.update S3 .uB []
  have hS4bak : S4 .sbak = M.reverse := by simp [S4, h4bak, hS1M, hS1bak]
  obtain ⟨r5, h5ok, _, _, _, h6⟩ := revMove_exec (by decide : Stk.sbak ≠ .sM) M.reverse { r3 with flag := false } S4 hS4bak
  let S5 := Function.update (Function.update S4 .sbak []) .sM (M.reverse.reverse ++ S4 .sM)
  have hS5eq : S5 = S := by
    have hS4M : S4 .sM = [] := by simp [S4, h4M]
    ext q
    by_cases hqM : q = .sM
    · subst hqM; simp [S5, hS4M, hM]
    · by_cases hqbak : q = .sbak
      · subst hqbak; simp [S5, hbak]
      · by_cases hqB : q = .uB
        · subst hqB; simp [S5, S4, huB]
        · by_cases hqA : q = .uA
          · subst hqA; simp [S5, S4, h4A, huA]
          · simp only [S5, S4, update_other (Ne.symm hqM), update_other (Ne.symm hqbak),
              update_other (Ne.symm hqB)]
            rw [h4oth q hqM hqbak hqA hqB]; simp [S1, hqA]
  change ExecBound _ _ _ (r5, S5) at h6
  rw [hS5eq] at h6
  have hsnlen : (S .sn).length = n := by rw [hsn, List.length_replicate]
  have hMrev : M.reverse.length = n * n := by rw [List.length_reverse, hMlen]
  refine ⟨r5, ?_, eb_mono (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 (eb_seq h5 h6)))))
    (by rw [hsnlen, hMrev, List.length_replicate]; nlinarith)⟩
  rw [h5ok]; dsimp only
  rw [h4ok, hS1M]; rfl

-- 18. Reusable row-column scanner: matches `scanRowsCol (v + 1 + w) v r (S mat) r.cnt.val`
private def scanRowsColProg (mat : Stk) : MProg :=
  .seq (peekNE .uC)
    (.while (fun r => r.flag)
      (.seq (.pop .uC (fun r _ => r))
        (.seq (moveExactRev mat .sbak .uA .uD)
          (.seq (.pop mat (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }))
            (.seq (.push .sbak (fun r => r.b1))
              (.seq (moveExactRev mat .sbak .uB .uD) (peekNE .uC)))))))

private lemma scanRowsColProg_exec {mat : Stk}
    (hmb : mat ≠ .sbak) (hmA : mat ≠ .uA) (hmB : mat ≠ .uB) (hmC : mat ≠ .uC) (hmD : mat ≠ .uD)
    (v w : ℕ) :
    ∀ (rows : ℕ) (r : Reg) (S : Stks),
      S .uA = List.replicate v true → S .uB = List.replicate w true →
      S .uC = List.replicate rows true → S .uD = [] →
      rows * (v + 1 + w) ≤ (S mat).length →
      ∃ r', r'.ok = r.ok ∧ r'.cnt.val = scanRowsCol (v + 1 + w) v rows (S mat) r.cnt.val ∧
        ExecBound (scanRowsColProg mat) (r, S) ((10 * (v + 1 + w) + 16) * rows + 2)
          (r', Function.update (Function.update (Function.update S .uC [])
                mat ((S mat).drop (rows * (v + 1 + w))))
                .sbak (((S mat).take (rows * (v + 1 + w))).reverse ++ S .sbak)) := by
  have hloop : ∀ (rows : ℕ) (r : Reg) (S : Stks),
      S .uA = List.replicate v true → S .uB = List.replicate w true →
      S .uC = List.replicate rows true → S .uD = [] →
      rows * (v + 1 + w) ≤ (S mat).length →
      r.flag = (List.replicate rows true).head?.isSome →
      ∃ r', r'.ok = r.ok ∧ r'.cnt.val = scanRowsCol (v + 1 + w) v rows (S mat) r.cnt.val ∧
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop .uC (fun r _ => r))
              (.seq (moveExactRev mat .sbak .uA .uD)
                (.seq (.pop mat (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }))
                  (.seq (.push .sbak (fun r => r.b1))
                    (.seq (moveExactRev mat .sbak .uB .uD) (peekNE .uC)))))))
          (r, S) ((10 * (v + 1 + w) + 16) * rows + 1)
          (r', Function.update (Function.update (Function.update S .uC [])
                mat ((S mat).drop (rows * (v + 1 + w))))
                .sbak (((S mat).take (rows * (v + 1 + w))).reverse ++ S .sbak)) := by
    intro rows
    induction rows with
    | zero =>
      intro r S _ _ huC _ _ hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, rfl, rfl, ?_⟩
      simp only [List.replicate_zero] at huC
      simp only [Nat.zero_mul, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
      rw [← huC, update_eq_self, update_eq_self, update_eq_self]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ rows ih =>
      intro r S huA huB huC huD hle hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop .uC (fun r _ => r) r S
      rw [huC, List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S .uC (List.replicate rows true)
      have hS1A : S1 .uA = List.replicate v true := by simp [S1, huA]
      have hS1D : S1 .uD = [] := by simp [S1, huD]
      have hS1m : S1 mat = S mat := by simp [S1, hmC]
      have hS1bak : S1 .sbak = S .sbak := by simp [S1]
      have hle_v : v ≤ (S1 mat).length := by rw [hS1m, Nat.succ_mul] at *; omega
      obtain ⟨r2, hok2, hcnt2, _, h2⟩ := moveExactRev_exec hmb hmA hmD (by decide) (by decide) (by decide)
        r S1 hS1A hS1D hle_v
      let S2 := Function.update (Function.update S1 mat ((S1 mat).drop v))
        .sbak (((S1 mat).take v).reverse ++ S1 .sbak)
      have hS2m : S2 mat = (S mat).drop v := by simp [S2, hmb, hS1m]
      have hv_lt : v < (S mat).length := by rw [Nat.succ_mul] at hle; omega
      have hdrop_ne : (S mat).drop v = (S mat).getD v false :: (S mat).drop (v + 1) := by
        rw [List.getD_eq_getElem _ _ hv_lt, List.drop_eq_getElem_cons hv_lt]
      have h3 := eb_pop mat (fun r ob => { r with b1 := ob.getD false, cnt := incFin5 r.cnt (ob.getD false) }) r2 S2
      rw [hS2m, hdrop_ne] at h3
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h3
      let b := (S mat).getD v false
      let r3 : Reg := { r2 with b1 := b, cnt := incFin5 r2.cnt b }
      let S3 := Function.update S2 mat ((S mat).drop (v + 1))
      have h4 := eb_push .sbak (fun r => r.b1) r3 S3
      let S4 := Function.update S3 .sbak (b :: S3 .sbak)
      have hS4B : S4 .uB = List.replicate w true := by simp [S4, S3, S2, S1, hmB.symm, huB]
      have hS4D : S4 .uD = [] := by simp [S4, S3, S2, S1, hmD.symm, huD]
      have hS4m : S4 mat = (S mat).drop (v + 1) := by simp [S4, S3, hmb]
      have hle_w : w ≤ (S4 mat).length := by
        rw [hS4m, List.length_drop]; rw [Nat.succ_mul] at hle; omega
      obtain ⟨r5, hok5, hcnt5, _, h5⟩ := moveExactRev_exec hmb hmB hmD (by decide) (by decide) (by decide)
        r3 S4 hS4B hS4D hle_w
      let S5 := Function.update (Function.update S4 mat ((S4 mat).drop w))
        .sbak (((S4 mat).take w).reverse ++ S4 .sbak)
      have hS5C : S5 .uC = List.replicate rows true := by simp [S5, S4, S3, S2, S1, hmC.symm]
      have h6 := eb_peek .uC (fun r ob => { r with flag := ob.isSome }) r5 S5
      rw [hS5C] at h6
      have hS5A : S5 .uA = List.replicate v true := by simp [S5, S4, S3, S2, S1, hmA.symm, huA]
      have hS5B : S5 .uB = List.replicate w true := by simp [S5, hmB.symm, hS4B]
      have hS5D : S5 .uD = [] := by simp [S5, hmD.symm, hS4D]
      have hS5m : S5 mat = (S mat).drop (v + 1 + w) := by
        simp only [S5, update_other (Ne.symm hmb), update_self, hS4m, List.drop_drop]
      have hle_rest : rows * (v + 1 + w) ≤ (S5 mat).length := by
        rw [hS5m, List.length_drop]; rw [Nat.succ_mul] at hle; omega
      obtain ⟨r', hok', hcnt', hrest⟩ :=
        ih { r5 with flag := (List.replicate rows true).head?.isSome } S5 hS5A hS5B hS5C hS5D hle_rest rfl
      refine ⟨r', ?_, ?_, ?_⟩
      · exact hok'.trans (hok5.trans hok2)
      · rw [hcnt', hS5m]; dsimp only
        rw [hcnt5]; dsimp only [r3]; rw [incFin5_val, hcnt2]
        rfl
      · have hSeq :
            Function.update (Function.update (Function.update S5 .uC [])
              mat ((S5 mat).drop (rows * (v + 1 + w))))
              .sbak (((S5 mat).take (rows * (v + 1 + w))).reverse ++ S5 .sbak) =
            Function.update (Function.update (Function.update S .uC [])
              mat ((S mat).drop ((rows + 1) * (v + 1 + w))))
              .sbak (((S mat).take ((rows + 1) * (v + 1 + w))).reverse ++ S .sbak) := by
          have hS5bak : S5 .sbak = ((S mat).take (v + 1 + w)).reverse ++ S .sbak := by
            have hS4bak : S4 .sbak = b :: ((S mat).take v).reverse ++ S .sbak := by
              simp only [S4, S3, S2, hS1m, hS1bak, update_self, update_other hmb, List.cons_append]
            have htake1 : (S mat).take v ++ [b] = (S mat).take (v + 1) := by
              have hsp : (S mat).take (v + 1) = (S mat).take v ++ ((S mat).drop v).take 1 := List.take_add
              rw [hsp, hdrop_ne]; rfl
            have htake2 : (S mat).take (v + 1) ++ ((S mat).drop (v + 1)).take w = (S mat).take (v + 1 + w) :=
              (List.take_add (i := v + 1) (j := w)).symm
            simp only [S5, update_self, hS4m, hS4bak]
            rw [← List.append_assoc, ← List.singleton_append, ← List.append_assoc,
                ← htake2, ← htake1, List.reverse_append, List.reverse_append, List.reverse_singleton]
            simp only [List.append_assoc]
          rw [hS5m, hS5bak, List.drop_drop, ← List.append_assoc, ← List.reverse_append]
          have hmul : v + 1 + w + rows * (v + 1 + w) = (rows + 1) * (v + 1 + w) := by
            rw [Nat.succ_mul]; omega
          have htk : (S mat).take (v + 1 + w) ++ ((S mat).drop (v + 1 + w)).take (rows * (v + 1 + w)) =
              (S mat).take ((rows + 1) * (v + 1 + w)) := by
            rw [← List.take_add, hmul]
          rw [hmul, htk]
          ext q
          by_cases hqb : q = .sbak
          · subst hqb; simp
          · by_cases hqm : q = mat
            · subst hqm; simp [hmb]
            · by_cases hqC : q = .uC
              · subst hqC; simp [hmC.symm]
              · simp [S5, S4, S3, S2, S1, hqb, hqm, hqC]
        rw [← hSeq]
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 (eb_seq h5 h6))))) hrest)
          (by rw [Nat.mul_succ]; omega)
  intro rows r S huA huB huC huD hle
  have h0 := eb_peek .uC (fun r ob => { r with flag := ob.isSome }) r S
  rw [huC] at h0
  obtain ⟨r', hok', hcnt', h1⟩ :=
    hloop rows { r with flag := (List.replicate rows true).head?.isSome } S huA huB huC huD hle rfl
  exact ⟨r', hok', hcnt', eb_mono (eb_seq h0 h1) (by omega)⟩

-- 19. Full vertex scanner: matches `scanVertex n v (S mat)` and restores ALL stacks
private def scanVertexProg (mat : Stk) : MProg :=
  .seq (.load (fun r => { r with cnt := 0 }))
    (.seq (copyPreserve .uA .uC .uD)
      (.seq (scanRowsColProg mat)
        (.seq (moveExactRevCount mat .sbak .sn .uD)
          (.seq (copyPreserve .uB .uC .uD)
            (.seq (scanRowsColProg mat)
              (revMove .sbak mat))))))

private lemma scanVertexProg_exec {mat : Stk}
    (hmsn : mat ≠ .sn) (hmb : mat ≠ .sbak) (hmA : mat ≠ .uA) (hmB : mat ≠ .uB)
    (hmC : mat ≠ .uC) (hmD : mat ≠ .uD)
    (n v : ℕ) (hv : v < n) (M : Bits) (r : Reg) (S : Stks)
    (hsn : S .sn = List.replicate n true) (hM : S mat = M) (hMlen : M.length = n * n)
    (hbak : S .sbak = []) (huA : S .uA = List.replicate v true)
    (huB : S .uB = List.replicate (n - 1 - v) true) (huC : S .uC = []) (huD : S .uD = []) :
    ∃ r', r'.ok = r.ok ∧ r'.cnt.val = scanVertex n v M ∧
      ExecBound (scanVertexProg mat) (r, S) (15 * n * n + 40 * n + 30) (r', S) := by
  have hvn : v + 1 + (n - 1 - v) = n := by omega
  have h0 := eb_load (fun r : Reg => { r with cnt := 0 }) r S
  let r0' : Reg := { r with cnt := 0 }
  obtain ⟨r1, hok1, hcnt1, _, h1⟩ := copyPreserve_exec (by decide : Stk.uA ≠ .uC) (by decide) (by decide) r0' S huD
  let S1 := Function.update S .uC (S .uA ++ S .uC)
  have hS1A : S1 .uA = List.replicate v true := by simp [S1, huA]
  have hS1B : S1 .uB = List.replicate (n - 1 - v) true := by simp [S1, huB]
  have hS1C : S1 .uC = List.replicate v true := by simp [S1, huA, huC]
  have hS1D : S1 .uD = [] := by simp [S1, huD]
  have hS1m : S1 mat = M := by simp [S1, hmC, hM]
  have hS1bak : S1 .sbak = [] := by simp [S1, hbak]
  have hS1sn : S1 .sn = List.replicate n true := by simp [S1, hsn]
  have hle1 : v * (v + 1 + (n - 1 - v)) ≤ (S1 mat).length := by
    rw [hvn, hS1m, hMlen]; exact Nat.mul_le_mul_right n (by omega)
  obtain ⟨r2, hok2, hcnt2, h2⟩ :=
    scanRowsColProg_exec hmb hmA hmB hmC hmD v (n - 1 - v) v r1 S1 hS1A hS1B hS1C hS1D hle1
  let S2 := Function.update (Function.update (Function.update S1 .uC [])
    mat ((S1 mat).drop (v * (v + 1 + (n - 1 - v)))))
    .sbak (((S1 mat).take (v * (v + 1 + (n - 1 - v)))).reverse ++ S1 .sbak)
  have hS2sn : S2 .sn = List.replicate n true := by simp [S2, hmsn.symm, hS1sn]
  have hS2D : S2 .uD = [] := by simp [S2, hmD.symm, hS1D]
  have hS2m : S2 mat = M.drop (v * n) := by simp [S2, hmb, hS1m, hvn]
  have hS2bak : S2 .sbak = (M.take (v * n)).reverse := by simp [S2, hS1m, hS1bak, hvn]
  have hle2 : n ≤ (S2 mat).length := by
    rw [hS2m, List.length_drop, hMlen]
    have h1' : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
    rw [Nat.succ_mul] at h1'; omega
  obtain ⟨r3, hok3, hcnt3, _, h3⟩ := moveExactRevCount_exec hmb hmsn hmD (by decide) (by decide) (by decide)
    r2 S2 hS2sn hS2D hle2
  let S3 := Function.update (Function.update S2 mat ((S2 mat).drop n))
    .sbak (((S2 mat).take n).reverse ++ S2 .sbak)
  have hS3D : S3 .uD = [] := by simp [S3, hmD.symm, hS2D]
  obtain ⟨r4, hok4, hcnt4, _, h4⟩ := copyPreserve_exec (by decide : Stk.uB ≠ .uC) (by decide) (by decide) r3 S3 hS3D
  let S4 := Function.update S3 .uC (S3 .uB ++ S3 .uC)
  have hS4A : S4 .uA = List.replicate v true := by simp [S4, S3, S2, hmA.symm, hS1A]
  have hS4B : S4 .uB = List.replicate (n - 1 - v) true := by simp [S4, S3, S2, hmB.symm, hS1B]
  have hS4C : S4 .uC = List.replicate (n - 1 - v) true := by
    have hS3C : S3 .uC = [] := by simp [S3, S2, hmC.symm]
    have hS3B : S3 .uB = List.replicate (n - 1 - v) true := by simp [S3, S2, hmB.symm, hS1B]
    simp [S4, hS3B, hS3C]
  have hS4D : S4 .uD = [] := by simp [S4, hS3D]
  have hS4m : S4 mat = M.drop ((v + 1) * n) := by
    have heq : v * n + n = (v + 1) * n := by rw [Nat.succ_mul]
    simp [S4, S3, hmC, hmb, hS2m, List.drop_drop, heq]
  have hS4bak : S4 .sbak = (M.take ((v + 1) * n)).reverse := by
    have heq : v * n + n = (v + 1) * n := by rw [Nat.succ_mul]
    simp only [S4, update_other (by decide : Stk.uC ≠ .sbak), S3, update_self, hS2m, hS2bak]
    rw [← List.reverse_append, ← List.take_add, heq]
  have htot : (v + 1) * n + (n - 1 - v) * n = n * n := by
    rw [← Nat.add_mul, hvn]
  have hle3 : (n - 1 - v) * (v + 1 + (n - 1 - v)) ≤ (S4 mat).length := by
    rw [hvn, hS4m, List.length_drop, hMlen]; omega
  obtain ⟨r5, hok5, hcnt5, h5⟩ :=
    scanRowsColProg_exec hmb hmA hmB hmC hmD v (n - 1 - v) (n - 1 - v) r4 S4 hS4A hS4B hS4C hS4D hle3
  let S5 := Function.update (Function.update (Function.update S4 .uC [])
    mat ((S4 mat).drop ((n - 1 - v) * (v + 1 + (n - 1 - v)))))
    .sbak (((S4 mat).take ((n - 1 - v) * (v + 1 + (n - 1 - v)))).reverse ++ S4 .sbak)
  have hS5bak : S5 .sbak = M.reverse := by
    simp only [S5, update_self, hvn, hS4m, hS4bak]
    rw [← List.reverse_append, ← List.take_add, htot, ← hMlen, List.take_length]
  have hS5m : S5 mat = [] := by
    simp only [S5, update_other (Ne.symm hmb), update_self, hvn, hS4m, List.drop_drop, htot, ← hMlen, List.drop_length]
  obtain ⟨r6, hok6, hcnt6, _, _, h6⟩ := revMove_exec hmb.symm M.reverse r5 S5 hS5bak
  let S6 := Function.update (Function.update S5 .sbak []) mat (M.reverse.reverse ++ S5 mat)
  have hS6eq : S6 = S := by
    ext q
    by_cases hqm : q = mat
    · subst hqm; simp [S6, hS5m, hM]
    · by_cases hqb : q = .sbak
      · subst hqb; simp [S6, hmb.symm, hbak]
      · by_cases hqC : q = .uC
        · subst hqC; simp [S6, S5, hmC.symm, huC]
        · simp [S6, S5, S4, S3, S2, S1, hqm, hqb, hqC]
  change ExecBound _ _ _ (r6, S6) at h6
  rw [hS6eq] at h6
  have hcnt_eq : r6.cnt.val = scanVertex n v M := by
    rw [hcnt6, hcnt5, hvn, hS4m, hcnt4, hcnt3, hS2m, hcnt2, hvn, hS1m, hcnt1]
    rfl
  have hAlen : (S .uA).length = v := by rw [huA, List.length_replicate]
  have hBlen : (S3 .uB).length = n - 1 - v := by
    have : S3 .uB = List.replicate (n - 1 - v) true := by simp [S3, S2, hmB.symm, hS1B]
    rw [this, List.length_replicate]
  have hMrev : M.reverse.length = n * n := by rw [List.length_reverse, hMlen]
  have hmul : (10 * n + 16) * v + (10 * n + 16) * (n - 1 - v) ≤ (10 * n + 16) * n := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨r6, hok6.trans (hok5.trans (hok4.trans (hok3.trans (hok2.trans hok1)))), hcnt_eq,
    eb_mono (eb_seq h0 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 (eb_seq h5 h6))))))
      (by rw [hAlen, hBlen, hMrev, hvn]; nlinarith)⟩

-- 20. Check cubic: matches `checkCubic n M`, preserves ALL stacks
private def checkCubicProg : MProg :=
  .seq (copyPreserve .sn .uB .uC)
    (.seq (.load (fun r => { r with ok := true }))
      (.seq (peekNE .uB)
        (.seq
          (.while (fun r => r.flag)
            (.seq (.pop .uB (fun r _ => r))
              (.seq (scanVertexProg .sM)
                (.seq (.load (fun r => { r with ok := r.ok && decide (r.cnt.val = 3) }))
                  (.seq (.push .uA (fun _ => true)) (peekNE .uB))))))
          (clearStk .uA))))

private lemma checkCubicProg_exec (n : ℕ) (M : Bits) (r : Reg) (S : Stks)
    (hsn : S .sn = List.replicate n true) (hM : S .sM = M) (hMlen : M.length = n * n)
    (hbak : S .sbak = []) (huA : S .uA = []) (huB : S .uB = []) (huC : S .uC = []) (huD : S .uD = []) :
    ∃ r', r'.ok = checkCubic n M ∧
      ExecBound checkCubicProg (r, S) ((15 * n * n + 40 * n + 35) * n + 15 * n + 15) (r', S) := by
  have hloop : ∀ (rem : ℕ) (r : Reg) (S : Stks),
      rem ≤ n → S .sn = List.replicate n true → S .sM = M → S .sbak = [] →
      S .uA = List.replicate (n - rem) true → S .uB = List.replicate rem true →
      S .uC = [] → S .uD = [] → r.flag = (List.replicate rem true).head?.isSome →
      ∃ r', r'.ok = (r.ok && (List.range' (n - rem) rem).all (fun v => decide (scanVertex n v M = 3))) ∧
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop .uB (fun r _ => r))
              (.seq (scanVertexProg .sM)
                (.seq (.load (fun r => { r with ok := r.ok && decide (r.cnt.val = 3) }))
                  (.seq (.push .uA (fun _ => true)) (peekNE .uB))))))
          (r, S) ((15 * n * n + 40 * n + 35) * rem + 1)
          (r', Function.update (Function.update S .uB []) .uA (List.replicate n true)) := by
    intro rem
    induction rem with
    | zero =>
      intro r S _ _ _ _ huA' huB' _ _ hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, by simp, ?_⟩
      have hSeq : Function.update (Function.update S .uB []) .uA (List.replicate n true) = S := by
        ext q
        by_cases hqA : q = .uA
        · subst hqA; simp [huA']
        · by_cases hqB : q = .uB
          · subst hqB; simp [huB']
          · simp [hqA, hqB]
      rw [hSeq]
      exact eb_mono (eb_while_false hrf0) (by omega)
    | succ rem ih =>
      intro r S hle hsn' hM' hbak' huA' huB' huC' huD' hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop .uB (fun r _ => r) r S
      rw [huB', List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S .uB (List.replicate rem true)
      let v := n - (rem + 1)
      have hv : v < n := by omega
      have hrem_eq : n - 1 - v = rem := by omega
      have hS1sn : S1 .sn = List.replicate n true := by simp [S1, hsn']
      have hS1M : S1 .sM = M := by simp [S1, hM']
      have hS1bak : S1 .sbak = [] := by simp [S1, hbak']
      have hS1A : S1 .uA = List.replicate v true := by simp [S1, huA', v]
      have hS1B : S1 .uB = List.replicate (n - 1 - v) true := by simp [S1, hrem_eq]
      have hS1C : S1 .uC = [] := by simp [S1, huC']
      have hS1D : S1 .uD = [] := by simp [S1, huD']
      obtain ⟨r2, hok2, hcnt2, h2⟩ := scanVertexProg_exec
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n v hv M r S1 hS1sn hS1M hMlen hS1bak hS1A hS1B hS1C hS1D
      have h3 := eb_load (fun r : Reg => { r with ok := r.ok && decide (r.cnt.val = 3) }) r2 S1
      let r3 : Reg := { r2 with ok := r2.ok && decide (r2.cnt.val = 3) }
      have h4 := eb_push .uA (fun _ => true) r3 S1
      let S2 := Function.update S1 .uA (true :: S1 .uA)
      have hS2B : S2 .uB = List.replicate rem true := by simp [S2, S1]
      have h5 := eb_peek .uB (fun r ob => { r with flag := ob.isSome }) r3 S2
      rw [hS2B] at h5
      have hS2A : S2 .uA = List.replicate (n - rem) true := by
        have hsub : v + 1 = n - rem := by omega
        simp only [S2, update_self, hS1A, ← List.replicate_succ, hsub]
      obtain ⟨r', hok', hrest⟩ :=
        ih { r3 with flag := (List.replicate rem true).head?.isSome } S2 (by omega)
          (by simp [S2, hS1sn]) (by simp [S2, hS1M]) (by simp [S2, hS1bak])
          hS2A hS2B (by simp [S2, hS1C]) (by simp [S2, hS1D]) rfl
      refine ⟨r', ?_, ?_⟩
      · rw [hok']; dsimp only [r3]; rw [hok2, hcnt2]
        have hrg : List.range' (n - (rem + 1)) (rem + 1) = v :: List.range' (n - rem) rem := by
          have hsub : n - (rem + 1) + 1 = n - rem := by omega
          simp only [List.range'_succ, hsub, v]
        rw [hrg, List.all_cons, Bool.and_assoc]
      · have hSeq : Function.update (Function.update S2 .uB []) .uA (List.replicate n true) =
            Function.update (Function.update S .uB []) .uA (List.replicate n true) := by
          ext q
          by_cases hqA : q = .uA
          · subst hqA; simp
          · by_cases hqB : q = .uB
            · subst hqB; simp
            · simp [S2, S1, hqA, hqB]
        rw [← hSeq]
        exact eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest)
          (by rw [Nat.mul_succ]; omega)
  obtain ⟨r1, _, _, _, h1⟩ := copyPreserve_exec (by decide : Stk.sn ≠ .uB) (by decide) (by decide) r S huC
  let S1 := Function.update S .uB (S .sn ++ S .uB)
  have h2 := eb_load (fun r : Reg => { r with ok := true }) r1 S1
  let r2 : Reg := { r1 with ok := true }
  have hS1B : S1 .uB = List.replicate n true := by simp [S1, hsn, huB]
  have h3 := eb_peek .uB (fun r ob => { r with flag := ob.isSome }) r2 S1
  rw [hS1B] at h3
  obtain ⟨r3, hok3, h4⟩ :=
    hloop n { r2 with flag := (List.replicate n true).head?.isSome } S1 le_rfl
      (by simp [S1, hsn]) (by simp [S1, hM]) (by simp [S1, hbak])
      (by simp [S1, huA]) hS1B (by simp [S1, huC]) (by simp [S1, huD]) rfl
  let S2 := Function.update (Function.update S1 .uB []) .uA (List.replicate n true)
  have h5 := clearStk_exec .uA (List.replicate n true) r3 S2 (by simp [S2])
  have hS3eq : Function.update S2 .uA [] = S := by
    ext q
    by_cases hqA : q = .uA
    · subst hqA; simp [huA]
    · by_cases hqB : q = .uB
      · subst hqB; simp [S2, huB]
      · simp [S2, S1, hqA, hqB]
  rw [hS3eq] at h5
  have hsnlen : (S .sn).length = n := by rw [hsn, List.length_replicate]
  refine ⟨{ r3 with flag := false }, ?_,
    eb_mono (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5))))
      (by rw [hsnlen, List.length_replicate]; omega)⟩
  dsimp only; rw [hok3]; dsimp only [r2]
  simp only [Nat.sub_self, Bool.true_and, checkCubic, List.range_eq_range']

-- 21. Subtract 3-edge matrix `sP` from residual `sM`: matches `subMatrix3 P R`
private def subMatrix3Prog : MProg :=
  .seq (.load (fun r => { r with ok := true, cnt := 0 }))
    (.seq (peekNE .sP)
      (.seq
        (.while (fun r => r.flag)
          (.seq (.pop .sP (fun r ob => { r with b1 := ob.getD false }))
            (.seq (.push .uA (fun r => r.b1))
              (.seq (.pop .sM (fun r ob =>
                let bp := r.b1
                let br := ob.getD false
                if bp then
                  if br then { r with b2 := false, cnt := incFin5 r.cnt true }
                  else { r with b2 := false, ok := false }
                else { r with b2 := br }))
                (.seq (.push .uB (fun r => r.b2)) (peekNE .sP))))))
        (.seq (revMove .uA .sP)
          (.seq (revMove .uB .sM)
            (.load (fun r => { r with ok := r.ok && decide (r.cnt.val = 3) }))))))

private lemma subMatrix3Prog_exec (P R : Bits) (hlen : P.length = R.length) (r : Reg) (S : Stks)
    (hP : S .sP = P) (hR : S .sM = R) (huA : S .uA = []) (huB : S .uB = []) :
    ∃ r' S',
      ExecBound subMatrix3Prog (r, S) (14 * P.length + 12) (r', S') ∧
      (∀ q, q ≠ .sM → S' q = S q) ∧
      (S' .sM).length = R.length ∧
      match subMatrix3 P R with
      | some R' => r'.ok = true ∧ S' .sM = R'
      | none => r'.ok = false := by
  have hloop : ∀ (ps rs : Bits) (r : Reg) (S : Stks),
      ps.length = rs.length → S .sP = ps → S .sM = rs → r.flag = ps.head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop .sP (fun r ob => { r with b1 := ob.getD false }))
              (.seq (.push .uA (fun r => r.b1))
                (.seq (.pop .sM (fun r ob =>
                  let bp := r.b1
                  let br := ob.getD false
                  if bp then
                    if br then { r with b2 := false, cnt := incFin5 r.cnt true }
                    else { r with b2 := false, ok := false }
                  else { r with b2 := br }))
                  (.seq (.push .uB (fun r => r.b2)) (peekNE .sP))))))
          (r, S) (6 * ps.length + 1) (r', S') ∧
        (∀ q, q ≠ .sP → q ≠ .sM → q ≠ .uA → q ≠ .uB → S' q = S q) ∧
        S' .sP = [] ∧ S' .sM = [] ∧ S' .uA = ps.reverse ++ S .uA ∧
        (S' .uB).length = ps.length + (S .uB).length ∧
        (r.ok = false → r'.ok = false) ∧
        (r.ok = true →
          match subMatrixAux ps rs r.cnt.val (S .uB) with
          | some (c', res) => r'.ok = true ∧ r'.cnt.val = c' ∧ (S' .uB).reverse = res
          | none => r'.ok = false) := by
    intro ps
    induction ps with
    | nil =>
      intro rs r S hlen' hSp hSm hrf
      cases rs with
      | cons _ _ => simp at hlen'
      | nil =>
        have hrf0 : r.flag = false := by simpa using hrf
        refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
          fun _ _ _ _ _ => rfl, hSp, hSm, by simp, by simp, fun h => h, ?_⟩
        intro hok
        exact ⟨hok, rfl, rfl⟩
    | cons bp ps ih =>
      intro rs r S hlen' hSp hSm hrf
      cases rs with
      | nil => simp at hlen'
      | cons br rs =>
        have hrf1 : r.flag = true := by simpa using hrf
        have h1 := eb_pop .sP (fun r ob => { r with b1 := ob.getD false }) r S
        rw [hSp] at h1; simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h1
        let r1 : Reg := { r with b1 := bp }
        let S1 := Function.update S .sP ps
        have h2 := eb_push .uA (fun r => r.b1) r1 S1
        let S2 := Function.update S1 .uA (bp :: S1 .uA)
        have hS2M : S2 .sM = br :: rs := by simp [S2, S1, hSm]
        let r2 : Reg :=
          if bp then
            if br then { r1 with b2 := false, cnt := incFin5 r1.cnt true }
            else { r1 with b2 := false, ok := false }
          else { r1 with b2 := br }
        have h3 := eb_pop .sM (fun r ob =>
          let bp' := r.b1
          let br' := ob.getD false
          if bp' then
            if br' then { r with b2 := false, cnt := incFin5 r.cnt true }
            else { r with b2 := false, ok := false }
          else { r with b2 := br' }) r1 S2
        rw [hS2M] at h3; simp only [List.head?_cons, Option.getD_some, List.tail_cons] at h3
        let S3 := Function.update S2 .sM rs
        have h4 := eb_push .uB (fun r => r.b2) r2 S3
        let S4 := Function.update S3 .uB (r2.b2 :: S3 .uB)
        have hS4P : S4 .sP = ps := by simp [S4, S3, S2, S1]
        have hS4M : S4 .sM = rs := by simp [S4, S3]
        have h5 := eb_peek .sP (fun r ob => { r with flag := ob.isSome }) r2 S4
        rw [hS4P] at h5
        have hlen_tail : ps.length = rs.length := by simp at hlen'; omega
        obtain ⟨r', S', hrest, hroth, hrP, hrM, hrA, hrBlen, hrf', hrt'⟩ :=
          ih rs { r2 with flag := ps.head?.isSome } S4 hlen_tail hS4P hS4M rfl
        have hS4A : S4 .uA = bp :: S .uA := by simp [S4, S3, S2, S1]
        have hS4B : S4 .uB = r2.b2 :: S .uB := by simp [S4, S3, S2, S1]
        refine ⟨r', S',
          eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest)
            (by simp; omega),
          ?_, hrP, hrM, ?_, ?_, ?_, ?_⟩
        · intro q hqP hqM hqA hqB
          rw [hroth q hqP hqM hqA hqB]; simp [S4, S3, S2, S1, hqP, hqM, hqA, hqB]
        · rw [hrA, hS4A, List.reverse_cons, List.append_assoc, List.singleton_append]
        · rw [hrBlen, hS4B]; simp; omega
        · intro hok0
          have hr2ok : r2.ok = false := by
            dsimp only [r2, r1]; cases bp <;> cases br <;> simp [hok0]
          exact hrf' hr2ok
        · intro hok1
          cases bp with
          | false =>
            have hr2ok : r2.ok = true := by simp [r2, r1, hok1]
            have hr2cnt : r2.cnt = r.cnt := rfl
            have hr2b2 : r2.b2 = br := rfl
            have hrec := hrt' hr2ok
            rw [hS4B, hr2b2] at hrec
            simpa only [subMatrixAux, Bool.false_eq_true, ↓reduceIte, hr2cnt] using hrec
          | true =>
            cases br with
            | false =>
              have hr2ok : r2.ok = false := rfl
              have hf := hrf' hr2ok
              simp [subMatrixAux, hf]
            | true =>
              have hr2ok : r2.ok = true := by simp [r2, r1, hok1]
              have hr2cnt : r2.cnt.val = min 4 (r.cnt.val + 1) := by
                simp only [r2, r1, ↓reduceIte]; rw [incFin5_val]; rfl
              have hr2b2 : r2.b2 = false := rfl
              have hrec := hrt' hr2ok
              rw [hS4B, hr2b2] at hrec
              simpa only [subMatrixAux, ↓reduceIte, hr2cnt] using hrec
  have h0 := eb_load (fun r : Reg => { r with ok := true, cnt := 0 }) r S
  let r1 : Reg := { r with ok := true, cnt := 0 }
  have h1 := eb_peek .sP (fun r ob => { r with flag := ob.isSome }) r1 S
  rw [hP] at h1
  obtain ⟨r2, S2, h2, h2oth, h2P, h2M, h2A, h2Blen, _, h2t⟩ :=
    hloop P R { r1 with flag := P.head?.isSome } S hlen hP hR rfl
  have hS2A : S2 .uA = P.reverse := by rw [h2A, huA, List.append_nil]
  obtain ⟨r3, h3ok, h3cnt, _, _, h3⟩ := revMove_exec (by decide : Stk.uA ≠ .sP) P.reverse r2 S2 hS2A
  let S3 := Function.update (Function.update S2 .uA []) .sP (P.reverse.reverse ++ S2 .sP)
  have hS3B : S3 .uB = S2 .uB := by simp [S3]
  obtain ⟨r4, h4ok, h4cnt, _, _, h4⟩ := revMove_exec (by decide : Stk.uB ≠ .sM) (S2 .uB) r3 S3 hS3B
  let S4 := Function.update (Function.update S3 .uB []) .sM ((S2 .uB).reverse ++ S3 .sM)
  have h5 := eb_load (fun r : Reg => { r with ok := r.ok && decide (r.cnt.val = 3) }) r4 S4
  let r5 : Reg := { r4 with ok := r4.ok && decide (r4.cnt.val = 3) }
  have hS3M : S3 .sM = [] := by simp [S3, h2M]
  have hS4M : S4 .sM = (S2 .uB).reverse := by simp [S4, hS3M]
  have hBlen : (S2 .uB).length = P.length := by rw [h2Blen, huB, List.length_nil, Nat.add_zero]
  refine ⟨r5, S4,
    eb_mono (eb_seq h0 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))))
      (by rw [List.length_reverse, hBlen]; omega),
    ?_, ?_, ?_⟩
  · intro q hqM
    by_cases hqP : q = .sP
    · subst hqP; simp [S4, S3, h2P, hP]
    · by_cases hqA : q = .uA
      · subst hqA; simp [S4, S3, huA]
      · by_cases hqB : q = .uB
        · subst hqB; simp [S4, huB]
        · simp only [S4, S3, update_other (Ne.symm hqM), update_other (Ne.symm hqB),
            update_other (Ne.symm hqP), update_other (Ne.symm hqA)]
          exact h2oth q hqP hqM hqA hqB
  · rw [hS4M, List.length_reverse, hBlen, hlen]
  · have hspec := h2t rfl
    rw [huB] at hspec
    simp only [r1, Fin.val_zero] at hspec
    unfold subMatrix3
    have hr4ok : r4.ok = r2.ok := h4ok.trans h3ok
    have hr4cnt : r4.cnt = r2.cnt := h4cnt.trans h3cnt
    cases hsm : subMatrixAux P R 0 [] with
    | none =>
      rw [hsm] at hspec
      simp [r5, hr4ok, hspec]
    | some p =>
      rcases p with ⟨c', R'⟩
      rw [hsm] at hspec
      obtain ⟨hok2, hcnt2, hrev⟩ := hspec
      cases c' with
      | zero => simp [r5, hr4ok, hr4cnt, hcnt2]
      | succ c1 =>
        cases c1 with
        | zero => simp [r5, hr4ok, hr4cnt, hcnt2]
        | succ c2 =>
          cases c2 with
          | zero => simp [r5, hr4ok, hr4cnt, hcnt2]
          | succ c3 =>
            cases c3 with
            | zero => exact ⟨by simp [r5, hr4ok, hr4cnt, hok2, hcnt2], by rw [hS4M, hrev]⟩
            | succ c4 => simp [r5, hr4ok, hr4cnt, hcnt2]

-- 22. Decrement LSB-first binary number on `tStk` by 1 (using `tmp = []`), preserving length
private def decBinaryProg (tStk tmp : Stk) : MProg :=
  .seq (.load (fun r => { r with flag := true }))
    (.seq
      (.while (fun r => r.flag)
        (.seq (.peek tStk (fun r ob =>
          match ob with
          | none => { r with ok := false, flag := false, b1 := false }
          | some b => { r with b1 := b }))
          (.ite (fun r => r.flag)
            (.seq (.pop tStk (fun r _ => r))
              (.ite (fun r => r.b1)
                (.seq (.push tmp (fun _ => false)) (.load (fun r => { r with flag := false })))
                (.push tmp (fun _ => true))))
            .nop)))
      (revMove tmp tStk))

private lemma decBinaryProg_exec {tStk tmp : Stk} (htt : tStk ≠ tmp)
    (T : Bits) (r : Reg) (S : Stks) (hT : S tStk = T) (htmp : S tmp = []) :
    ∃ r' S',
      ExecBound (decBinaryProg tStk tmp) (r, S) (12 * T.length + 10) (r', S') ∧
      (∀ q, q ≠ tStk → S' q = S q) ∧
      (S' tStk).length = T.length ∧
      if 0 < bitsVal T then
        r'.ok = r.ok ∧ bitsVal (S' tStk) = bitsVal T - 1
      else
        r'.ok = false := by
  have hloop : ∀ (L : Bits) (r : Reg) (S : Stks),
      S tStk = L → r.flag = true →
      ∃ r' S' pref rest,
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.peek tStk (fun r ob =>
              match ob with
              | none => { r with ok := false, flag := false, b1 := false }
              | some b => { r with b1 := b }))
              (.ite (fun r => r.flag)
                (.seq (.pop tStk (fun r _ => r))
                  (.ite (fun r => r.b1)
                    (.seq (.push tmp (fun _ => false)) (.load (fun r => { r with flag := false })))
                    (.push tmp (fun _ => true))))
                .nop)))
          (r, S) (8 * L.length + 5) (r', S') ∧
        S' = Function.update (Function.update S tStk rest) tmp (pref.reverse ++ S tmp) ∧
        pref.length + rest.length = L.length ∧
        if 0 < bitsVal L then
          r'.ok = r.ok ∧ bitsVal (pref ++ rest) = bitsVal L - 1
        else
          r'.ok = false := by
    intro L
    induction L with
    | nil =>
      intro r S hS hrf
      have h1 := eb_peek tStk (fun r ob =>
        match ob with
        | none => { r with ok := false, flag := false, b1 := false }
        | some b => { r with b1 := b }) r S
      rw [hS] at h1; simp only [List.head?_nil] at h1
      let r1 : Reg := { r with ok := false, flag := false, b1 := false }
      refine ⟨r1, S, [], [],
        eb_mono (eb_while_true hrf (eb_seq h1 (eb_ite_false rfl (eb_nop r1 S))) (eb_while_false rfl)) (by omega),
        by rw [List.reverse_nil, List.nil_append, ← hS, update_eq_self, update_eq_self], by simp, by simp [bitsVal, r1]⟩
    | cons b bs ih =>
      intro r S hS hrf
      have h1 := eb_peek tStk (fun r ob =>
        match ob with
        | none => { r with ok := false, flag := false, b1 := false }
        | some b => { r with b1 := b }) r S
      rw [hS] at h1; simp only [List.head?_cons] at h1
      let r1 : Reg := { r with b1 := b }
      have hrf1 : r1.flag = true := hrf
      have h2 := eb_pop tStk (fun r _ => r) r1 S
      rw [hS] at h2; simp only [List.tail_cons] at h2
      let S1 := Function.update S tStk bs
      cases b with
      | true =>
        have h3 := eb_push tmp (fun _ => false) r1 S1
        let S2 := Function.update S1 tmp (false :: S1 tmp)
        have h4 := eb_load (fun r : Reg => { r with flag := false }) r1 S2
        let r2 : Reg := { r1 with flag := false }
        have hS2eq : S2 = Function.update (Function.update S tStk bs) tmp ([false].reverse ++ S tmp) := by
          simp [S2, S1, htt.symm]
        refine ⟨r2, S2, [false], bs,
          eb_mono (eb_while_true hrf (eb_seq h1 (eb_ite_true hrf1 (eb_seq h2 (eb_ite_true rfl (eb_seq h3 h4)))))
            (eb_while_false rfl)) (by simp; omega),
          hS2eq, by simp; omega, ?_⟩
        rw [bitsVal_cons]
        simp only [↓reduceIte]
        rw [if_pos (by omega)]
        exact ⟨rfl, by simp [bitsVal_cons]⟩
      | false =>
        have h3 := eb_push tmp (fun _ => true) r1 S1
        let S2 := Function.update S1 tmp (true :: S1 tmp)
        have hS2t : S2 tStk = bs := by simp [S2, S1, htt]
        obtain ⟨r', S', pref, rest, hrest, hS'eq, hlen', hspec⟩ := ih r1 S2 hS2t hrf1
        have hS2tmp : S2 tmp = true :: S tmp := by simp [S2, S1, htt.symm]
        have hSeq : S' = Function.update (Function.update S tStk rest) tmp ((true :: pref).reverse ++ S tmp) := by
          rw [hS'eq, hS2tmp, List.reverse_cons, List.append_assoc, List.singleton_append]
          ext q
          by_cases hqt : q = tmp
          · subst hqt; simp
          · by_cases hqk : q = tStk
            · subst hqk; simp [htt]
            · simp [S2, S1, hqt, hqk]
        refine ⟨r', S', true :: pref, rest,
          eb_mono (eb_while_true hrf (eb_seq h1 (eb_ite_true hrf1 (eb_seq h2 (eb_ite_false rfl h3)))) hrest)
            (by simp; omega),
          hSeq, by simp; omega, ?_⟩
        rw [bitsVal_cons]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hpos : 0 < bitsVal bs
        · rw [if_pos hpos] at hspec
          rw [if_pos (by omega)]
          refine ⟨hspec.1, ?_⟩
          rw [List.cons_append, bitsVal_cons, hspec.2]
          simp only [↓reduceIte]; omega
        · rw [if_neg hpos] at hspec
          rw [if_neg (by omega)]
          exact hspec
  have h0 := eb_load (fun r : Reg => { r with flag := true }) r S
  obtain ⟨r1, S1, pref, rest, h1, hS1eq, hlen', hspec⟩ := hloop T { r with flag := true } S hT rfl
  have hS1tmp : S1 tmp = pref.reverse := by rw [hS1eq]; simp [htmp]
  obtain ⟨r2, h2ok, _, _, _, h2⟩ := revMove_exec htt.symm pref.reverse r1 S1 hS1tmp
  let S2 := Function.update (Function.update S1 tmp []) tStk (pref.reverse.reverse ++ S1 tStk)
  have hS1t : S1 tStk = rest := by rw [hS1eq]; simp [htt]
  have hS2t : S2 tStk = pref ++ rest := by simp [S2, hS1t]
  refine ⟨r2, S2,
    eb_mono (eb_seq h0 (eb_seq h1 h2)) (by rw [List.length_reverse]; omega),
    ?_, by rw [hS2t, List.length_append, hlen'], ?_⟩
  · intro q hqt
    by_cases hqm : q = tmp
    · subst hqm; simp [S2, htt.symm, htmp]
    · simp only [S2, update_other (Ne.symm hqt), update_other (Ne.symm hqm)]
      rw [hS1eq]; simp [hqt, hqm]
  · split_ifs at hspec ⊢ with hpos
    · exact ⟨h2ok.trans hspec.1, by rw [hS2t]; exact hspec.2⟩
    · exact h2ok.trans hspec

-- 23. Charge incident vertices of `sP` against binary budget `sT`
private def chargeIncidentProg : MProg :=
  .seq (copyPreserve .sn .uB .uC)
    (.seq (peekNE .uB)
      (.seq
        (.while (fun r => r.flag)
          (.seq (.pop .uB (fun r _ => r))
            (.seq (scanVertexProg .sP)
              (.seq (.ite (fun r => r.ok && decide (0 < r.cnt.val)) (decBinaryProg .sT .uC) .nop)
                (.seq (.push .uA (fun _ => true)) (peekNE .uB))))))
        (clearStk .uA)))

private lemma chargeIncidentProg_exec (n : ℕ) (P T : Bits) (r : Reg) (S : Stks)
    (hok : r.ok = true)
    (hsn : S .sn = List.replicate n true) (hP : S .sP = P) (hPlen : P.length = n * n)
    (hT : S .sT = T) (hbak : S .sbak = []) (huA : S .uA = []) (huB : S .uB = [])
    (huC : S .uC = []) (huD : S .uD = []) :
    ∃ r' S',
      ExecBound chargeIncidentProg (r, S)
        ((15 * n * n + 40 * n + 12 * T.length + 50) * n + 15 * n + 15) (r', S') ∧
      (∀ q, q ≠ .sT → S' q = S q) ∧
      (S' .sT).length = T.length ∧
      if incidentCount n P ≤ bitsVal T then
        r'.ok = true ∧ bitsVal (S' .sT) = bitsVal T - incidentCount n P
      else
        r'.ok = false := by
  have hloop : ∀ (rem : ℕ) (r : Reg) (S : Stks),
      rem ≤ n → S .sn = List.replicate n true → S .sP = P → (S .sT).length = T.length →
      S .sbak = [] → S .uA = List.replicate (n - rem) true → S .uB = List.replicate rem true →
      S .uC = [] → S .uD = [] → r.flag = (List.replicate rem true).head?.isSome →
      ∃ r' S',
        ExecBound
          (.while (fun r => r.flag)
            (.seq (.pop .uB (fun r _ => r))
              (.seq (scanVertexProg .sP)
                (.seq (.ite (fun r => r.ok && decide (0 < r.cnt.val)) (decBinaryProg .sT .uC) .nop)
                  (.seq (.push .uA (fun _ => true)) (peekNE .uB))))))
          (r, S) ((15 * n * n + 40 * n + 12 * T.length + 50) * rem + 1) (r', S') ∧
        (∀ q, q ≠ .sT → q ≠ .uA → q ≠ .uB → S' q = S q) ∧
        S' .uA = List.replicate n true ∧ S' .uB = [] ∧
        (S' .sT).length = T.length ∧
        (r.ok = false → r'.ok = false) ∧
        (r.ok = true →
          let c := (List.range' (n - rem) rem).countP (fun v => decide (0 < scanVertex n v P))
          if c ≤ bitsVal (S .sT) then
            r'.ok = true ∧ bitsVal (S' .sT) = bitsVal (S .sT) - c
          else
            r'.ok = false) := by
    intro rem
    induction rem with
    | zero =>
      intro r S _ _ _ hTlen _ huA' huB' _ _ hrf
      have hrf0 : r.flag = false := by simpa using hrf
      refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
        fun _ _ _ _ => rfl, by simpa using huA', huB', hTlen, fun h => h, ?_⟩
      intro hok1; simp [hok1]
    | succ rem ih =>
      intro r S hle hsn' hP' hTlen hbak' huA' huB' huC' huD' hrf
      have hrf1 : r.flag = true := by simp [List.replicate_succ] at hrf; exact hrf
      have h1 := eb_pop .uB (fun r _ => r) r S
      rw [huB', List.replicate_succ] at h1; simp only [List.tail_cons] at h1
      let S1 := Function.update S .uB (List.replicate rem true)
      let v := n - (rem + 1)
      have hv : v < n := by omega
      have hrem_eq : n - 1 - v = rem := by omega
      have hS1sn : S1 .sn = List.replicate n true := by simp [S1, hsn']
      have hS1P : S1 .sP = P := by simp [S1, hP']
      have hS1T : S1 .sT = S .sT := by simp [S1]
      have hS1bak : S1 .sbak = [] := by simp [S1, hbak']
      have hS1A : S1 .uA = List.replicate v true := by simp [S1, huA', v]
      have hS1B : S1 .uB = List.replicate (n - 1 - v) true := by simp [S1, hrem_eq]
      have hS1C : S1 .uC = [] := by simp [S1, huC']
      have hS1D : S1 .uD = [] := by simp [S1, huD']
      obtain ⟨r2, hok2, hcnt2, h2⟩ := scanVertexProg_exec
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n v hv P r S1 hS1sn hS1P hPlen hS1bak hS1A hS1B hS1C hS1D
      -- Step 3: conditional decBinaryProg
      have h3ex : ∃ r3 S3,
          ExecBound (.ite (fun r => r.ok && decide (0 < r.cnt.val)) (decBinaryProg .sT .uC) .nop)
            (r2, S1) (12 * T.length + 12) (r3, S3) ∧
          (∀ q, q ≠ .sT → S3 q = S1 q) ∧
          (S3 .sT).length = T.length ∧
          (r.ok = false → r3.ok = false) ∧
          (r.ok = true →
            let d := if 0 < scanVertex n v P then 1 else 0
            if d ≤ bitsVal (S .sT) then
              r3.ok = true ∧ bitsVal (S3 .sT) = bitsVal (S .sT) - d
            else
              r3.ok = false) := by
        by_cases hc : (r2.ok && decide (0 < r2.cnt.val)) = true
        · obtain ⟨r3, S3, hd, hdoth, hdlen, hdspec⟩ :=
            decBinaryProg_exec (by decide : Stk.sT ≠ .uC) (S .sT) r2 S1 hS1T hS1C
          refine ⟨r3, S3, eb_mono (eb_ite_true hc hd) (by rw [hTlen]; omega),
            hdoth, by rw [hdlen, hTlen], ?_, ?_⟩
          · intro hok0
            rw [hok2, hok0] at hc; simp at hc
          · intro hok1
            have hpos_v : 0 < scanVertex n v P := by
              rw [Bool.and_eq_true, decide_eq_true_eq] at hc; rw [← hcnt2]; exact hc.2
            dsimp only
            rw [if_pos hpos_v]
            by_cases hgt : 0 < bitsVal (S .sT)
            · rw [if_pos hgt] at hdspec
              rw [if_pos (by omega)]
              exact ⟨hdspec.1.trans (hok2.trans hok1), hdspec.2⟩
            · rw [if_neg hgt] at hdspec
              rw [if_neg (by omega)]
              exact hdspec
        · have hcf : (r2.ok && decide (0 < r2.cnt.val)) = false := by
            cases h : (r2.ok && decide (0 < r2.cnt.val)) <;> simp_all
          refine ⟨r2, S1, eb_mono (eb_ite_false hcf (eb_nop r2 S1)) (by omega),
            fun _ _ => rfl, by rw [hS1T, hTlen], fun h => hok2.trans h, ?_⟩
          intro hok1
          have hzero : ¬ (0 < scanVertex n v P) := by
            intro hp
            rw [hok2, hok1, Bool.true_and, decide_eq_false_iff_not, hcnt2] at hcf
            exact hcf hp
          dsimp only
          rw [if_neg hzero, if_pos (Nat.zero_le _), hS1T]
          exact ⟨hok2.trans hok1, by omega⟩
      obtain ⟨r3, S3, h3, h3oth, h3Tlen, h3f, h3t⟩ := h3ex
      have h4 := eb_push .uA (fun _ => true) r3 S3
      let S4 := Function.update S3 .uA (true :: S3 .uA)
      have hS4B : S4 .uB = List.replicate rem true := by
        simp [S4, h3oth .uB (by decide), S1]
      have h5 := eb_peek .uB (fun r ob => { r with flag := ob.isSome }) r3 S4
      rw [hS4B] at h5
      have hS4A : S4 .uA = List.replicate (n - rem) true := by
        have hsub : v + 1 = n - rem := by omega
        simp only [S4, update_self, h3oth .uA (by decide), hS1A, ← List.replicate_succ, hsub]
      have hS4T : S4 .sT = S3 .sT := by simp [S4]
      obtain ⟨r', S', hrest, hroth, hrA, hrB, hrTlen, hrf', hrt'⟩ :=
        ih { r3 with flag := (List.replicate rem true).head?.isSome } S4 (by omega)
          (by simp [S4, h3oth .sn (by decide), hS1sn])
          (by simp [S4, h3oth .sP (by decide), hS1P])
          (by rw [hS4T, h3Tlen])
          (by simp [S4, h3oth .sbak (by decide), hS1bak])
          hS4A hS4B
          (by simp [S4, h3oth .uC (by decide), hS1C])
          (by simp [S4, h3oth .uD (by decide), hS1D]) rfl
      refine ⟨r', S',
        eb_mono (eb_while_true hrf1 (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 h5)))) hrest)
          (by rw [Nat.mul_add, Nat.mul_one]; omega),
        ?_, hrA, hrB, hrTlen, fun hok0 => hrf' (h3f hok0), ?_⟩
      · intro q hqT hqA hqB
        rw [hroth q hqT hqA hqB]; simp [S4, hqA, h3oth q hqT, S1, hqB]
      · intro hok1
        have hrg : List.range' (n - (rem + 1)) (rem + 1) = v :: List.range' (n - rem) rem := by
          have hsub : n - (rem + 1) + 1 = n - rem := by omega
          simp only [List.range'_succ, hsub, v]
        have hcp : (List.range' (n - (rem + 1)) (rem + 1)).countP (fun u => decide (0 < scanVertex n u P)) =
            (if 0 < scanVertex n v P then 1 else 0) +
            (List.range' (n - rem) rem).countP (fun u => decide (0 < scanVertex n u P)) := by
          rw [hrg, List.countP_cons]
          by_cases hp : 0 < scanVertex n v P
          · simp [hp]; omega
          · simp [hp]
        dsimp only
        rw [hcp]
        have h3spec := h3t hok1
        dsimp only at h3spec
        by_cases hd : (if 0 < scanVertex n v P then 1 else 0) ≤ bitsVal (S .sT)
        · rw [if_pos hd] at h3spec
          obtain ⟨h3ok, h3val⟩ := h3spec
          have hrec := hrt' h3ok
          dsimp only at hrec
          rw [hS4T, h3val] at hrec
          by_cases hle1 : (if 0 < scanVertex n v P then 1 else 0) +
              (List.range' (n - rem) rem).countP (fun u => decide (0 < scanVertex n u P)) ≤ bitsVal (S .sT)
          · rw [if_pos hle1]
            rw [if_pos (by omega)] at hrec
            exact ⟨hrec.1, by omega⟩
          · rw [if_neg hle1]
            rw [if_neg (by omega)] at hrec
            exact hrec
        · rw [if_neg hd] at h3spec
          rw [if_neg (by omega)]
          exact hrf' h3spec
  obtain ⟨r1, hok1, _, _, h1⟩ := copyPreserve_exec (by decide : Stk.sn ≠ .uB) (by decide) (by decide) r S huC
  let S1 := Function.update S .uB (S .sn ++ S .uB)
  have hS1B : S1 .uB = List.replicate n true := by simp [S1, hsn, huB]
  have hS1T : S1 .sT = T := by simp [S1, hT]
  have h2 := eb_peek .uB (fun r ob => { r with flag := ob.isSome }) r1 S1
  rw [hS1B] at h2
  obtain ⟨r2, S2, h3, h3oth, h3A, h3B, h3Tlen, _, h3t⟩ :=
    hloop n { r1 with flag := (List.replicate n true).head?.isSome } S1 le_rfl
      (by simp [S1, hsn]) (by simp [S1, hP]) (by rw [hS1T]) (by simp [S1, hbak])
      (by simp [S1, huA]) hS1B (by simp [S1, huC]) (by simp [S1, huD]) rfl
  have h4 := clearStk_exec .uA (List.replicate n true) r2 S2 h3A
  let S3 := Function.update S2 .uA []
  have hS3T : S3 .sT = S2 .sT := by simp [S3]
  have hsnlen : (S .sn).length = n := by rw [hsn, List.length_replicate]
  refine ⟨{ r2 with flag := false }, S3,
    eb_mono (eb_seq h1 (eb_seq h2 (eb_seq h3 h4)))
      (by rw [hsnlen, List.length_replicate]; omega),
    ?_, by rw [hS3T, h3Tlen], ?_⟩
  · intro q hqT
    by_cases hqA : q = .uA
    · subst hqA; simp [S3, huA]
    · by_cases hqB : q = .uB
      · subst hqB; simp [S3, h3B, huB]
      · simp only [S3, update_other (Ne.symm hqA)]
        rw [h3oth q hqT hqA hqB]; simp [S1, hqB]
  · have hspec := h3t (hok1.trans hok)
    dsimp only at hspec
    rw [hS1T, Nat.sub_self, ← List.range_eq_range'] at hspec
    unfold incidentCount
    rw [hS3T]
    simpa using hspec

-- 24. Witness checking loop: matches `checkWitness n M (bitsVal T) w`
private def witnessLoopProg : MProg :=
  .seq (peekNE .sn)
    (.ite (fun r => r.flag)
      (.seq (.peek .inp (fun r ob => { r with flag := r.ok && ob.isSome }))
        (.seq
          (.while (fun r => r.flag)
            (.seq (moveExactRevChecked .inp .uA .sn2 .uC)
              (.seq
                (.ite (fun r => r.ok)
                  (.seq (revMove .uA .sP)
                    (.seq subMatrix3Prog
                      (.seq (.ite (fun r => r.ok) chargeIncidentProg .nop)
                        (clearStk .sP))))
                  (clearStk .uA))
                (.peek .inp (fun r ob => { r with flag := r.ok && ob.isSome })))))
          (.ite (fun r => r.ok) (checkAllFalse .sM .uA) .nop)))
      (.peek .inp (fun r ob => { r with ok := !ob.isSome })))

private lemma witnessLoopProg_exec (n : ℕ) (M T w : Bits) (r : Reg) (S : Stks)
    (hok : r.ok = true)
    (hsn : S .sn = List.replicate n true) (hsn2 : S .sn2 = List.replicate (n * n) true)
    (hM : S .sM = M) (hMlen : M.length = n * n) (hT : S .sT = T) (hw : S .inp = w)
    (hP : S .sP = []) (hbak : S .sbak = []) (huA : S .uA = []) (huB : S .uB = [])
    (huC : S .uC = []) (huD : S .uD = []) :
    ∃ r' S',
      ExecBound witnessLoopProg (r, S)
        ((w.length + 1) * ((15 * n * n + 80 * n + 12 * T.length + 120) * (n + 1)) + 8 * n * n + 20) (r', S') ∧
      r'.ok = checkWitness n M (bitsVal T) w ∧
      (∀ q, q ≠ .inp → q ≠ .sM → q ≠ .sT → S' q = S q) ∧
      (S' .inp).length ≤ w.length ∧ (S' .sM).length = n * n ∧ (S' .sT).length = T.length := by
  have h0 := eb_peek .sn (fun r ob => { r with flag := ob.isSome }) r S
  rw [hsn] at h0
  by_cases hn : 0 < n
  · have hflag1 : (List.replicate n true).head?.isSome = true := by
      cases n with
      | zero => omega
      | succ m => rfl
    rw [hflag1] at h0
    let r1 : Reg := { r with flag := true }
    let stepB := (15 * n * n + 80 * n + 12 * T.length + 120) * (n + 1)
    have hloop : ∀ (k : ℕ) (R Tcur wcur : Bits) (r : Reg) (S : Stks),
        wcur.length ≤ k → r.ok = true → r.flag = wcur.head?.isSome →
        S .sn = List.replicate n true → S .sn2 = List.replicate (n * n) true →
        S .sM = R → R.length = n * n → S .sT = Tcur → Tcur.length = T.length →
        S .inp = wcur → S .sP = [] → S .sbak = [] →
        S .uA = [] → S .uB = [] → S .uC = [] → S .uD = [] →
        ∃ r' S',
          ExecBound
            (.while (fun r => r.flag)
              (.seq (moveExactRevChecked .inp .uA .sn2 .uC)
                (.seq
                  (.ite (fun r => r.ok)
                    (.seq (revMove .uA .sP)
                      (.seq subMatrix3Prog
                        (.seq (.ite (fun r => r.ok) chargeIncidentProg .nop)
                          (clearStk .sP))))
                    (clearStk .uA))
                  (.peek .inp (fun r ob => { r with flag := r.ok && ob.isSome })))))
            (r, S) (k * stepB + 1) (r', S') ∧
          (∀ q, q ≠ .inp → q ≠ .sM → q ≠ .sT → S' q = S q) ∧
          (S' .inp).length ≤ wcur.length ∧ (S' .sM).length = n * n ∧ (S' .sT).length = T.length ∧
          if r'.ok then
            checkWitnessAux n hn R (bitsVal Tcur) wcur = (S' .sM).all (fun b => !b)
          else
            checkWitnessAux n hn R (bitsVal Tcur) wcur = false := by
      intro k
      induction k with
      | zero =>
        intro R Tcur wcur r S hlen hok' hrf _ _ hM' hRlen hT' hTlen hw' _ _ _ _ _ _
        have hw0 : wcur = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw0
        have hrf0 : r.flag = false := by simpa using hrf
        refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
          fun _ _ _ _ => rfl, by rw [hw'], by rw [hM', hRlen], by rw [hT', hTlen], ?_⟩
        rw [if_pos hok', hM']; unfold checkWitnessAux; rfl
      | succ k ih =>
        intro R Tcur wcur r S hlen hok' hrf hsn' hsn2' hM' hRlen hT' hTlen hw' hP' hbak' huA' huB' huC' huD'
        cases wcur with
        | nil =>
          have hrf0 : r.flag = false := by simpa using hrf
          refine ⟨r, S, eb_mono (eb_while_false hrf0) (by omega),
            fun _ _ _ _ => rfl, by rw [hw'], by rw [hM', hRlen], by rw [hT', hTlen], ?_⟩
          rw [if_pos hok', hM']; unfold checkWitnessAux; rfl
        | cons bw bws =>
          have hrf1 : r.flag = true := by simpa using hrf
          obtain ⟨r2, hok2, _, _, h2⟩ := moveExactRevChecked_exec
            (by decide : Stk.inp ≠ .uA) (by decide) (by decide) (by decide) (by decide) (by decide)
            r S hsn2' huC'
          let S2 := Function.update (Function.update S .inp ((S .inp).drop (n * n)))
            .uA (((S .inp).take (n * n)).reverse ++ S .uA)
          have hok2' : r2.ok = decide (n * n ≤ (bw :: bws).length) := by rw [hok2, hok', hw']; simp
          have hS2inp : S2 .inp = (bw :: bws).drop (n * n) := by simp [S2, hw']
          have hS2A : S2 .uA = ((bw :: bws).take (n * n)).reverse := by simp [S2, hw', huA']
          by_cases hnn_le : n * n ≤ (bw :: bws).length
          · -- Enough bits in witness for next matrix P
            have hr2t : r2.ok = true := by rw [hok2']; exact decide_eq_true hnn_le
            let P := (bw :: bws).take (n * n)
            let w' := (bw :: bws).drop (n * n)
            have hPlen : P.length = n * n := by rw [List.length_take, Nat.min_eq_left hnn_le]
            obtain ⟨r3, hok3, _, _, _, h3⟩ := revMove_exec (by decide : Stk.uA ≠ .sP) P.reverse r2 S2 hS2A
            let S3 := Function.update (Function.update S2 .uA []) .sP (P.reverse.reverse ++ S2 .sP)
            have hS3P : S3 .sP = P := by simp [S3, S2, hP']
            have hS3M : S3 .sM = R := by simp [S3, S2, hM']
            have hS3A : S3 .uA = [] := by simp [S3]
            have hS3B : S3 .uB = [] := by simp [S3, S2, huB']
            obtain ⟨r4, S4, h4, h4oth, h4Mlen, h4spec⟩ :=
              subMatrix3Prog_exec P R (by rw [hPlen, hRlen]) r3 S3 hS3P hS3M hS3A hS3B
            have hS4P : S4 .sP = P := by rw [h4oth .sP (by decide), hS3P]
            have hS4sn : S4 .sn = List.replicate n true := by rw [h4oth .sn (by decide)]; simp [S3, S2, hsn']
            have hS4sn2 : S4 .sn2 = List.replicate (n * n) true := by rw [h4oth .sn2 (by decide)]; simp [S3, S2, hsn2']
            have hS4T : S4 .sT = Tcur := by rw [h4oth .sT (by decide)]; simp [S3, S2, hT']
            have hS4inp : S4 .inp = w' := by rw [h4oth .inp (by decide)]; simp [S3, hS2inp, w']
            have hS4bak : S4 .sbak = [] := by rw [h4oth .sbak (by decide)]; simp [S3, S2, hbak']
            have hS4A : S4 .uA = [] := by rw [h4oth .uA (by decide), hS3A]
            have hS4B : S4 .uB = [] := by rw [h4oth .uB (by decide), hS3B]
            have hS4C : S4 .uC = [] := by rw [h4oth .uC (by decide)]; simp [S3, S2, huC']
            have hS4D : S4 .uD = [] := by rw [h4oth .uD (by decide)]; simp [S3, S2, huD']
            cases hsub : subMatrix3 P R with
            | none =>
              rw [hsub] at h4spec
              have h5 := eb_ite_false (c := fun r : Reg => r.ok) (p := chargeIncidentProg) h4spec (eb_nop r4 S4)
              have h6 := clearStk_exec .sP P r4 S4 hS4P
              let S5 := Function.update S4 .sP []
              have hS5inp : S5 .inp = w' := by simp [S5, hS4inp]
              have h7 := eb_peek .inp (fun r ob => { r with flag := r.ok && ob.isSome }) { r4 with flag := false } S5
              rw [hS5inp] at h7
              let r5 : Reg := { { r4 with flag := false } with flag := r4.ok && w'.head?.isSome }
              have hr5f : r5.flag = false := by simp [r5, h4spec]
              have hstep_b : 1 + (13 * (n * n) + 5 + (1 + (4 * P.reverse.length + 2 +
                  (14 * P.length + 12 + (1 + 0 + (3 * P.length + 2)))) + 1)) + 1 ≤ (k + 1) * stepB + 1 := by
                have hP_rev : P.reverse.length = n * n := by rw [List.length_reverse, hPlen]
                have hmul1 : (15 * n * n + 80 * n + 12 * T.length + 120) * (n + 1) =
                    (15 * n * n + 80 * n + 12 * T.length + 120) * n + (15 * n * n + 80 * n + 12 * T.length + 120) := by
                  rw [Nat.mul_add, Nat.mul_one]
                have h3 : 20 * (n * n) ≤ (15 * n * n + 80 * n + 12 * T.length + 120) * n := by
                  have h1 : 20 * n ≤ 15 * n * n + 80 * n + 12 * T.length + 120 := by omega
                  have h2 := Nat.mul_le_mul_right n h1
                  rw [Nat.mul_assoc] at h2; exact h2
                have hstep_le : 34 * (n * n) + 30 ≤ stepB := by
                  dsimp only [stepB]; rw [hmul1]
                  have h15 : 15 * n * n = 15 * (n * n) := Nat.mul_assoc 15 n n
                  omega
                have hmulk : (k + 1) * stepB = k * stepB + stepB := by rw [Nat.add_mul, Nat.one_mul]
                rw [hP_rev, hPlen, hmulk]; omega
              refine ⟨r5, S5,
                eb_mono (eb_while_true hrf1
                  (eb_seq h2 (eb_seq (eb_ite_true hr2t (eb_seq h3 (eb_seq h4 (eb_seq h5 h6)))) h7))
                  (eb_while_false hr5f)) hstep_b,
                ?_, ?_, ?_, ?_, ?_⟩
              · intro q hqi hqM hqT
                by_cases hqP : q = .sP
                · subst hqP; simp [S5, hP']
                · by_cases hqA : q = .uA
                  · subst hqA; simp [S5, hS4A, huA']
                  · simp only [S5, update_other (Ne.symm hqP)]
                    rw [h4oth q hqM]; simp [S3, S2, hqP, hqA, hqi]
              · rw [hS5inp, List.length_drop]; omega
              · simp [S5, h4Mlen, hRlen]
              · simp [S5, hS4T, hTlen]
              · rw [if_neg (by simp [r5, h4spec])]
                unfold checkWitnessAux; rw [dif_pos hnn_le]; dsimp only
                rw [show (bw :: bws).take (n * n) = P from rfl, hsub]
            | some R' =>
              rw [hsub] at h4spec
              obtain ⟨h4ok, h4M⟩ := h4spec
              obtain ⟨r5, S5, h5, h5oth, h5Tlen, h5spec⟩ :=
                chargeIncidentProg_exec n P Tcur r4 S4 h4ok hS4sn hS4P hPlen hS4T hS4bak hS4A hS4B hS4C hS4D
              have hS5P : S5 .sP = P := by rw [h5oth .sP (by decide), hS4P]
              have h6 := clearStk_exec .sP P r5 S5 hS5P
              let S6 := Function.update S5 .sP []
              have hS6inp : S6 .inp = w' := by simp [S6, h5oth .inp (by decide), hS4inp]
              have hS6M : S6 .sM = R' := by simp [S6, h5oth .sM (by decide), h4M]
              have hS6T : S6 .sT = S5 .sT := by simp [S6]
              have h7 := eb_peek .inp (fun r ob => { r with flag := r.ok && ob.isSome }) { r5 with flag := false } S6
              rw [hS6inp] at h7
              have hstep_main : 34 * (n * n) +
                  (15 * n * n + 40 * n + 12 * T.length + 50) * n + 15 * n + 50 ≤ stepB := by
                have hmul1 : (15 * n * n + 80 * n + 12 * T.length + 120) * (n + 1) =
                    (15 * n * n + 80 * n + 12 * T.length + 120) * n + (15 * n * n + 80 * n + 12 * T.length + 120) := by
                  rw [Nat.mul_add, Nat.mul_one]
                have h1 : (15 * n * n + 40 * n + 12 * T.length + 50) * n + 40 * (n * n) ≤
                    (15 * n * n + 80 * n + 12 * T.length + 120) * n := by
                  have h40 : 40 * (n * n) = (40 * n) * n := (Nat.mul_assoc 40 n n).symm
                  have ha : (15 * n * n + 40 * n + 12 * T.length + 50) * n + (40 * n) * n =
                      (15 * n * n + 80 * n + 12 * T.length + 50) * n := by
                    rw [← Nat.add_mul]; congr 1; omega
                  have hb : (15 * n * n + 80 * n + 12 * T.length + 50) * n ≤
                      (15 * n * n + 80 * n + 12 * T.length + 120) * n :=
                    Nat.mul_le_mul_right n (by omega)
                  rw [h40, ha]; exact hb
                have h15 : 15 * n * n = 15 * (n * n) := Nat.mul_assoc 15 n n
                dsimp only [stepB]; rw [hmul1]; omega
              by_cases hcost : incidentCount n P ≤ bitsVal Tcur
              · rw [if_pos hcost] at h5spec
                obtain ⟨h5ok, h5val⟩ := h5spec
                let r6 : Reg := { { r5 with flag := false } with flag := r5.ok && w'.head?.isSome }
                have hw'len : w'.length ≤ k := by
                  simp only [w', List.length_drop]
                  have hnn_pos : 0 < n * n := Nat.mul_pos hn hn
                  omega
                have hR'len : R'.length = n * n := by rw [← h4M, h4Mlen, hRlen]
                obtain ⟨r', S', hrest, hroth, hrinp, hrM, hrT, hrspec⟩ :=
                  ih R' (S6 .sT) w' r6 S6 hw'len h5ok (by simp [r6, h5ok])
                    (by simp [S6, h5oth .sn (by decide), hS4sn])
                    (by simp [S6, h5oth .sn2 (by decide), hS4sn2])
                    hS6M hR'len rfl (by rw [hS6T, h5Tlen, hTlen])
                    hS6inp (by simp [S6])
                    (by simp [S6, h5oth .sbak (by decide), hS4bak])
                    (by simp [S6, h5oth .uA (by decide), hS4A])
                    (by simp [S6, h5oth .uB (by decide), hS4B])
                    (by simp [S6, h5oth .uC (by decide), hS4C])
                    (by simp [S6, h5oth .uD (by decide), hS4D])
                have hstep_b : 1 + (13 * (n * n) + 5 + (1 + (4 * P.reverse.length + 2 +
                    (14 * P.length + 12 + (1 + ((15 * n * n + 40 * n + 12 * Tcur.length + 50) * n + 15 * n + 15) +
                      (3 * P.length + 2)))) + 1)) + (k * stepB + 1) ≤ (k + 1) * stepB + 1 := by
                  have hP_rev : P.reverse.length = n * n := by rw [List.length_reverse, hPlen]
                  have hmulk : (k + 1) * stepB = k * stepB + stepB := by rw [Nat.add_mul, Nat.one_mul]
                  rw [hP_rev, hPlen, hTlen, hmulk]; omega
                refine ⟨r', S',
                  eb_mono (eb_while_true hrf1
                    (eb_seq h2 (eb_seq (eb_ite_true hr2t (eb_seq h3 (eb_seq h4 (eb_seq (eb_ite_true h4ok h5) h6)))) h7))
                    hrest) hstep_b,
                  ?_, ?_, hrM, hrT, ?_⟩
                · intro q hqi hqM hqT
                  rw [hroth q hqi hqM hqT]
                  by_cases hqP : q = .sP
                  · subst hqP; simp [S6, hP']
                  · by_cases hqA : q = .uA
                    · subst hqA; simp [S6, h5oth .uA (by decide), hS4A, huA']
                    · simp only [S6, update_other (Ne.symm hqP)]
                      rw [h5oth q hqT, h4oth q hqM]; simp [S3, S2, hqP, hqA, hqi]
                · exact le_trans hrinp (by simp [w'])
                · have hcw : checkWitnessAux n hn R (bitsVal Tcur) (bw :: bws) =
                      checkWitnessAux n hn R' (bitsVal Tcur - incidentCount n P) w' := by
                    conv_lhs => unfold checkWitnessAux
                    rw [dif_pos hnn_le]; dsimp only
                    rw [show (bw :: bws).take (n * n) = P from rfl, hsub]; dsimp only
                    rw [if_pos hcost]
                  rw [hcw]
                  rw [hS6T, h5val] at hrspec
                  exact hrspec
              · rw [if_neg hcost] at h5spec
                let r6 : Reg := { { r5 with flag := false } with flag := r5.ok && w'.head?.isSome }
                have hr6f : r6.flag = false := by simp [r6, h5spec]
                have hstep_b : 1 + (13 * (n * n) + 5 + (1 + (4 * P.reverse.length + 2 +
                    (14 * P.length + 12 + (1 + ((15 * n * n + 40 * n + 12 * Tcur.length + 50) * n + 15 * n + 15) +
                      (3 * P.length + 2)))) + 1)) + 1 ≤ (k + 1) * stepB + 1 := by
                  have hP_rev : P.reverse.length = n * n := by rw [List.length_reverse, hPlen]
                  have hmulk : (k + 1) * stepB = k * stepB + stepB := by rw [Nat.add_mul, Nat.one_mul]
                  rw [hP_rev, hPlen, hTlen, hmulk]; omega
                refine ⟨r6, S6,
                  eb_mono (eb_while_true hrf1
                    (eb_seq h2 (eb_seq (eb_ite_true hr2t (eb_seq h3 (eb_seq h4 (eb_seq (eb_ite_true h4ok h5) h6)))) h7))
                    (eb_while_false hr6f)) hstep_b,
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro q hqi hqM hqT
                  by_cases hqP : q = .sP
                  · subst hqP; simp [S6, hP']
                  · by_cases hqA : q = .uA
                    · subst hqA; simp [S6, h5oth .uA (by decide), hS4A, huA']
                    · simp only [S6, update_other (Ne.symm hqP)]
                      rw [h5oth q hqT, h4oth q hqM]; simp [S3, S2, hqP, hqA, hqi]
                · rw [hS6inp, List.length_drop]; omega
                · rw [hS6M, ← h4M, h4Mlen, hRlen]
                · rw [hS6T, h5Tlen, hTlen]
                · rw [if_neg (by simp [r6, h5spec])]
                  unfold checkWitnessAux; rw [dif_pos hnn_le]; dsimp only
                  rw [show (bw :: bws).take (n * n) = P from rfl, hsub]; dsimp only
                  rw [if_neg hcost]
          · -- Not enough bits in witness (`n * n > (bw :: bws).length`)
            have hr2f : r2.ok = false := by rw [hok2']; exact decide_eq_false hnn_le
            have h3 := clearStk_exec .uA ((bw :: bws).take (n * n)).reverse r2 S2 hS2A
            let S3 := Function.update S2 .uA []
            have hS3inp : S3 .inp = (bw :: bws).drop (n * n) := by simp [S3, hS2inp]
            have h4 := eb_peek .inp (fun r ob => { r with flag := r.ok && ob.isSome }) { r2 with flag := false } S3
            rw [hS3inp] at h4
            let r3 : Reg := { { r2 with flag := false } with flag := r2.ok && ((bw :: bws).drop (n * n)).head?.isSome }
            have hr3f : r3.flag = false := by simp [r3, hr2f]
            have htk_le : ((bw :: bws).take (n * n)).reverse.length ≤ n * n := by
              rw [List.length_reverse, List.length_take]; omega
            have hstep_b : 1 + (13 * (n * n) + 5 + (1 + (3 * ((bw :: bws).take (n * n)).reverse.length + 2) + 1)) + 1 ≤
                (k + 1) * stepB + 1 := by
              have hmul1 : (15 * n * n + 80 * n + 12 * T.length + 120) * (n + 1) =
                  (15 * n * n + 80 * n + 12 * T.length + 120) * n + (15 * n * n + 80 * n + 12 * T.length + 120) := by
                rw [Nat.mul_add, Nat.mul_one]
              have h1 : 16 * (n * n) + 20 ≤ stepB := by
                have h2 : 16 * (n * n) ≤ (15 * n * n + 80 * n + 12 * T.length + 120) * n := by
                  have ha : 16 * n ≤ 15 * n * n + 80 * n + 12 * T.length + 120 := by omega
                  have hb := Nat.mul_le_mul_right n ha
                  rw [Nat.mul_assoc] at hb; exact hb
                dsimp only [stepB]; rw [hmul1]; omega
              have hmulk : (k + 1) * stepB = k * stepB + stepB := by rw [Nat.add_mul, Nat.one_mul]
              rw [hmulk]; omega
            refine ⟨r3, S3,
              eb_mono (eb_while_true hrf1
                (eb_seq h2 (eb_seq (eb_ite_false hr2f h3) h4))
                (eb_while_false hr3f)) hstep_b,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro q hqi hqM hqT
              by_cases hqA : q = .uA
              · subst hqA; simp [S3, huA']
              · simp [S3, S2, hqA, hqi]
            · rw [hS3inp, List.length_drop]; omega
            · simp [S3, S2, hM', hRlen]
            · simp [S3, S2, hT', hTlen]
            · rw [if_neg (by simp [r3, hr2f])]
              unfold checkWitnessAux; rw [dif_neg hnn_le]
    have h1 := eb_peek .inp (fun r ob => { r with flag := r.ok && ob.isSome }) r1 S
    rw [hw] at h1
    let r1' : Reg := { r1 with flag := r1.ok && w.head?.isSome }
    obtain ⟨r2, S2, h2, h2oth, h2inp, h2M, h2T, h2spec⟩ :=
      hloop w.length M T w r1' S le_rfl hok (by simp [r1', r1, hok])
        hsn hsn2 hM hMlen hT rfl hw hP hbak huA huB huC huD
    have hmulw : (w.length + 1) * stepB = w.length * stepB + stepB := by rw [Nat.add_mul, Nat.one_mul]
    have hstep_pos : 120 ≤ stepB := by
      have h1' : 120 ≤ (15 * n * n + 80 * n + 12 * T.length + 120) * 1 := by omega
      exact le_trans h1' (Nat.mul_le_mul_left _ (by omega))
    have h8 : 8 * (n * n) = 8 * n * n := (Nat.mul_assoc 8 n n).symm
    cases hr2 : r2.ok with
    | true =>
      rw [if_pos hr2] at h2spec
      have hS2A : S2 .uA = [] := by rw [h2oth .uA (by decide) (by decide) (by decide), huA]
      obtain ⟨r3, h3ok, _, _, h3⟩ := checkAllFalse_exec (by decide : Stk.sM ≠ .uA) r2 S2 hS2A
      refine ⟨r3, S2,
        eb_mono (eb_seq h0 (eb_ite_true rfl (eb_seq h1 (eb_seq h2 (eb_ite_true hr2 h3)))))
          (by change _ ≤ (w.length + 1) * stepB + 8 * n * n + 20; rw [h2M, hmulw, h8]; omega),
        ?_, h2oth, h2inp, h2M, h2T⟩
      unfold checkWitness; rw [dif_pos hn, h2spec, h3ok, hr2, Bool.true_and]
    | false =>
      rw [if_neg (by rw [hr2]; decide)] at h2spec
      refine ⟨r2, S2,
        eb_mono (eb_seq h0 (eb_ite_true rfl (eb_seq h1 (eb_seq h2 (eb_ite_false hr2 (eb_nop r2 S2))))))
          (by change _ ≤ (w.length + 1) * stepB + 8 * n * n + 20; rw [hmulw]; omega),
        ?_, h2oth, h2inp, h2M, h2T⟩
      unfold checkWitness; rw [dif_pos hn, h2spec, hr2]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [List.replicate_zero] at h0
    simp only [List.head?_nil, Option.isSome_none] at h0
    have h1 := eb_peek .inp (fun r ob => { r with ok := !ob.isSome }) { r with flag := false } S
    rw [hw] at h1
    refine ⟨{ r with flag := false, ok := !w.head?.isSome }, S,
      eb_mono (eb_seq h0 (eb_ite_false rfl h1)) (by omega),
      ?_, fun _ _ _ _ => rfl, by rw [hw], by rw [hM, hMlen], by rw [hT]⟩
    unfold checkWitness; rw [dif_neg hn]
    cases w <;> rfl

-- 25. Cleanup all non-output stacks, write `r.ok` onto `.out`, reset register to `r0`
private def cleanupAndOut : MProg :=
  .seq (.push .out (fun r => r.ok))
    (.seq (clearStk .inp)
      (.seq (clearStk .sx)
        (.seq (clearStk .sw)
          (.seq (clearStk .sn)
            (.seq (clearStk .sn2)
              (.seq (clearStk .sM)
                (.seq (clearStk .sT)
                  (.seq (clearStk .sP)
                    (.seq (clearStk .sbak)
                      (.seq (clearStk .uA)
                        (.seq (clearStk .uB)
                          (.seq (clearStk .uC)
                            (.seq (clearStk .uD)
                              (.seq (clearStk .uE)
                                (.load (fun _ => r0))))))))))))))))

private lemma cleanupAndOut_exec (B : ℕ) (r : Reg) (S : Stks)
    (hout : S .out = []) (hB : ∀ q, (S q).length ≤ B) :
    ExecBound cleanupAndOut (r, S) (42 * B + 35)
      (r0, fun q => if q = .out then [r.ok] else []) := by
  have hclear_b : ∀ (k : Stk) (r' : Reg) (S' : Stks),
      (S' k).length ≤ B →
      ExecBound (clearStk k) (r', S') (3 * B + 2)
        ({ r' with flag := false }, Function.update S' k []) := fun k r' S' hle =>
    eb_mono (clearStk_exec k (S' k) r' S' rfl) (by omega)
  let rf : Reg := { r with flag := false }
  have hrf : ({ rf with flag := false } : Reg) = rf := rfl
  have hp := eb_push .out (fun r => r.ok) r S
  let S0 := Function.update S .out (r.ok :: S .out)
  have h1 := hclear_b .inp r S0 (by simp [S0]; exact hB .inp)
  let S1 := Function.update S0 .inp []
  have h2 := hclear_b .sx rf S1 (by simp [S1, S0]; exact hB .sx)
  rw [hrf] at h2
  let S2 := Function.update S1 .sx []
  have h3 := hclear_b .sw rf S2 (by simp [S2, S1, S0]; exact hB .sw)
  rw [hrf] at h3
  let S3 := Function.update S2 .sw []
  have h4 := hclear_b .sn rf S3 (by simp [S3, S2, S1, S0]; exact hB .sn)
  rw [hrf] at h4
  let S4 := Function.update S3 .sn []
  have h5 := hclear_b .sn2 rf S4 (by simp [S4, S3, S2, S1, S0]; exact hB .sn2)
  rw [hrf] at h5
  let S5 := Function.update S4 .sn2 []
  have h6 := hclear_b .sM rf S5 (by simp [S5, S4, S3, S2, S1, S0]; exact hB .sM)
  rw [hrf] at h6
  let S6 := Function.update S5 .sM []
  have h7 := hclear_b .sT rf S6 (by simp [S6, S5, S4, S3, S2, S1, S0]; exact hB .sT)
  rw [hrf] at h7
  let S7 := Function.update S6 .sT []
  have h8 := hclear_b .sP rf S7 (by simp [S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .sP)
  rw [hrf] at h8
  let S8 := Function.update S7 .sP []
  have h9 := hclear_b .sbak rf S8 (by simp [S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .sbak)
  rw [hrf] at h9
  let S9 := Function.update S8 .sbak []
  have h10 := hclear_b .uA rf S9 (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .uA)
  rw [hrf] at h10
  let S10 := Function.update S9 .uA []
  have h11 := hclear_b .uB rf S10 (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .uB)
  rw [hrf] at h11
  let S11 := Function.update S10 .uB []
  have h12 := hclear_b .uC rf S11 (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .uC)
  rw [hrf] at h12
  let S12 := Function.update S11 .uC []
  have h13 := hclear_b .uD rf S12 (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .uD)
  rw [hrf] at h13
  let S13 := Function.update S12 .uD []
  have h14 := hclear_b .uE rf S13 (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]; exact hB .uE)
  rw [hrf] at h14
  let S14 := Function.update S13 .uE []
  have h15 := eb_load (fun _ : Reg => r0) rf S14
  have hSeq : S14 = fun q => if q = .out then [r.ok] else [] := by
    ext q; cases q <;> simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, hout]
  have hcomb := eb_seq hp (eb_seq h1 (eb_seq h2 (eb_seq h3 (eb_seq h4 (eb_seq h5 (eb_seq h6 (eb_seq h7
    (eb_seq h8 (eb_seq h9 (eb_seq h10 (eb_seq h11 (eb_seq h12 (eb_seq h13 (eb_seq h14 h15))))))))))))))
  rw [hSeq] at hcomb
  exact eb_mono hcomb (by omega)

-- 26. Split `sx` into `sM` (first n*n bits) and `sT` (remaining bits), check `isCanonBits`
private def verifySplitCanon : MProg :=
  .seq (moveExactRev .sx .uA .sn2 .uB)
    (.seq (revMove .uA .sM)
      (.seq (revMove .sx .uA)
        (.seq (revMove .uA .sT)
          (checkCanon .sT .uA))))

private lemma verifySplitCanon_exec (n : ℕ) (rest w : Bits) (hnn_le : n * n ≤ rest.length)
    (r : Reg) (S : Stks)
    (hw : S .inp = w) (hrest : S .sx = rest)
    (hsn : S .sn = List.replicate n true) (hsn2 : S .sn2 = List.replicate (n * n) true)
    (hoth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .sn → q ≠ .sn2 → S q = []) :
    let M := rest.take (n * n)
    let tbits := rest.drop (n * n)
    ∃ r' S',
      ExecBound verifySplitCanon (r, S) (30 * rest.length + 25) (r', S') ∧
      r'.ok = isCanonBits tbits ∧
      S' .inp = w ∧ S' .sn = List.replicate n true ∧ S' .sn2 = List.replicate (n * n) true ∧
      S' .sM = M ∧ S' .sT = tbits ∧
      (∀ q, q ≠ .inp → q ≠ .sn → q ≠ .sn2 → q ≠ .sM → q ≠ .sT → S' q = []) := by
  intro M tbits
  have hMlen : M.length = n * n := by rw [List.length_take, Nat.min_eq_left hnn_le]
  have hTlen : tbits.length ≤ rest.length := by rw [List.length_drop]; omega
  obtain ⟨r8, _, _, _, h10⟩ := moveExactRev_exec
    (by decide : Stk.sx ≠ .uA) (by decide) (by decide) (by decide) (by decide) (by decide)
    r S hsn2 (hoth .uB (by decide) (by decide) (by decide) (by decide))
    (by rw [hrest]; exact hnn_le)
  let S9 := Function.update (Function.update S .sx ((S .sx).drop (n * n)))
    .uA (((S .sx).take (n * n)).reverse ++ S .uA)
  have hS9A : S9 .uA = M.reverse := by
    simp [S9, hrest, hoth .uA (by decide) (by decide) (by decide) (by decide), M]
  obtain ⟨r9, _, _, _, _, h11⟩ := revMove_exec (by decide : Stk.uA ≠ .sM) M.reverse r8 S9 hS9A
  let S10 := Function.update (Function.update S9 .uA []) .sM (M.reverse.reverse ++ S9 .sM)
  have hS10sx : S10 .sx = tbits := by simp [S10, S9, hrest, tbits]
  obtain ⟨r10, _, _, _, _, h12⟩ := revMove_exec (by decide : Stk.sx ≠ .uA) tbits r9 S10 hS10sx
  let S11 := Function.update (Function.update S10 .sx []) .uA (tbits.reverse ++ S10 .uA)
  have hS11A : S11 .uA = tbits.reverse := by simp [S11, S10]
  obtain ⟨r11, _, _, _, _, h13⟩ := revMove_exec (by decide : Stk.uA ≠ .sT) tbits.reverse r10 S11 hS11A
  let S12 := Function.update (Function.update S11 .uA []) .sT (tbits.reverse.reverse ++ S11 .sT)
  have hS12M : S12 .sM = M := by
    simp [S12, S11, S10, S9, hoth .sM (by decide) (by decide) (by decide) (by decide)]
  have hS12T : S12 .sT = tbits := by
    simp [S12, S11, S10, S9, hoth .sT (by decide) (by decide) (by decide) (by decide)]
  have hS12w : S12 .inp = w := by simp [S12, S11, S10, S9, hw]
  have hS12sn : S12 .sn = List.replicate n true := by simp [S12, S11, S10, S9, hsn]
  have hS12sn2 : S12 .sn2 = List.replicate (n * n) true := by simp [S12, S11, S10, S9, hsn2]
  have hS12oth : ∀ q, q ≠ .inp → q ≠ .sn → q ≠ .sn2 → q ≠ .sM → q ≠ .sT → S12 q = [] := by
    intro q hqi hqn hqn2 hqM hqT
    by_cases hqA : q = .uA
    · subst hqA; simp [S12]
    · by_cases hqx : q = .sx
      · subst hqx; simp [S12, S11]
      · simp [S12, S11, S10, S9, hqT, hqA, hqx, hqM, hoth q hqi hqx hqn hqn2]
  obtain ⟨r12, h14ok, _, _, h14⟩ := checkCanon_exec (by decide : Stk.sT ≠ .uA) r11 S12
    (hS12oth .uA (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hS12T] at h14ok
  refine ⟨r12, S12,
    eb_mono (eb_seq h10 (eb_seq h11 (eb_seq h12 (eb_seq h13 h14))))
      (by rw [hS12T, List.length_reverse, List.length_reverse, hMlen]; omega),
    h14ok, hS12w, hS12sn, hS12sn2, hS12M, hS12T, hS12oth⟩

-- 27. Graph & witness checks on parsed (n, M, tbits, w)
private def verifyChecks : MProg :=
  .seq checkUpperTriProg
    (.ite (fun r => r.ok)
      (.seq checkCubicProg
        (.ite (fun r => r.ok) witnessLoopProg .nop))
      .nop)

private lemma verifyChecks_exec (L n : ℕ) (M tbits w : Bits)
    (hMlen : M.length = n * n) (hnnL : n * n ≤ L) (hnL : n ≤ L) (hTlen : tbits.length ≤ L) (hwL : w.length ≤ L)
    (r : Reg) (S : Stks)
    (hw : S .inp = w) (hsn : S .sn = List.replicate n true) (hsn2 : S .sn2 = List.replicate (n * n) true)
    (hM : S .sM = M) (hT : S .sT = tbits)
    (hoth : ∀ q, q ≠ .inp → q ≠ .sn → q ≠ .sn2 → q ≠ .sM → q ≠ .sT → S q = []) :
    ∃ r' S',
      ExecBound verifyChecks (r, S) (400 * (L + 1) ^ 3) (r', S') ∧
      r'.ok = (checkUpperTri n M && checkCubic n M && checkWitness n M (bitsVal tbits) w) ∧
      S' .out = [] ∧
      ∀ q, (S' q).length ≤ L := by
  have hpow3 : (L + 1) ^ 3 = (L + 1) * (L + 1) * (L + 1) := by rw [pow_succ, pow_two]
  have hpow0 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
  have hpow2 : (L + 1) * (L + 1) ≤ (L + 1) ^ 3 := by
    rw [hpow3]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have hpow1 : L + 1 ≤ (L + 1) ^ 3 := by
    have h1 : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self (L + 1)
    omega
  have hSlen : ∀ q, (S q).length ≤ L := by
    intro q
    by_cases hqi : q = .inp
    · subst hqi; rw [hw]; exact hwL
    · by_cases hqn : q = .sn
      · subst hqn; rw [hsn, List.length_replicate]; exact hnL
      · by_cases hqn2 : q = .sn2
        · subst hqn2; rw [hsn2, List.length_replicate]; exact hnnL
        · by_cases hqM : q = .sM
          · subst hqM; rw [hM, hMlen]; exact hnnL
          · by_cases hqT : q = .sT
            · subst hqT; rw [hT]; exact hTlen
            · rw [hoth q hqi hqn hqn2 hqM hqT]; simp
  obtain ⟨r13, h15ok, h15⟩ := checkUpperTriProg_exec n M r S hsn hM hMlen
    (hoth .sbak (by decide) (by decide) (by decide) (by decide) (by decide))
    (hoth .uA (by decide) (by decide) (by decide) (by decide) (by decide))
    (hoth .uB (by decide) (by decide) (by decide) (by decide) (by decide))
    (hoth .uC (by decide) (by decide) (by decide) (by decide) (by decide))
  have hut_b : 14 * n * n + 30 * n + 20 ≤ 44 * L + 20 := by
    have : 14 * n * n = 14 * (n * n) := Nat.mul_assoc 14 n n; omega
  cases hut : checkUpperTri n M with
  | false =>
    rw [hut] at h15ok
    refine ⟨r13, S,
      eb_mono (eb_seq h15 (eb_ite_false h15ok (eb_nop r13 S))) (by omega),
      by simp [h15ok], hoth .out (by decide) (by decide) (by decide) (by decide) (by decide), hSlen⟩
  | true =>
    rw [hut] at h15ok
    obtain ⟨r14, h16ok, h16⟩ := checkCubicProg_exec n M r13 S hsn hM hMlen
      (hoth .sbak (by decide) (by decide) (by decide) (by decide) (by decide))
      (hoth .uA (by decide) (by decide) (by decide) (by decide) (by decide))
      (hoth .uB (by decide) (by decide) (by decide) (by decide) (by decide))
      (hoth .uC (by decide) (by decide) (by decide) (by decide) (by decide))
      (hoth .uD (by decide) (by decide) (by decide) (by decide) (by decide))
    have hcub_b : (15 * n * n + 40 * n + 35) * n + 15 * n + 15 ≤ 55 * ((L + 1) * (L + 1)) + 50 * L + 15 := by
      have h15n : 15 * n * n = 15 * (n * n) := Nat.mul_assoc 15 n n
      have h1' : (15 * n * n + 40 * n + 35) * n ≤ (55 * L + 35) * L :=
        Nat.mul_le_mul (by omega) hnL
      have h2' : 55 * L * L ≤ 55 * ((L + 1) * (L + 1)) := by
        have ha : L * L ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 55 ha
      have h3' : (55 * L + 35) * L = 55 * L * L + 35 * L := Nat.add_mul _ _ _
      omega
    cases hcu : checkCubic n M with
    | false =>
      rw [hcu] at h16ok
      refine ⟨r14, S,
        eb_mono (eb_seq h15 (eb_ite_true h15ok (eb_seq h16 (eb_ite_false h16ok (eb_nop r14 S))))) (by omega),
        by simp [h16ok], hoth .out (by decide) (by decide) (by decide) (by decide) (by decide), hSlen⟩
    | true =>
      rw [hcu] at h16ok
      obtain ⟨r15, S13, h17, h17ok, h17oth, h17inp, h17M, h17T⟩ :=
        witnessLoopProg_exec n M tbits w r14 S h16ok hsn hsn2 hM hMlen hT hw
          (hoth .sP (by decide) (by decide) (by decide) (by decide) (by decide))
          (hoth .sbak (by decide) (by decide) (by decide) (by decide) (by decide))
          (hoth .uA (by decide) (by decide) (by decide) (by decide) (by decide))
          (hoth .uB (by decide) (by decide) (by decide) (by decide) (by decide))
          (hoth .uC (by decide) (by decide) (by decide) (by decide) (by decide))
          (hoth .uD (by decide) (by decide) (by decide) (by decide) (by decide))
      have hwit_b : (w.length + 1) * ((15 * n * n + 80 * n + 12 * tbits.length + 120) * (n + 1)) +
          8 * n * n + 20 ≤ 200 * (L + 1) ^ 3 := by
        have h15n : 15 * n * n = 15 * (n * n) := Nat.mul_assoc 15 n n
        have h8n : 8 * n * n = 8 * (n * n) := Nat.mul_assoc 8 n n
        have ha : 15 * n * n + 80 * n + 12 * tbits.length + 120 ≤ 120 * (L + 1) := by omega
        have hb : (15 * n * n + 80 * n + 12 * tbits.length + 120) * (n + 1) ≤
            120 * (L + 1) * (L + 1) :=
          Nat.mul_le_mul ha (by omega)
        have hc : (w.length + 1) * ((15 * n * n + 80 * n + 12 * tbits.length + 120) * (n + 1)) ≤
            (L + 1) * (120 * (L + 1) * (L + 1)) :=
          Nat.mul_le_mul (by omega) hb
        have hd : (L + 1) * (120 * (L + 1) * (L + 1)) = 120 * (L + 1) ^ 3 := by
          rw [hpow3]; ring
        omega
      refine ⟨r15, S13,
        eb_mono (eb_seq h15 (eb_ite_true h15ok (eb_seq h16 (eb_ite_true h16ok h17)))) (by omega),
        by simp [h17ok],
        by rw [h17oth .out (by decide) (by decide) (by decide)]; exact hoth .out (by decide) (by decide) (by decide) (by decide) (by decide),
        ?_⟩
      intro q
      by_cases hqi : q = .inp
      · subst hqi; omega
      · by_cases hqM : q = .sM
        · subst hqM; omega
        · by_cases hqT : q = .sT
          · subst hqT; omega
          · rw [h17oth q hqi hqM hqT]; exact hSlen q

-- 28. Decode n, compute n*n, split M & tbits, check canonical tbits
private def verifyDecodeAndSplit : MProg :=
  .seq (copyPreserve .sx .uD .uA)
    (.seq (decodeNatBounded .uE .sn .uD .uA .uB)
      (.seq (clearStk .uD)
        (.ite (fun r => r.ok)
          (.seq (copyPreserve .sx .uD .uA)
            (.seq (mulSquareBounded .sn .sn2 .uD .uA .uB .uC)
              (.seq (clearStk .uD)
                (.ite (fun r => r.ok) verifySplitCanon .nop))))
          .nop)))

private lemma verifyDecodeAndSplit_exec (L : ℕ) (nbits rest w : Bits)
    (hnbL : nbits.length ≤ L) (hrestL : rest.length ≤ L) (hwL : w.length ≤ L)
    (r : Reg) (S : Stks)
    (hw : S .inp = w) (hrest : S .sx = rest) (hE : S .uE = nbits)
    (hoth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .uE → S q = []) :
    let n := bitsVal nbits
    ∃ r' S',
      ExecBound verifyDecodeAndSplit (r, S) (160 * (L + 1) ^ 3) (r', S') ∧
      S' .out = [] ∧
      (∀ q, (S' q).length ≤ L) ∧
      if n * n ≤ rest.length then
        let M := rest.take (n * n)
        let tbits := rest.drop (n * n)
        r'.ok = isCanonBits tbits ∧ M.length = n * n ∧ n * n ≤ L ∧ n ≤ L ∧ tbits.length ≤ L ∧
        S' .inp = w ∧ S' .sn = List.replicate n true ∧ S' .sn2 = List.replicate (n * n) true ∧
        S' .sM = M ∧ S' .sT = tbits ∧
        (∀ q, q ≠ .inp → q ≠ .sn → q ≠ .sn2 → q ≠ .sM → q ≠ .sT → S' q = [])
      else
        r'.ok = false := by
  intro n
  have hpow3 : (L + 1) ^ 3 = (L + 1) * (L + 1) * (L + 1) := by rw [pow_succ, pow_two]
  have hpow2 : (L + 1) * (L + 1) ≤ (L + 1) ^ 3 := by
    rw [hpow3]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have hpow1 : L + 1 ≤ (L + 1) ^ 3 := by
    have h1 : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self (L + 1); omega
  obtain ⟨r4, _, _, _, h4⟩ := copyPreserve_exec (by decide : Stk.sx ≠ .uD) (by decide) (by decide)
    r S (hoth .uA (by decide) (by decide) (by decide))
  let S3 := Function.update S .uD (S .sx ++ S .uD)
  have hS3D : S3 .uD = rest := by simp [S3, hrest, hoth .uD (by decide) (by decide) (by decide)]
  have hS3E : S3 .uE = nbits := by simp [S3, hE]
  have hS3oth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .uE → q ≠ .uD → S3 q = [] := by
    intro q hqi hqx hqE hqD; simp [S3, hqD, hoth q hqi hqx hqE]
  obtain ⟨r5, S4, h5, h5oth, h5E, h5A, h5B, h5cons, h5spec⟩ :=
    decodeNatBounded_exec (src := .uE) (dst := .sn) (budget := .uD) (revSrc := .uA) (tmp := .uB)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r4 S3 (hS3oth .sn (by decide) (by decide) (by decide) (by decide))
      (hS3oth .uA (by decide) (by decide) (by decide) (by decide))
      (hS3oth .uB (by decide) (by decide) (by decide) (by decide))
  rw [hS3E] at h5spec
  rw [hS3D] at h5spec h5cons
  have h6 := clearStk_exec .uD (S4 .uD) r5 S4 rfl
  let S5 := Function.update S4 .uD []
  have hS5oth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .sn → S5 q = [] := by
    intro q hqi hqx hqn
    by_cases hqD : q = .uD
    · subst hqD; simp [S5]
    · by_cases hqE : q = .uE
      · subst hqE; simp [S5, h5E]
      · by_cases hqA : q = .uA
        · subst hqA; simp [S5, h5A]
        · by_cases hqB : q = .uB
          · subst hqB; simp [S5, h5B]
          · simp only [S5, update_other (Ne.symm hqD)]
            rw [h5oth q hqE hqn hqD hqA hqB]; exact hS3oth q hqi hqx hqE hqD
  have hS5w : S5 .inp = w := by simp [S5, h5oth .inp (by decide) (by decide) (by decide) (by decide) (by decide), S3, hw]
  have hS5rest : S5 .sx = rest := by simp [S5, h5oth .sx (by decide) (by decide) (by decide) (by decide) (by decide), S3, hrest]
  have hS5sn : S5 .sn = S4 .sn := by simp [S5]
  have hdec_b : (14 * (S3 .uD).length + 25) * (S3 .uE).length + 4 * (S3 .uE).length + 10 ≤
      14 * ((L + 1) * (L + 1)) + 29 * L + 10 := by
    rw [hS3D, hS3E]
    have h1' : (14 * rest.length + 25) * nbits.length ≤ (14 * L + 25) * L := Nat.mul_le_mul (by omega) hnbL
    have h2' : 14 * L * L ≤ 14 * ((L + 1) * (L + 1)) := by
      have ha : L * L ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 ha
    have h3' : (14 * L + 25) * L = 14 * L * L + 25 * L := Nat.add_mul _ _ _
    omega
  by_cases hn_le : n ≤ rest.length
  · rw [if_pos hn_le] at h5spec
    obtain ⟨h5ok, h5sn⟩ := h5spec
    obtain ⟨r6, _, _, _, h7⟩ := copyPreserve_exec (by decide : Stk.sx ≠ .uD) (by decide) (by decide)
      { r5 with flag := false } S5 (hS5oth .uA (by decide) (by decide) (by decide))
    let S6 := Function.update S5 .uD (S5 .sx ++ S5 .uD)
    have hS6D : S6 .uD = rest := by simp [S6, hS5rest, hS5oth .uD (by decide) (by decide) (by decide)]
    have hS6sn : S6 .sn = List.replicate n true := by simp [S6, hS5sn, h5sn, n]
    have hS6oth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .sn → q ≠ .uD → S6 q = [] := by
      intro q hqi hqx hqn hqD; simp [S6, hqD, hS5oth q hqi hqx hqn]
    obtain ⟨r7, S7, h8, h8oth, h8cons, h8spec⟩ :=
      mulSquareBounded_exec (un := .sn) (dst := .sn2) (budget := .uD) (outer := .uA) (tmp1 := .uB) (tmp2 := .uC)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        r6 S6 hS6sn
        (hS6oth .sn2 (by decide) (by decide) (by decide) (by decide))
        (hS6oth .uA (by decide) (by decide) (by decide) (by decide))
        (hS6oth .uB (by decide) (by decide) (by decide) (by decide))
        (hS6oth .uC (by decide) (by decide) (by decide) (by decide))
    rw [hS6D] at h8spec h8cons
    have h9 := clearStk_exec .uD (S7 .uD) r7 S7 rfl
    let S8 := Function.update S7 .uD []
    have hS8oth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .sn → q ≠ .sn2 → S8 q = [] := by
      intro q hqi hqx hqn hqn2
      by_cases hqD : q = .uD
      · subst hqD; simp [S8]
      · simp only [S8, update_other (Ne.symm hqD)]
        rw [h8oth q hqn2 hqD]; exact hS6oth q hqi hqx hqn hqD
    have hS8w : S8 .inp = w := by simp [S8, h8oth .inp (by decide) (by decide), S6, hS5w]
    have hS8rest : S8 .sx = rest := by simp [S8, h8oth .sx (by decide) (by decide), S6, hS5rest]
    have hS8sn : S8 .sn = List.replicate n true := by simp [S8, h8oth .sn (by decide) (by decide), hS6sn]
    have hS8sn2 : S8 .sn2 = S7 .sn2 := by simp [S8]
    have hmul_b : (14 * n + 15) * n + 9 * n + 10 ≤ 14 * ((L + 1) * (L + 1)) + 24 * L + 10 := by
      have h1' : 14 * n * n ≤ 14 * ((L + 1) * (L + 1)) := by
        have ha : n * n ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 ha
      have h2' : (14 * n + 15) * n = 14 * n * n + 15 * n := Nat.add_mul _ _ _
      omega
    by_cases hnn_le : n * n ≤ rest.length
    · rw [if_pos hnn_le] at h8spec
      obtain ⟨h8ok, h8sn2⟩ := h8spec
      have hS8sn2' : S8 .sn2 = List.replicate (n * n) true := by rw [hS8sn2, h8sn2]
      obtain ⟨r12, S12, h10, h10ok, h12w, h12sn, h12sn2, h12M, h12T, h12oth⟩ :=
        verifySplitCanon_exec n rest w hnn_le { r7 with flag := false } S8 hS8w hS8rest hS8sn hS8sn2' hS8oth
      have hMlen : (rest.take (n * n)).length = n * n := by rw [List.length_take, Nat.min_eq_left hnn_le]
      have hTlen : (rest.drop (n * n)).length ≤ L := by rw [List.length_drop]; omega
      refine ⟨r12, S12,
        eb_mono (eb_seq h4 (eb_seq h5 (eb_seq h6 (eb_ite_true h5ok (eb_seq h7 (eb_seq h8 (eb_seq h9
          (eb_ite_true h8ok h10)))))))) (by rw [hrest, hS5rest]; omega),
        h12oth .out (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
      · intro q
        by_cases hqi : q = .inp
        · subst hqi; rw [h12w]; exact hwL
        · by_cases hqn : q = .sn
          · subst hqn; rw [h12sn, List.length_replicate]; omega
          · by_cases hqn2 : q = .sn2
            · subst hqn2; rw [h12sn2, List.length_replicate]; omega
            · by_cases hqM : q = .sM
              · subst hqM; rw [h12M, hMlen]; omega
              · by_cases hqT : q = .sT
                · subst hqT; rw [h12T]; exact hTlen
                · rw [h12oth q hqi hqn hqn2 hqM hqT]; simp
      · rw [if_pos hnn_le]
        exact ⟨h10ok, hMlen, by omega, by omega, hTlen, h12w, h12sn, h12sn2, h12M, h12T, h12oth⟩
    · rw [if_neg hnn_le] at h8spec
      refine ⟨{ r7 with flag := false }, S8,
        eb_mono (eb_seq h4 (eb_seq h5 (eb_seq h6 (eb_ite_true h5ok (eb_seq h7 (eb_seq h8 (eb_seq h9
          (eb_ite_false h8spec (eb_nop _ S8))))))))) (by rw [hrest, hS5rest]; omega),
        hS8oth .out (by decide) (by decide) (by decide) (by decide), ?_, by rw [if_neg hnn_le]; exact h8spec⟩
      intro q
      by_cases hqi : q = .inp
      · subst hqi; rw [hS8w]; exact hwL
      · by_cases hqx : q = .sx
        · subst hqx; rw [hS8rest]; exact hrestL
        · by_cases hqn : q = .sn
          · subst hqn; rw [hS8sn, List.length_replicate]; omega
          · by_cases hqn2 : q = .sn2
            · subst hqn2; rw [hS8sn2]; omega
            · rw [hS8oth q hqi hqx hqn hqn2]; simp
  · rw [if_neg hn_le] at h5spec
    have hnn_gt : ¬ (n * n ≤ rest.length) := by have : n ≤ n * n := Nat.le_mul_self n; omega
    refine ⟨{ r5 with flag := false }, S5,
      eb_mono (eb_seq h4 (eb_seq h5 (eb_seq h6 (eb_ite_false h5spec (eb_nop _ S5))))) (by rw [hrest]; omega),
      hS5oth .out (by decide) (by decide) (by decide), ?_, by rw [if_neg hnn_gt]; exact h5spec⟩
    intro q
    by_cases hqi : q = .inp
    · subst hqi; rw [hS5w]; exact hwL
    · by_cases hqx : q = .sx
      · subst hqx; rw [hS5rest]; exact hrestL
      · by_cases hqn : q = .sn
        · subst hqn; rw [hS5sn]; omega
        · rw [hS5oth q hqi hqx hqn]; simp

-- 29. Top-level parsing + verification
private def verifyParse : MProg :=
  .seq (parseFrameProg .inp .sx .uA .uB)
    (.seq (parseFrameProg .sx .uE .uA .uB)
      (.ite (fun r => r.ok)
        (.seq (checkCanon .uE .uA)
          (.ite (fun r => r.ok) verifyDecodeAndSplit .nop))
        .nop))

private def verifyCore : MProg :=
  .seq verifyParse (.ite (fun r => r.ok) verifyChecks .nop)

private def verifyProg : MProg :=
  .seq verifyCore cleanupAndOut

private lemma verifyParse_exec (x w : Bits) :
    let L := (frame x ++ w).length
    ∃ r' S',
      ExecBound verifyParse (r0, fun q => if q = .inp then frame x ++ w else [])
        (250 * (L + 1) ^ 3) (r', S') ∧
      S' .out = [] ∧
      (∀ q, (S' q).length ≤ L) ∧
      match parseX x with
      | none => r'.ok = false
      | some (n, M, tbits) =>
          r'.ok = true ∧ M.length = n * n ∧ n * n ≤ L ∧ n ≤ L ∧ tbits.length ≤ L ∧
          S' .inp = w ∧ S' .sn = List.replicate n true ∧ S' .sn2 = List.replicate (n * n) true ∧
          S' .sM = M ∧ S' .sT = tbits ∧
          (∀ q, q ≠ .inp → q ≠ .sn → q ≠ .sn2 → q ≠ .sM → q ≠ .sT → S' q = []) := by
  intro L
  let S0 : Stks := fun q => if q = .inp then frame x ++ w else []
  have hL : (S0 .inp).length = L := rfl
  have hxL : x.length ≤ L := by
    have : L = (frame x).length + w.length := List.length_append
    unfold frame at this; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at this
    omega
  have hwL : w.length ≤ L := by
    have : L = (frame x).length + w.length := List.length_append; omega
  have hpow3 : (L + 1) ^ 3 = (L + 1) * (L + 1) * (L + 1) := by rw [pow_succ, pow_two]
  have hpow2 : (L + 1) * (L + 1) ≤ (L + 1) ^ 3 := by
    rw [hpow3]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have hpow1 : L + 1 ≤ (L + 1) ^ 3 := by
    have h1 : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self (L + 1); omega
  obtain ⟨r1, S1, h1, h1oth, h1A, h1B, _, _, h1spec⟩ :=
    parseFrameProg_exec (src := .inp) (dst := .sx) (cnt := .uA) (tmp := .uB)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r0 S0 rfl rfl rfl
  have hS0inp : S0 .inp = frame x ++ w := rfl
  rw [hS0inp, parseFrame_frame] at h1spec
  obtain ⟨_, hS1x, hS1w⟩ := h1spec
  have hS1oth : ∀ q, q ≠ .inp → q ≠ .sx → S1 q = [] := by
    intro q hqi hqx
    by_cases hqA : q = .uA
    · subst hqA; exact h1A
    · by_cases hqB : q = .uB
      · subst hqB; exact h1B
      · rw [h1oth q hqi hqx hqA hqB]; simp [S0, hqi]
  obtain ⟨r2, S2, h2, h2oth, h2A, h2B, h2sx_len, h2uE_len, h2spec⟩ :=
    parseFrameProg_exec (src := .sx) (dst := .uE) (cnt := .uA) (tmp := .uB)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r1 S1 (hS1oth .uE (by decide) (by decide)) (hS1oth .uA (by decide) (by decide)) (hS1oth .uB (by decide) (by decide))
  rw [hS1x] at h2spec h2sx_len h2uE_len
  have hS2oth : ∀ q, q ≠ .inp → q ≠ .sx → q ≠ .uE → S2 q = [] := by
    intro q hqi hqx hqE
    by_cases hqA : q = .uA
    · subst hqA; exact h2A
    · by_cases hqB : q = .uB
      · subst hqB; exact h2B
      · rw [h2oth q hqx hqE hqA hqB]; exact hS1oth q hqi hqx
  have hS2w : S2 .inp = w := by rw [h2oth .inp (by decide) (by decide) (by decide) (by decide), hS1w]
  cases hpx : parseFrame x with
  | none =>
    rw [hpx] at h2spec
    refine ⟨r2, S2,
      eb_mono (eb_seq h1 (eb_seq h2 (eb_ite_false h2spec (eb_nop r2 S2)))) (by rw [hL, hS1x]; omega),
      hS2oth .out (by decide) (by decide) (by decide), ?_, by unfold parseX; rw [hpx]; exact h2spec⟩
    intro q
    by_cases hqi : q = .inp
    · subst hqi; rw [hS2w]; exact hwL
    · by_cases hqx : q = .sx
      · subst hqx; omega
      · by_cases hqE : q = .uE
        · subst hqE; omega
        · rw [hS2oth q hqi hqx hqE]; simp
  | some p =>
    rcases p with ⟨nbits, rest⟩
    rw [hpx] at h2spec
    obtain ⟨hr2ok, hS2E, hS2rest⟩ := h2spec
    have hnbL : nbits.length ≤ L := by rw [← hS2E]; omega
    have hrestL : rest.length ≤ L := by rw [← hS2rest]; omega
    obtain ⟨r3, h3ok, _, _, h3⟩ := checkCanon_exec (by decide : Stk.uE ≠ .uA) r2 S2 (hS2oth .uA (by decide) (by decide) (by decide))
    rw [hS2E] at h3ok
    cases hcn : isCanonBits nbits with
    | false =>
      rw [hcn] at h3ok
      refine ⟨r3, S2,
        eb_mono (eb_seq h1 (eb_seq h2 (eb_ite_true hr2ok (eb_seq h3 (eb_ite_false h3ok (eb_nop r3 S2))))))
          (by rw [hL, hS1x, hS2E]; omega),
        hS2oth .out (by decide) (by decide) (by decide), ?_,
        by unfold parseX; rw [hpx]; simp [hcn, h3ok]⟩
      intro q
      by_cases hqi : q = .inp
      · subst hqi; rw [hS2w]; exact hwL
      · by_cases hqx : q = .sx
        · subst hqx; rw [hS2rest]; exact hrestL
        · by_cases hqE : q = .uE
          · subst hqE; rw [hS2E]; exact hnbL
          · rw [hS2oth q hqi hqx hqE]; simp
    | true =>
      rw [hcn] at h3ok
      obtain ⟨r4, S4, h4, h4out, h4len, h4spec⟩ :=
        verifyDecodeAndSplit_exec L nbits rest w hnbL hrestL hwL r3 S2 hS2w hS2rest hS2E hS2oth
      refine ⟨r4, S4,
        eb_mono (eb_seq h1 (eb_seq h2 (eb_ite_true hr2ok (eb_seq h3 (eb_ite_true h3ok h4)))))
          (by rw [hL, hS1x, hS2E]; omega),
        h4out, h4len, ?_⟩
      unfold parseX; rw [hpx]; dsimp only; rw [if_pos hcn]
      by_cases hnn : bitsVal nbits * bitsVal nbits ≤ rest.length
      · rw [if_pos hnn] at h4spec ⊢
        dsimp only at h4spec ⊢
        obtain ⟨h4ok, hrest_spec⟩ := h4spec
        cases hct : isCanonBits (rest.drop (bitsVal nbits * bitsVal nbits)) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact h4ok.trans hct
        | true =>
          simp only [↓reduceIte]; exact ⟨h4ok.trans hct, hrest_spec⟩
      · rw [if_neg hnn] at h4spec ⊢; exact h4spec

private lemma verifyCore_exec (x w : Bits) :
    let L := (frame x ++ w).length
    ∃ r' S',
      ExecBound verifyCore (r0, fun q => if q = .inp then frame x ++ w else [])
        (660 * (L + 1) ^ 3) (r', S') ∧
      r'.ok = verifyBool (x, w) ∧
      S' .out = [] ∧
      ∀ q, (S' q).length ≤ L := by
  intro L
  have hpow0 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
  have hwL : w.length ≤ L := by
    have : L = (frame x).length + w.length := List.length_append; omega
  obtain ⟨r1, S1, h1, h1out, h1len, h1spec⟩ := verifyParse_exec x w
  change ExecBound verifyParse _ (250 * (L + 1) ^ 3) _ at h1
  cases hpx : parseX x with
  | none =>
    rw [hpx] at h1spec
    refine ⟨r1, S1,
      eb_mono (eb_seq h1 (eb_ite_false h1spec (eb_nop r1 S1))) (by omega),
      by unfold verifyBool; rw [hpx]; exact h1spec, h1out, h1len⟩
  | some q =>
    rcases q with ⟨n, M, tbits⟩
    rw [hpx] at h1spec
    obtain ⟨h1ok, hMlen, hnnL, hnL, hTlen, h1w, h1sn, h1sn2, h1M, h1T, h1oth⟩ := h1spec
    obtain ⟨r2, S2, h2, h2ok, h2out, h2len⟩ :=
      verifyChecks_exec L n M tbits w hMlen hnnL hnL hTlen hwL r1 S1 h1w h1sn h1sn2 h1M h1T h1oth
    refine ⟨r2, S2,
      eb_mono (eb_seq h1 (eb_ite_true h1ok h2)) (by omega),
      by unfold verifyBool; rw [hpx]; exact h2ok, h2out, h2len⟩

private lemma verifyProg_outputs (p : Bits × Bits) :
    Nonempty (TM2OutputsInTime (compileProg .inp .out r0 verifyProg) (frame p.1 ++ p.2)
      (some [verifyBool p]) (Polynomial.eval (frame p.1 ++ p.2).length (Polynomial.C 800 * (Polynomial.X + 1) ^ 3))) := by
  rcases p with ⟨x, w⟩
  let L := (frame x ++ w).length
  obtain ⟨r1, S1, h1, hok, hout, hB⟩ := verifyCore_exec x w
  have h2 := cleanupAndOut_exec L r1 S1 hout hB
  rw [hok] at h2
  obtain ⟨t, ht, hex⟩ := eb_seq h1 h2
  have hpoly : Polynomial.eval L (Polynomial.C 800 * (Polynomial.X + 1) ^ 3) = 800 * (L + 1) ^ 3 := by
    simp
  have hpow3 : (L + 1) ^ 3 = (L + 1) * (L + 1) * (L + 1) := by rw [pow_succ, pow_two]
  have hpow1 : L + 1 ≤ (L + 1) ^ 3 := by
    have ha : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self (L + 1)
    have hb : (L + 1) * (L + 1) ≤ (L + 1) ^ 3 := by rw [hpow3]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
    omega
  have hbound : t + 1 ≤ Polynomial.eval L (Polynomial.C 800 * (Polynomial.X + 1) ^ 3) := by
    rw [hpoly]
    change t ≤ 660 * (L + 1) ^ 3 + (42 * L + 35) at ht
    omega
  exact compileProg_outputs .inp .out r0 verifyProg (frame x ++ w) [verifyBool (x, w)] t
    (Polynomial.eval L (Polynomial.C 800 * (Polynomial.X + 1) ^ 3)) hbound hex

private noncomputable def verifyTM2 :
    TM2ComputableInPolyTime (fun p : Bits × Bits => frame p.1 ++ p.2) (fun b : Bool => [b]) verifyBool where
  tm := compileProg .inp .out r0 verifyProg
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 800 * (Polynomial.X + 1) ^ 3
  outputsFun := fun p => by
    let F : List Bool → List Bool → Type := fun a b =>
      TM2OutputsInTime (compileProg .inp .out r0 verifyProg) a (some b)
        (Polynomial.eval (frame p.1 ++ p.2).length (Polynomial.C 800 * (Polynomial.X + 1) ^ 3))
    change F (List.map (Equiv.refl Bool).invFun (frame p.1 ++ p.2))
      (List.map (Equiv.refl Bool).invFun [verifyBool p])
    have hm1 : List.map (Equiv.refl Bool).invFun (frame p.1 ++ p.2) = frame p.1 ++ p.2 := by simp
    have hm2 : List.map (Equiv.refl Bool).invFun [verifyBool p] = [verifyBool p] := by simp
    rw [hm1, hm2]
    exact Classical.choice (verifyProg_outputs p)

end StackMachine

end OMA.P_mo_43679_R1_H1

theorem OMA.solution : OMA.R_mo_43679_R1.H1 := by
  refine ⟨OMA.P_mo_43679_R1_H1.verifyBool, 1, 2, ⟨OMA.P_mo_43679_R1_H1.verifyTM2⟩, ?_⟩
  exact OMA.P_mo_43679_R1_H1.verifyBool_spec
