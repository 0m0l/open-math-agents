import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time `FinTM2` verifier for explicit row transitions (`R2.H1.R1.H1`)

We build a structured stack-program DSL `Prog` that compiles directly to `Turing.FinTM2`,
prove compositional big-step soundness (`Runs`), implement the row-table verifier `V`,
establish an `O(N^6)` universal step bound on all inputs, and prove exact correctness on
all well-formed outer instances and arbitrary witness strings `z`.
-/

namespace RowVerifier

open ComplexityTheory BitstringEncoding Computability Turing StateTransition

/- ## Section 1: Structured Stack-Program DSL and Compiler to `FinTM2` -/

inductive Sym : Type
  | b0 | b1 | sep | endS
  deriving DecidableEq

def symEquivFin : Sym ≃ Fin 4 where
  toFun
    | .b0 => 0
    | .b1 => 1
    | .sep => 2
    | .endS => 3
  invFun
    | ⟨0, _⟩ => .b0
    | ⟨1, _⟩ => .b1
    | ⟨2, _⟩ => .sep
    | ⟨3, _⟩ => .endS
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Sym := Fintype.ofEquiv (Fin 4) symEquivFin.symm

abbrev Work := Fin 26
abbrev K := Option Work

def Γ : K → Type
  | none => Bool
  | some _ => Sym

structure Reg : Type where
  ok  : Bool
  flg : Bool
  a   : Option Sym
  b   : Option Sym
  io  : Option Bool
  deriving DecidableEq

def regEquiv : Reg ≃ Bool × Bool × Option Sym × Option Sym × Option Bool where
  toFun r := (r.ok, r.flg, r.a, r.b, r.io)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance : Fintype Reg :=
  Fintype.ofEquiv (Bool × Bool × Option Sym × Option Sym × Option Bool) regEquiv.symm

def initReg : Reg := ⟨true, false, none, none, none⟩

abbrev Stk := ∀ k : K, List (Γ k)

def getW (S : Stk) (k : Work) : List Sym := S (some k)

def setW (S : Stk) (k : Work) (l : List Sym) : Stk := Function.update S (some k) l

lemma getW_setW_self (S : Stk) (k : Work) (l : List Sym) : getW (setW S k l) k = l := by
  dsimp [getW, setW, Function.update]
  exact dif_pos rfl

lemma getW_setW_ne (S : Stk) {k k' : Work} (h : k' ≠ k) (l : List Sym) :
    getW (setW S k l) k' = getW S k' := by
  dsimp [getW, setW, Function.update]
  exact dif_neg (by intro heq; exact h (Option.some.inj heq))

lemma io_setW (S : Stk) (k : Work) (l : List Sym) : (setW S k l) none = S none := rfl

def AgreeExceptW (mod : List Work) (S S' : Stk) : Prop :=
  S' none = S none ∧ ∀ k : Work, k ∉ mod → getW S' k = getW S k

lemma agreeExceptW_refl (mod : List Work) (S : Stk) : AgreeExceptW mod S S :=
  ⟨rfl, fun _ _ => rfl⟩

lemma agreeExceptW_trans {m₁ m₂ : List Work} {S₀ S₁ S₂ : Stk}
    (h₁ : AgreeExceptW m₁ S₀ S₁) (h₂ : AgreeExceptW m₂ S₁ S₂) :
    AgreeExceptW (m₁ ++ m₂) S₀ S₂ :=
  ⟨h₂.1.trans h₁.1, fun k hk => by
    rw [List.mem_append, not_or] at hk
    exact (h₂.2 k hk.2).trans (h₁.2 k hk.1)⟩

lemma agreeExceptW_mono {m₁ m₂ : List Work} {S₀ S₁ : Stk}
    (h : AgreeExceptW m₁ S₀ S₁) (hsub : ∀ x ∈ m₁, x ∈ m₂) :
    AgreeExceptW m₂ S₀ S₁ :=
  ⟨h.1, fun k hk => h.2 k (fun hm => hk (hsub k hm))⟩

lemma agreeExceptW_setW (S : Stk) (k : Work) (l : List Sym) :
    AgreeExceptW [k] S (setW S k l) :=
  ⟨io_setW S k l, fun k' hk' => getW_setW_ne S (by simpa using hk') l⟩

inductive Prog : Type where
  | noop  : Prog
  | push  : (k : K) → (Reg → Γ k) → Prog
  | pop   : (k : K) → (Reg → Option (Γ k) → Reg) → Prog
  | peek  : (k : K) → (Reg → Option (Γ k) → Reg) → Prog
  | load  : (Reg → Reg) → Prog
  | seq   : Prog → Prog → Prog
  | ite   : (Reg → Bool) → Prog → Prog → Prog
  | while : (Reg → Bool) → Prog → Prog

def Prog.Labels : Prog → Type
  | .noop       => Empty
  | .push _ _   => Unit
  | .pop _ _    => Unit
  | .peek _ _   => Unit
  | .load _     => Unit
  | .seq p q    => p.Labels ⊕ q.Labels
  | .ite _ p q  => Unit ⊕ (p.Labels ⊕ q.Labels)
  | .while _ p  => Unit ⊕ p.Labels

def Prog.numLabels : Prog → ℕ
  | .noop       => 0
  | .push _ _   => 1
  | .pop _ _    => 1
  | .peek _ _   => 1
  | .load _     => 1
  | .seq p q    => p.numLabels + q.numLabels
  | .ite _ p q  => 1 + (p.numLabels + q.numLabels)
  | .while _ p  => 1 + p.numLabels

def Prog.labelsEquiv : (p : Prog) → p.Labels ≃ Fin p.numLabels
  | .noop      => finZeroEquiv.symm
  | .push _ _  => (Equiv.equivPUnit (Fin 1)).symm
  | .pop _ _   => (Equiv.equivPUnit (Fin 1)).symm
  | .peek _ _  => (Equiv.equivPUnit (Fin 1)).symm
  | .load _    => (Equiv.equivPUnit (Fin 1)).symm
  | .seq p q   => (Equiv.sumCongr p.labelsEquiv q.labelsEquiv).trans finSumFinEquiv
  | .ite _ p q =>
      (Equiv.sumCongr (Equiv.equivPUnit (Fin 1)).symm
        ((Equiv.sumCongr p.labelsEquiv q.labelsEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  | .while _ p =>
      (Equiv.sumCongr (Equiv.equivPUnit (Fin 1)).symm p.labelsEquiv).trans finSumFinEquiv

instance (p : Prog) : Fintype p.Labels :=
  Fintype.ofEquiv (Fin p.numLabels) p.labelsEquiv.symm

def Prog.entry {Λ : Type} : (p : Prog) → (p.Labels → Λ) → Λ → Λ
  | .noop,      _,   exit => exit
  | .push _ _,  emb, _    => emb ()
  | .pop _ _,   emb, _    => emb ()
  | .peek _ _,  emb, _    => emb ()
  | .load _,    emb, _    => emb ()
  | .seq p q,   emb, exit => p.entry (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) exit)
  | .ite _ _ _, emb, _    => emb (Sum.inl ())
  | .while _ _, emb, _    => emb (Sum.inl ())

def Prog.emit {Λ : Type} : (p : Prog) → (p.Labels → Λ) → Λ → p.Labels → TM2.Stmt Γ Λ Reg
  | .noop,      _,   _,    l => Empty.elim l
  | .push k f,  _,   exit, _ => .push k f (.goto fun _ => exit)
  | .pop k f,   _,   exit, _ => .pop k f (.goto fun _ => exit)
  | .peek k f,  _,   exit, _ => .peek k f (.goto fun _ => exit)
  | .load f,    _,   exit, _ => .load f (.goto fun _ => exit)
  | .seq p q,   emb, exit, Sum.inl l => p.emit (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) exit) l
  | .seq _ q,   emb, exit, Sum.inr l => q.emit (emb ∘ Sum.inr) exit l
  | .ite c p q, emb, exit, Sum.inl () =>
      .branch c (.goto fun _ => p.entry (emb ∘ Sum.inr ∘ Sum.inl) exit)
                (.goto fun _ => q.entry (emb ∘ Sum.inr ∘ Sum.inr) exit)
  | .ite _ p _, emb, exit, Sum.inr (Sum.inl l) => p.emit (emb ∘ Sum.inr ∘ Sum.inl) exit l
  | .ite _ _ q, emb, exit, Sum.inr (Sum.inr l) => q.emit (emb ∘ Sum.inr ∘ Sum.inr) exit l
  | .while c p, emb, exit, Sum.inl () =>
      .branch c (.goto fun _ => p.entry (emb ∘ Sum.inr) (emb (Sum.inl ())))
                (.goto fun _ => exit)
  | .while _ p, emb, _,    Sum.inr l => p.emit (emb ∘ Sum.inr) (emb (Sum.inl ())) l

def Prog.toFinTM2 (p : Prog) : FinTM2 where
  K := K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := none
  k₁ := none
  Γ := Γ
  Λ := Option p.Labels
  main := p.entry some none
  ΛFin := inferInstance
  σ := Reg
  initialState := initReg
  σFin := inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun
    | none => .halt
    | some l => p.emit some none l

def Runs (p : Prog) (r₀ : Reg) (S₀ : Stk) (r₁ : Reg) (S₁ : Stk) (t : ℕ) : Prop :=
  ∀ (Λ : Type) (m : Λ → TM2.Stmt Γ Λ Reg) (emb : p.Labels → Λ) (exit : Λ),
    (∀ l, m (emb l) = p.emit emb exit l) →
    ∃ n ≤ t,
      (flip bind (TM2.step m))^[n] (some ⟨some (p.entry emb exit), r₀, S₀⟩) =
        some ⟨some exit, r₁, S₁⟩

lemma runs_mono {p r₀ S₀ r₁ S₁ t t'} (h : Runs p r₀ S₀ r₁ S₁ t) (hle : t ≤ t') :
    Runs p r₀ S₀ r₁ S₁ t' := by
  intro Λ m emb exit hm
  obtain ⟨n, hn, he⟩ := h Λ m emb exit hm
  exact ⟨n, hn.trans hle, he⟩

lemma runs_noop (r : Reg) (S : Stk) : Runs .noop r S r S 0 := by
  intro Λ m emb exit _
  exact ⟨0, le_rfl, rfl⟩

lemma runs_push (k : K) (f : Reg → Γ k) (r : Reg) (S : Stk) :
    Runs (.push k f) r S r (Function.update S k (f r :: S k)) 1 := by
  intro Λ m emb exit hm
  refine ⟨1, le_rfl, ?_⟩
  simp [flip, TM2.step, Prog.entry, hm (), Prog.emit, TM2.stepAux]

lemma runs_pop (k : K) (f : Reg → Option (Γ k) → Reg) (r : Reg) (S : Stk) :
    Runs (.pop k f) r S (f r (S k).head?) (Function.update S k (S k).tail) 1 := by
  intro Λ m emb exit hm
  refine ⟨1, le_rfl, ?_⟩
  simp [flip, TM2.step, Prog.entry, hm (), Prog.emit, TM2.stepAux]

lemma runs_peek (k : K) (f : Reg → Option (Γ k) → Reg) (r : Reg) (S : Stk) :
    Runs (.peek k f) r S (f r (S k).head?) S 1 := by
  intro Λ m emb exit hm
  refine ⟨1, le_rfl, ?_⟩
  simp [flip, TM2.step, Prog.entry, hm (), Prog.emit, TM2.stepAux]

lemma runs_load (f : Reg → Reg) (r : Reg) (S : Stk) :
    Runs (.load f) r S (f r) S 1 := by
  intro Λ m emb exit hm
  refine ⟨1, le_rfl, ?_⟩
  simp [flip, TM2.step, Prog.entry, hm (), Prog.emit, TM2.stepAux]

lemma runs_seq {p q r₀ S₀ r₁ S₁ r₂ S₂ t₁ t₂}
    (hp : Runs p r₀ S₀ r₁ S₁ t₁) (hq : Runs q r₁ S₁ r₂ S₂ t₂) :
    Runs (.seq p q) r₀ S₀ r₂ S₂ (t₁ + t₂) := by
  intro Λ m emb exit hm
  obtain ⟨n₁, hn₁, he₁⟩ :=
    hp Λ m (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) exit) (fun l => hm (Sum.inl l))
  obtain ⟨n₂, hn₂, he₂⟩ := hq Λ m (emb ∘ Sum.inr) exit (fun l => hm (Sum.inr l))
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  change (flip bind (TM2.step m))^[n₂]
    ((flip bind (TM2.step m))^[n₁]
      (some ⟨some (p.entry (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) exit)), r₀, S₀⟩)) = _
  rw [he₁, he₂]

lemma runs_ite_true {c p q r₀ S₀ r₁ S₁ t} (hc : c r₀ = true)
    (hp : Runs p r₀ S₀ r₁ S₁ t) :
    Runs (.ite c p q) r₀ S₀ r₁ S₁ (t + 1) := by
  intro Λ m emb exit hm
  obtain ⟨n, hn, he⟩ := hp Λ m (emb ∘ Sum.inr ∘ Sum.inl) exit (fun l => hm (Sum.inr (Sum.inl l)))
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  have h1 : flip bind (TM2.step m) (some ⟨some ((Prog.ite c p q).entry emb exit), r₀, S₀⟩) =
      some ⟨some (p.entry (emb ∘ Sum.inr ∘ Sum.inl) exit), r₀, S₀⟩ := by
    simp [flip, TM2.step, Prog.entry, hm (Sum.inl ()), Prog.emit, TM2.stepAux, hc]
  rw [h1, he]

lemma runs_ite_false {c p q r₀ S₀ r₁ S₁ t} (hc : c r₀ = false)
    (hq : Runs q r₀ S₀ r₁ S₁ t) :
    Runs (.ite c p q) r₀ S₀ r₁ S₁ (t + 1) := by
  intro Λ m emb exit hm
  obtain ⟨n, hn, he⟩ := hq Λ m (emb ∘ Sum.inr ∘ Sum.inr) exit (fun l => hm (Sum.inr (Sum.inr l)))
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  have h1 : flip bind (TM2.step m) (some ⟨some ((Prog.ite c p q).entry emb exit), r₀, S₀⟩) =
      some ⟨some (q.entry (emb ∘ Sum.inr ∘ Sum.inr) exit), r₀, S₀⟩ := by
    simp [flip, TM2.step, Prog.entry, hm (Sum.inl ()), Prog.emit, TM2.stepAux, hc]
  rw [h1, he]

lemma runs_while_false {c p r₀ S₀} (hc : c r₀ = false) :
    Runs (.while c p) r₀ S₀ r₀ S₀ 1 := by
  intro Λ m emb exit hm
  refine ⟨1, le_rfl, ?_⟩
  simp [flip, TM2.step, Prog.entry, hm (Sum.inl ()), Prog.emit, TM2.stepAux, hc]

lemma runs_while_true {c p r₀ S₀ r₁ S₁ r₂ S₂ t₁ t₂} (hc : c r₀ = true)
    (hp : Runs p r₀ S₀ r₁ S₁ t₁)
    (hrest : Runs (.while c p) r₁ S₁ r₂ S₂ t₂) :
    Runs (.while c p) r₀ S₀ r₂ S₂ (t₁ + t₂ + 1) := by
  intro Λ m emb exit hm
  obtain ⟨n₁, hn₁, he₁⟩ := hp Λ m (emb ∘ Sum.inr) (emb (Sum.inl ())) (fun l => hm (Sum.inr l))
  obtain ⟨n₂, hn₂, he₂⟩ := hrest Λ m emb exit hm
  refine ⟨n₂ + n₁ + 1, by omega, ?_⟩
  rw [Nat.add_assoc, Function.iterate_add_apply, Function.iterate_succ_apply]
  have h1 : flip bind (TM2.step m) (some ⟨some ((Prog.while c p).entry emb exit), r₀, S₀⟩) =
      some ⟨some (p.entry (emb ∘ Sum.inr) (emb (Sum.inl ()))), r₀, S₀⟩ := by
    simp [flip, TM2.step, Prog.entry, hm (Sum.inl ()), Prog.emit, TM2.stepAux, hc]
  rw [h1]
  exact (congrArg ((flip bind (TM2.step m))^[n₂]) he₁).trans he₂

lemma iterate_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma tm2_halt_unique (tm : FinTM2) (c : tm.Cfg) (o₁ o₂ : List (tm.Γ tm.k₁)) (n₁ n₂ : ℕ)
    (h₁ : (flip bind tm.step)^[n₁] (some c) = some (haltList tm o₁))
    (h₂ : (flip bind tm.step)^[n₂] (some c) = some (haltList tm o₂)) :
    o₁ = o₂ := by
  have hstep : ∀ o, tm.step (haltList tm o) = none := fun _ => rfl
  have hle : ∀ {a b : ℕ} {x y : List (tm.Γ tm.k₁)}, a ≤ b →
      (flip bind tm.step)^[a] (some c) = some (haltList tm x) →
      (flip bind tm.step)^[b] (some c) = some (haltList tm y) → x = y := by
    intro a b x y hab ha hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    cases d with
    | zero =>
      have heq : haltList tm x = haltList tm y := Option.some.inj (ha.symm.trans hb)
      have hstk := congrArg (fun cfg => cfg.stk tm.k₁) heq
      simpa [haltList] using hstk
    | succ d =>
      rw [Nat.add_comm a (d + 1), Function.iterate_add_apply, ha,
        Function.iterate_succ_apply] at hb
      change (flip bind tm.step)^[d] (tm.step (haltList tm x)) = some (haltList tm y) at hb
      rw [hstep, iterate_bind_none] at hb
      cases hb
  rcases le_total n₁ n₂ with h | h
  · exact hle h h₁ h₂
  · exact (hle h h₂ h₁).symm

lemma runs_to_evals (p : Prog) (L out : List Bool) (t : ℕ)
    (h : Runs p initReg (initList p.toFinTM2 L).stk initReg (haltList p.toFinTM2 out).stk t) :
    ∃ n ≤ t + 1,
      (flip bind p.toFinTM2.step)^[n] (some (initList p.toFinTM2 L)) =
        some (haltList p.toFinTM2 out) := by
  obtain ⟨n, hn, he⟩ := h (Option p.Labels) p.toFinTM2.m some none (fun _ => rfl)
  refine ⟨n + 1, by omega, ?_⟩
  rw [Nat.add_comm n 1, Function.iterate_add_apply]
  exact (congrArg (flip bind p.toFinTM2.step) he).trans rfl

/- ## Section 2: Helper Combinators and Generic Stack Primitives -/

def whenOk (p : Prog) : Prog := .ite (fun r => r.ok) p .noop
def setOkFalse : Prog := .load (fun r => { r with ok := false })
def setFlg (v : Bool) : Prog := .load (fun r => { r with flg := v })
def pushW (k : Work) (f : Reg → Sym) : Prog := .push (some k) f
def popA (k : Work) : Prog := .pop (some k) (fun r o => { r with a := o })
def popB (k : Work) : Prog := .pop (some k) (fun r o => { r with b := o })
def peekA (k : Work) : Prog := .peek (some k) (fun r o => { r with a := o })
def peekB (k : Work) : Prog := .peek (some k) (fun r o => { r with b := o })

lemma runs_whenOk_false {p r S} (h : r.ok = false) :
    Runs (whenOk p) r S r S 1 :=
  runs_ite_false h (runs_noop r S)

lemma runs_whenOk_true {p r₀ S₀ r₁ S₁ t} (h : r₀.ok = true)
    (hp : Runs p r₀ S₀ r₁ S₁ t) :
    Runs (whenOk p) r₀ S₀ r₁ S₁ (t + 1) :=
  runs_ite_true h hp

lemma runs_pushW (k : Work) (f : Reg → Sym) (r : Reg) (S : Stk) :
    Runs (pushW k f) r S r (setW S k (f r :: getW S k)) 1 :=
  runs_push (some k) f r S

lemma runs_pushW_eq (k : Work) (f : Reg → Sym) (r : Reg) (S : Stk) {v : Sym} {xs : List Sym}
    (hv : f r = v) (hx : getW S k = xs) :
    Runs (pushW k f) r S r (setW S k (v :: xs)) 1 := by
  have hp := runs_pushW k f r S
  rw [hv, hx] at hp
  exact hp

lemma runs_popA (k : Work) (r : Reg) (S : Stk) :
    Runs (popA k) r S { r with a := (getW S k).head? } (setW S k (getW S k).tail) 1 :=
  runs_pop (some k) (fun r o => { r with a := o }) r S

lemma runs_popA_cons (k : Work) (r : Reg) (S : Stk) {x : Sym} {xs : List Sym}
    (h : getW S k = x :: xs) :
    Runs (popA k) r S { r with a := some x } (setW S k xs) 1 := by
  have hp := runs_popA k r S
  rw [h] at hp
  exact hp

lemma runs_popA_nil (k : Work) (r : Reg) (S : Stk) (h : getW S k = []) :
    Runs (popA k) r S { r with a := none } (setW S k []) 1 := by
  have hp := runs_popA k r S
  rw [h] at hp
  exact hp

lemma runs_popB (k : Work) (r : Reg) (S : Stk) :
    Runs (popB k) r S { r with b := (getW S k).head? } (setW S k (getW S k).tail) 1 :=
  runs_pop (some k) (fun r o => { r with b := o }) r S

lemma runs_popB_cons (k : Work) (r : Reg) (S : Stk) {x : Sym} {xs : List Sym}
    (h : getW S k = x :: xs) :
    Runs (popB k) r S { r with b := some x } (setW S k xs) 1 := by
  have hp := runs_popB k r S
  rw [h] at hp
  exact hp

lemma runs_popB_nil (k : Work) (r : Reg) (S : Stk) (h : getW S k = []) :
    Runs (popB k) r S { r with b := none } (setW S k []) 1 := by
  have hp := runs_popB k r S
  rw [h] at hp
  exact hp

lemma runs_peekA (k : Work) (r : Reg) (S : Stk) :
    Runs (peekA k) r S { r with a := (getW S k).head? } S 1 :=
  runs_peek (some k) (fun r o => { r with a := o }) r S

lemma runs_peekA_eq (k : Work) (r : Reg) (S : Stk) {xs : List Sym} (h : getW S k = xs) :
    Runs (peekA k) r S { r with a := xs.head? } S 1 := by
  have hp := runs_peekA k r S
  rw [h] at hp
  exact hp

lemma runs_peekB (k : Work) (r : Reg) (S : Stk) :
    Runs (peekB k) r S { r with b := (getW S k).head? } S 1 :=
  runs_peek (some k) (fun r o => { r with b := o }) r S

lemma runs_peekB_eq (k : Work) (r : Reg) (S : Stk) {xs : List Sym} (h : getW S k = xs) :
    Runs (peekB k) r S { r with b := xs.head? } S 1 := by
  have hp := runs_peekB k r S
  rw [h] at hp
  exact hp

/-- Empty stack `k`. -/
def clearW (k : Work) : Prog :=
  .seq (peekA k) (.while (fun r => r.a.isSome) (.seq (popA k) (peekA k)))

lemma runs_clearW (k : Work) (r : Reg) (S : Stk) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' k = [] ∧
      AgreeExceptW [k] S S' ∧
      Runs (clearW k) r S r' S' (3 * (getW S k).length + 2) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      getW S₀ k = xs → r₀.a = xs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧ getW S' k = [] ∧ AgreeExceptW [k] S₀ S' ∧
        Runs (.while (fun r => r.a.isSome) (.seq (popA k) (peekA k)))
          r₀ S₀ r' S' (3 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hS ha
      exact ⟨r₀, S₀, rfl, hS, agreeExceptW_refl _ _, runs_while_false (by simp [ha])⟩
    | cons x xs ih =>
      intro r₀ S₀ hS ha
      have hpop := runs_popA_cons k r₀ S₀ hS
      have hpeek := runs_peekA_eq k { r₀ with a := some x } (setW S₀ k xs) (getW_setW_self _ _ _)
      obtain ⟨r', S', hok', hk', hfr, hrest⟩ :=
        ih { r₀ with a := xs.head? } (setW S₀ k xs) (getW_setW_self _ _ _) rfl
      refine ⟨r', S', hok', hk',
        agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr) (by simp),
        runs_mono (runs_while_true (by simp [ha]) (runs_seq hpop hpeek) hrest) (by simp; omega)⟩
  obtain ⟨r', S', hok', hk', hfr, hrest⟩ :=
    hloop (getW S k) { r with a := (getW S k).head? } S rfl rfl
  exact ⟨r', S', hok', hk', hfr, runs_mono (runs_seq (runs_peekA k r S) hrest) (by omega)⟩

/-- Move all elements from `src` onto `dst` (reversing `src`). -/
def revMove (src dst : Work) : Prog :=
  .seq (peekA src)
    (.while (fun r => r.a.isSome)
      (.seq (popA src) (.seq (pushW dst (fun r => r.a.getD .b0)) (peekA src))))

lemma runs_revMove (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = [] ∧
      getW S' dst = (getW S src).reverse ++ getW S dst ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (revMove src dst) r S r' S' (4 * (getW S src).length + 2) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      getW S₀ src = xs → r₀.a = xs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧
        getW S' src = [] ∧
        getW S' dst = xs.reverse ++ getW S₀ dst ∧
        AgreeExceptW [src, dst] S₀ S' ∧
        Runs (.while (fun r => r.a.isSome)
            (.seq (popA src) (.seq (pushW dst (fun r => r.a.getD .b0)) (peekA src))))
          r₀ S₀ r' S' (4 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hS ha
      exact ⟨r₀, S₀, rfl, hS, by simp, agreeExceptW_refl _ _, runs_while_false (by simp [ha])⟩
    | cons x xs ih =>
      intro r₀ S₀ hS ha
      set S₁ := setW S₀ src xs
      set S₂ := setW S₁ dst (x :: getW S₀ dst)
      have hpop := runs_popA_cons src r₀ S₀ hS
      have hdst1 : getW S₁ dst = getW S₀ dst := getW_setW_ne S₀ hne.symm xs
      have hpush := runs_pushW_eq dst (fun r => r.a.getD .b0) { r₀ with a := some x } S₁ rfl hdst1
      have hsrc2 : getW S₂ src = xs := by
        rw [getW_setW_ne _ hne, getW_setW_self]
      have hpeek := runs_peekA_eq src { r₀ with a := some x } S₂ hsrc2
      obtain ⟨r', S', hok', hsrc', hdst', hfr, hrest⟩ :=
        ih { r₀ with a := xs.head? } S₂ hsrc2 rfl
      have hdst2 : getW S₂ dst = x :: getW S₀ dst := getW_setW_self _ _ _
      refine ⟨r', S', hok', hsrc', ?_, ?_, ?_⟩
      · rw [hdst', hdst2]; simp [List.reverse_cons]
      · exact agreeExceptW_mono
          (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW S₀ src xs)
            (agreeExceptW_setW S₁ dst _)) hfr)
          (by intro k hk; simp at hk ⊢; tauto)
      · exact runs_mono
          (runs_while_true (by simp [ha]) (runs_seq hpop (runs_seq hpush hpeek)) hrest)
          (by simp; omega)
  obtain ⟨r', S', hok', hsrc', hdst', hfr, hrest⟩ :=
    hloop (getW S src) { r with a := (getW S src).head? } S rfl rfl
  exact ⟨r', S', hok', hsrc', hdst', hfr, runs_mono (runs_seq (runs_peekA src r S) hrest) (by omega)⟩

/-- Move all elements from `src` onto both `dst1` and `dst2` (reversing `src`). -/
def revMoveDup (src dst1 dst2 : Work) : Prog :=
  .seq (peekA src)
    (.while (fun r => r.a.isSome)
      (.seq (popA src)
        (.seq (pushW dst1 (fun r => r.a.getD .b0))
          (.seq (pushW dst2 (fun r => r.a.getD .b0)) (peekA src)))))

lemma runs_revMoveDup (src dst1 dst2 : Work)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h3 : dst1 ≠ dst2) (r : Reg) (S : Stk) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = [] ∧
      getW S' dst1 = (getW S src).reverse ++ getW S dst1 ∧
      getW S' dst2 = (getW S src).reverse ++ getW S dst2 ∧
      AgreeExceptW [src, dst1, dst2] S S' ∧
      Runs (revMoveDup src dst1 dst2) r S r' S' (5 * (getW S src).length + 2) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      getW S₀ src = xs → r₀.a = xs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧
        getW S' src = [] ∧
        getW S' dst1 = xs.reverse ++ getW S₀ dst1 ∧
        getW S' dst2 = xs.reverse ++ getW S₀ dst2 ∧
        AgreeExceptW [src, dst1, dst2] S₀ S' ∧
        Runs (.while (fun r => r.a.isSome)
            (.seq (popA src)
              (.seq (pushW dst1 (fun r => r.a.getD .b0))
                (.seq (pushW dst2 (fun r => r.a.getD .b0)) (peekA src)))))
          r₀ S₀ r' S' (5 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hS ha
      exact ⟨r₀, S₀, rfl, hS, by simp, by simp, agreeExceptW_refl _ _,
        runs_while_false (by simp [ha])⟩
    | cons x xs ih =>
      intro r₀ S₀ hS ha
      set S₁ := setW S₀ src xs
      set S₂ := setW S₁ dst1 (x :: getW S₀ dst1)
      set S₃ := setW S₂ dst2 (x :: getW S₀ dst2)
      have hpop := runs_popA_cons src r₀ S₀ hS
      have hpush1 := runs_pushW_eq dst1 (fun r => r.a.getD .b0) { r₀ with a := some x } S₁
        rfl (getW_setW_ne S₀ h1.symm xs)
      have hdst2 : getW S₂ dst2 = getW S₀ dst2 := by
        rw [getW_setW_ne _ h3.symm, getW_setW_ne _ h2.symm]
      have hpush2 := runs_pushW_eq dst2 (fun r => r.a.getD .b0) { r₀ with a := some x } S₂
        rfl hdst2
      have hsrc3 : getW S₃ src = xs := by
        rw [getW_setW_ne _ h2, getW_setW_ne _ h1, getW_setW_self]
      have hpeek := runs_peekA_eq src { r₀ with a := some x } S₃ hsrc3
      obtain ⟨r', S', hok', hsrc', hd1', hd2', hfr, hrest⟩ :=
        ih { r₀ with a := xs.head? } S₃ hsrc3 rfl
      refine ⟨r', S', hok', hsrc', ?_, ?_, ?_, ?_⟩
      · rw [hd1', getW_setW_ne _ h3, getW_setW_self]; simp [List.reverse_cons]
      · rw [hd2', getW_setW_self]; simp [List.reverse_cons]
      · exact agreeExceptW_mono
          (agreeExceptW_trans
            (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW S₀ src xs)
              (agreeExceptW_setW S₁ dst1 _)) (agreeExceptW_setW S₂ dst2 _)) hfr)
          (by intro k hk; simp at hk ⊢; tauto)
      · exact runs_mono
          (runs_while_true (by simp [ha])
            (runs_seq hpop (runs_seq hpush1 (runs_seq hpush2 hpeek))) hrest)
          (by simp; omega)
  obtain ⟨r', S', hok', hsrc', hd1', hd2', hfr, hrest⟩ :=
    hloop (getW S src) { r with a := (getW S src).head? } S rfl rfl
  exact ⟨r', S', hok', hsrc', hd1', hd2', hfr,
    runs_mono (runs_seq (runs_peekA src r S) hrest) (by omega)⟩

/-- Copy `src` (preserving order and `src`) onto `dst`, using empty `tmp`. -/
def copyFwd (src dst tmp : Work) : Prog :=
  .seq (revMove src tmp) (revMoveDup tmp src dst)

lemma runs_copyFwd (src dst tmp : Work)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (r : Reg) (S : Stk) (htmp : getW S tmp = []) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = getW S src ∧
      getW S' dst = getW S src ++ getW S dst ∧
      getW S' tmp = [] ∧
      AgreeExceptW [src, dst, tmp] S S' ∧
      Runs (copyFwd src dst tmp) r S r' S' (9 * (getW S src).length + 4) := by
  obtain ⟨r₁, S₁, hok₁, hsrc₁, htmp₁, hfr₁, hr₁⟩ := runs_revMove src tmp h2 r S
  have hdst₁ : getW S₁ dst = getW S dst := hfr₁.2 dst (by simp [h1.symm, h3])
  rw [htmp, List.append_nil] at htmp₁
  obtain ⟨r₂, S₂, hok₂, htmp₂, hsrc₂, hdst₂, hfr₂, hr₂⟩ :=
    runs_revMoveDup tmp src dst h2.symm h3.symm h1 r₁ S₁
  have hlen : (getW S₁ tmp).length = (getW S src).length := by rw [htmp₁, List.length_reverse]
  rw [hlen] at hr₂
  refine ⟨r₂, S₂, hok₂.trans hok₁, ?_, ?_, htmp₂, ?_, ?_⟩
  · rw [hsrc₂, htmp₁, hsrc₁, List.reverse_reverse, List.append_nil]
  · rw [hdst₂, htmp₁, hdst₁, List.reverse_reverse]
  · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro k hk; simp at hk ⊢; tauto)
  · exact runs_mono (runs_seq hr₁ hr₂) (by omega)

/-- Append `src.reverse` onto `dst` while preserving `src`, using empty `tmp`. -/
def copyToRev (src dst tmp : Work) : Prog :=
  .seq (revMoveDup src dst tmp) (revMove tmp src)

lemma runs_copyToRev (src dst tmp : Work)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (r : Reg) (S : Stk) (htmp : getW S tmp = []) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = getW S src ∧
      getW S' dst = (getW S src).reverse ++ getW S dst ∧
      getW S' tmp = [] ∧
      AgreeExceptW [src, dst, tmp] S S' ∧
      Runs (copyToRev src dst tmp) r S r' S' (9 * (getW S src).length + 4) := by
  obtain ⟨r₁, S₁, hok₁, hsrc₁, hdst₁, htmp₁, hfr₁, hr₁⟩ := runs_revMoveDup src dst tmp h1 h2 h3 r S
  rw [htmp, List.append_nil] at htmp₁
  obtain ⟨r₂, S₂, hok₂, htmp₂, hsrc₂, hfr₂, hr₂⟩ := runs_revMove tmp src h2.symm r₁ S₁
  have hdst₂ : getW S₂ dst = getW S₁ dst := hfr₂.2 dst (by simp [h1.symm, h3])
  have hlen : (getW S₁ tmp).length = (getW S src).length := by rw [htmp₁, List.length_reverse]
  rw [hlen] at hr₂
  refine ⟨r₂, S₂, hok₂.trans hok₁, ?_, ?_, htmp₂, ?_, ?_⟩
  · rw [hsrc₂, htmp₁, hsrc₁, List.reverse_reverse, List.append_nil]
  · rw [hdst₂, hdst₁]
  · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro k hk; simp at hk ⊢; tauto)
  · exact runs_mono (runs_seq hr₁ hr₂) (by omega)

/-- Check `k` is empty; if not, set `ok := false`. -/
def checkEmpty (k : Work) : Prog :=
  .seq (peekA k) (.ite (fun r => r.a.isSome) setOkFalse .noop)

lemma runs_checkEmpty (k : Work) (r : Reg) (S : Stk) :
    ∃ r', r'.ok = (r.ok && (getW S k).isEmpty) ∧
      Runs (checkEmpty k) r S r' S 3 := by
  cases hS : getW S k with
  | nil =>
    have hpeek := runs_peekA_eq k r S hS
    refine ⟨{ r with a := none }, by simp, ?_⟩
    exact runs_mono (runs_seq hpeek (runs_ite_false rfl (runs_noop _ _))) (by omega)
  | cons x xs =>
    have hpeek := runs_peekA_eq k r S hS
    refine ⟨{ r with a := some x, ok := false }, by simp, ?_⟩
    exact runs_mono (runs_seq hpeek (runs_ite_true rfl (runs_load _ _ _))) (by omega)

/-- Destructively compare `k₁` and `k₂`; sets `ok := r.ok && (S k₁ == S k₂)`. -/
def eqStacks (k₁ k₂ : Work) : Prog :=
  .seq (setFlg true)
    (.while (fun r => r.ok && r.flg)
      (.seq (popA k₁)
        (.seq (popB k₂)
          (.ite (fun r => decide (r.a = r.b))
            (.ite (fun r => r.a.isNone) (setFlg false) .noop)
            setOkFalse))))

lemma runs_eqStacks (k₁ k₂ : Work) (hne : k₁ ≠ k₂) (r : Reg) (S : Stk) :
    ∃ r' S',
      r'.ok = (r.ok && decide (getW S k₁ = getW S k₂)) ∧
      (getW S' k₁).length ≤ (getW S k₁).length ∧
      (getW S' k₂).length ≤ (getW S k₂).length ∧
      AgreeExceptW [k₁, k₂] S S' ∧
      Runs (eqStacks k₁ k₂) r S r' S' (6 * (getW S k₁).length + 8) := by
  have hloop : ∀ (xs ys : List Sym) (r₀ : Reg) (S₀ : Stk),
      r₀.flg = true → getW S₀ k₁ = xs → getW S₀ k₂ = ys →
      ∃ r' S',
        r'.ok = (r₀.ok && decide (xs = ys)) ∧
        (getW S' k₁).length ≤ xs.length ∧
        (getW S' k₂).length ≤ ys.length ∧
        AgreeExceptW [k₁, k₂] S₀ S' ∧
        Runs (.while (fun r => r.ok && r.flg)
            (.seq (popA k₁)
              (.seq (popB k₂)
                (.ite (fun r => decide (r.a = r.b))
                  (.ite (fun r => r.a.isNone) (setFlg false) .noop)
                  setOkFalse))))
          r₀ S₀ r' S' (6 * xs.length + 7) := by
    intro xs
    induction xs with
    | nil =>
      intro ys r₀ S₀ hflg h1 h2
      cases hok : r₀.ok with
      | false =>
        exact ⟨r₀, S₀, by simp [hok], by simp [h1], by simp [h2], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hok])) (by omega)⟩
      | true =>
        cases ys with
        | nil =>
          set S₁ := setW S₀ k₁ []
          set S₂ := setW S₁ k₂ []
          have hpop1 := runs_popA_nil k₁ r₀ S₀ h1
          have h2' : getW S₁ k₂ = [] := (getW_setW_ne S₀ hne.symm []).trans h2
          have hpop2 := runs_popB_nil k₂ { r₀ with a := none } S₁ h2'
          refine ⟨{ r₀ with a := none, b := none, flg := false }, S₂, by simp [hok],
            by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self],
            by simp [S₂, getW_setW_self],
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
          exact runs_mono (runs_while_true (by simp [hok, hflg])
            (runs_seq hpop1 (runs_seq hpop2
              (runs_ite_true rfl (runs_ite_true rfl (runs_load _ _ _)))))
            (runs_while_false (by simp))) (by omega)
        | cons y ys =>
          set S₁ := setW S₀ k₁ []
          set S₂ := setW S₁ k₂ ys
          have hpop1 := runs_popA_nil k₁ r₀ S₀ h1
          have h2' : getW S₁ k₂ = y :: ys := (getW_setW_ne S₀ hne.symm []).trans h2
          have hpop2 := runs_popB_cons k₂ { r₀ with a := none } S₁ h2'
          refine ⟨{ r₀ with a := none, b := some y, ok := false }, S₂, by simp,
            by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self],
            by simp [S₂, getW_setW_self],
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
          exact runs_mono (runs_while_true (by simp [hok, hflg])
            (runs_seq hpop1 (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _))))
            (runs_while_false (by simp))) (by omega)
    | cons x xs ih =>
      intro ys r₀ S₀ hflg h1 h2
      cases hok : r₀.ok with
      | false =>
        exact ⟨r₀, S₀, by simp [hok], by simp [h1], by simp [h2], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hok])) (by omega)⟩
      | true =>
        cases ys with
        | nil =>
          set S₁ := setW S₀ k₁ xs
          set S₂ := setW S₁ k₂ []
          have hpop1 := runs_popA_cons k₁ r₀ S₀ h1
          have h2' : getW S₁ k₂ = [] := (getW_setW_ne S₀ hne.symm xs).trans h2
          have hpop2 := runs_popB_nil k₂ { r₀ with a := some x } S₁ h2'
          refine ⟨{ r₀ with a := some x, b := none, ok := false }, S₂, by simp,
            by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self],
            by simp [S₂, getW_setW_self],
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
          exact runs_mono (runs_while_true (by simp [hok, hflg])
            (runs_seq hpop1 (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _))))
            (runs_while_false (by simp))) (by simp)
        | cons y ys =>
          set S₁ := setW S₀ k₁ xs
          set S₂ := setW S₁ k₂ ys
          have hpop1 := runs_popA_cons k₁ r₀ S₀ h1
          have h2' : getW S₁ k₂ = y :: ys := (getW_setW_ne S₀ hne.symm xs).trans h2
          have hpop2 := runs_popB_cons k₂ { r₀ with a := some x } S₁ h2'
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨r', S', hok', hl1, hl2, hfr, hrest⟩ :=
              ih ys { r₀ with a := some x, b := some x } S₂ hflg
                (by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self])
                (by simp [S₂, getW_setW_self])
            refine ⟨r', S', ?_, by simp; omega, by simp; omega, ?_, ?_⟩
            · simp [hok', hok]
            · exact agreeExceptW_mono
                (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_setW _ _ _)) hfr)
                (by intro k hk; simp at hk ⊢; tauto)
            · exact runs_mono (runs_while_true (by simp [hok, hflg])
                (runs_seq hpop1 (runs_seq hpop2
                  (runs_ite_true (decide_eq_true rfl) (runs_ite_false rfl (runs_noop _ _)))))
                hrest) (by simp; omega)
          · have hneq : decide (some x = some y) = false :=
              decide_eq_false (by intro h; exact hxy (Option.some.inj h))
            refine ⟨{ r₀ with a := some x, b := some y, ok := false }, S₂,
              by simp [hxy],
              by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self],
              by simp [S₂, getW_setW_self],
              agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
            exact runs_mono (runs_while_true (by simp [hok, hflg])
              (runs_seq hpop1 (runs_seq hpop2 (runs_ite_false hneq (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
  obtain ⟨r', S', hok', hl1, hl2, hfr, hrest⟩ :=
    hloop (getW S k₁) (getW S k₂) { r with flg := true } S rfl rfl rfl
  exact ⟨r', S', hok', hl1, hl2, hfr, runs_mono (runs_seq (runs_load _ r S) hrest) (by omega)⟩

/- ## Section 3: Encoding/Decoding Pure Specs and `Prog` Subroutines -/

def bitToSym : Bool → Sym
  | false => .b0
  | true => .b1

def ofBits (l : List Bool) : List Sym := l.map bitToSym

lemma bitToSym_injective : Function.Injective bitToSym := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

lemma ofBits_injective : Function.Injective ofBits :=
  List.map_injective_iff.mpr bitToSym_injective

@[simp] lemma ofBits_nil : ofBits [] = [] := rfl
@[simp] lemma ofBits_cons (b : Bool) (l : List Bool) : ofBits (b :: l) = bitToSym b :: ofBits l := rfl
@[simp] lemma ofBits_append (l₁ l₂ : List Bool) : ofBits (l₁ ++ l₂) = ofBits l₁ ++ ofBits l₂ :=
  List.map_append
@[simp] lemma ofBits_length (l : List Bool) : (ofBits l).length = l.length := by
  simp [ofBits]

def encNat (n : ℕ) : List Sym := ofBits (bitEncode n) ++ [.sep]
def encStack (s : List ℕ) : List Sym := s.flatMap encNat
def encStacks (cs : List (List ℕ)) : List Sym := cs.flatMap (fun s => encStack s ++ [.endS])

lemma mem_ofBits_ne_sep {l : List Bool} {s : Sym} (hs : s ∈ ofBits l) : s ≠ .sep := by
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  cases b <;> decide

lemma mem_ofBits_ne_endS {l : List Bool} {s : Sym} (hs : s ∈ ofBits l) : s ≠ .endS := by
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  cases b <;> decide

lemma mem_encStack_ne_endS {s : List ℕ} {x : Sym} (hx : x ∈ encStack s) : x ≠ .endS := by
  rcases List.mem_flatMap.mp hx with ⟨n, _, hn⟩
  rcases List.mem_append.mp hn with h | h
  · exact mem_ofBits_ne_endS h
  · simp at h; rw [h]; decide

lemma prefix_sep_unique {a₁ a₂ b₁ b₂ : List Sym}
    (ha₁ : ∀ s ∈ a₁, s ≠ .sep) (ha₂ : ∀ s ∈ a₂, s ≠ .sep)
    (h : a₁ ++ .sep :: b₁ = a₂ ++ .sep :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using h
    | cons y ys =>
      have : Sym.sep = y := (List.cons.inj h).1
      exact absurd this.symm (ha₂ y List.mem_cons_self)
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      have : x = Sym.sep := (List.cons.inj h).1
      exact absurd this (ha₁ x List.mem_cons_self)
    | cons y ys =>
      rcases List.cons.inj h with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl⟩ := ih
        (fun s hs => ha₁ s (List.mem_cons_of_mem _ hs))
        (fun s hs => ha₂ s (List.mem_cons_of_mem _ hs)) htail
      exact ⟨rfl, rfl⟩

lemma prefix_endS_unique {a₁ a₂ b₁ b₂ : List Sym}
    (ha₁ : ∀ s ∈ a₁, s ≠ .endS) (ha₂ : ∀ s ∈ a₂, s ≠ .endS)
    (h : a₁ ++ .endS :: b₁ = a₂ ++ .endS :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using h
    | cons y ys =>
      have : Sym.endS = y := (List.cons.inj h).1
      exact absurd this.symm (ha₂ y List.mem_cons_self)
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      have : x = Sym.endS := (List.cons.inj h).1
      exact absurd this (ha₁ x List.mem_cons_self)
    | cons y ys =>
      rcases List.cons.inj h with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl⟩ := ih
        (fun s hs => ha₁ s (List.mem_cons_of_mem _ hs))
        (fun s hs => ha₂ s (List.mem_cons_of_mem _ hs)) htail
      exact ⟨rfl, rfl⟩

lemma encStack_injective : Function.Injective encStack := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ h
    cases s₂ with
    | nil => rfl
    | cons n ns =>
      have : (encStack (n :: ns)).length = 0 := by rw [← h]; rfl
      simp [encStack, encNat] at this
  | cons n₁ ns₁ ih =>
    intro s₂ h
    cases s₂ with
    | nil =>
      have : (encStack (n₁ :: ns₁)).length = 0 := by rw [h]; rfl
      simp [encStack, encNat] at this
    | cons n₂ ns₂ =>
      simp only [encStack, List.flatMap_cons, encNat, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨heq, htail⟩ := prefix_sep_unique
        (fun _ hs => mem_ofBits_ne_sep hs) (fun _ hs => mem_ofBits_ne_sep hs) h
      have hn : n₁ = n₂ := bitEncode_injective (ofBits_injective heq)
      have hns : ns₁ = ns₂ := ih htail
      rw [hn, hns]

lemma encStacks_injective : Function.Injective encStacks := by
  intro cs₁
  induction cs₁ with
  | nil =>
    intro cs₂ h
    cases cs₂ with
    | nil => rfl
    | cons s ss =>
      have : (encStacks (s :: ss)).length = 0 := by rw [← h]; rfl
      simp [encStacks] at this
  | cons s₁ ss₁ ih =>
    intro cs₂ h
    cases cs₂ with
    | nil =>
      have : (encStacks (s₁ :: ss₁)).length = 0 := by rw [h]; rfl
      simp [encStacks] at this
    | cons s₂ ss₂ =>
      simp only [encStacks, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨heq, htail⟩ := prefix_endS_unique
        (fun _ hs => mem_encStack_ne_endS hs) (fun _ hs => mem_encStack_ne_endS hs) h
      rw [encStack_injective heq, ih htail]

/-- Little-endian binary decrement on `List Sym`. -/
def decLE : List Sym → List Sym
  | [] => []
  | [.b1] => []
  | .b1 :: s :: rest => .b0 :: s :: rest
  | .b0 :: rest => .b1 :: decLE rest
  | _ :: rest => rest

lemma decLE_length_le (l : List Sym) : (decLE l).length ≤ l.length := by
  induction l with
  | nil => simp [decLE]
  | cons x xs ih =>
    cases x with
    | b0 => simp [decLE]; omega
    | b1 => cases xs <;> simp [decLE]
    | sep => simp [decLE]
    | endS => simp [decLE]

lemma encodePosNum_ne_nil (p : PosNum) : encodePosNum p ≠ [] := by
  cases p <;> simp [encodePosNum]

lemma decLE_ofBits_encodePosNum_succ (p : PosNum) :
    decLE (ofBits (encodePosNum p.succ)) = ofBits (encodePosNum p) := by
  induction p with
  | one => rfl
  | bit0 q _ =>
    have hne : encodePosNum q ≠ [] := encodePosNum_ne_nil q
    cases hq : encodePosNum q with
    | nil => exact absurd hq hne
    | cons b bs =>
      have h1 : encodePosNum (PosNum.bit0 q).succ = true :: b :: bs := by
        change true :: encodePosNum q = true :: b :: bs
        rw [hq]
      have h2 : encodePosNum (PosNum.bit0 q) = false :: b :: bs := by
        change false :: encodePosNum q = false :: b :: bs
        rw [hq]
      rw [h1, h2]
      rfl
  | bit1 q ih =>
    have h1 : encodePosNum (PosNum.bit1 q).succ = false :: encodePosNum q.succ := rfl
    have h2 : encodePosNum (PosNum.bit1 q) = true :: encodePosNum q := rfl
    rw [h1, h2]
    change .b1 :: decLE (ofBits (encodePosNum q.succ)) = .b1 :: ofBits (encodePosNum q)
    rw [ih]

lemma num_cast_succ (n : ℕ) : (↑(n + 1) : Num) = (↑n : Num).succ := by
  rw [Nat.cast_succ]
  cases h : (↑n : Num) with
  | zero => rfl
  | pos p =>
    change Num.pos (p + PosNum.one) = Num.pos p.succ
    cases p <;> rfl

lemma decLE_ofBits_encodeNat (n : ℕ) :
    decLE (ofBits (bitEncode (n + 1))) = ofBits (bitEncode n) := by
  change decLE (ofBits (encodeNum (↑(n + 1) : Num))) = ofBits (encodeNum (↑n : Num))
  rw [num_cast_succ]
  cases h : (↑n : Num) with
  | zero => rfl
  | pos p =>
    change decLE (ofBits (encodePosNum p.succ)) = ofBits (encodePosNum p)
    exact decLE_ofBits_encodePosNum_succ p

/-- `Prog` implementing `decLE` in-place on `k` using empty `tmp`. -/
def decBinary (k tmp : Work) : Prog :=
  .seq (setFlg true)
    (.seq
      (.while (fun r => r.flg)
        (.seq (popA k)
          (.ite (fun r => decide (r.a = some .b0))
            (pushW tmp (fun _ => .b1))
            (.ite (fun r => decide (r.a = some .b1))
              (.seq (peekB k)
                (.ite (fun r => r.b.isNone)
                  (setFlg false)
                  (.seq (pushW tmp (fun _ => .b0)) (setFlg false))))
              (setFlg false)))))
      (revMove tmp k))

lemma runs_decBinary (k tmp : Work) (hne : k ≠ tmp) (r : Reg) (S : Stk)
    (htmp : getW S tmp = []) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' k = decLE (getW S k) ∧
      getW S' tmp = [] ∧
      AgreeExceptW [k, tmp] S S' ∧
      Runs (decBinary k tmp) r S r' S' (11 * (getW S k).length + 11) := by
  have hloop : ∀ (xs acc : List Sym) (r₀ : Reg) (S₀ : Stk),
      r₀.flg = true → getW S₀ k = xs → getW S₀ tmp = acc →
      ∃ r' S', r'.ok = r₀.ok ∧
        (getW S' tmp).reverse ++ getW S' k = acc.reverse ++ decLE xs ∧
        (getW S' tmp).length ≤ acc.length + xs.length ∧
        AgreeExceptW [k, tmp] S₀ S' ∧
        Runs (.while (fun r => r.flg)
            (.seq (popA k)
              (.ite (fun r => decide (r.a = some .b0))
                (pushW tmp (fun _ => .b1))
                (.ite (fun r => decide (r.a = some .b1))
                  (.seq (peekB k)
                    (.ite (fun r => r.b.isNone)
                      (setFlg false)
                      (.seq (pushW tmp (fun _ => .b0)) (setFlg false))))
                  (setFlg false)))))
          r₀ S₀ r' S' (7 * xs.length + 7) := by
    intro xs
    induction xs with
    | nil =>
      intro acc r₀ S₀ hflg hk htp
      set S₁ := setW S₀ k []
      have hpop := runs_popA_nil k r₀ S₀ hk
      refine ⟨{ r₀ with a := none, flg := false }, S₁, rfl, ?_, ?_, ?_, ?_⟩
      · simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm, htp, decLE]
      · simp [S₁, getW_setW_ne _ hne.symm, htp]
      · exact agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp)
      · exact runs_mono (runs_while_true hflg
          (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
          (runs_while_false rfl)) (by omega)
    | cons x xs ih =>
      intro acc r₀ S₀ hflg hk htp
      set S₁ := setW S₀ k xs
      have hpop := runs_popA_cons k r₀ S₀ hk
      cases x with
      | b0 =>
        set S₂ := setW S₁ tmp (.b1 :: acc)
        have htp1 : getW S₁ tmp = acc := (getW_setW_ne S₀ hne.symm xs).trans htp
        have hpush := runs_pushW_eq tmp (fun _ => .b1) { r₀ with a := some .b0 } S₁ rfl htp1
        obtain ⟨r', S', hok', heq, hlen, hfr, hrest⟩ :=
          ih (.b1 :: acc) { r₀ with a := some .b0 } S₂ hflg
            (by simp [S₂, S₁, getW_setW_ne _ hne, getW_setW_self])
            (by simp [S₂, getW_setW_self])
        refine ⟨r', S', hok', ?_, by simp at hlen ⊢; omega, ?_, ?_⟩
        · simpa [decLE, List.reverse_cons, List.append_assoc] using heq
        · exact agreeExceptW_mono
            (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) hfr)
            (by intro j hj; simp at hj ⊢; tauto)
        · exact runs_mono (runs_while_true hflg (runs_seq hpop (runs_ite_true rfl hpush)) hrest)
            (by simp; omega)
      | b1 =>
        have hpeek := runs_peekB_eq k { r₀ with a := some .b1 } S₁ (getW_setW_self S₀ k xs)
        cases xs with
        | nil =>
          refine ⟨{ r₀ with a := some .b1, b := none, flg := false }, S₁, rfl, ?_, ?_, ?_, ?_⟩
          · simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm, htp, decLE]
          · simp [S₁, getW_setW_ne _ hne.symm, htp]
          · exact agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp)
          · exact runs_mono (runs_while_true hflg
              (runs_seq hpop (runs_ite_false rfl
                (runs_ite_true rfl (runs_seq hpeek (runs_ite_true rfl (runs_load _ _ _))))))
              (runs_while_false rfl)) (by simp)
        | cons y ys =>
          set S₂ := setW S₁ tmp (.b0 :: acc)
          have htp1 : getW S₁ tmp = acc := (getW_setW_ne S₀ hne.symm (y :: ys)).trans htp
          have hpush := runs_pushW_eq tmp (fun _ => .b0)
            { r₀ with a := some .b1, b := some y } S₁ rfl htp1
          refine ⟨{ r₀ with a := some .b1, b := some y, flg := false }, S₂, rfl, ?_, ?_, ?_, ?_⟩
          · simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne, decLE, List.reverse_cons]
          · simp [S₂, getW_setW_self]
          · exact agreeExceptW_mono
              (agreeExceptW_trans (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _)) (by simp)
          · exact runs_mono (runs_while_true hflg
              (runs_seq hpop (runs_ite_false rfl
                (runs_ite_true rfl
                  (runs_seq hpeek (runs_ite_false rfl (runs_seq hpush (runs_load _ _ _)))))))
              (runs_while_false rfl)) (by simp; omega)
      | sep =>
        refine ⟨{ r₀ with a := some .sep, flg := false }, S₁, rfl, ?_, ?_, ?_, ?_⟩
        · simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm, htp, decLE]
        · simp [S₁, getW_setW_ne _ hne.symm, htp]
        · exact agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp)
        · exact runs_mono (runs_while_true hflg
            (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
            (runs_while_false rfl)) (by simp)
      | endS =>
        refine ⟨{ r₀ with a := some .endS, flg := false }, S₁, rfl, ?_, ?_, ?_, ?_⟩
        · simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm, htp, decLE]
        · simp [S₁, getW_setW_ne _ hne.symm, htp]
        · exact agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp)
        · exact runs_mono (runs_while_true hflg
            (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
            (runs_while_false rfl)) (by simp)
  obtain ⟨r₁, S₁, hok₁, heq₁, hlen₁, hfr₁, hr₁⟩ :=
    hloop (getW S k) [] { r with flg := true } S rfl rfl htmp
  obtain ⟨r₂, S₂, hok₂, htmp₂, hk₂, hfr₂, hr₂⟩ := runs_revMove tmp k hne.symm r₁ S₁
  refine ⟨r₂, S₂, hok₂.trans hok₁, ?_, htmp₂, ?_, ?_⟩
  · simpa using hk₂.trans heq₁
  · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro j hj; simp at hj ⊢; tauto)
  · simp at hlen₁
    exact runs_mono (runs_seq (runs_load _ r S) (runs_seq hr₁ hr₂)) (by omega)

/-- Pure `undelimit` on `List Sym` (accepting only `b0`/`b1`). -/
def undelimitSym : List Sym → Option (List Sym × List Sym)
  | .b0 :: rest => some ([], rest)
  | .b1 :: .b0 :: rest => (undelimitSym rest).map fun p => (.b0 :: p.1, p.2)
  | .b1 :: .b1 :: rest => (undelimitSym rest).map fun p => (.b1 :: p.1, p.2)
  | _ => none

lemma undelimitSym_ofBits (l : List Bool) :
    undelimitSym (ofBits l) = (undelimit l).map fun p => (ofBits p.1, ofBits p.2) := by
  match l with
  | [] => rfl
  | false :: rest => rfl
  | [true] => rfl
  | true :: false :: rest =>
    simp only [ofBits_cons, bitToSym, undelimitSym, undelimit, undelimitSym_ofBits rest]
    cases undelimit rest <;> rfl
  | true :: true :: rest =>
    simp only [ofBits_cons, bitToSym, undelimitSym, undelimit, undelimitSym_ofBits rest]
    cases undelimit rest <;> rfl

lemma undelimit_eq_some_iff (l pay rest : List Bool) :
    undelimit l = some (pay, rest) ↔ l = delimit pay ++ rest := by
  constructor
  · intro h
    induction pay generalizing l with
    | nil =>
      cases l with
      | nil => simp [undelimit] at h
      | cons b bs =>
        cases b with
        | false =>
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          rfl
        | true =>
          cases bs with
          | nil => simp [undelimit] at h
          | cons b2 bs2 =>
            simp only [undelimit, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨_, _⟩, _, heq⟩
            cases heq
    | cons b bs ih =>
      cases l with
      | nil => simp [undelimit] at h
      | cons b1 bs1 =>
        cases b1 with
        | false =>
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
          cases h.1
        | true =>
          cases bs1 with
          | nil => simp [undelimit] at h
          | cons b2 bs2 =>
            simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
            rcases h with ⟨⟨p, r⟩, hu, h1, rfl⟩
            rcases List.cons.inj h1 with ⟨rfl, rfl⟩
            rw [ih bs2 hu]
            rfl
  · rintro rfl
    exact undelimit_delimit pay rest

lemma undelimitSym_ofBits_delimit (l rest : List Bool) :
    undelimitSym (ofBits (delimit l ++ rest)) = some (ofBits l, ofBits rest) := by
  rw [undelimitSym_ofBits, undelimit_delimit]
  rfl

/-- Parse one `delimit` block from `src`, pushing its payload bits onto `dst` (reversed). -/
def undelimitRev (src dst : Work) : Prog :=
  whenOk
    (.seq (setFlg true)
      (.while (fun r => r.ok && r.flg)
        (.seq (popA src)
          (.ite (fun r => decide (r.a = some .b0))
            (setFlg false)
            (.ite (fun r => decide (r.a = some .b1))
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b0) || decide (r.a = some .b1))
                  (pushW dst (fun r => r.a.getD .b0))
                  setOkFalse))
              setOkFalse)))))

lemma runs_undelimitRev (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (r.ok = true →
        match undelimitSym (getW S src) with
        | some (pay, rest) =>
            r'.ok = true ∧ getW S' src = rest ∧ getW S' dst = pay.reverse ++ getW S dst
        | none =>
            r'.ok = false) ∧
      (r.ok = true → (getW S src).length > 0 → (getW S' src).length < (getW S src).length) ∧
      (getW S' src).length ≤ (getW S src).length ∧
      (r.ok = true → (getW S src).length > 0 →
        (getW S' dst).length + (getW S' src).length + 1 ≤ (getW S dst).length + (getW S src).length) ∧
      (getW S' dst).length + (getW S' src).length ≤ (getW S dst).length + (getW S src).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (undelimitRev src dst) r S r' S' (8 * (getW S src).length + 10) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, le_rfl, fun h => Bool.noConfusion h, le_rfl,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        xs.length ≤ n → r₀.ok = true → r₀.flg = true → getW S₀ src = xs →
        ∃ r' S',
          (match undelimitSym xs with
           | some (pay, rest) =>
               r'.ok = true ∧ getW S' src = rest ∧ getW S' dst = pay.reverse ++ getW S₀ dst
           | none => r'.ok = false) ∧
          (xs.length > 0 → (getW S' src).length < xs.length) ∧
          (getW S' src).length ≤ xs.length ∧
          (xs.length > 0 →
            (getW S' dst).length + (getW S' src).length + 1 ≤ (getW S₀ dst).length + xs.length) ∧
          (getW S' dst).length + (getW S' src).length ≤ (getW S₀ dst).length + xs.length ∧
          AgreeExceptW [src, dst] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.flg)
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b0))
                  (setFlg false)
                  (.ite (fun r => decide (r.a = some .b1))
                    (.seq (popA src)
                      (.ite (fun r => decide (r.a = some .b0) || decide (r.a = some .b1))
                        (pushW dst (fun r => r.a.getD .b0))
                        setOkFalse))
                    setOkFalse))))
            r₀ S₀ r' S' (8 * xs.length + 7) := by
      intro n
      induction n with
      | zero =>
        intro xs r₀ S₀ hlen hok₀ hflg hS
        have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        set S₁ := setW S₀ src []
        have hpop := runs_popA_nil src r₀ S₀ hS
        refine ⟨{ r₀ with a := none, ok := false }, S₁, by simp [undelimitSym],
          by simp, by simp [S₁, getW_setW_self], by simp,
          by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
          agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
        exact runs_mono (runs_while_true (by simp [hok₀, hflg])
          (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
          (runs_while_false (by simp))) (by omega)
      | succ n ih =>
        intro xs r₀ S₀ hlen hok₀ hflg hS
        cases xs with
        | nil =>
          exact ih [] r₀ S₀ (Nat.zero_le _) hok₀ hflg hS
        | cons x rest =>
          set S₁ := setW S₀ src rest
          have hpop1 := runs_popA_cons src r₀ S₀ hS
          cases x with
          | b0 =>
            refine ⟨{ r₀ with a := some .b0, flg := false }, S₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [undelimitSym, hok₀, S₁, getW_setW_self, getW_setW_ne _ hne.symm]
            · simp [S₁, getW_setW_self]
            · simp [S₁, getW_setW_self]
            · intro _; simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm]
            · simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm]
            · exact agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp)
            · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop1 (runs_ite_true rfl (runs_load _ _ _)))
                (runs_while_false (by simp))) (by simp)
          | b1 =>
            cases rest with
            | nil =>
              set S₂ := setW S₁ src []
              have hpop2 := runs_popA_nil src { r₀ with a := some .b1 } S₁ (getW_setW_self S₀ src [])
              refine ⟨{ r₀ with a := none, ok := false }, S₂, by simp [undelimitSym],
                by simp [S₂, getW_setW_self], by simp [S₂, getW_setW_self],
                by intro _; simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm],
                by simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm],
                agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
              exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop1 (runs_ite_false rfl
                  (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _))))))
                (runs_while_false (by simp))) (by simp)
            | cons y ys =>
              set S₂ := setW S₁ src ys
              have hpop2 := runs_popA_cons src { r₀ with a := some .b1 } S₁
                (getW_setW_self S₀ src (y :: ys))
              cases y with
              | b0 =>
                set S₃ := setW S₂ dst (.b0 :: getW S₀ dst)
                have hdst2 : getW S₂ dst = getW S₀ dst := by
                  rw [getW_setW_ne _ hne.symm, getW_setW_ne _ hne.symm]
                have hpush := runs_pushW_eq dst (fun r => r.a.getD .b0)
                  { r₀ with a := some .b0 } S₂ rfl hdst2
                obtain ⟨r', S', hspec, _, hle1, _, hsum, hfr, hrest⟩ :=
                  ih ys { r₀ with a := some .b0 } S₃ (by simp at hlen; omega) hok₀ hflg
                    (by simp [S₃, S₂, getW_setW_ne _ hne, getW_setW_self])
                have hS₃dst : (getW S₃ dst).length = (getW S₀ dst).length + 1 := by
                  simp [S₃, getW_setW_self]
                refine ⟨r', S', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [undelimitSym]
                  cases hu : undelimitSym ys with
                  | none => simpa [hu] using hspec
                  | some pr =>
                    rcases pr with ⟨pay, rrest⟩
                    simp only [hu, Option.map_some] at hspec ⊢
                    rcases hspec with ⟨h1, h2, h3⟩
                    refine ⟨h1, h2, ?_⟩
                    rw [h3, getW_setW_self]; simp [List.reverse_cons]
                · intro _; simp at hle1 ⊢; omega
                · simp at hle1 ⊢; omega
                · intro _; simp; omega
                · simp; omega
                · exact agreeExceptW_mono
                    (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                      (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                      (agreeExceptW_setW _ _ _)) hfr)
                    (by intro j hj; simp at hj ⊢; tauto)
                · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                    (runs_seq hpop1 (runs_ite_false rfl
                      (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true rfl hpush)))))
                    hrest) (by simp; omega)
              | b1 =>
                set S₃ := setW S₂ dst (.b1 :: getW S₀ dst)
                have hdst2 : getW S₂ dst = getW S₀ dst := by
                  rw [getW_setW_ne _ hne.symm, getW_setW_ne _ hne.symm]
                have hpush := runs_pushW_eq dst (fun r => r.a.getD .b0)
                  { r₀ with a := some .b1 } S₂ rfl hdst2
                obtain ⟨r', S', hspec, _, hle1, _, hsum, hfr, hrest⟩ :=
                  ih ys { r₀ with a := some .b1 } S₃ (by simp at hlen; omega) hok₀ hflg
                    (by simp [S₃, S₂, getW_setW_ne _ hne, getW_setW_self])
                have hS₃dst : (getW S₃ dst).length = (getW S₀ dst).length + 1 := by
                  simp [S₃, getW_setW_self]
                refine ⟨r', S', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [undelimitSym]
                  cases hu : undelimitSym ys with
                  | none => simpa [hu] using hspec
                  | some pr =>
                    rcases pr with ⟨pay, rrest⟩
                    simp only [hu, Option.map_some] at hspec ⊢
                    rcases hspec with ⟨h1, h2, h3⟩
                    refine ⟨h1, h2, ?_⟩
                    rw [h3, getW_setW_self]; simp [List.reverse_cons]
                · intro _; simp at hle1 ⊢; omega
                · simp at hle1 ⊢; omega
                · intro _; simp; omega
                · simp; omega
                · exact agreeExceptW_mono
                    (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                      (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                      (agreeExceptW_setW _ _ _)) hfr)
                    (by intro j hj; simp at hj ⊢; tauto)
                · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                    (runs_seq hpop1 (runs_ite_false rfl
                      (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true rfl hpush)))))
                    hrest) (by simp; omega)
              | sep =>
                refine ⟨{ r₀ with a := some .sep, ok := false }, S₂, by simp [undelimitSym],
                  by simp [S₂, getW_setW_self], by simp [S₂, getW_setW_self]; omega,
                  by intro _; simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm],
                  by simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm]; omega,
                  agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                    (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
                exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                  (runs_seq hpop1 (runs_ite_false rfl
                    (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _))))))
                  (runs_while_false (by simp))) (by simp; omega)
              | endS =>
                refine ⟨{ r₀ with a := some .endS, ok := false }, S₂, by simp [undelimitSym],
                  by simp [S₂, getW_setW_self], by simp [S₂, getW_setW_self]; omega,
                  by intro _; simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm],
                  by simp [S₂, S₁, getW_setW_self, getW_setW_ne _ hne.symm]; omega,
                  agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                    (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
                exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                  (runs_seq hpop1 (runs_ite_false rfl
                    (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _))))))
                  (runs_while_false (by simp))) (by simp; omega)
          | sep =>
            refine ⟨{ r₀ with a := some .sep, ok := false }, S₁, by simp [undelimitSym],
              by simp [S₁, getW_setW_self], by simp [S₁, getW_setW_self],
              by intro _; simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
              by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
            exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop1 (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
          | endS =>
            refine ⟨{ r₀ with a := some .endS, ok := false }, S₁, by simp [undelimitSym],
              by simp [S₁, getW_setW_self], by simp [S₁, getW_setW_self],
              by intro _; simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
              by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
            exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop1 (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
    obtain ⟨r', S', hspec, hlt, hle1, hsum1, hsum, hfr, hr⟩ :=
      hloop (getW S src).length (getW S src) { r with flg := true } S le_rfl hok rfl rfl
    exact ⟨r', S', fun h => Bool.noConfusion h, fun _ => hspec, fun _ => hlt,
      hle1, fun _ => hsum1, hsum, hfr,
      runs_mono (runs_whenOk_true hok (runs_seq (runs_load _ r S) hr)) (by omega)⟩

/-- Parse one `delimit` block from `src` in forward order onto empty `dst`, using empty `tmp`. -/
def undelimitFwd (src dst tmp : Work) : Prog :=
  whenOk (.seq (undelimitRev src tmp) (revMove tmp dst))

lemma runs_undelimitFwd (src dst tmp : Work)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (r : Reg) (S : Stk) (hdst : getW S dst = []) (htmp : getW S tmp = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (r.ok = true →
        match undelimitSym (getW S src) with
        | some (pay, rest) =>
            r'.ok = true ∧ getW S' src = rest ∧ getW S' dst = pay ∧ getW S' tmp = []
        | none =>
            r'.ok = false) ∧
      (r.ok = true → (getW S src).length > 0 → (getW S' src).length < (getW S src).length) ∧
      (getW S' dst).length + (getW S' src).length ≤ (getW S src).length ∧
      getW S' tmp = [] ∧
      AgreeExceptW [src, dst, tmp] S S' ∧
      Runs (undelimitFwd src dst tmp) r S r' S' (12 * (getW S src).length + 13) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, by rw [hdst]; simp, htmp,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    obtain ⟨r₁, S₁, _, hspec₁, hlt₁, _, _, hsum₁, hfr₁, hr₁⟩ := runs_undelimitRev src tmp h2 r S
    have hdst₁ : getW S₁ dst = [] := (hfr₁.2 dst (by simp [h1.symm, h3])).trans hdst
    obtain ⟨r₂, S₂, hok₂, htmp₂, hdst₂, hfr₂, hr₂⟩ := runs_revMove tmp dst h3.symm r₁ S₁
    have hsrc₂ : getW S₂ src = getW S₁ src := hfr₂.2 src (by simp [h1, h2])
    rw [htmp] at hsum₁; simp only [List.length_nil, Nat.zero_add] at hsum₁
    refine ⟨r₂, S₂, fun h => Bool.noConfusion h, ?_, ?_, ?_, htmp₂, ?_, ?_⟩
    · intro _
      have hs1 := hspec₁ hok
      cases hu : undelimitSym (getW S src) with
      | none =>
        rw [hu] at hs1; exact hok₂.trans hs1
      | some pr =>
        rcases pr with ⟨pay, rest⟩
        rw [hu] at hs1
        rcases hs1 with ⟨h1ok, h1src, h1tmp⟩
        refine ⟨hok₂.trans h1ok, hsrc₂.trans h1src, ?_, htmp₂⟩
        rw [hdst₂, h1tmp, htmp, hdst₁, List.append_nil, List.append_nil, List.reverse_reverse]
    · intro _ hpos; rw [hsrc₂]; exact hlt₁ hok hpos
    · rw [hdst₂, hdst₁, hsrc₂, List.append_nil, List.length_reverse]; exact hsum₁
    · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro j hj; simp at hj ⊢; tauto)
    · exact runs_mono (runs_whenOk_true hok (runs_seq hr₁ hr₂)) (by omega)

/-- Transfer `io` (`none`) onto empty `dst` in forward order (as `b0`/`b1`), using empty `tmp`. -/
def ioToWork (dst tmp : Work) : Prog :=
  .seq (.peek none (fun r o => { r with io := o }))
    (.seq
      (.while (fun r => r.io.isSome)
        (.seq (.pop none (fun r o => { r with io := o }))
          (.seq (pushW tmp (fun r => bitToSym (r.io.getD false)))
            (.peek none (fun r o => { r with io := o })))))
      (revMove tmp dst))

lemma runs_ioToWork (dst tmp : Work) (hne : dst ≠ tmp) (r : Reg) (S : Stk)
    (hdst : getW S dst = []) (htmp : getW S tmp = []) :
    ∃ r' S', r'.ok = r.ok ∧
      S' none = [] ∧
      getW S' dst = ofBits (S none) ∧
      getW S' tmp = [] ∧
      (∀ k : Work, k ≠ dst → k ≠ tmp → getW S' k = getW S k) ∧
      Runs (ioToWork dst tmp) r S r' S' (8 * (S none).length + 6) := by
  have hloop : ∀ (bs : List Bool) (r₀ : Reg) (S₀ : Stk),
      S₀ none = bs → r₀.io = bs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧
        S' none = [] ∧
        getW S' tmp = (ofBits bs).reverse ++ getW S₀ tmp ∧
        (∀ k : Work, k ≠ tmp → getW S' k = getW S₀ k) ∧
        Runs (.while (fun r => r.io.isSome)
            (.seq (.pop none (fun r o => { r with io := o }))
              (.seq (pushW tmp (fun r => bitToSym (r.io.getD false)))
                (.peek none (fun r o => { r with io := o })))))
          r₀ S₀ r' S' (4 * bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro r₀ S₀ hio hrio
      exact ⟨r₀, S₀, rfl, hio, by simp, fun _ _ => rfl, runs_while_false (by simp [hrio])⟩
    | cons b bs ih =>
      intro r₀ S₀ hio hrio
      set S₁ : Stk := Function.update S₀ none bs
      set S₂ : Stk := setW S₁ tmp (bitToSym b :: getW S₀ tmp)
      have hpop : Runs (.pop none (fun r o => { r with io := o })) r₀ S₀
          { r₀ with io := some b } S₁ 1 := by
        have hp := runs_pop none (fun r o => { r with io := o }) r₀ S₀
        rw [hio] at hp; exact hp
      have hS₁k : ∀ k : Work, getW S₁ k = getW S₀ k := fun _ => rfl
      have hpush := runs_pushW_eq tmp (fun r => bitToSym (r.io.getD false))
        { r₀ with io := some b } S₁ rfl (hS₁k tmp)
      have hS₂io : S₂ none = bs := rfl
      have hpeek : Runs (.peek none (fun r o => { r with io := o })) { r₀ with io := some b } S₂
          { r₀ with io := bs.head? } S₂ 1 := by
        have hp := runs_peek none (fun r o => { r with io := o }) { r₀ with io := some b } S₂
        rw [hS₂io] at hp; exact hp
      obtain ⟨r', S', hok', hio', htmp', hfr, hrest⟩ :=
        ih { r₀ with io := bs.head? } S₂ hS₂io rfl
      refine ⟨r', S', hok', hio', ?_, ?_, ?_⟩
      · rw [htmp', getW_setW_self]; simp [List.reverse_cons]
      · intro k hk
        rw [hfr k hk, getW_setW_ne _ hk, hS₁k k]
      · exact runs_mono (runs_while_true (by simp [hrio])
          (runs_seq hpop (runs_seq hpush hpeek)) hrest) (by simp; omega)
  have hpeek0 := runs_peek none (fun r o => { r with io := o }) r S
  obtain ⟨r₁, S₁, hok₁, hio₁, htmp₁, hfr₁, hr₁⟩ :=
    hloop (S none) { r with io := (S none).head? } S rfl rfl
  rw [htmp, List.append_nil] at htmp₁
  have hdst₁ : getW S₁ dst = [] := (hfr₁ dst hne).trans hdst
  obtain ⟨r₂, S₂, hok₂, htmp₂, hdst₂, hfr₂, hr₂⟩ := runs_revMove tmp dst hne.symm r₁ S₁
  have hlen₁ : (getW S₁ tmp).length = (S none).length := by
    rw [htmp₁, List.length_reverse]
    exact ofBits_length (S none)
  rw [hlen₁] at hr₂
  refine ⟨r₂, S₂, hok₂.trans hok₁, hfr₂.1.trans hio₁, ?_, htmp₂, ?_, ?_⟩
  · rw [hdst₂, htmp₁, hdst₁, List.append_nil, List.reverse_reverse]
  · intro k hk1 hk2
    rw [hfr₂.2 k (by simp [hk1, hk2]), hfr₁ k hk2]
  · exact runs_mono (runs_seq hpeek0 (runs_seq hr₁ hr₂)) (by
      change 1 + (4 * (S none).length + 1 + (4 * (S none).length + 2)) ≤ 8 * (S none).length + 6
      omega)

/-- Decode `bitEncode (l : List Bool)` (`[b1, b, b0]` per bit) from `src` onto empty `dst`. -/
def decodeBitList (src dst tmp : Work) : Prog :=
  whenOk
    (.seq (peekA src)
      (.seq
        (.while (fun r => r.ok && r.a.isSome)
          (.seq (popA src)
            (.ite (fun r => decide (r.a = some .b1))
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b0) || decide (r.a = some .b1))
                  (.seq (pushW tmp (fun r => r.a.getD .b0))
                    (.seq (popB src)
                      (.ite (fun r => decide (r.b = some .b0))
                        (peekA src)
                        setOkFalse)))
                  setOkFalse))
              setOkFalse)))
        (revMove tmp dst)))

@[simp] lemma bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

lemma runs_decodeBitList (src dst tmp : Work)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (r : Reg) (S : Stk) (hdst : getW S dst = []) (htmp : getW S tmp = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ l : List Bool, r.ok = true → getW S src = ofBits (bitEncode l) →
        r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = ofBits l) ∧
      (getW S' src).length ≤ (getW S src).length ∧
      (getW S' dst).length ≤ (getW S src).length ∧
      getW S' tmp = [] ∧
      AgreeExceptW [src, dst, tmp] S S' ∧
      Runs (decodeBitList src dst tmp) r S r' S' (15 * (getW S src).length + 14) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ h => Bool.noConfusion h,
      le_rfl, by rw [hdst]; simp, htmp, agreeExceptW_refl _ _,
      runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        xs.length ≤ n → r₀.ok = true → r₀.a = xs.head? → getW S₀ src = xs →
        ∃ r' S',
          (∀ l : List Bool, xs = ofBits (bitEncode l) →
            r'.ok = true ∧ getW S' src = [] ∧ getW S' tmp = (ofBits l).reverse ++ getW S₀ tmp) ∧
          (getW S' src).length ≤ xs.length ∧
          (getW S' tmp).length ≤ (getW S₀ tmp).length + xs.length ∧
          AgreeExceptW [src, tmp] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome)
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b1))
                  (.seq (popA src)
                    (.ite (fun r => decide (r.a = some .b0) || decide (r.a = some .b1))
                      (.seq (pushW tmp (fun r => r.a.getD .b0))
                        (.seq (popB src)
                          (.ite (fun r => decide (r.b = some .b0))
                            (peekA src)
                            setOkFalse)))
                      setOkFalse))
                  setOkFalse)))
            r₀ S₀ r' S' (11 * xs.length + 10) := by
      intro n
      induction n with
      | zero =>
        intro xs r₀ S₀ hlen hok₀ ha hS
        have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨r₀, S₀, ?_, by simp [hS], by simp, agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro l hl
        cases l with
        | nil => exact ⟨hok₀, hS, by simp⟩
        | cons b bs => simp [bitEncode_listBool_cons] at hl
      | succ n ih =>
        intro xs r₀ S₀ hlen hok₀ ha hS
        cases xs with
        | nil => exact ih [] r₀ S₀ (Nat.zero_le _) hok₀ ha hS
        | cons x rest =>
          set S₁ := setW S₀ src rest
          have hpop1 := runs_popA_cons src r₀ S₀ hS
          cases x with
          | b1 =>
            cases rest with
            | nil =>
              set S₂ := setW S₁ src []
              have hpop2 := runs_popA_nil src { r₀ with a := some .b1 } S₁ (getW_setW_self S₀ src [])
              refine ⟨{ r₀ with a := none, ok := false }, S₂, ?_,
                by simp [S₂, getW_setW_self], by simp [S₂, S₁, getW_setW_ne _ h2.symm],
                agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
              · intro l hl; cases l <;> simp [bitEncode_listBool_cons] at hl
              · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                  (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _)))))
                  (runs_while_false (by simp))) (by simp)
            | cons y rest2 =>
              set S₂ := setW S₁ src rest2
              have hpop2 := runs_popA_cons src { r₀ with a := some .b1 } S₁
                (getW_setW_self S₀ src (y :: rest2))
              have hbit : ∀ (hcond : (decide (some y = some .b0) || decide (some y = some .b1)) = true),
                  ∃ r' S',
                    (∀ l : List Bool, Sym.b1 :: y :: rest2 = ofBits (bitEncode l) →
                      r'.ok = true ∧ getW S' src = [] ∧ getW S' tmp = (ofBits l).reverse ++ getW S₀ tmp) ∧
                    (getW S' src).length ≤ rest2.length + 2 ∧
                    (getW S' tmp).length ≤ (getW S₀ tmp).length + (rest2.length + 2) ∧
                    AgreeExceptW [src, tmp] S₀ S' ∧
                    Runs (.while (fun r => r.ok && r.a.isSome)
                        (.seq (popA src)
                          (.ite (fun r => decide (r.a = some .b1))
                            (.seq (popA src)
                              (.ite (fun r => decide (r.a = some .b0) || decide (r.a = some .b1))
                                (.seq (pushW tmp (fun r => r.a.getD .b0))
                                  (.seq (popB src)
                                    (.ite (fun r => decide (r.b = some .b0))
                                      (peekA src)
                                      setOkFalse)))
                                setOkFalse))
                            setOkFalse)))
                      r₀ S₀ r' S' (11 * (rest2.length + 2) + 10) := by
                intro hcond
                set S₃ := setW S₂ tmp (y :: getW S₀ tmp)
                have htmp2 : getW S₂ tmp = getW S₀ tmp := by
                  rw [getW_setW_ne _ h2.symm, getW_setW_ne _ h2.symm]
                have hpush := runs_pushW_eq tmp (fun r => r.a.getD .b0)
                  { r₀ with a := some y } S₂ rfl htmp2
                have hsrc3 : getW S₃ src = rest2 := by
                  rw [getW_setW_ne _ h2, getW_setW_self]
                cases rest2 with
                | nil =>
                  set S₄ := setW S₃ src []
                  have hpop3 := runs_popB_nil src { r₀ with a := some y } S₃ hsrc3
                  refine ⟨{ r₀ with a := some y, b := none, ok := false }, S₄, ?_,
                    by simp [S₄, getW_setW_self],
                    by simp [S₄, S₃, getW_setW_ne _ h2.symm, getW_setW_self],
                    agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                      (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                      (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _))
                      (by intro k hk; simp at hk ⊢; tauto), ?_⟩
                  · intro l hl; cases l <;> simp [bitEncode_listBool_cons] at hl
                  · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                      (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true hcond
                        (runs_seq hpush (runs_seq hpop3 (runs_ite_false rfl (runs_load _ _ _))))))))
                      (runs_while_false (by simp))) (by simp)
                | cons z rest3 =>
                  set S₄ := setW S₃ src rest3
                  have hpop3 := runs_popB_cons src { r₀ with a := some y } S₃ hsrc3
                  cases z with
                  | b0 =>
                    have hpeek := runs_peekA_eq src { r₀ with a := some y, b := some .b0 } S₄
                      (getW_setW_self S₃ src rest3)
                    obtain ⟨r', S', hspec, hl1, hl2, hfr, hrest⟩ :=
                      ih rest3 { r₀ with a := rest3.head?, b := some .b0 } S₄
                        (by simp at hlen; omega) hok₀ rfl (getW_setW_self _ _ _)
                    have htmp4 : getW S₄ tmp = y :: getW S₀ tmp := by
                      rw [getW_setW_ne _ h2.symm, getW_setW_self]
                    refine ⟨r', S', ?_, by simp; omega, ?_, ?_, ?_⟩
                    · intro l hl
                      cases l with
                      | nil => simp at hl
                      | cons b bs =>
                        simp only [bitEncode_listBool_cons, ofBits_cons, bitToSym] at hl
                        rcases List.cons.inj hl with ⟨_, htail⟩
                        rcases List.cons.inj htail with ⟨hyb, htail2⟩
                        rcases List.cons.inj htail2 with ⟨_, hrest3⟩
                        obtain ⟨h1', h2', h3'⟩ := hspec bs hrest3
                        refine ⟨h1', h2', ?_⟩
                        rw [h3', htmp4, hyb]; simp [List.reverse_cons]; rfl
                    · rw [htmp4] at hl2; simp at hl2 ⊢; omega
                    · exact agreeExceptW_mono
                        (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                          (agreeExceptW_trans (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                          (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _)) hfr)
                        (by intro k hk; simp at hk ⊢; tauto)
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true hcond
                          (runs_seq hpush (runs_seq hpop3 (runs_ite_true rfl hpeek)))))))
                        hrest) (by simp; omega)
                  | b1 =>
                    refine ⟨{ r₀ with a := some y, b := some .b1, ok := false }, S₄, ?_,
                      by simp [S₄, getW_setW_self]; omega,
                      by simp [S₄, S₃, getW_setW_ne _ h2.symm, getW_setW_self],
                      agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                        (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                        (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _))
                        (by intro k hk; simp at hk ⊢; tauto), ?_⟩
                    · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true hcond
                          (runs_seq hpush (runs_seq hpop3 (runs_ite_false rfl (runs_load _ _ _))))))))
                        (runs_while_false (by simp))) (by simp)
                  | sep =>
                    refine ⟨{ r₀ with a := some y, b := some .sep, ok := false }, S₄, ?_,
                      by simp [S₄, getW_setW_self]; omega,
                      by simp [S₄, S₃, getW_setW_ne _ h2.symm, getW_setW_self],
                      agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                        (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                        (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _))
                        (by intro k hk; simp at hk ⊢; tauto), ?_⟩
                    · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true hcond
                          (runs_seq hpush (runs_seq hpop3 (runs_ite_false rfl (runs_load _ _ _))))))))
                        (runs_while_false (by simp))) (by simp)
                  | endS =>
                    refine ⟨{ r₀ with a := some y, b := some .endS, ok := false }, S₄, ?_,
                      by simp [S₄, getW_setW_self]; omega,
                      by simp [S₄, S₃, getW_setW_ne _ h2.symm, getW_setW_self],
                      agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
                        (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
                        (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _))
                        (by intro k hk; simp at hk ⊢; tauto), ?_⟩
                    · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_true hcond
                          (runs_seq hpush (runs_seq hpop3 (runs_ite_false rfl (runs_load _ _ _))))))))
                        (runs_while_false (by simp))) (by simp)
              cases y with
              | b0 => exact hbit rfl
              | b1 => exact hbit rfl
              | sep =>
                refine ⟨{ r₀ with a := some .sep, ok := false }, S₂, ?_,
                  by simp [S₂, getW_setW_self]; omega,
                  by simp [S₂, S₁, getW_setW_ne _ h2.symm],
                  agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                    (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
                · intro l hl
                  cases l with
                  | nil => simp at hl
                  | cons b bs =>
                    simp only [bitEncode_listBool_cons, ofBits_cons, bitToSym] at hl
                    cases b <;> simp at hl
                · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                    (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _)))))
                    (runs_while_false (by simp))) (by simp)
              | endS =>
                refine ⟨{ r₀ with a := some .endS, ok := false }, S₂, ?_,
                  by simp [S₂, getW_setW_self]; omega,
                  by simp [S₂, S₁, getW_setW_ne _ h2.symm],
                  agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                    (agreeExceptW_setW _ _ _)) (by simp), ?_⟩
                · intro l hl
                  cases l with
                  | nil => simp at hl
                  | cons b bs =>
                    simp only [bitEncode_listBool_cons, ofBits_cons, bitToSym] at hl
                    cases b <;> simp at hl
                · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                    (runs_seq hpop1 (runs_ite_true rfl (runs_seq hpop2 (runs_ite_false rfl (runs_load _ _ _)))))
                    (runs_while_false (by simp))) (by simp)
          | b0 =>
            refine ⟨{ r₀ with a := some .b0, ok := false }, S₁, ?_,
              by simp [S₁, getW_setW_self], by simp [S₁, getW_setW_ne _ h2.symm],
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
            · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
            · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                (runs_seq hpop1 (runs_ite_false rfl (runs_load _ _ _)))
                (runs_while_false (by simp))) (by simp)
          | sep =>
            refine ⟨{ r₀ with a := some .sep, ok := false }, S₁, ?_,
              by simp [S₁, getW_setW_self], by simp [S₁, getW_setW_ne _ h2.symm],
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
            · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
            · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                (runs_seq hpop1 (runs_ite_false rfl (runs_load _ _ _)))
                (runs_while_false (by simp))) (by simp)
          | endS =>
            refine ⟨{ r₀ with a := some .endS, ok := false }, S₁, ?_,
              by simp [S₁, getW_setW_self], by simp [S₁, getW_setW_ne _ h2.symm],
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
            · intro l hl; cases l <;> simp [bitEncode_listBool_cons, bitToSym] at hl
            · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                (runs_seq hpop1 (runs_ite_false rfl (runs_load _ _ _)))
                (runs_while_false (by simp))) (by simp)
    obtain ⟨r₁, S₁, hspec₁, hle1, hle2, hfr₁, hr₁⟩ :=
      hloop (getW S src).length (getW S src) { r with a := (getW S src).head? } S le_rfl hok rfl rfl
    have hdst₁ : getW S₁ dst = [] := (hfr₁.2 dst (by simp [h1.symm, h3])).trans hdst
    obtain ⟨r₂, S₂, hok₂, htmp₂, hdst₂, hfr₂, hr₂⟩ := runs_revMove tmp dst h3.symm r₁ S₁
    have hsrc₂ : getW S₂ src = getW S₁ src := hfr₂.2 src (by simp [h1, h2])
    rw [htmp] at hle2; simp only [List.length_nil, Nat.zero_add] at hle2
    refine ⟨r₂, S₂, fun h => Bool.noConfusion h, ?_, ?_, ?_, htmp₂, ?_, ?_⟩
    · intro l _ hl
      obtain ⟨h1ok, h1src, h1tmp⟩ := hspec₁ l hl
      refine ⟨hok₂.trans h1ok, hsrc₂.trans h1src, ?_⟩
      rw [hdst₂, h1tmp, htmp, hdst₁, List.append_nil, List.append_nil, List.reverse_reverse]
    · rw [hsrc₂]; exact hle1
    · rw [hdst₂, hdst₁, List.append_nil, List.length_reverse]; exact hle2
    · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro j hj; simp at hj ⊢; tauto)
    · exact runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA src r S) (runs_seq hr₁ hr₂)))
        (by omega)

/-- Consume `src`, pushing `(ofBits (bitEncode l)).reverse` onto `dst`. -/
def encodeBitListRev (src dst : Work) : Prog :=
  .seq (peekA src)
    (.while (fun r => r.a.isSome)
      (.seq (popA src)
        (.seq (pushW dst (fun _ => .b1))
          (.seq (pushW dst (fun r => r.a.getD .b0))
            (.seq (pushW dst (fun _ => .b0)) (peekA src))))))

lemma runs_encodeBitListRev (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = [] ∧
      (∀ l : List Bool, getW S src = ofBits l →
        getW S' dst = (ofBits (bitEncode l)).reverse ++ getW S dst) ∧
      (getW S' dst).length = 3 * (getW S src).length + (getW S dst).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (encodeBitListRev src dst) r S r' S' (6 * (getW S src).length + 2) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      getW S₀ src = xs → r₀.a = xs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧
        getW S' src = [] ∧
        (∀ l : List Bool, xs = ofBits l →
          getW S' dst = (ofBits (bitEncode l)).reverse ++ getW S₀ dst) ∧
        (getW S' dst).length = 3 * xs.length + (getW S₀ dst).length ∧
        AgreeExceptW [src, dst] S₀ S' ∧
        Runs (.while (fun r => r.a.isSome)
            (.seq (popA src)
              (.seq (pushW dst (fun _ => .b1))
                (.seq (pushW dst (fun r => r.a.getD .b0))
                  (.seq (pushW dst (fun _ => .b0)) (peekA src))))))
          r₀ S₀ r' S' (6 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hS ha
      refine ⟨r₀, S₀, rfl, hS, ?_, by simp, agreeExceptW_refl _ _,
        runs_while_false (by simp [ha])⟩
      intro l hl; cases l with
      | nil => simp
      | cons _ _ => simp at hl
    | cons x xs ih =>
      intro r₀ S₀ hS ha
      set S₁ := setW S₀ src xs
      set S₂ := setW S₁ dst (.b1 :: getW S₀ dst)
      set S₃ := setW S₂ dst (x :: .b1 :: getW S₀ dst)
      set S₄ := setW S₃ dst (.b0 :: x :: .b1 :: getW S₀ dst)
      have hpop := runs_popA_cons src r₀ S₀ hS
      have hp1 := runs_pushW_eq dst (fun _ => .b1) { r₀ with a := some x } S₁
        rfl (getW_setW_ne S₀ hne.symm xs)
      have hp2 := runs_pushW_eq dst (fun r => r.a.getD .b0) { r₀ with a := some x } S₂
        rfl (getW_setW_self S₁ dst _)
      have hp3 := runs_pushW_eq dst (fun _ => .b0) { r₀ with a := some x } S₃
        rfl (getW_setW_self S₂ dst _)
      have hsrc4 : getW S₄ src = xs := by
        rw [getW_setW_ne _ hne, getW_setW_ne _ hne, getW_setW_ne _ hne, getW_setW_self]
      have hpeek := runs_peekA_eq src { r₀ with a := some x } S₄ hsrc4
      obtain ⟨r', S', hok', hsrc', hspec, hlen, hfr, hrest⟩ :=
        ih { r₀ with a := xs.head? } S₄ hsrc4 rfl
      refine ⟨r', S', hok', hsrc', ?_, ?_, ?_, ?_⟩
      · intro l hl
        cases l with
        | nil => simp at hl
        | cons b bs =>
          rcases List.cons.inj hl with ⟨rfl, rfl⟩
          rw [hspec bs rfl, getW_setW_self]
          simp [bitEncode_listBool_cons, bitToSym, List.reverse_cons]
      · rw [hlen, getW_setW_self]; simp; omega
      · exact agreeExceptW_mono
          (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
            (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
            (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _)) hfr)
          (by intro j hj; simp at hj ⊢; tauto)
      · exact runs_mono (runs_while_true (by simp [ha])
          (runs_seq hpop (runs_seq hp1 (runs_seq hp2 (runs_seq hp3 hpeek)))) hrest)
          (by simp; omega)
  obtain ⟨r', S', hok', hsrc', hspec, hlen, hfr, hr⟩ :=
    hloop (getW S src) { r with a := (getW S src).head? } S rfl rfl
  exact ⟨r', S', hok', hsrc', hspec, hlen, hfr,
    runs_mono (runs_seq (runs_peekA src r S) hr) (by omega)⟩

/-- Consume `src`, pushing `(ofBits (delimit l)).reverse` onto `dst`. -/
def delimitRev (src dst : Work) : Prog :=
  .seq (peekA src)
    (.seq
      (.while (fun r => r.a.isSome)
        (.seq (popA src)
          (.seq (pushW dst (fun _ => .b1))
            (.seq (pushW dst (fun r => r.a.getD .b0)) (peekA src)))))
      (pushW dst (fun _ => .b0)))

lemma runs_delimitRev (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S', r'.ok = r.ok ∧
      getW S' src = [] ∧
      (∀ l : List Bool, getW S src = ofBits l →
        getW S' dst = (ofBits (delimit l)).reverse ++ getW S dst) ∧
      (getW S' dst).length = 2 * (getW S src).length + 1 + (getW S dst).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (delimitRev src dst) r S r' S' (5 * (getW S src).length + 3) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      getW S₀ src = xs → r₀.a = xs.head? →
      ∃ r' S', r'.ok = r₀.ok ∧
        getW S' src = [] ∧
        (∀ l : List Bool, xs = ofBits l →
          .b0 :: getW S' dst = (ofBits (delimit l)).reverse ++ getW S₀ dst) ∧
        (getW S' dst).length = 2 * xs.length + (getW S₀ dst).length ∧
        AgreeExceptW [src, dst] S₀ S' ∧
        Runs (.while (fun r => r.a.isSome)
            (.seq (popA src)
              (.seq (pushW dst (fun _ => .b1))
                (.seq (pushW dst (fun r => r.a.getD .b0)) (peekA src)))))
          r₀ S₀ r' S' (5 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hS ha
      refine ⟨r₀, S₀, rfl, hS, ?_, by simp, agreeExceptW_refl _ _,
        runs_while_false (by simp [ha])⟩
      intro l hl; cases l with
      | nil => simp [delimit, bitToSym]
      | cons _ _ => simp at hl
    | cons x xs ih =>
      intro r₀ S₀ hS ha
      set S₁ := setW S₀ src xs
      set S₂ := setW S₁ dst (.b1 :: getW S₀ dst)
      set S₃ := setW S₂ dst (x :: .b1 :: getW S₀ dst)
      have hpop := runs_popA_cons src r₀ S₀ hS
      have hp1 := runs_pushW_eq dst (fun _ => .b1) { r₀ with a := some x } S₁
        rfl (getW_setW_ne S₀ hne.symm xs)
      have hp2 := runs_pushW_eq dst (fun r => r.a.getD .b0) { r₀ with a := some x } S₂
        rfl (getW_setW_self S₁ dst _)
      have hsrc3 : getW S₃ src = xs := by
        rw [getW_setW_ne _ hne, getW_setW_ne _ hne, getW_setW_self]
      have hpeek := runs_peekA_eq src { r₀ with a := some x } S₃ hsrc3
      obtain ⟨r', S', hok', hsrc', hspec, hlen, hfr, hrest⟩ :=
        ih { r₀ with a := xs.head? } S₃ hsrc3 rfl
      refine ⟨r', S', hok', hsrc', ?_, ?_, ?_, ?_⟩
      · intro l hl
        cases l with
        | nil => simp at hl
        | cons b bs =>
          rcases List.cons.inj hl with ⟨rfl, rfl⟩
          rw [hspec bs rfl, getW_setW_self]
          simp [delimit, bitToSym, List.reverse_cons]
      · rw [hlen, getW_setW_self]; simp; omega
      · exact agreeExceptW_mono
          (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
            (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))
            (agreeExceptW_setW _ _ _)) hfr)
          (by intro j hj; simp at hj ⊢; tauto)
      · exact runs_mono (runs_while_true (by simp [ha])
          (runs_seq hpop (runs_seq hp1 (runs_seq hp2 hpeek))) hrest)
          (by simp; omega)
  obtain ⟨r₁, S₁, hok₁, hsrc₁, hspec₁, hlen₁, hfr₁, hr₁⟩ :=
    hloop (getW S src) { r with a := (getW S src).head? } S rfl rfl
  set S₂ := setW S₁ dst (.b0 :: getW S₁ dst)
  have hpush := runs_pushW dst (fun _ => .b0) r₁ S₁
  refine ⟨r₁, S₂, hok₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getW_setW_ne _ hne, hsrc₁]
  · intro l hl; rw [getW_setW_self]; exact hspec₁ l hl
  · rw [getW_setW_self]; simp [hlen₁]; omega
  · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ (agreeExceptW_setW _ _ _))
      (by intro j hj; simp at hj ⊢; tauto)
  · exact runs_mono (runs_seq (runs_peekA src r S) (runs_seq hr₁ hpush)) (by omega)

/-- Decode `ofBits (bitEncode (ns : List ℕ))` from `src`, pushing `(encStack ns).reverse` onto `dst`. -/
def decodeNatListRev (src dst : Work) : Prog :=
  whenOk
    (.seq (peekA src)
      (.while (fun r => r.ok && r.a.isSome)
        (.seq (undelimitRev src dst)
          (.seq (whenOk (pushW dst (fun _ => .sep)))
            (peekA src)))))

lemma bitEncode_list_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma runs_decodeNatListRev (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ ns : List ℕ, r.ok = true → getW S src = ofBits (bitEncode ns) →
        r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = (encStack ns).reverse ++ getW S dst) ∧
      (getW S' src).length ≤ (getW S src).length ∧
      (getW S' dst).length + (getW S' src).length ≤ (getW S dst).length + (getW S src).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (decodeNatListRev src dst) r S r' S' (8 * (getW S src).length * (getW S src).length + 14 * (getW S src).length + 4) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ h => Bool.noConfusion h, le_rfl, le_rfl,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        xs.length ≤ n → r₀.a = xs.head? → getW S₀ src = xs →
        ∃ r' S',
          (∀ ns : List ℕ, r₀.ok = true → xs = ofBits (bitEncode ns) →
            r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = (encStack ns).reverse ++ getW S₀ dst) ∧
          (getW S' src).length ≤ xs.length ∧
          (getW S' dst).length + (getW S' src).length ≤ (getW S₀ dst).length + xs.length ∧
          AgreeExceptW [src, dst] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome)
              (.seq (undelimitRev src dst)
                (.seq (whenOk (pushW dst (fun _ => .sep)))
                  (peekA src))))
            r₀ S₀ r' S' (8 * xs.length * xs.length + 14 * xs.length + 1) := by
      intro n
      induction n with
      | zero =>
        intro xs r₀ S₀ hlen ha hS
        have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨r₀, S₀, ?_, by simp [hS], by simp [hS], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro ns hok₀ hns
        cases ns with
        | nil => exact ⟨hok₀, hS, by simp [encStack]⟩
        | cons a as =>
          have : (ofBits (bitEncode (a :: as))).length = 0 := by rw [← hns]; rfl
          simp [bitEncode_list_cons, length_delimit] at this
      | succ n ih =>
        intro xs r₀ S₀ hlen ha hS
        cases xs with
        | nil => exact ih [] r₀ S₀ (Nat.zero_le _) ha hS
        | cons x rest =>
          cases hok₀ : r₀.ok with
          | false =>
            exact ⟨r₀, S₀, fun _ h => Bool.noConfusion h, by simp [hS], by simp [hS],
              agreeExceptW_refl _ _, runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
          | true =>
            obtain ⟨r₁, S₁, _, hspec₁, hlt₁, _, hsum1, hsum₁, hfr₁, hr₁⟩ :=
              runs_undelimitRev src dst hne r₀ S₀
            rw [hS] at hlt₁ hsum1 hsum₁ hr₁
            have hlt' : (getW S₁ src).length < (x :: rest).length := hlt₁ hok₀ (by simp)
            have hsum1' : (getW S₁ dst).length + (getW S₁ src).length + 1 ≤
                (getW S₀ dst).length + (x :: rest).length := hsum1 hok₀ (by simp)
            cases hok₁ : r₁.ok with
            | false =>
              have hpush_skip := runs_whenOk_false (p := pushW dst (fun _ => .sep)) (S := S₁) hok₁
              have hpeek := runs_peekA src r₁ S₁
              have hstop := runs_while_false
                (c := fun r => r.ok && r.a.isSome)
                (p := .seq (undelimitRev src dst) (.seq (whenOk (pushW dst (fun _ => .sep))) (peekA src)))
                (r₀ := { r₁ with a := (getW S₁ src).head? }) (S₀ := S₁) (by simp [hok₁])
              refine ⟨{ r₁ with a := (getW S₁ src).head? }, S₁, ?_, by omega, by omega, hfr₁, ?_⟩
              · intro ns _ hns
                cases ns with
                | nil => simp at hns
                | cons a as =>
                  have hs := hspec₁ hok₀
                  rw [hS, hns, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs
                  exact Bool.noConfusion (hok₁.symm.trans hs.1)
              · have hstep := runs_while_true (by simp [hok₀, ha])
                  (runs_seq hr₁ (runs_seq hpush_skip hpeek)) hstop
                refine runs_mono hstep ?_
                have : (x :: rest).length ≥ 1 := by simp
                nlinarith
            | true =>
              set S₂ := setW S₁ dst (.sep :: getW S₁ dst)
              have hpush := runs_whenOk_true hok₁ (runs_pushW dst (fun _ => .sep) r₁ S₁)
              have hsrc2 : getW S₂ src = getW S₁ src := getW_setW_ne S₁ hne _
              have hpeek := runs_peekA src r₁ S₂
              obtain ⟨r', S', hspec₂, hle₂, hsum₂, hfr₂, hrest⟩ :=
                ih (getW S₂ src) { r₁ with a := (getW S₂ src).head? } S₂
                  (by rw [hsrc2]; omega) rfl rfl
              have hS₂dst : (getW S₂ dst).length = (getW S₁ dst).length + 1 := by
                simp [S₂, getW_setW_self]
              refine ⟨r', S', ?_, by rw [hsrc2] at hle₂; omega, by rw [hsrc2] at hsum₂; omega, ?_, ?_⟩
              · intro ns _ hns
                cases ns with
                | nil => simp at hns
                | cons a as =>
                  have hs := hspec₁ hok₀
                  rw [hS, hns, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs
                  rcases hs with ⟨_, h1src, h1dst⟩
                  have hsrc2' : getW S₂ src = ofBits (bitEncode as) := hsrc2.trans h1src
                  obtain ⟨h2ok, h2src, h2dst⟩ := hspec₂ as hok₁ hsrc2'
                  refine ⟨h2ok, h2src, ?_⟩
                  rw [h2dst, getW_setW_self, h1dst]
                  simp [encStack, encNat, List.reverse_append]
              · exact agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_trans hfr₁
                  (agreeExceptW_setW _ _ _)) hfr₂)
                  (by intro k hk; simp at hk ⊢; tauto)
              · have hstep := runs_while_true (by simp [hok₀, ha])
                  (runs_seq hr₁ (runs_seq hpush hpeek)) hrest
                refine runs_mono hstep ?_
                have hlt2 : (getW S₂ src).length + 1 ≤ (x :: rest).length := by rw [hsrc2]; omega
                nlinarith
    obtain ⟨r', S', hspec, hle1, hsum, hfr, hr⟩ :=
      hloop (getW S src).length (getW S src) { r with a := (getW S src).head? } S le_rfl rfl rfl
    exact ⟨r', S', fun h => Bool.noConfusion h, fun ns _ hns => hspec ns hok hns,
      hle1, hsum, hfr,
      runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA src r S) hr)) (by omega)⟩

/-- Decode `ofBits (bitEncode (ns : List ℕ))` from `src` onto empty `dst` in forward order. -/
def decodeNatListFwd (src dst tmp : Work) : Prog :=
  whenOk (.seq (decodeNatListRev src tmp) (revMove tmp dst))

lemma runs_decodeNatListFwd (src dst tmp : Work)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (r : Reg) (S : Stk) (hdst : getW S dst = []) (htmp : getW S tmp = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ ns : List ℕ, r.ok = true → getW S src = ofBits (bitEncode ns) →
        r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = encStack ns) ∧
      (getW S' src).length ≤ (getW S src).length ∧
      (getW S' dst).length ≤ (getW S src).length ∧
      getW S' tmp = [] ∧
      AgreeExceptW [src, dst, tmp] S S' ∧
      Runs (decodeNatListFwd src dst tmp) r S r' S' (8 * (getW S src).length * (getW S src).length + 18 * (getW S src).length + 7) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ h => Bool.noConfusion h,
      le_rfl, by rw [hdst]; simp, htmp, agreeExceptW_refl _ _,
      runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    obtain ⟨r₁, S₁, _, hspec₁, hle1, hsum₁, hfr₁, hr₁⟩ := runs_decodeNatListRev src tmp h2 r S
    have hdst₁ : getW S₁ dst = [] := (hfr₁.2 dst (by simp [h1.symm, h3])).trans hdst
    obtain ⟨r₂, S₂, hok₂, htmp₂, hdst₂, hfr₂, hr₂⟩ := runs_revMove tmp dst h3.symm r₁ S₁
    have hsrc₂ : getW S₂ src = getW S₁ src := hfr₂.2 src (by simp [h1, h2])
    rw [htmp] at hsum₁; simp only [List.length_nil, Nat.zero_add] at hsum₁
    refine ⟨r₂, S₂, fun h => Bool.noConfusion h, ?_, ?_, ?_, htmp₂, ?_, ?_⟩
    · intro ns _ hns
      obtain ⟨h1ok, h1src, h1tmp⟩ := hspec₁ ns hok hns
      refine ⟨hok₂.trans h1ok, hsrc₂.trans h1src, ?_⟩
      rw [hdst₂, h1tmp, htmp, hdst₁, List.append_nil, List.append_nil, List.reverse_reverse]
    · rw [hsrc₂]; exact hle1
    · rw [hdst₂, hdst₁, List.append_nil, List.length_reverse]; omega
    · exact agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by intro j hj; simp at hj ⊢; tauto)
    · exact runs_mono (runs_whenOk_true hok (runs_seq hr₁ hr₂)) (by omega)

/- ## Section 4: Named Work Stacks and Phases 0–2 (Input Decoding, Outer Parsing, Header Init) -/

def sIn       : Work := ⟨0, by decide⟩
def sInst     : Work := ⟨1, by decide⟩
def sZ        : Work := ⟨2, by decide⟩
def sHR       : Work := ⟨3, by decide⟩
def sRows     : Work := ⟨4, by decide⟩
def sRowsW    : Work := ⟨5, by decide⟩
def sRow      : Work := ⟨6, by decide⟩
def sOp       : Work := ⟨7, by decide⟩
def sX        : Work := ⟨8, by decide⟩
def sW        : Work := ⟨9, by decide⟩
def sXW       : Work := ⟨10, by decide⟩
def sB        : Work := ⟨11, by decide⟩
def sT        : Work := ⟨12, by decide⟩
def sCtrl     : Work := ⟨13, by decide⟩
def sStopCtrl : Work := ⟨14, by decide⟩
def sCfg      : Work := ⟨15, by decide⟩
def sCfgRev   : Work := ⟨16, by decide⟩
def sStop     : Work := ⟨17, by decide⟩
def sStopRev  : Work := ⟨18, by decide⟩
def sCheck    : Work := ⟨19, by decide⟩
def sDrop     : Work := ⟨20, by decide⟩
def sPush     : Work := ⟨21, by decide⟩
def sSaved    : Work := ⟨22, by decide⟩
def sTmp1     : Work := ⟨23, by decide⟩
def sTmp2     : Work := ⟨24, by decide⟩
def sTmp3     : Work := ⟨25, by decide⟩

def AllEmptyExcept (keep : List Work) (S : Stk) : Prop :=
  S none = [] ∧ ∀ k : Work, k ∉ keep → getW S k = []

lemma bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

/- ### Phase 0: Unpack `bitEncode (inst, z)` from `io` into `sInst` and `sZ` -/

def pDecodeInput : Prog :=
  .seq (ioToWork sIn sTmp1)
    (.seq (undelimitFwd sIn sTmp1 sTmp2)
      (.seq (decodeBitList sTmp1 sInst sTmp2)
        (.seq (decodeBitList sIn sZ sTmp2)
          (.seq (clearW sIn) (clearW sTmp1)))))

lemma runs_pDecodeInput (L : List Bool) (S₀ : Stk)
    (hio : S₀ none = L) (hempty : ∀ k : Work, getW S₀ k = []) :
    ∃ r₁ S₁,
      (∀ inst z : List Bool, L = bitEncode (inst, z) →
        r₁.ok = true ∧ getW S₁ sInst = ofBits inst ∧ getW S₁ sZ = ofBits z) ∧
      (getW S₁ sInst).length + (getW S₁ sZ).length ≤ L.length ∧
      AllEmptyExcept [sInst, sZ] S₁ ∧
      Runs pDecodeInput initReg S₀ r₁ S₁ (60 * L.length + 80) := by
  obtain ⟨r₁, S₁, hok₁, hio₁, hsIn₁, hsT1₁, hfr₁, hr₁⟩ :=
    runs_ioToWork sIn sTmp1 (by decide) initReg S₀ (hempty _) (hempty _)
  rw [hio] at hsIn₁ hr₁
  change Runs (ioToWork sIn sTmp1) initReg S₀ r₁ S₁ (8 * L.length + 6) at hr₁
  have hS₁e : ∀ k : Work, k ≠ sIn → getW S₁ k = [] := fun k hk => by
    by_cases h2 : k = sTmp1
    · subst h2; exact hsT1₁
    · exact (hfr₁ k hk h2).trans (hempty k)
  obtain ⟨r₂, S₂, _, hspec₂, _, hsum₂, hsT2₂, hfr₂, hr₂⟩ :=
    runs_undelimitFwd sIn sTmp1 sTmp2 (by decide) (by decide) (by decide)
      r₁ S₁ (hS₁e _ (by decide)) (hS₁e _ (by decide))
  rw [hsIn₁] at hsum₂ hr₂
  simp only [ofBits_length] at hsum₂ hr₂
  have hS₂inst : getW S₂ sInst = [] := (hfr₂.2 sInst (by decide)).trans (hS₁e _ (by decide))
  obtain ⟨r₃, S₃, _, hspec₃, hl3s, hl3d, hsT2₃, hfr₃, hr₃⟩ :=
    runs_decodeBitList sTmp1 sInst sTmp2 (by decide) (by decide) (by decide)
      r₂ S₂ hS₂inst hsT2₂
  have hS₃z : getW S₃ sZ = [] :=
    (hfr₃.2 sZ (by decide)).trans ((hfr₂.2 sZ (by decide)).trans (hS₁e _ (by decide)))
  have hS₃in : getW S₃ sIn = getW S₂ sIn := hfr₃.2 sIn (by decide)
  obtain ⟨r₄, S₄, _, hspec₄, hl4s, hl4d, hsT2₄, hfr₄, hr₄⟩ :=
    runs_decodeBitList sIn sZ sTmp2 (by decide) (by decide) (by decide)
      r₃ S₃ hS₃z hsT2₃
  obtain ⟨r₅, S₅, hok₅, hsIn₅, hfr₅, hr₅⟩ := runs_clearW sIn r₄ S₄
  obtain ⟨r₆, S₆, hok₆, hsT1₆, hfr₆, hr₆⟩ := runs_clearW sTmp1 r₅ S₅
  have hfr26 : AgreeExceptW [sIn, sTmp1, sTmp2, sInst, sZ] S₁ S₆ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃
        (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ hfr₆))))
      (by decide)
  have hS₆inst : getW S₆ sInst = getW S₃ sInst := by
    rw [hfr₆.2 sInst (by decide), hfr₅.2 sInst (by decide), hfr₄.2 sInst (by decide)]
  have hS₆z : getW S₆ sZ = getW S₄ sZ := by
    rw [hfr₆.2 sZ (by decide), hfr₅.2 sZ (by decide)]
  refine ⟨r₆, S₆, ?_, ?_, ?_, ?_⟩
  · intro inst z hL
    have hs2 := hspec₂ hok₁
    rw [hsIn₁, hL, bitEncode_prod, undelimitSym_ofBits_delimit] at hs2
    rcases hs2 with ⟨h2ok, h2in, h2t1, _⟩
    obtain ⟨h3ok, _, h3inst⟩ := hspec₃ inst h2ok h2t1
    obtain ⟨h4ok, _, h4z⟩ := hspec₄ z h3ok (hS₃in.trans h2in)
    exact ⟨hok₆.trans (hok₅.trans h4ok), hS₆inst.trans h3inst, hS₆z.trans h4z⟩
  · rw [hS₆inst, hS₆z]; rw [hS₃in] at hl4d; omega
  · refine ⟨hfr26.1.trans hio₁, fun k hk => ?_⟩
    by_cases h1 : k = sIn
    · subst h1; exact (hfr₆.2 sIn (by decide)).trans hsIn₅
    · by_cases h2 : k = sTmp1
      · subst h2; exact hsT1₆
      · by_cases h3 : k = sTmp2
        · subst h3
          exact (hfr₆.2 sTmp2 (by decide)).trans ((hfr₅.2 sTmp2 (by decide)).trans hsT2₄)
        · have hnot : k ∉ [sIn, sTmp1, sTmp2, sInst, sZ] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk ⊢
            exact ⟨h1, h2, h3, hk.1, hk.2⟩
          exact (hfr26.2 k hnot).trans (hS₁e k h1)
  · have ht1 : (getW S₅ sTmp1).length ≤ L.length := by
      have : getW S₅ sTmp1 = getW S₃ sTmp1 := by
        rw [hfr₅.2 sTmp1 (by decide), hfr₄.2 sTmp1 (by decide)]
      rw [this]; omega
    have hin4 : (getW S₄ sIn).length ≤ L.length := by rw [hS₃in] at hl4s; omega
    rw [hS₃in] at hr₄
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅ hr₆))))
    exact runs_mono hrun (by omega)

/- ### Phase 1: Parse `inst` and `z`, verify `w.length ≤ b`, build `sXW = bitEncode (x, w)` -/

/-- Consume `1^b ++ [false]` from `src` onto `dst` as `List.replicate b .b1`. -/
def readUnaryTerm (src dst : Work) : Prog :=
  whenOk
    (.seq (setFlg true)
      (.while (fun r => r.ok && r.flg)
        (.seq (popA src)
          (.ite (fun r => decide (r.a = some .b1))
            (pushW dst (fun _ => .b1))
            (.ite (fun r => decide (r.a = some .b0))
              (setFlg false)
              setOkFalse)))))

lemma runs_readUnaryTerm (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (b : ℕ) (rest : List Bool), r.ok = true →
        getW S src = ofBits (List.replicate b true ++ [false] ++ rest) →
        r'.ok = true ∧ getW S' src = ofBits rest ∧
        getW S' dst = List.replicate b .b1 ++ getW S dst) ∧
      (getW S' dst).length + (getW S' src).length ≤ (getW S dst).length + (getW S src).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (readUnaryTerm src dst) r S r' S' (6 * (getW S src).length + 9) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ h => Bool.noConfusion h, le_rfl,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.ok = true → r₀.flg = true → getW S₀ src = xs →
        ∃ r' S',
          (∀ (b : ℕ) (rest : List Bool),
            xs = ofBits (List.replicate b true ++ [false] ++ rest) →
            r'.ok = true ∧ getW S' src = ofBits rest ∧
            getW S' dst = List.replicate b .b1 ++ getW S₀ dst) ∧
          (getW S' dst).length + (getW S' src).length ≤ (getW S₀ dst).length + xs.length ∧
          AgreeExceptW [src, dst] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.flg)
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b1))
                  (pushW dst (fun _ => .b1))
                  (.ite (fun r => decide (r.a = some .b0))
                    (setFlg false)
                    setOkFalse))))
            r₀ S₀ r' S' (6 * xs.length + 7) := by
      intro xs
      induction xs with
      | nil =>
        intro r₀ S₀ hok₀ hflg hS
        set S₁ := setW S₀ src []
        have hpop := runs_popA_nil src r₀ S₀ hS
        refine ⟨{ r₀ with a := none, ok := false }, S₁, ?_,
          by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
          agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
        · intro b rest hb
          cases b <;> simp [List.replicate_succ, ofBits] at hb
        · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
            (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
            (runs_while_false (by simp))) (by omega)
      | cons x rest ih =>
        intro r₀ S₀ hok₀ hflg hS
        set S₁ := setW S₀ src rest
        have hpop := runs_popA_cons src r₀ S₀ hS
        cases x with
        | b1 =>
          set S₂ := setW S₁ dst (.b1 :: getW S₀ dst)
          have hpush := runs_pushW_eq dst (fun _ => .b1) { r₀ with a := some .b1 } S₁
            rfl (getW_setW_ne S₀ hne.symm rest)
          have hsrc2 : getW S₂ src = rest := by
            rw [getW_setW_ne _ hne, getW_setW_self]
          obtain ⟨r', S', hspec, hsum, hfr, hrest⟩ :=
            ih { r₀ with a := some .b1 } S₂ hok₀ hflg hsrc2
          have hS₂dst : getW S₂ dst = .b1 :: getW S₀ dst := getW_setW_self _ _ _
          refine ⟨r', S', ?_, ?_, ?_, ?_⟩
          · intro b rrest hb
            cases b with
            | zero => simp [ofBits, bitToSym] at hb
            | succ b' =>
              simp only [List.replicate_succ, List.cons_append, ofBits_cons, bitToSym] at hb
              rcases List.cons.inj hb with ⟨_, htail⟩
              obtain ⟨h1, h2, h3⟩ := hspec b' rrest htail
              refine ⟨h1, h2, ?_⟩
              rw [h3, hS₂dst]
              have hrep : List.replicate b' Sym.b1 ++ Sym.b1 :: getW S₀ dst =
                  List.replicate (b' + 1) Sym.b1 ++ getW S₀ dst := by
                rw [List.replicate_succ', List.append_assoc]; rfl
              exact hrep
          · rw [hS₂dst] at hsum; simp at hsum ⊢; omega
          · exact agreeExceptW_mono
              (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_setW _ _ _)) hfr)
              (by intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hk ⊢; rcases hk with (rfl | rfl) | (rfl | rfl) <;> simp)
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_true rfl hpush)) hrest) (by simp; omega)
        | b0 =>
          refine ⟨{ r₀ with a := some .b0, flg := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro b rrest hb
            cases b with
            | zero =>
              simp only [List.replicate_zero, List.nil_append, List.singleton_append,
                ofBits_cons, bitToSym] at hb
              rcases List.cons.inj hb with ⟨_, htail⟩
              exact ⟨hok₀, (getW_setW_self _ _ _).trans htail,
                by simp [S₁, getW_setW_ne _ hne.symm]⟩
            | succ b' =>
              simp [List.replicate_succ, ofBits, bitToSym] at hb
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_false rfl (runs_ite_true rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
        | sep =>
          refine ⟨{ r₀ with a := some .sep, ok := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro b rrest hb; cases b <;> simp [List.replicate_succ, ofBits, bitToSym] at hb
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
        | endS =>
          refine ⟨{ r₀ with a := some .endS, ok := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro b rrest hb; cases b <;> simp [List.replicate_succ, ofBits, bitToSym] at hb
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by simp)
    obtain ⟨r', S', hspec, hsum, hfr, hr⟩ :=
      hloop (getW S src) { r with flg := true } S hok rfl rfl
    exact ⟨r', S', fun h => Bool.noConfusion h, fun b rest _ hb => hspec b rest hb,
      hsum, hfr, runs_mono (runs_whenOk_true hok (runs_seq (runs_load _ r S) hr)) (by omega)⟩

/-- Consume all `.b1`s from `src` onto `dst`; fail if any non-`.b1` appears. -/
def readUnaryAll (src dst : Work) : Prog :=
  whenOk
    (.seq (peekA src)
      (.while (fun r => r.ok && r.a.isSome)
        (.seq (popA src)
          (.ite (fun r => decide (r.a = some .b1))
            (.seq (pushW dst (fun _ => .b1)) (peekA src))
            setOkFalse))))

lemma runs_readUnaryAll (src dst : Work) (hne : src ≠ dst) (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ t : ℕ, r.ok = true → getW S src = ofBits (List.replicate t true) →
        r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = List.replicate t .b1 ++ getW S dst) ∧
      (getW S' dst).length + (getW S' src).length ≤ (getW S dst).length + (getW S src).length ∧
      AgreeExceptW [src, dst] S S' ∧
      Runs (readUnaryAll src dst) r S r' S' (6 * (getW S src).length + 7) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ h => Bool.noConfusion h, le_rfl,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.ok = true → r₀.a = xs.head? → getW S₀ src = xs →
        ∃ r' S',
          (∀ t : ℕ, xs = ofBits (List.replicate t true) →
            r'.ok = true ∧ getW S' src = [] ∧ getW S' dst = List.replicate t .b1 ++ getW S₀ dst) ∧
          (getW S' dst).length + (getW S' src).length ≤ (getW S₀ dst).length + xs.length ∧
          AgreeExceptW [src, dst] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome)
              (.seq (popA src)
                (.ite (fun r => decide (r.a = some .b1))
                  (.seq (pushW dst (fun _ => .b1)) (peekA src))
                  setOkFalse)))
            r₀ S₀ r' S' (6 * xs.length + 5) := by
      intro xs
      induction xs with
      | nil =>
        intro r₀ S₀ hok₀ ha hS
        refine ⟨r₀, S₀, ?_, by simp [hS], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro t ht
        cases t with
        | zero => exact ⟨hok₀, hS, by simp⟩
        | succ t' => simp [List.replicate_succ] at ht
      | cons x rest ih =>
        intro r₀ S₀ hok₀ ha hS
        set S₁ := setW S₀ src rest
        have hpop := runs_popA_cons src r₀ S₀ hS
        cases x with
        | b1 =>
          set S₂ := setW S₁ dst (.b1 :: getW S₀ dst)
          have hpush := runs_pushW_eq dst (fun _ => .b1) { r₀ with a := some .b1 } S₁
            rfl (getW_setW_ne S₀ hne.symm rest)
          have hsrc2 : getW S₂ src = rest := by
            rw [getW_setW_ne _ hne, getW_setW_self]
          have hpeek := runs_peekA_eq src { r₀ with a := some .b1 } S₂ hsrc2
          obtain ⟨r', S', hspec, hsum, hfr, hrest⟩ :=
            ih { r₀ with a := rest.head? } S₂ hok₀ rfl hsrc2
          have hS₂dst : getW S₂ dst = .b1 :: getW S₀ dst := getW_setW_self _ _ _
          refine ⟨r', S', ?_, ?_, ?_, ?_⟩
          · intro t ht
            cases t with
            | zero => simp at ht
            | succ t' =>
              simp only [List.replicate_succ, ofBits_cons, bitToSym] at ht
              rcases List.cons.inj ht with ⟨_, htail⟩
              obtain ⟨h1, h2, h3⟩ := hspec t' htail
              refine ⟨h1, h2, ?_⟩
              rw [h3, hS₂dst]
              have hrep : List.replicate t' Sym.b1 ++ Sym.b1 :: getW S₀ dst =
                  List.replicate (t' + 1) Sym.b1 ++ getW S₀ dst := by
                rw [List.replicate_succ', List.append_assoc]; rfl
              exact hrep
          · rw [hS₂dst] at hsum; simp at hsum ⊢; omega
          · exact agreeExceptW_mono
              (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_setW _ _ _)) hfr)
              (by intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hk ⊢; rcases hk with (rfl | rfl) | (rfl | rfl) <;> simp)
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpop (runs_ite_true rfl (runs_seq hpush hpeek))) hrest)
              (by simp; omega)
        | b0 =>
          refine ⟨{ r₀ with a := some .b0, ok := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro t ht; cases t <;> simp [List.replicate_succ, bitToSym] at ht
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))
              (runs_while_false (by simp))) (by simp)
        | sep =>
          refine ⟨{ r₀ with a := some .sep, ok := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro t ht; cases t <;> simp [List.replicate_succ, bitToSym] at ht
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))
              (runs_while_false (by simp))) (by simp)
        | endS =>
          refine ⟨{ r₀ with a := some .endS, ok := false }, S₁, ?_,
            by simp [S₁, getW_setW_self, getW_setW_ne _ hne.symm],
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by simp), ?_⟩
          · intro t ht; cases t <;> simp [List.replicate_succ, bitToSym] at ht
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))
              (runs_while_false (by simp))) (by simp)
    obtain ⟨r', S', hspec, hsum, hfr, hr⟩ :=
      hloop (getW S src) { r with a := (getW S src).head? } S hok rfl rfl
    exact ⟨r', S', fun h => Bool.noConfusion h, fun t _ ht => hspec t ht, hsum, hfr,
      runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA src r S) hr)) (by omega)⟩

/-- Check `|kW| ≤ |kB|`, preserving `kW` via empty `tmp` and consuming from `kB`. -/
def checkLenLe (kW kB tmp : Work) : Prog :=
  whenOk
    (.seq (peekA kW)
      (.seq
        (.while (fun r => r.ok && r.a.isSome)
          (.seq (popA kW)
            (.seq (pushW tmp (fun r => r.a.getD .b0))
              (.seq (popB kB)
                (.ite (fun r => r.b.isSome) (peekA kW) setOkFalse)))))
        (revMove tmp kW)))

lemma runs_checkLenLe (kW kB tmp : Work)
    (h1 : kW ≠ kB) (h2 : kW ≠ tmp) (h3 : kB ≠ tmp)
    (r : Reg) (S : Stk) (htmp : getW S tmp = []) :
    ∃ r' S',
      r'.ok = (r.ok && decide ((getW S kW).length ≤ (getW S kB).length)) ∧
      getW S' kW = getW S kW ∧
      (getW S' kB).length ≤ (getW S kB).length ∧
      getW S' tmp = [] ∧
      AgreeExceptW [kW, kB, tmp] S S' ∧
      Runs (checkLenLe kW kB tmp) r S r' S' (11 * (getW S kW).length + 12) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, by simp [hok], rfl, le_rfl, htmp, agreeExceptW_refl _ _,
      runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (xs ys : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.ok = true → r₀.a = xs.head? → getW S₀ kW = xs → getW S₀ kB = ys →
        ∃ r' S',
          r'.ok = decide (xs.length ≤ ys.length) ∧
          (getW S' tmp).reverse ++ getW S' kW = (getW S₀ tmp).reverse ++ xs ∧
          (getW S' tmp).length ≤ (getW S₀ tmp).length + xs.length ∧
          (getW S' kB).length ≤ ys.length ∧
          AgreeExceptW [kW, kB, tmp] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome)
              (.seq (popA kW)
                (.seq (pushW tmp (fun r => r.a.getD .b0))
                  (.seq (popB kB)
                    (.ite (fun r => r.b.isSome) (peekA kW) setOkFalse)))))
            r₀ S₀ r' S' (7 * xs.length + 7) := by
      intro xs
      induction xs with
      | nil =>
        intro ys r₀ S₀ hok₀ ha hW hB
        exact ⟨r₀, S₀, by simp [hok₀], by simp [hW], by simp, by simp [hB],
          agreeExceptW_refl _ _, runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
      | cons x xs ih =>
        intro ys r₀ S₀ hok₀ ha hW hB
        set S₁ := setW S₀ kW xs
        set S₂ := setW S₁ tmp (x :: getW S₀ tmp)
        have hpopW := runs_popA_cons kW r₀ S₀ hW
        have hpush := runs_pushW_eq tmp (fun r => r.a.getD .b0) { r₀ with a := some x } S₁
          rfl (getW_setW_ne S₀ h2.symm xs)
        have hB2 : getW S₂ kB = ys := by
          rw [getW_setW_ne _ h3, getW_setW_ne _ h1.symm, hB]
        cases ys with
        | nil =>
          set S₃ := setW S₂ kB []
          have hpopB := runs_popB_nil kB { r₀ with a := some x } S₂ hB2
          refine ⟨{ r₀ with a := some x, b := none, ok := false }, S₃, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · simp [S₃, S₂, S₁, getW_setW_ne _ h3.symm, getW_setW_ne _ h1,
              getW_setW_ne _ h2, getW_setW_self, List.reverse_cons]
          · simp [S₃, S₂, getW_setW_ne _ h3.symm, getW_setW_self]
          · simp [S₃, getW_setW_self]
          · exact agreeExceptW_mono
              (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _))
              (by intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hk ⊢; rcases hk with (rfl | rfl) | rfl <;> simp)
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpopW (runs_seq hpush (runs_seq hpopB (runs_ite_false rfl (runs_load _ _ _)))))
              (runs_while_false (by simp))) (by simp)
        | cons y ys =>
          set S₃ := setW S₂ kB ys
          have hpopB := runs_popB_cons kB { r₀ with a := some x } S₂ hB2
          have hW3 : getW S₃ kW = xs := by
            rw [getW_setW_ne _ h1, getW_setW_ne _ h2, getW_setW_self]
          have hpeek := runs_peekA_eq kW { r₀ with a := some x, b := some y } S₃ hW3
          obtain ⟨r', S', hok', heq, htl, hbl, hfr, hrest⟩ :=
            ih ys { r₀ with a := xs.head?, b := some y } S₃ hok₀ rfl hW3 (getW_setW_self _ _ _)
          have htmp3 : getW S₃ tmp = x :: getW S₀ tmp := by
            rw [getW_setW_ne _ h3.symm, getW_setW_self]
          refine ⟨r', S', ?_, ?_, ?_, by simp; omega, ?_, ?_⟩
          · simp [hok']
          · rw [htmp3] at heq; simpa [List.reverse_cons, List.append_assoc] using heq
          · rw [htmp3] at htl; simp at htl ⊢; omega
          · exact agreeExceptW_mono
              (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_setW _ _ _)) (agreeExceptW_setW _ _ _)) hfr)
              (by intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hk ⊢; rcases hk with ((rfl | rfl) | rfl) | (rfl | rfl | rfl) <;> simp)
          · exact runs_mono (runs_while_true (by simp [hok₀, ha])
              (runs_seq hpopW (runs_seq hpush (runs_seq hpopB (runs_ite_true rfl hpeek)))) hrest)
              (by simp; omega)
    obtain ⟨r₁, S₁, hok₁, heq₁, htl₁, hbl₁, hfr₁, hr₁⟩ :=
      hloop (getW S kW) (getW S kB) { r with a := (getW S kW).head? } S hok rfl rfl rfl
    obtain ⟨r₂, S₂, hok₂, htmp₂, hW₂, hfr₂, hr₂⟩ := runs_revMove tmp kW h2.symm r₁ S₁
    have hB₂ : getW S₂ kB = getW S₁ kB := hfr₂.2 kB (by simp [h1.symm, h3])
    rw [htmp] at heq₁ htl₁; simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at heq₁ htl₁
    refine ⟨r₂, S₂, by simp [hok₂, hok₁], hW₂.trans heq₁, by rw [hB₂]; exact hbl₁, htmp₂,
      agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂)
        (by intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hk ⊢; rcases hk with (rfl | rfl | rfl) | (rfl | rfl) <;> simp), ?_⟩
    exact runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA kW r S) (runs_seq hr₁ hr₂)))
      (by omega)

/-- Build `sXW = ofBits (bitEncode (x, w))` consuming `sX` and `sW` (using empty `sTmp1, sTmp2`). -/
def pBuildXW : Prog :=
  whenOk
    (.seq (encodeBitListRev sX sTmp1)
      (.seq (revMove sTmp1 sTmp2)
        (.seq (delimitRev sTmp2 sTmp1)
          (.seq (encodeBitListRev sW sTmp1)
            (revMove sTmp1 sXW)))))

lemma runs_pBuildXW (r : Reg) (S : Stk)
    (hxw : getW S sXW = []) (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) :
    ∃ r' S',
      r'.ok = r.ok ∧
      (∀ x w : List Bool, r.ok = true → getW S sX = ofBits x → getW S sW = ofBits w →
        getW S' sXW = ofBits (bitEncode (x, w))) ∧
      getW S' sTmp1 = [] ∧
      getW S' sTmp2 = [] ∧
      (getW S' sX).length ≤ (getW S sX).length ∧
      (getW S' sW).length ≤ (getW S sW).length ∧
      (getW S' sXW).length ≤ 6 * (getW S sX).length + 3 * (getW S sW).length + 1 ∧
      AgreeExceptW [sX, sW, sXW, sTmp1, sTmp2] S S' ∧
      Runs pBuildXW r S r' S' (60 * ((getW S sX).length + (getW S sW).length) + 30) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, hok, fun _ _ h => Bool.noConfusion h, ht1, ht2, le_rfl, le_rfl,
      by rw [hxw]; simp, agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    obtain ⟨r₁, S₁, hok₁, hsX₁, hspec₁, hlen₁, hfr₁, hr₁⟩ :=
      runs_encodeBitListRev sX sTmp1 (by decide) r S
    simp only [ht1, List.append_nil] at hspec₁
    rw [ht1, List.length_nil, Nat.add_zero] at hlen₁
    have hS₁t2 : getW S₁ sTmp2 = [] := (hfr₁.2 sTmp2 (by decide)).trans ht2
    obtain ⟨r₂, S₂, hok₂, hsT1₂, hsT2₂, hfr₂, hr₂⟩ :=
      runs_revMove sTmp1 sTmp2 (by decide) r₁ S₁
    rw [hS₁t2, List.append_nil] at hsT2₂
    have hlen₂ : (getW S₂ sTmp2).length = 3 * (getW S sX).length := by
      rw [hsT2₂, List.length_reverse, hlen₁]
    obtain ⟨r₃, S₃, hok₃, hsT2₃, hspec₃, hlen₃, hfr₃, hr₃⟩ :=
      runs_delimitRev sTmp2 sTmp1 (by decide) r₂ S₂
    simp only [hsT1₂, List.append_nil] at hspec₃
    rw [hsT1₂, List.length_nil, Nat.add_zero, hlen₂] at hlen₃
    have hS₃w : getW S₃ sW = getW S sW :=
      (hfr₃.2 sW (by decide)).trans ((hfr₂.2 sW (by decide)).trans (hfr₁.2 sW (by decide)))
    obtain ⟨r₄, S₄, hok₄, hsW₄, hspec₄, hlen₄, hfr₄, hr₄⟩ :=
      runs_encodeBitListRev sW sTmp1 (by decide) r₃ S₃
    rw [hS₃w, hlen₃] at hlen₄
    have hS₄xw : getW S₄ sXW = [] :=
      (hfr₄.2 sXW (by decide)).trans ((hfr₃.2 sXW (by decide)).trans
        ((hfr₂.2 sXW (by decide)).trans ((hfr₁.2 sXW (by decide)).trans hxw)))
    obtain ⟨r₅, S₅, hok₅, hsT1₅, hsXW₅, hfr₅, hr₅⟩ :=
      runs_revMove sTmp1 sXW (by decide) r₄ S₄
    rw [hS₄xw, List.append_nil] at hsXW₅
    have hX5 : getW S₅ sX = [] :=
      (hfr₅.2 sX (by decide)).trans ((hfr₄.2 sX (by decide)).trans
        ((hfr₃.2 sX (by decide)).trans ((hfr₂.2 sX (by decide)).trans hsX₁)))
    have hW5 : getW S₅ sW = [] := (hfr₅.2 sW (by decide)).trans hsW₄
    have hT25 : getW S₅ sTmp2 = [] :=
      (hfr₅.2 sTmp2 (by decide)).trans ((hfr₄.2 sTmp2 (by decide)).trans hsT2₃)
    refine ⟨r₅, S₅, hok₅.trans (hok₄.trans (hok₃.trans (hok₂.trans (hok₁.trans hok)))),
      ?_, hsT1₅, hT25, by rw [hX5]; simp, by rw [hW5]; simp, ?_, ?_, ?_⟩
    · intro x w _ hx hw
      have h1 := hspec₁ x hx
      have h2 : getW S₂ sTmp2 = ofBits (bitEncode x) := by
        rw [hsT2₂, h1, List.reverse_reverse]
      have h3 := hspec₃ (bitEncode x) h2
      have h4 := hspec₄ w (hS₃w.trans hw)
      rw [hsXW₅, h4, h3, bitEncode_prod, ofBits_append, List.reverse_append,
        List.reverse_reverse, List.reverse_reverse]
    · rw [hsXW₅, List.length_reverse, hlen₄]; omega
    · exact agreeExceptW_mono
        (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂
          (agreeExceptW_trans hfr₃ (agreeExceptW_trans hfr₄ hfr₅))))
        (by decide)
    · rw [hlen₁] at hr₂
      rw [hlen₂] at hr₃
      rw [hS₃w] at hr₄
      rw [hlen₄] at hr₅
      exact runs_mono (runs_whenOk_true hok
        (runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ hr₅))))) (by omega)

def pParseOuter : Prog :=
  .seq (undelimitFwd sInst sHR sTmp1)
    (.seq (undelimitFwd sInst sX sTmp1)
      (.seq (readUnaryTerm sInst sB)
        (.seq (readUnaryAll sInst sT)
          (.seq (undelimitFwd sZ sW sTmp1)
            (.seq (checkLenLe sW sB sTmp1)
              (.seq pBuildXW
                (.seq (clearW sInst)
                  (.seq (clearW sB)
                    (.seq (clearW sX) (clearW sW))))))))))

lemma runs_pParseOuter (r : Reg) (S : Stk) (N : ℕ)
    (hN : (getW S sInst).length + (getW S sZ).length ≤ N)
    (hEmpty : AllEmptyExcept [sInst, sZ] S) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (hr x : List Bool) (b t : ℕ) (z : List Bool),
        r.ok = true →
        getW S sInst = ofBits (delimit hr ++ delimit x ++ List.replicate b true ++ [false] ++ List.replicate t true) →
        getW S sZ = ofBits z →
        match undelimit z with
        | none => r'.ok = false
        | some (w, zrest) =>
          if w.length ≤ b then
            r'.ok = true ∧ getW S' sHR = ofBits hr ∧ getW S' sXW = ofBits (bitEncode (x, w)) ∧
            getW S' sT = List.replicate t .b1 ∧ getW S' sZ = ofBits zrest
          else r'.ok = false) ∧
      (getW S' sHR).length ≤ N ∧
      (getW S' sXW).length ≤ 9 * N + 1 ∧
      (getW S' sT).length ≤ N ∧
      (getW S' sZ).length ≤ N ∧
      AllEmptyExcept [sHR, sXW, sT, sZ] S' ∧
      Runs pParseOuter r S r' S' (150 * N + 150) := by
  obtain ⟨r₁, S₁, hok₁f, hspec₁, _, hsum₁, ht1₁, hfr₁, hr₁⟩ :=
    runs_undelimitFwd sInst sHR sTmp1 (by decide) (by decide) (by decide)
      r S (hEmpty.2 sHR (by decide)) (hEmpty.2 sTmp1 (by decide))
  have hS₁x : getW S₁ sX = [] := (hfr₁.2 sX (by decide)).trans (hEmpty.2 sX (by decide))
  obtain ⟨r₂, S₂, hok₂f, hspec₂, _, hsum₂, ht1₂, hfr₂, hr₂⟩ :=
    runs_undelimitFwd sInst sX sTmp1 (by decide) (by decide) (by decide)
      r₁ S₁ hS₁x ht1₁
  have hS₂b : getW S₂ sB = [] :=
    (hfr₂.2 sB (by decide)).trans ((hfr₁.2 sB (by decide)).trans (hEmpty.2 sB (by decide)))
  obtain ⟨r₃, S₃, hok₃f, hspec₃, hsum₃, hfr₃, hr₃⟩ :=
    runs_readUnaryTerm sInst sB (by decide) r₂ S₂
  rw [hS₂b, List.length_nil, Nat.zero_add] at hsum₃
  have hS₃t : getW S₃ sT = [] :=
    (hfr₃.2 sT (by decide)).trans ((hfr₂.2 sT (by decide)).trans
      ((hfr₁.2 sT (by decide)).trans (hEmpty.2 sT (by decide))))
  obtain ⟨r₄, S₄, hok₄f, hspec₄, hsum₄, hfr₄, hr₄⟩ :=
    runs_readUnaryAll sInst sT (by decide) r₃ S₃
  rw [hS₃t, List.length_nil, Nat.zero_add] at hsum₄
  have hS₄z : getW S₄ sZ = getW S sZ :=
    (hfr₄.2 sZ (by decide)).trans ((hfr₃.2 sZ (by decide)).trans
      ((hfr₂.2 sZ (by decide)).trans (hfr₁.2 sZ (by decide))))
  have hS₄w : getW S₄ sW = [] :=
    (hfr₄.2 sW (by decide)).trans ((hfr₃.2 sW (by decide)).trans
      ((hfr₂.2 sW (by decide)).trans ((hfr₁.2 sW (by decide)).trans (hEmpty.2 sW (by decide)))))
  have hS₄t1 : getW S₄ sTmp1 = [] :=
    (hfr₄.2 sTmp1 (by decide)).trans ((hfr₃.2 sTmp1 (by decide)).trans ht1₂)
  obtain ⟨r₅, S₅, hok₅f, hspec₅, _, hsum₅, ht1₅, hfr₅, hr₅⟩ :=
    runs_undelimitFwd sZ sW sTmp1 (by decide) (by decide) (by decide)
      r₄ S₄ hS₄w hS₄t1
  obtain ⟨r₆, S₆, hok₆, hsW₆, hlB₆, ht1₆, hfr₆, hr₆⟩ :=
    runs_checkLenLe sW sB sTmp1 (by decide) (by decide) (by decide) r₅ S₅ ht1₅
  have hS₆xw : getW S₆ sXW = [] :=
    (hfr₆.2 sXW (by decide)).trans ((hfr₅.2 sXW (by decide)).trans
      ((hfr₄.2 sXW (by decide)).trans ((hfr₃.2 sXW (by decide)).trans
        ((hfr₂.2 sXW (by decide)).trans ((hfr₁.2 sXW (by decide)).trans (hEmpty.2 sXW (by decide)))))))
  have hS₆t2 : getW S₆ sTmp2 = [] :=
    (hfr₆.2 sTmp2 (by decide)).trans ((hfr₅.2 sTmp2 (by decide)).trans
      ((hfr₄.2 sTmp2 (by decide)).trans ((hfr₃.2 sTmp2 (by decide)).trans
        ((hfr₂.2 sTmp2 (by decide)).trans ((hfr₁.2 sTmp2 (by decide)).trans (hEmpty.2 sTmp2 (by decide)))))))
  obtain ⟨r₇, S₇, hok₇, hspec₇, ht1₇, ht2₇, hlX₇, hlW₇, hlXW₇, hfr₇, hr₇⟩ :=
    runs_pBuildXW r₆ S₆ hS₆xw ht1₆ hS₆t2
  obtain ⟨r₈, S₈, hok₈, hsInst₈, hfr₈, hr₈⟩ := runs_clearW sInst r₇ S₇
  obtain ⟨r₉, S₉, hok₉, hsB₉, hfr₉, hr₉⟩ := runs_clearW sB r₈ S₈
  obtain ⟨r₁₀, S₁₀, hok₁₀, hsX₁₀, hfr₁₀, hr₁₀⟩ := runs_clearW sX r₉ S₉
  obtain ⟨r₁₁, S₁₁, hok₁₁, hsW₁₁, hfr₁₁, hr₁₁⟩ := runs_clearW sW r₁₀ S₁₀
  have hfrAll : AgreeExceptW [sInst, sZ, sHR, sX, sB, sT, sW, sXW, sTmp1, sTmp2] S S₁₁ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃
        (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ (agreeExceptW_trans hfr₆
          (agreeExceptW_trans hfr₇ (agreeExceptW_trans hfr₈ (agreeExceptW_trans hfr₉
            (agreeExceptW_trans hfr₁₀ hfr₁₁))))))))))
      (by decide)
  have hHR_eq : getW S₁₁ sHR = getW S₁ sHR := by
    rw [hfr₁₁.2 sHR (by decide), hfr₁₀.2 sHR (by decide), hfr₉.2 sHR (by decide),
      hfr₈.2 sHR (by decide), hfr₇.2 sHR (by decide), hfr₆.2 sHR (by decide),
      hfr₅.2 sHR (by decide), hfr₄.2 sHR (by decide), hfr₃.2 sHR (by decide),
      hfr₂.2 sHR (by decide)]
  have hXW_eq : getW S₁₁ sXW = getW S₇ sXW := by
    rw [hfr₁₁.2 sXW (by decide), hfr₁₀.2 sXW (by decide), hfr₉.2 sXW (by decide),
      hfr₈.2 sXW (by decide)]
  have hT_eq : getW S₁₁ sT = getW S₄ sT := by
    rw [hfr₁₁.2 sT (by decide), hfr₁₀.2 sT (by decide), hfr₉.2 sT (by decide),
      hfr₈.2 sT (by decide), hfr₇.2 sT (by decide), hfr₆.2 sT (by decide),
      hfr₅.2 sT (by decide)]
  have hZ_eq : getW S₁₁ sZ = getW S₅ sZ := by
    rw [hfr₁₁.2 sZ (by decide), hfr₁₀.2 sZ (by decide), hfr₉.2 sZ (by decide),
      hfr₈.2 sZ (by decide), hfr₇.2 sZ (by decide), hfr₆.2 sZ (by decide)]
  have hX6 : getW S₆ sX = getW S₂ sX := by
    rw [hfr₆.2 sX (by decide), hfr₅.2 sX (by decide), hfr₄.2 sX (by decide),
      hfr₃.2 sX (by decide)]
  have hB5 : getW S₅ sB = getW S₃ sB := by
    rw [hfr₅.2 sB (by decide), hfr₄.2 sB (by decide)]
  have hInst7 : getW S₇ sInst = getW S₄ sInst := by
    rw [hfr₇.2 sInst (by decide), hfr₆.2 sInst (by decide), hfr₅.2 sInst (by decide)]
  have hB8 : getW S₈ sB = getW S₆ sB := by
    rw [hfr₈.2 sB (by decide), hfr₇.2 sB (by decide)]
  have hX9 : getW S₉ sX = getW S₇ sX := by
    rw [hfr₉.2 sX (by decide), hfr₈.2 sX (by decide)]
  have hW10 : getW S₁₀ sW = getW S₇ sW := by
    rw [hfr₁₀.2 sW (by decide), hfr₉.2 sW (by decide), hfr₈.2 sW (by decide)]
  have hok_chain : r₁₁.ok = r₆.ok := hok₁₁.trans (hok₁₀.trans (hok₉.trans (hok₈.trans hok₇)))
  refine ⟨r₁₁, S₁₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf
    have h1 := (hok₁f hf).1
    have h2 := (hok₂f h1).1
    have h3 := (hok₃f h2).1
    have h4 := (hok₄f h3).1
    have h5 := (hok₅f h4).1
    rw [hok_chain, hok₆, h5]; rfl
  · intro hr x b t z hok hinst hz
    have hs1 := hspec₁ hok
    rw [hinst, List.append_assoc, List.append_assoc, List.append_assoc,
      undelimitSym_ofBits_delimit] at hs1
    rcases hs1 with ⟨h1ok, h1inst, h1hr, _⟩
    have hs2 := hspec₂ h1ok
    rw [h1inst, undelimitSym_ofBits_delimit] at hs2
    rcases hs2 with ⟨h2ok, h2inst, h2x, _⟩
    have h2inst' : getW S₂ sInst = ofBits (List.replicate b true ++ [false] ++ List.replicate t true) := by
      simpa [List.append_assoc] using h2inst
    obtain ⟨h3ok, h3inst, h3b⟩ := hspec₃ b (List.replicate t true) h2ok h2inst'
    rw [hS₂b, List.append_nil] at h3b
    obtain ⟨h4ok, _, h4t⟩ := hspec₄ t h3ok h3inst
    rw [hS₃t, List.append_nil] at h4t
    have hs5 := hspec₅ h4ok
    rw [hS₄z, hz, undelimitSym_ofBits] at hs5
    cases huz : undelimit z with
    | none =>
      rw [huz] at hs5
      rw [hok_chain, hok₆, hs5]; rfl
    | some wz =>
      rcases wz with ⟨w, zrest⟩
      rw [huz, Option.map_some] at hs5
      rcases hs5 with ⟨h5ok, h5z, h5w, _⟩
      have hlen_cmp : decide ((getW S₅ sW).length ≤ (getW S₅ sB).length) = decide (w.length ≤ b) := by
        rw [h5w, hB5, h3b]; simp
      have h6ok : r₆.ok = decide (w.length ≤ b) := by rw [hok₆, h5ok, hlen_cmp]; simp
      dsimp only
      by_cases hwb : w.length ≤ b
      · rw [if_pos hwb]
        have h6t : r₆.ok = true := by rw [h6ok]; exact decide_eq_true hwb
        have h7xw := hspec₇ x w h6t (hX6.trans h2x) (hsW₆.trans h5w)
        exact ⟨hok_chain.trans h6t, hHR_eq.trans h1hr, hXW_eq.trans h7xw,
          hT_eq.trans h4t, hZ_eq.trans h5z⟩
      · rw [if_neg hwb]
        rw [hok_chain, h6ok]; exact decide_eq_false hwb
  · rw [hHR_eq]; omega
  · rw [hXW_eq]; rw [hX6, hsW₆] at hlXW₇; rw [hS₄z] at hsum₅; omega
  · rw [hT_eq]; omega
  · rw [hZ_eq]; rw [hS₄z] at hsum₅; omega
  · refine ⟨hfrAll.1.trans hEmpty.1, fun k hk => ?_⟩
    by_cases h1 : k = sInst
    · subst h1; exact (hfr₁₁.2 sInst (by decide)).trans ((hfr₁₀.2 sInst (by decide)).trans
        ((hfr₉.2 sInst (by decide)).trans hsInst₈))
    · by_cases h2 : k = sB
      · subst h2; exact (hfr₁₁.2 sB (by decide)).trans ((hfr₁₀.2 sB (by decide)).trans hsB₉)
      · by_cases h3 : k = sX
        · subst h3; exact (hfr₁₁.2 sX (by decide)).trans hsX₁₀
        · by_cases h4 : k = sW
          · subst h4; exact hsW₁₁
          · by_cases h5 : k = sTmp1
            · subst h5
              exact (hfr₁₁.2 sTmp1 (by decide)).trans ((hfr₁₀.2 sTmp1 (by decide)).trans
                ((hfr₉.2 sTmp1 (by decide)).trans ((hfr₈.2 sTmp1 (by decide)).trans ht1₇)))
            · by_cases h6 : k = sTmp2
              · subst h6
                exact (hfr₁₁.2 sTmp2 (by decide)).trans ((hfr₁₀.2 sTmp2 (by decide)).trans
                  ((hfr₉.2 sTmp2 (by decide)).trans ((hfr₈.2 sTmp2 (by decide)).trans ht2₇)))
              · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
                have hnot : k ∉ [sInst, sZ, sHR, sX, sB, sT, sW, sXW, sTmp1, sTmp2] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨h1, hk.2.2.2, hk.1, h3, h2, hk.2.2.1, h4, hk.2.1, h5, h6⟩
                have hnot0 : k ∉ [sInst, sZ] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨h1, hk.2.2.2⟩
                exact (hfrAll.2 k hnot).trans (hEmpty.2 k hnot0)
  · rw [hS₄z] at hr₅ hsum₅
    rw [hX6, hsW₆] at hr₇
    rw [hX6] at hlX₇
    rw [hsW₆] at hlW₇
    rw [hInst7] at hr₈
    rw [hB8] at hr₉
    rw [hX9] at hr₁₀
    rw [hW10] at hr₁₁
    rw [hB5] at hlB₆
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄
      (runs_seq hr₅ (runs_seq hr₆ (runs_seq hr₇ (runs_seq hr₈ (runs_seq hr₉ (runs_seq hr₁₀ hr₁₁)))))))))
    exact runs_mono hrun (by omega)

/- ### Phase 2: Parse header `h` and rows, initialize `sCtrl, sStopCtrl, sCfg, sStop, sRows` -/

/-- Append `(encStack (xw.map (fun b => if b then z1 else z0))).reverse` onto `sCfgRev`. -/
def appendMappedXW : Prog :=
  whenOk
    (.seq (peekA sXW)
      (.seq
        (.while (fun r => r.a.isSome)
          (.seq (popA sXW)
            (.seq (pushW sTmp2 (fun r => r.a.getD .b0))
              (.seq
                (.ite (fun r => decide (r.a = some .b1))
                  (copyToRev sTmp1 sCfgRev sOp)
                  (copyToRev sSaved sCfgRev sOp))
                (.seq (pushW sCfgRev (fun _ => .sep))
                  (peekA sXW))))))
        (revMove sTmp2 sXW)))

lemma runs_appendMappedXW (r : Reg) (S : Stk)
    (ht2 : getW S sTmp2 = []) (hop : getW S sOp = []) :
    ∃ r' S',
      r'.ok = r.ok ∧
      (∀ (xw : List Bool) (z0 z1 : ℕ), r.ok = true →
        getW S sXW = ofBits xw →
        getW S sSaved = ofBits (bitEncode z0) →
        getW S sTmp1 = ofBits (bitEncode z1) →
        getW S' sCfgRev =
          (encStack (xw.map (fun b => if b then z1 else z0))).reverse ++ getW S sCfgRev) ∧
      getW S' sXW = getW S sXW ∧
      getW S' sSaved = getW S sSaved ∧
      getW S' sTmp1 = getW S sTmp1 ∧
      getW S' sTmp2 = [] ∧
      getW S' sOp = [] ∧
      (getW S' sCfgRev).length ≤
        (getW S sCfgRev).length + (getW S sXW).length * ((getW S sSaved).length + (getW S sTmp1).length + 1) ∧
      AgreeExceptW [sXW, sCfgRev, sSaved, sTmp1, sTmp2, sOp] S S' ∧
      Runs appendMappedXW r S r' S'
        ((9 * ((getW S sSaved).length + (getW S sTmp1).length) + 16) * (getW S sXW).length + 10) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, hok, fun _ _ _ h => Bool.noConfusion h, rfl, rfl, rfl, ht2, hop,
      by simp, agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.ok = true → r₀.a = xs.head? → getW S₀ sXW = xs → getW S₀ sOp = [] →
        ∃ r' S',
          r'.ok = true ∧
          (∀ (xw : List Bool) (z0 z1 : ℕ),
            xs = ofBits xw →
            getW S₀ sSaved = ofBits (bitEncode z0) →
            getW S₀ sTmp1 = ofBits (bitEncode z1) →
            getW S' sCfgRev =
              (encStack (xw.map (fun b => if b then z1 else z0))).reverse ++ getW S₀ sCfgRev) ∧
          getW S' sXW = [] ∧
          getW S' sTmp2 = xs.reverse ++ getW S₀ sTmp2 ∧
          getW S' sSaved = getW S₀ sSaved ∧
          getW S' sTmp1 = getW S₀ sTmp1 ∧
          getW S' sOp = [] ∧
          (getW S' sCfgRev).length ≤
            (getW S₀ sCfgRev).length + xs.length * ((getW S₀ sSaved).length + (getW S₀ sTmp1).length + 1) ∧
          AgreeExceptW [sXW, sCfgRev, sSaved, sTmp1, sTmp2, sOp] S₀ S' ∧
          Runs (.while (fun r => r.a.isSome)
              (.seq (popA sXW)
                (.seq (pushW sTmp2 (fun r => r.a.getD .b0))
                  (.seq
                    (.ite (fun r => decide (r.a = some .b1))
                      (copyToRev sTmp1 sCfgRev sOp)
                      (copyToRev sSaved sCfgRev sOp))
                    (.seq (pushW sCfgRev (fun _ => .sep))
                      (peekA sXW))))))
            r₀ S₀ r' S'
            ((9 * ((getW S₀ sSaved).length + (getW S₀ sTmp1).length) + 12) * xs.length + 1) := by
      intro xs
      induction xs with
      | nil =>
        intro r₀ S₀ hok₀ ha hXW hOp
        refine ⟨r₀, S₀, hok₀, ?_, hXW, by simp, rfl, rfl, hOp, by simp,
          agreeExceptW_refl _ _, runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro xw _ _ hxw _ _
        cases xw with
        | nil => simp [encStack]
        | cons _ _ => simp at hxw
      | cons x xs ih =>
        intro r₀ S₀ hok₀ ha hXW hOp
        set S₁ := setW S₀ sXW xs
        set S₂ := setW S₁ sTmp2 (x :: getW S₀ sTmp2)
        have hpop := runs_popA_cons sXW r₀ S₀ hXW
        have hpush := runs_pushW_eq sTmp2 (fun r => r.a.getD .b0) { r₀ with a := some x } S₁
          rfl (getW_setW_ne S₀ (by decide) xs)
        have hS₂op : getW S₂ sOp = [] := by
          rw [getW_setW_ne _ (by decide), getW_setW_ne _ (by decide), hOp]
        have hS₂saved : getW S₂ sSaved = getW S₀ sSaved := by
          rw [getW_setW_ne _ (by decide), getW_setW_ne _ (by decide)]
        have hS₂t1 : getW S₂ sTmp1 = getW S₀ sTmp1 := by
          rw [getW_setW_ne _ (by decide), getW_setW_ne _ (by decide)]
        have hS₂cfg : getW S₂ sCfgRev = getW S₀ sCfgRev := by
          rw [getW_setW_ne _ (by decide), getW_setW_ne _ (by decide)]
        have hS₂xw : getW S₂ sXW = xs := by
          rw [getW_setW_ne _ (by decide), getW_setW_self]
        have hS₂t2 : getW S₂ sTmp2 = x :: getW S₀ sTmp2 := getW_setW_self _ _ _
        have hbranch : ∃ r₃ S₃,
            r₃.ok = true ∧
            getW S₃ sCfgRev = (if x = .b1 then getW S₀ sTmp1 else getW S₀ sSaved).reverse ++ getW S₀ sCfgRev ∧
            getW S₃ sSaved = getW S₀ sSaved ∧
            getW S₃ sTmp1 = getW S₀ sTmp1 ∧
            getW S₃ sOp = [] ∧
            getW S₃ sXW = xs ∧
            getW S₃ sTmp2 = x :: getW S₀ sTmp2 ∧
            AgreeExceptW [sCfgRev, sSaved, sTmp1, sOp] S₂ S₃ ∧
            Runs (.ite (fun r => decide (r.a = some .b1))
                (copyToRev sTmp1 sCfgRev sOp)
                (copyToRev sSaved sCfgRev sOp))
              { r₀ with a := some x } S₂ r₃ S₃
              (9 * ((getW S₀ sSaved).length + (getW S₀ sTmp1).length) + 5) := by
          by_cases hx : x = .b1
          · subst hx
            obtain ⟨r₃, S₃, hok₃, ht1₃, hcfg₃, hop₃, hfr₃, hr₃⟩ :=
              runs_copyToRev sTmp1 sCfgRev sOp (by decide) (by decide) (by decide)
                { r₀ with a := some .b1 } S₂ hS₂op
            refine ⟨r₃, S₃, hok₃.trans hok₀, by simp [hcfg₃, hS₂t1, hS₂cfg],
              (hfr₃.2 sSaved (by decide)).trans hS₂saved, ht1₃.trans hS₂t1, hop₃,
              (hfr₃.2 sXW (by decide)).trans hS₂xw, (hfr₃.2 sTmp2 (by decide)).trans hS₂t2,
              agreeExceptW_mono hfr₃ (by decide), ?_⟩
            rw [hS₂t1] at hr₃
            exact runs_mono (runs_ite_true rfl hr₃) (by omega)
          · have hcond : decide (some x = some .b1) = false :=
              decide_eq_false (by intro h; exact hx (Option.some.inj h))
            obtain ⟨r₃, S₃, hok₃, hsav₃, hcfg₃, hop₃, hfr₃, hr₃⟩ :=
              runs_copyToRev sSaved sCfgRev sOp (by decide) (by decide) (by decide)
                { r₀ with a := some x } S₂ hS₂op
            refine ⟨r₃, S₃, hok₃.trans hok₀, by simp [hx, hcfg₃, hS₂saved, hS₂cfg],
              hsav₃.trans hS₂saved, (hfr₃.2 sTmp1 (by decide)).trans hS₂t1, hop₃,
              (hfr₃.2 sXW (by decide)).trans hS₂xw, (hfr₃.2 sTmp2 (by decide)).trans hS₂t2,
              agreeExceptW_mono hfr₃ (by decide), ?_⟩
            rw [hS₂saved] at hr₃
            exact runs_mono (runs_ite_false hcond hr₃) (by omega)
        obtain ⟨r₃, S₃, hok₃, hcfg₃, hsav₃, ht1₃, hop₃, hxw₃, ht2₃, hfr₃, hr₃⟩ := hbranch
        set S₄ := setW S₃ sCfgRev (.sep :: getW S₃ sCfgRev)
        have hpushSep := runs_pushW sCfgRev (fun _ => .sep) r₃ S₃
        have hxw₄ : getW S₄ sXW = xs := (getW_setW_ne S₃ (by decide) _).trans hxw₃
        have hpeek := runs_peekA_eq sXW r₃ S₄ hxw₄
        have hop₄ : getW S₄ sOp = [] := (getW_setW_ne S₃ (by decide) _).trans hop₃
        have hsav₄ : getW S₄ sSaved = getW S₀ sSaved := (getW_setW_ne S₃ (by decide) _).trans hsav₃
        have ht1₄ : getW S₄ sTmp1 = getW S₀ sTmp1 := (getW_setW_ne S₃ (by decide) _).trans ht1₃
        have ht2₄ : getW S₄ sTmp2 = x :: getW S₀ sTmp2 := (getW_setW_ne S₃ (by decide) _).trans ht2₃
        obtain ⟨r', S', hok', hspec', hxw', ht2', hsav', ht1', hop', hlen', hfr', hrest⟩ :=
          ih { r₃ with a := xs.head? } S₄ hok₃ rfl hxw₄ hop₄
        rw [hsav₄, ht1₄] at hlen' hrest
        refine ⟨r', S', hok', ?_, hxw', ?_, hsav'.trans hsav₄, ht1'.trans ht1₄, hop', ?_, ?_, ?_⟩
        · intro xw z0 z1 hxw hz0 hz1
          cases xw with
          | nil => simp at hxw
          | cons b bs =>
            rcases List.cons.inj hxw with ⟨rfl, rfl⟩
            have h1 := hspec' bs z0 z1 rfl (hsav₄.trans hz0) (ht1₄.trans hz1)
            rw [h1, getW_setW_self, hcfg₃]
            cases b <;> simp [bitToSym, encStack, encNat, hz0, hz1, List.reverse_append]
        · rw [ht2', ht2₄]; simp [List.reverse_cons]
        · have hS₄cfg : (getW S₄ sCfgRev).length ≤
              (getW S₀ sCfgRev).length + ((getW S₀ sSaved).length + (getW S₀ sTmp1).length + 1) := by
            rw [getW_setW_self, hcfg₃]
            split_ifs <;> simp <;> omega
          simp only [List.length_cons]
          nlinarith
        · exact agreeExceptW_mono
            (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans (agreeExceptW_trans
              (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _)) hfr₃)
              (agreeExceptW_setW _ _ _)) hfr')
            (by decide)
        · have hstep := runs_while_true (by simp [ha])
            (runs_seq hpop (runs_seq hpush (runs_seq hr₃ (runs_seq hpushSep hpeek)))) hrest
          refine runs_mono hstep ?_
          simp only [List.length_cons]
          nlinarith
    obtain ⟨r₁, S₁, hok₁, hspec₁, hxw₁, ht2₁, hsav₁, ht1₁, hop₁, hlen₁, hfr₁, hr₁⟩ :=
      hloop (getW S sXW) { r with a := (getW S sXW).head? } S hok rfl rfl hop
    rw [ht2, List.append_nil] at ht2₁
    obtain ⟨r₂, S₂, hok₂, ht2₂, hxw₂, hfr₂, hr₂⟩ := runs_revMove sTmp2 sXW (by decide) r₁ S₁
    have hcfg₂ : getW S₂ sCfgRev = getW S₁ sCfgRev := hfr₂.2 sCfgRev (by decide)
    have hsav₂ : getW S₂ sSaved = getW S sSaved := (hfr₂.2 sSaved (by decide)).trans hsav₁
    have ht1₂ : getW S₂ sTmp1 = getW S sTmp1 := (hfr₂.2 sTmp1 (by decide)).trans ht1₁
    have hop₂ : getW S₂ sOp = [] := (hfr₂.2 sOp (by decide)).trans hop₁
    have hlen_t2 : (getW S₁ sTmp2).length = (getW S sXW).length := by rw [ht2₁, List.length_reverse]
    rw [hlen_t2] at hr₂
    refine ⟨r₂, S₂, hok₂.trans hok₁, ?_, ?_, hsav₂, ht1₂, ht2₂, hop₂,
      by rw [hcfg₂]; exact hlen₁,
      agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by decide), ?_⟩
    · intro xw z0 z1 _ hxw hz0 hz1
      rw [hcfg₂]
      exact hspec₁ xw z0 z1 hxw hz0 hz1
    · rw [hxw₂, ht2₁, hxw₁, List.append_nil, List.reverse_reverse]
    · have hrun := runs_whenOk_true hok (runs_seq (runs_peekA sXW r S) (runs_seq hr₁ hr₂))
      refine runs_mono hrun ?_
      nlinarith

/-- Parse one stack spec from `sRow` and append its start/stop stacks to `sCfgRev`/`sStopRev`. -/
def pInitOneSpec : Prog :=
  whenOk
    (.seq (undelimitFwd sRow sOp sTmp2)
      (.seq (undelimitFwd sOp sTmp3 sTmp2)
        (.seq (undelimitFwd sOp sSaved sTmp2)
          (.seq (undelimitFwd sOp sTmp1 sTmp2)
            (.seq (decodeNatListRev sOp sStopRev)
              (.seq (clearW sOp)
                (.seq (whenOk (pushW sStopRev (fun _ => .endS)))
                  (.seq (whenOk (.seq (popA sTmp3)
                    (.ite (fun r => decide (r.a = some .b1))
                      appendMappedXW
                      .noop)))
                    (.seq (whenOk (pushW sCfgRev (fun _ => .endS)))
                      (.seq (clearW sSaved)
                        (.seq (clearW sTmp1) (clearW sTmp3))))))))))))

lemma runs_pInitOneSpec (r : Reg) (S : Stk)
    (hop : getW S sOp = []) (hsav : getW S sSaved = [])
    (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) (ht3 : getW S sTmp3 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (spec : Bool × ℕ × ℕ × List ℕ) (rest : List (Bool × ℕ × ℕ × List ℕ)) (xw : List Bool),
        r.ok = true →
        getW S sRow = ofBits (bitEncode (spec :: rest)) →
        getW S sXW = ofBits xw →
        r'.ok = true ∧
        getW S' sRow = ofBits (bitEncode rest) ∧
        getW S' sCfgRev =
          (encStack (if spec.1 then xw.map (fun (b : Bool) => if b then spec.2.2.1 else spec.2.1) else []) ++
            [Sym.endS]).reverse ++ getW S sCfgRev ∧
        getW S' sStopRev = (encStack spec.2.2.2 ++ [Sym.endS]).reverse ++ getW S sStopRev) ∧
      (r.ok = true → (getW S sRow).length > 0 → (getW S' sRow).length < (getW S sRow).length) ∧
      (getW S' sRow).length ≤ (getW S sRow).length ∧
      (getW S' sStopRev).length + (getW S' sRow).length ≤ (getW S sStopRev).length + (getW S sRow).length + 1 ∧
      (getW S' sCfgRev).length ≤
        (getW S sCfgRev).length + ((getW S sXW).length + 1) * ((getW S sRow).length + 1) ∧
      getW S' sXW = getW S sXW ∧
      getW S' sOp = [] ∧ getW S' sSaved = [] ∧
      getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧ getW S' sTmp3 = [] ∧
      AgreeExceptW [sRow, sOp, sSaved, sTmp1, sTmp2, sTmp3, sXW, sCfgRev, sStopRev] S S' ∧
      Runs pInitOneSpec r S r' S'
        (8 * (getW S sRow).length * (getW S sRow).length +
         (9 * (getW S sRow).length + 16) * (getW S sXW).length +
         100 * (getW S sRow).length + 120) := by
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ _ h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, le_rfl, by omega, by omega, rfl, hop, hsav, ht1, ht2, ht3,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    obtain ⟨r₁, S₁, _, hspec₁, hlt₁, hsum₁, ht2₁, hfr₁, hr₁⟩ :=
      runs_undelimitFwd sRow sOp sTmp2 (by decide) (by decide) (by decide) r S hop ht2
    have hS₁t3 : getW S₁ sTmp3 = [] := (hfr₁.2 sTmp3 (by decide)).trans ht3
    obtain ⟨r₂, S₂, _, hspec₂, _, hsum₂, ht2₂, hfr₂, hr₂⟩ :=
      runs_undelimitFwd sOp sTmp3 sTmp2 (by decide) (by decide) (by decide) r₁ S₁ hS₁t3 ht2₁
    have hS₂sav : getW S₂ sSaved = [] :=
      (hfr₂.2 sSaved (by decide)).trans ((hfr₁.2 sSaved (by decide)).trans hsav)
    obtain ⟨r₃, S₃, _, hspec₃, _, hsum₃, ht2₃, hfr₃, hr₃⟩ :=
      runs_undelimitFwd sOp sSaved sTmp2 (by decide) (by decide) (by decide) r₂ S₂ hS₂sav ht2₂
    have hS₃t1 : getW S₃ sTmp1 = [] :=
      (hfr₃.2 sTmp1 (by decide)).trans ((hfr₂.2 sTmp1 (by decide)).trans
        ((hfr₁.2 sTmp1 (by decide)).trans ht1))
    obtain ⟨r₄, S₄, _, hspec₄, _, hsum₄, ht2₄, hfr₄, hr₄⟩ :=
      runs_undelimitFwd sOp sTmp1 sTmp2 (by decide) (by decide) (by decide) r₃ S₃ hS₃t1 ht2₃
    obtain ⟨r₅, S₅, _, hspec₅, hlOp₅, hsum₅, hfr₅, hr₅⟩ :=
      runs_decodeNatListRev sOp sStopRev (by decide) r₄ S₄
    obtain ⟨r₆, S₆, hok₆, hOp₆, hfr₆, hr₆⟩ := runs_clearW sOp r₅ S₅
    -- Step 7: whenOk (pushW sStopRev endS)
    have h7 : ∃ r₇ S₇,
        r₇.ok = r₆.ok ∧
        (r₆.ok = true → getW S₇ sStopRev = .endS :: getW S₆ sStopRev) ∧
        (getW S₇ sStopRev).length ≤ (getW S₆ sStopRev).length + 1 ∧
        AgreeExceptW [sStopRev] S₆ S₇ ∧
        Runs (whenOk (pushW sStopRev (fun _ => .endS))) r₆ S₆ r₇ S₇ 2 := by
      cases h6 : r₆.ok with
      | false =>
        exact ⟨r₆, S₆, h6, fun h => Bool.noConfusion h, by omega, agreeExceptW_refl _ _,
          runs_mono (runs_whenOk_false h6) (by omega)⟩
      | true =>
        refine ⟨r₆, setW S₆ sStopRev (.endS :: getW S₆ sStopRev), h6,
          fun _ => getW_setW_self _ _ _, by simp [getW_setW_self],
          agreeExceptW_setW _ _ _, runs_whenOk_true h6 (runs_pushW _ _ _ _)⟩
    obtain ⟨r₇, S₇, hok₇, hstop₇, hlStop₇, hfr₇, hr₇⟩ := h7
    -- Step 8: whenOk (popA sTmp3; ite (a == some b1) appendMappedXW noop)
    have hS₇t2 : getW S₇ sTmp2 = [] :=
      (hfr₇.2 sTmp2 (by decide)).trans ((hfr₆.2 sTmp2 (by decide)).trans
        ((hfr₅.2 sTmp2 (by decide)).trans ht2₄))
    have hS₇op : getW S₇ sOp = [] := (hfr₇.2 sOp (by decide)).trans hOp₆
    have hS₇xw : getW S₇ sXW = getW S sXW := by
      rw [hfr₇.2 sXW (by decide), hfr₆.2 sXW (by decide), hfr₅.2 sXW (by decide),
        hfr₄.2 sXW (by decide), hfr₃.2 sXW (by decide), hfr₂.2 sXW (by decide),
        hfr₁.2 sXW (by decide)]
    have hS₇sav : getW S₇ sSaved = getW S₃ sSaved := by
      rw [hfr₇.2 sSaved (by decide), hfr₆.2 sSaved (by decide), hfr₅.2 sSaved (by decide),
        hfr₄.2 sSaved (by decide)]
    have hS₇t1 : getW S₇ sTmp1 = getW S₄ sTmp1 := by
      rw [hfr₇.2 sTmp1 (by decide), hfr₆.2 sTmp1 (by decide), hfr₅.2 sTmp1 (by decide)]
    have hS₇t3 : getW S₇ sTmp3 = getW S₂ sTmp3 := by
      rw [hfr₇.2 sTmp3 (by decide), hfr₆.2 sTmp3 (by decide), hfr₅.2 sTmp3 (by decide),
        hfr₄.2 sTmp3 (by decide), hfr₃.2 sTmp3 (by decide)]
    have hS₇cfg : getW S₇ sCfgRev = getW S sCfgRev := by
      rw [hfr₇.2 sCfgRev (by decide), hfr₆.2 sCfgRev (by decide), hfr₅.2 sCfgRev (by decide),
        hfr₄.2 sCfgRev (by decide), hfr₃.2 sCfgRev (by decide), hfr₂.2 sCfgRev (by decide),
        hfr₁.2 sCfgRev (by decide)]
    have h8 : ∃ r₈ S₈,
        r₈.ok = r₇.ok ∧
        (∀ (b : Bool) (xw : List Bool) (z0 z1 : ℕ), r₇.ok = true →
          getW S₇ sTmp3 = [bitToSym b] →
          getW S₇ sXW = ofBits xw →
          getW S₇ sSaved = ofBits (bitEncode z0) →
          getW S₇ sTmp1 = ofBits (bitEncode z1) →
          getW S₈ sCfgRev =
            (encStack (if b then xw.map (fun bit => if bit then z1 else z0) else [])).reverse ++
              getW S₇ sCfgRev) ∧
        getW S₈ sXW = getW S₇ sXW ∧
        getW S₈ sTmp2 = [] ∧
        getW S₈ sOp = [] ∧
        (getW S₈ sSaved).length ≤ (getW S₇ sSaved).length ∧
        (getW S₈ sTmp1).length ≤ (getW S₇ sTmp1).length ∧
        (getW S₈ sTmp3).length ≤ (getW S₇ sTmp3).length ∧
        (getW S₈ sCfgRev).length ≤
          (getW S₇ sCfgRev).length +
            (getW S₇ sXW).length * ((getW S₇ sSaved).length + (getW S₇ sTmp1).length + 1) ∧
        AgreeExceptW [sXW, sCfgRev, sSaved, sTmp1, sTmp2, sOp, sTmp3] S₇ S₈ ∧
        Runs (whenOk (.seq (popA sTmp3) (.ite (fun r => decide (r.a = some .b1)) appendMappedXW .noop)))
          r₇ S₇ r₈ S₈
          ((9 * ((getW S₇ sSaved).length + (getW S₇ sTmp1).length) + 16) * (getW S₇ sXW).length + 14) := by
      cases h7ok : r₇.ok with
      | false =>
        exact ⟨r₇, S₇, h7ok, fun _ _ _ _ h => Bool.noConfusion h, rfl, hS₇t2, hS₇op,
          le_rfl, le_rfl, le_rfl, by simp, agreeExceptW_refl _ _,
          runs_mono (runs_whenOk_false h7ok) (by omega)⟩
      | true =>
        set S₇a := setW S₇ sTmp3 (getW S₇ sTmp3).tail
        have hpop := runs_popA sTmp3 r₇ S₇
        have hS₇a_eq : ∀ k : Work, k ≠ sTmp3 → getW S₇a k = getW S₇ k :=
          fun k hk => getW_setW_ne S₇ hk _
        by_cases hcond : decide ((getW S₇ sTmp3).head? = some .b1) = true
        · obtain ⟨r₈, S₈, hok₈, hspec₈, hxw₈, hsav₈, ht1₈, ht2₈, hop₈, hcfg₈, hfr₈, hr₈⟩ :=
            runs_appendMappedXW { r₇ with a := (getW S₇ sTmp3).head? } S₇a
              ((hS₇a_eq sTmp2 (by decide)).trans hS₇t2)
              ((hS₇a_eq sOp (by decide)).trans hS₇op)
          rw [hS₇a_eq sXW (by decide), hS₇a_eq sSaved (by decide), hS₇a_eq sTmp1 (by decide),
            hS₇a_eq sCfgRev (by decide)] at hspec₈ hcfg₈
          rw [hS₇a_eq sXW (by decide)] at hxw₈
          rw [hS₇a_eq sSaved (by decide)] at hsav₈
          rw [hS₇a_eq sTmp1 (by decide)] at ht1₈
          rw [hS₇a_eq sXW (by decide), hS₇a_eq sSaved (by decide), hS₇a_eq sTmp1 (by decide)] at hr₈
          refine ⟨r₈, S₈, hok₈.trans h7ok, ?_, hxw₈, ht2₈, hop₈,
            by rw [hsav₈], by rw [ht1₈], ?_, hcfg₈, ?_, ?_⟩
          · intro b xw z0 z1 _ ht3b hxw hz0 hz1
            cases b with
            | false => simp [ht3b, bitToSym] at hcond
            | true => exact hspec₈ xw z0 z1 h7ok hxw hz0 hz1
          · rw [hfr₈.2 sTmp3 (by decide)]; simp [S₇a, getW_setW_self]
          · exact agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr₈) (by decide)
          · exact runs_mono (runs_whenOk_true h7ok (runs_seq hpop (runs_ite_true hcond hr₈)))
              (by omega)
        · have hcondf : decide ((getW S₇ sTmp3).head? = some .b1) = false :=
            Bool.eq_false_iff.mpr hcond
          refine ⟨{ r₇ with a := (getW S₇ sTmp3).head? }, S₇a, h7ok, ?_,
            hS₇a_eq sXW (by decide), (hS₇a_eq sTmp2 (by decide)).trans hS₇t2,
            (hS₇a_eq sOp (by decide)).trans hS₇op,
            by rw [hS₇a_eq sSaved (by decide)], by rw [hS₇a_eq sTmp1 (by decide)],
            by simp [S₇a, getW_setW_self], by rw [hS₇a_eq sCfgRev (by decide)]; omega,
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
          · intro b _ _ _ _ ht3b _ _ _
            cases b with
            | true => simp [ht3b, bitToSym] at hcondf
            | false => rw [hS₇a_eq sCfgRev (by decide)]; simp [encStack]
          · exact runs_mono (runs_whenOk_true h7ok (runs_seq hpop (runs_ite_false hcondf (runs_noop _ _))))
              (by omega)
    obtain ⟨r₈, S₈, hok₈, hspec₈, hxw₈, ht2₈, hop₈, hlsav₈, hlt1₈, hlt3₈, hlcfg₈, hfr₈, hr₈⟩ := h8
    -- Step 9: whenOk (pushW sCfgRev endS)
    have h9 : ∃ r₉ S₉,
        r₉.ok = r₈.ok ∧
        (r₈.ok = true → getW S₉ sCfgRev = .endS :: getW S₈ sCfgRev) ∧
        (getW S₉ sCfgRev).length ≤ (getW S₈ sCfgRev).length + 1 ∧
        AgreeExceptW [sCfgRev] S₈ S₉ ∧
        Runs (whenOk (pushW sCfgRev (fun _ => .endS))) r₈ S₈ r₉ S₉ 2 := by
      cases h8ok : r₈.ok with
      | false =>
        exact ⟨r₈, S₈, h8ok, fun h => Bool.noConfusion h, by omega, agreeExceptW_refl _ _,
          runs_mono (runs_whenOk_false h8ok) (by omega)⟩
      | true =>
        refine ⟨r₈, setW S₈ sCfgRev (.endS :: getW S₈ sCfgRev), h8ok,
          fun _ => getW_setW_self _ _ _, by simp [getW_setW_self],
          agreeExceptW_setW _ _ _, runs_whenOk_true h8ok (runs_pushW _ _ _ _)⟩
    obtain ⟨r₉, S₉, hok₉, hcfg₉, hlcfg₉, hfr₉, hr₉⟩ := h9
    obtain ⟨r₁₀, S₁₀, hok₁₀, hsav₁₀, hfr₁₀, hr₁₀⟩ := runs_clearW sSaved r₉ S₉
    obtain ⟨r₁₁, S₁₁, hok₁₁, ht1₁₁, hfr₁₁, hr₁₁⟩ := runs_clearW sTmp1 r₁₀ S₁₀
    obtain ⟨r₁₂, S₁₂, hok₁₂, ht3₁₂, hfr₁₂, hr₁₂⟩ := runs_clearW sTmp3 r₁₁ S₁₁
    have hfrAll : AgreeExceptW [sRow, sOp, sSaved, sTmp1, sTmp2, sTmp3, sXW, sCfgRev, sStopRev] S S₁₂ :=
      agreeExceptW_mono
        (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃
          (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ (agreeExceptW_trans hfr₆
            (agreeExceptW_trans hfr₇ (agreeExceptW_trans hfr₈ (agreeExceptW_trans hfr₉
              (agreeExceptW_trans hfr₁₀ (agreeExceptW_trans hfr₁₁ hfr₁₂)))))))))))
        (by decide)
    have hRow12 : getW S₁₂ sRow = getW S₁ sRow := by
      rw [hfr₁₂.2 sRow (by decide), hfr₁₁.2 sRow (by decide), hfr₁₀.2 sRow (by decide),
        hfr₉.2 sRow (by decide), hfr₈.2 sRow (by decide), hfr₇.2 sRow (by decide),
        hfr₆.2 sRow (by decide), hfr₅.2 sRow (by decide), hfr₄.2 sRow (by decide),
        hfr₃.2 sRow (by decide), hfr₂.2 sRow (by decide)]
    have hStop12 : getW S₁₂ sStopRev = getW S₇ sStopRev := by
      rw [hfr₁₂.2 sStopRev (by decide), hfr₁₁.2 sStopRev (by decide), hfr₁₀.2 sStopRev (by decide),
        hfr₉.2 sStopRev (by decide), hfr₈.2 sStopRev (by decide)]
    have hCfg12 : getW S₁₂ sCfgRev = getW S₉ sCfgRev := by
      rw [hfr₁₂.2 sCfgRev (by decide), hfr₁₁.2 sCfgRev (by decide), hfr₁₀.2 sCfgRev (by decide)]
    have hXW12 : getW S₁₂ sXW = getW S sXW := by
      rw [hfr₁₂.2 sXW (by decide), hfr₁₁.2 sXW (by decide), hfr₁₀.2 sXW (by decide),
        hfr₉.2 sXW (by decide), hxw₈, hS₇xw]
    have hOp12 : getW S₁₂ sOp = [] := by
      rw [hfr₁₂.2 sOp (by decide), hfr₁₁.2 sOp (by decide), hfr₁₀.2 sOp (by decide),
        hfr₉.2 sOp (by decide), hop₈]
    have hSav12 : getW S₁₂ sSaved = [] := by
      rw [hfr₁₂.2 sSaved (by decide), hfr₁₁.2 sSaved (by decide), hsav₁₀]
    have hT112 : getW S₁₂ sTmp1 = [] := by
      rw [hfr₁₂.2 sTmp1 (by decide), ht1₁₁]
    have hT212 : getW S₁₂ sTmp2 = [] := by
      rw [hfr₁₂.2 sTmp2 (by decide), hfr₁₁.2 sTmp2 (by decide), hfr₁₀.2 sTmp2 (by decide),
        hfr₉.2 sTmp2 (by decide), ht2₈]
    have hStop4 : getW S₄ sStopRev = getW S sStopRev := by
      rw [hfr₄.2 sStopRev (by decide), hfr₃.2 sStopRev (by decide),
        hfr₂.2 sStopRev (by decide), hfr₁.2 sStopRev (by decide)]
    have hStop6 : getW S₆ sStopRev = getW S₅ sStopRev := hfr₆.2 sStopRev (by decide)
    have hok_eq : r₁₂.ok = r₅.ok :=
      hok₁₂.trans (hok₁₁.trans (hok₁₀.trans (hok₉.trans (hok₈.trans (hok₇.trans hok₆)))))
    refine ⟨r₁₂, S₁₂, fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_, ?_, hXW12,
      hOp12, hSav12, hT112, hT212, ht3₁₂, hfrAll, ?_⟩
    · intro spec rest xw _ hrow hxw
      have hs1 := hspec₁ hok
      rw [hrow, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs1
      rcases hs1 with ⟨h1ok, h1row, h1op, _⟩
      have hs2 := hspec₂ h1ok
      rw [h1op, bitEncode_prod, bitEncode_bool, undelimitSym_ofBits_delimit] at hs2
      rcases hs2 with ⟨h2ok, h2op, h2t3, _⟩
      have hs3 := hspec₃ h2ok
      rw [h2op, bitEncode_prod, undelimitSym_ofBits_delimit] at hs3
      rcases hs3 with ⟨h3ok, h3op, h3sav, _⟩
      have hs4 := hspec₄ h3ok
      rw [h3op, bitEncode_prod, undelimitSym_ofBits_delimit] at hs4
      rcases hs4 with ⟨h4ok, h4op, h4t1, _⟩
      obtain ⟨h5ok, _, h5stop⟩ := hspec₅ spec.2.2.2 h4ok h4op
      have h6ok : r₆.ok = true := hok₆.trans h5ok
      have h7ok : r₇.ok = true := hok₇.trans h6ok
      have h8ok : r₈.ok = true := hok₈.trans h7ok
      have hcfg8_eq := hspec₈ spec.1 xw spec.2.1 spec.2.2.1 h7ok
        (hS₇t3.trans h2t3) (hS₇xw.trans hxw) (hS₇sav.trans h3sav) (hS₇t1.trans h4t1)
      refine ⟨hok_eq.trans h5ok, hRow12.trans h1row, ?_, ?_⟩
      · rw [hCfg12, hcfg₉ h8ok, hcfg8_eq, hS₇cfg]; simp [List.reverse_append]
      · rw [hStop12, hstop₇ h6ok, hStop6, h5stop, hStop4]; simp [List.reverse_append]
    · intro _ hpos; rw [hRow12]; exact hlt₁ hok hpos
    · rw [hRow12]; omega
    · rw [hStop12, hRow12]; rw [hStop6] at hlStop₇; rw [hStop4] at hsum₅; omega
    · rw [hCfg12]; rw [hS₇cfg, hS₇xw, hS₇sav, hS₇t1] at hlcfg₈
      have hsum_op : (getW S₃ sSaved).length + (getW S₄ sTmp1).length ≤ (getW S sRow).length := by omega
      nlinarith
    · have hSav9 : getW S₉ sSaved = getW S₈ sSaved := hfr₉.2 sSaved (by decide)
      have hT110 : getW S₁₀ sTmp1 = getW S₈ sTmp1 :=
        (hfr₁₀.2 sTmp1 (by decide)).trans (hfr₉.2 sTmp1 (by decide))
      have hT311 : getW S₁₁ sTmp3 = getW S₈ sTmp3 :=
        (hfr₁₁.2 sTmp3 (by decide)).trans ((hfr₁₀.2 sTmp3 (by decide)).trans (hfr₉.2 sTmp3 (by decide)))
      rw [hS₇xw, hS₇sav, hS₇t1] at hr₈
      rw [hS₇sav] at hlsav₈
      rw [hS₇t1] at hlt1₈
      rw [hS₇t3] at hlt3₈
      rw [hSav9] at hr₁₀
      rw [hT110] at hr₁₁
      rw [hT311] at hr₁₂
      have hrun := runs_whenOk_true hok
        (runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅
          (runs_seq hr₆ (runs_seq hr₇ (runs_seq hr₈ (runs_seq hr₉
            (runs_seq hr₁₀ (runs_seq hr₁₁ hr₁₂)))))))))))
      refine runs_mono hrun ?_
      have hle_op : (getW S₁ sOp).length ≤ (getW S sRow).length := by omega
      have hle_op2 : (getW S₂ sOp).length ≤ (getW S sRow).length := by omega
      have hle_op3 : (getW S₃ sOp).length ≤ (getW S sRow).length := by omega
      have hle_op4 : (getW S₄ sOp).length ≤ (getW S sRow).length := by omega
      have hle_op5 : (getW S₅ sOp).length ≤ (getW S sRow).length := by omega
      have hle_st : (getW S₃ sSaved).length + (getW S₄ sTmp1).length ≤ (getW S sRow).length := by omega
      have hle_t3 : (getW S₂ sTmp3).length ≤ (getW S sRow).length := by omega
      have hmul_xw : (9 * ((getW S₃ sSaved).length + (getW S₄ sTmp1).length) + 16) * (getW S sXW).length ≤
          (9 * (getW S sRow).length + 16) * (getW S sXW).length :=
        Nat.mul_le_mul_right _ (by omega)
      have hsq : 8 * (getW S₄ sOp).length * (getW S₄ sOp).length ≤
          8 * (getW S sRow).length * (getW S sRow).length :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hle_op4) hle_op4
      omega

/-- Process all stack specs in `sRow`. -/
def pInitSpecs : Prog :=
  whenOk
    (.seq (peekA sRow)
      (.while (fun r => r.ok && r.a.isSome)
        (.seq pInitOneSpec (peekA sRow))))

lemma runs_pInitSpecs (r : Reg) (S : Stk)
    (hop : getW S sOp = []) (hsav : getW S sSaved = [])
    (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) (ht3 : getW S sTmp3 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (specs : List (Bool × ℕ × ℕ × List ℕ)) (xw : List Bool),
        r.ok = true →
        getW S sRow = ofBits (bitEncode specs) →
        getW S sXW = ofBits xw →
        r'.ok = true ∧
        getW S' sRow = [] ∧
        getW S' sCfgRev =
          (encStacks (specs.map (fun spec =>
            if spec.1 then xw.map (fun (b : Bool) => if b then spec.2.2.1 else spec.2.1) else []))).reverse ++
            getW S sCfgRev ∧
        getW S' sStopRev = (encStacks (specs.map (fun spec => spec.2.2.2))).reverse ++ getW S sStopRev) ∧
      (getW S' sRow).length ≤ (getW S sRow).length ∧
      (getW S' sStopRev).length ≤ (getW S sStopRev).length + 2 * (getW S sRow).length ∧
      (getW S' sCfgRev).length ≤
        (getW S sCfgRev).length + (getW S sRow).length * ((getW S sXW).length + 1) * ((getW S sRow).length + 1) ∧
      getW S' sXW = getW S sXW ∧
      getW S' sOp = [] ∧ getW S' sSaved = [] ∧
      getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧ getW S' sTmp3 = [] ∧
      AgreeExceptW [sRow, sOp, sSaved, sTmp1, sTmp2, sTmp3, sXW, sCfgRev, sStopRev] S S' ∧
      Runs pInitSpecs r S r' S'
        ((getW S sRow).length *
          (8 * (getW S sRow).length * (getW S sRow).length +
           (9 * (getW S sRow).length + 16) * (getW S sXW).length +
           100 * (getW S sRow).length + 125) + 5) := by
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ h => Bool.noConfusion h,
      le_rfl, by omega, by omega, rfl, hop, hsav, ht1, ht2, ht3,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        xs.length ≤ n → r₀.a = xs.head? → getW S₀ sRow = xs →
        getW S₀ sOp = [] → getW S₀ sSaved = [] →
        getW S₀ sTmp1 = [] → getW S₀ sTmp2 = [] → getW S₀ sTmp3 = [] →
        ∃ r' S',
          (∀ (specs : List (Bool × ℕ × ℕ × List ℕ)) (xw : List Bool),
            r₀.ok = true →
            xs = ofBits (bitEncode specs) →
            getW S₀ sXW = ofBits xw →
            r'.ok = true ∧
            getW S' sRow = [] ∧
            getW S' sCfgRev =
              (encStacks (specs.map (fun spec =>
                if spec.1 then xw.map (fun (b : Bool) => if b then spec.2.2.1 else spec.2.1) else []))).reverse ++
                getW S₀ sCfgRev ∧
            getW S' sStopRev =
              (encStacks (specs.map (fun spec => spec.2.2.2))).reverse ++ getW S₀ sStopRev) ∧
          (getW S' sRow).length ≤ xs.length ∧
          (getW S' sStopRev).length ≤ (getW S₀ sStopRev).length + 2 * xs.length ∧
          (getW S' sCfgRev).length ≤
            (getW S₀ sCfgRev).length + xs.length * ((getW S₀ sXW).length + 1) * (xs.length + 1) ∧
          getW S' sXW = getW S₀ sXW ∧
          getW S' sOp = [] ∧ getW S' sSaved = [] ∧
          getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧ getW S' sTmp3 = [] ∧
          AgreeExceptW [sRow, sOp, sSaved, sTmp1, sTmp2, sTmp3, sXW, sCfgRev, sStopRev] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome) (.seq pInitOneSpec (peekA sRow)))
            r₀ S₀ r' S'
            (xs.length *
              (8 * xs.length * xs.length +
               (9 * xs.length + 16) * (getW S₀ sXW).length +
               100 * xs.length + 125) + 1) := by
      intro n
      induction n with
      | zero =>
        intro xs r₀ S₀ hlen ha hRow hOp hSav hT1 hT2 hT3
        have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨r₀, S₀, ?_, by simp [hRow], by simp, by simp, rfl, hOp, hSav, hT1, hT2, hT3,
          agreeExceptW_refl _ _, runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro specs xw hok₀ hsp _
        cases specs with
        | nil => exact ⟨hok₀, hRow, by simp [encStacks], by simp [encStacks]⟩
        | cons sp sps =>
          have : (ofBits (bitEncode (sp :: sps))).length = 0 := by rw [← hsp]; rfl
          simp [bitEncode_list_cons, length_delimit] at this
      | succ n ih =>
        intro xs r₀ S₀ hlen ha hRow hOp hSav hT1 hT2 hT3
        cases xs with
        | nil => exact ih [] r₀ S₀ (Nat.zero_le _) ha hRow hOp hSav hT1 hT2 hT3
        | cons x rest =>
          cases hok₀ : r₀.ok with
          | false =>
            exact ⟨r₀, S₀, fun _ _ h => Bool.noConfusion h, by simp [hRow], by omega, by omega,
              rfl, hOp, hSav, hT1, hT2, hT3, agreeExceptW_refl _ _,
              runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
          | true =>
            obtain ⟨r₁, S₁, _, hspec₁, hlt₁, hleRow₁, hsumStop₁, hlCfg₁, hxw₁,
              hop₁, hsav₁, ht1₁, ht2₁, ht3₁, hfr₁, hr₁⟩ :=
              runs_pInitOneSpec r₀ S₀ hOp hSav hT1 hT2 hT3
            rw [hRow] at hlt₁ hleRow₁ hsumStop₁ hlCfg₁ hr₁
            have hlt' : (getW S₁ sRow).length < (x :: rest).length := hlt₁ hok₀ (by simp)
            have hpeek := runs_peekA sRow r₁ S₁
            obtain ⟨r', S', hspec', hleRow', hlStop', hlCfg', hxw',
              hop', hsav', ht1', ht2', ht3', hfr', hrest⟩ :=
              ih (getW S₁ sRow) { r₁ with a := (getW S₁ sRow).head? } S₁
                (by omega) rfl rfl hop₁ hsav₁ ht1₁ ht2₁ ht3₁
            rw [hxw₁] at hlCfg' hrest
            refine ⟨r', S', ?_, by omega, ?_, ?_, hxw'.trans hxw₁, hop', hsav', ht1', ht2', ht3',
              agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr') (by decide), ?_⟩
            · intro specs xw _ hsp hxw
              cases specs with
              | nil => simp at hsp
              | cons sp sps =>
                obtain ⟨h1ok, h1row, h1cfg, h1stop⟩ := hspec₁ sp sps xw hok₀ (hRow.trans hsp) hxw
                obtain ⟨h2ok, h2row, h2cfg, h2stop⟩ := hspec' sps xw h1ok h1row (hxw₁.trans hxw)
                refine ⟨h2ok, h2row, ?_, ?_⟩
                · rw [h2cfg, h1cfg]; simp [encStacks, List.reverse_append]
                · rw [h2stop, h1stop]; simp [encStacks, List.reverse_append]
            · omega
            · have hL1 : (getW S₁ sRow).length + 1 ≤ (x :: rest).length := by omega
              have hmono1 : (getW S₁ sRow).length * ((getW S₀ sXW).length + 1) * ((getW S₁ sRow).length + 1) ≤
                  (getW S₁ sRow).length * ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) := by
                exact Nat.mul_le_mul_left _ (by omega)
              have hmono2 : ((getW S₁ sRow).length + 1) * ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) ≤
                  (x :: rest).length * ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL1)
              have hdist :
                  ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) +
                  (getW S₁ sRow).length * ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) =
                  ((getW S₁ sRow).length + 1) * ((getW S₀ sXW).length + 1) * ((x :: rest).length + 1) := by
                ring
              omega
            · have hstep := runs_while_true (by simp [hok₀, ha]) (runs_seq hr₁ hpeek) hrest
              refine runs_mono hstep ?_
              have hL1 : (getW S₁ sRow).length + 1 ≤ (x :: rest).length := by omega
              set A := (x :: rest).length
              set B := (getW S₁ sRow).length
              set W := (getW S₀ sXW).length
              have hinner :
                  8 * B * B + (9 * B + 16) * W + 100 * B + 125 ≤
                  8 * A * A + (9 * A + 16) * W + 100 * A + 125 := by
                have h1 : 8 * B * B ≤ 8 * A * A :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
                have h2 : (9 * B + 16) * W ≤ (9 * A + 16) * W := Nat.mul_le_mul_right W (by omega)
                omega
              have hmul : B * (8 * B * B + (9 * B + 16) * W + 100 * B + 125) ≤
                  B * (8 * A * A + (9 * A + 16) * W + 100 * A + 125) :=
                Nat.mul_le_mul_left B hinner
              have hmul2 : (B + 1) * (8 * A * A + (9 * A + 16) * W + 100 * A + 125) ≤
                  A * (8 * A * A + (9 * A + 16) * W + 100 * A + 125) :=
                Nat.mul_le_mul_right _ hL1
              have hdist :
                  (8 * A * A + (9 * A + 16) * W + 100 * A + 125) +
                  B * (8 * A * A + (9 * A + 16) * W + 100 * A + 125) =
                  (B + 1) * (8 * A * A + (9 * A + 16) * W + 100 * A + 125) := by ring
              omega
    obtain ⟨r', S', hspec', hleRow', hlStop', hlCfg', hxw',
      hop', hsav', ht1', ht2', ht3', hfr', hr'⟩ :=
      hloop (getW S sRow).length (getW S sRow) { r with a := (getW S sRow).head? } S
        le_rfl rfl rfl hop hsav ht1 ht2 ht3
    exact ⟨r', S', fun h => Bool.noConfusion h, fun specs xw _ hsp hxw => hspec' specs xw hok hsp hxw,
      hleRow', hlStop', hlCfg', hxw', hop', hsav', ht1', ht2', ht3', hfr',
      runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA sRow r S) hr')) (by omega)⟩

/-- Phase 2: parse `sHR = bitEncode (h, rows)` and initialize `sRows, sCtrl, sStopCtrl, sCfg, sStop`. -/
def pInitHeader : Prog :=
  .seq (undelimitFwd sHR sTmp1 sTmp2)
    (.seq (revMove sHR sTmp2)
      (.seq (revMove sTmp2 sRows)
        (.seq (undelimitFwd sTmp1 sCtrl sTmp2)
          (.seq (undelimitFwd sTmp1 sStopCtrl sTmp2)
            (.seq (revMove sTmp1 sTmp2)
              (.seq (revMove sTmp2 sRow)
                (.seq pInitSpecs
                  (.seq (revMove sCfgRev sCfg)
                    (.seq (revMove sStopRev sStop)
                      (.seq (clearW sXW) (clearW sRow)))))))))))

lemma runs_pInitHeader (r : Reg) (S : Stk) (N : ℕ)
    (hHR : (getW S sHR).length ≤ N)
    (hXW : (getW S sXW).length ≤ 9 * N + 1)
    (hEmpty : AllEmptyExcept [sHR, sXW, sT, sZ] S) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ))
         (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
         (xw : List Bool),
        r.ok = true →
        getW S sHR = ofBits (bitEncode (h, rows)) →
        getW S sXW = ofBits xw →
        r'.ok = true ∧
        getW S' sRows = ofBits (bitEncode rows) ∧
        getW S' sCtrl = ofBits (bitEncode h.1) ∧
        getW S' sStopCtrl = ofBits (bitEncode h.2.1) ∧
        getW S' sCfg = encStacks (h.2.2.map (fun spec =>
          if spec.1 then xw.map (fun (b : Bool) => if b then spec.2.2.1 else spec.2.1) else [])) ∧
        getW S' sStop = encStacks (h.2.2.map (fun spec => spec.2.2.2)) ∧
        getW S' sT = getW S sT ∧
        getW S' sZ = getW S sZ) ∧
      (getW S' sRows).length ≤ N ∧
      (getW S' sCtrl).length ≤ N ∧
      (getW S' sStopCtrl).length ≤ N ∧
      (getW S' sCfg).length ≤ 10 * (N + 1) * (N + 1) * (N + 1) ∧
      (getW S' sStop).length ≤ 2 * N ∧
      getW S' sT = getW S sT ∧
      getW S' sZ = getW S sZ ∧
      AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S' ∧
      Runs pInitHeader r S r' S' (700 * (N + 1) * (N + 1) * (N + 1) + 200) := by
  obtain ⟨r₁, S₁, hok₁f, hspec₁, _, hsum₁, ht2₁, hfr₁, hr₁⟩ :=
    runs_undelimitFwd sHR sTmp1 sTmp2 (by decide) (by decide) (by decide)
      r S (hEmpty.2 sTmp1 (by decide)) (hEmpty.2 sTmp2 (by decide))
  obtain ⟨r₂, S₂, hok₂, hHR₂, ht2₂, hfr₂, hr₂⟩ := runs_revMove sHR sTmp2 (by decide) r₁ S₁
  rw [ht2₁, List.append_nil] at ht2₂
  have hS₂rows : getW S₂ sRows = [] :=
    (hfr₂.2 sRows (by decide)).trans ((hfr₁.2 sRows (by decide)).trans (hEmpty.2 sRows (by decide)))
  obtain ⟨r₃, S₃, hok₃, ht2₃, hRows₃, hfr₃, hr₃⟩ := runs_revMove sTmp2 sRows (by decide) r₂ S₂
  rw [hS₂rows, List.append_nil, ht2₂, List.reverse_reverse] at hRows₃
  have hS₃t1 : getW S₃ sTmp1 = getW S₁ sTmp1 :=
    (hfr₃.2 sTmp1 (by decide)).trans (hfr₂.2 sTmp1 (by decide))
  have hS₃ctrl : getW S₃ sCtrl = [] :=
    (hfr₃.2 sCtrl (by decide)).trans ((hfr₂.2 sCtrl (by decide)).trans
      ((hfr₁.2 sCtrl (by decide)).trans (hEmpty.2 sCtrl (by decide))))
  obtain ⟨r₄, S₄, hok₄f, hspec₄, _, hsum₄, ht2₄, hfr₄, hr₄⟩ :=
    runs_undelimitFwd sTmp1 sCtrl sTmp2 (by decide) (by decide) (by decide) r₃ S₃ hS₃ctrl ht2₃
  have hS₄sc : getW S₄ sStopCtrl = [] :=
    (hfr₄.2 sStopCtrl (by decide)).trans ((hfr₃.2 sStopCtrl (by decide)).trans
      ((hfr₂.2 sStopCtrl (by decide)).trans ((hfr₁.2 sStopCtrl (by decide)).trans
        (hEmpty.2 sStopCtrl (by decide)))))
  obtain ⟨r₅, S₅, hok₅f, hspec₅, _, hsum₅, ht2₅, hfr₅, hr₅⟩ :=
    runs_undelimitFwd sTmp1 sStopCtrl sTmp2 (by decide) (by decide) (by decide) r₄ S₄ hS₄sc ht2₄
  obtain ⟨r₆, S₆, hok₆, ht1₆, ht2₆, hfr₆, hr₆⟩ := runs_revMove sTmp1 sTmp2 (by decide) r₅ S₅
  rw [ht2₅, List.append_nil] at ht2₆
  have hS₆row : getW S₆ sRow = [] :=
    (hfr₆.2 sRow (by decide)).trans ((hfr₅.2 sRow (by decide)).trans
      ((hfr₄.2 sRow (by decide)).trans ((hfr₃.2 sRow (by decide)).trans
        ((hfr₂.2 sRow (by decide)).trans ((hfr₁.2 sRow (by decide)).trans (hEmpty.2 sRow (by decide)))))))
  obtain ⟨r₇, S₇, hok₇, ht2₇, hRow₇, hfr₇, hr₇⟩ := runs_revMove sTmp2 sRow (by decide) r₆ S₆
  rw [hS₆row, List.append_nil, ht2₆, List.reverse_reverse] at hRow₇
  have hfr17 : AgreeExceptW [sHR, sRows, sCtrl, sStopCtrl, sRow, sTmp1, sTmp2] S S₇ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃
        (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ (agreeExceptW_trans hfr₆ hfr₇))))))
      (by decide)
  have hS₇t1 : getW S₇ sTmp1 = [] := (hfr₇.2 sTmp1 (by decide)).trans ht1₆
  obtain ⟨r₈, S₈, hok₈f, hspec₈, hlRow₈, hlStop₈, hlCfg₈, hxw₈,
    hop₈, hsav₈, ht1₈, ht2₈, ht3₈, hfr₈, hr₈⟩ :=
    runs_pInitSpecs r₇ S₇
      ((hfr17.2 sOp (by decide)).trans (hEmpty.2 sOp (by decide)))
      ((hfr17.2 sSaved (by decide)).trans (hEmpty.2 sSaved (by decide)))
      hS₇t1 ht2₇
      ((hfr17.2 sTmp3 (by decide)).trans (hEmpty.2 sTmp3 (by decide)))
  obtain ⟨r₉, S₉, hok₉, hCfgRev₉, hCfg₉, hfr₉, hr₉⟩ := runs_revMove sCfgRev sCfg (by decide) r₈ S₈
  obtain ⟨r₁₀, S₁₀, hok₁₀, hStopRev₁₀, hStop₁₀, hfr₁₀, hr₁₀⟩ :=
    runs_revMove sStopRev sStop (by decide) r₉ S₉
  obtain ⟨r₁₁, S₁₁, hok₁₁, hXW₁₁, hfr₁₁, hr₁₁⟩ := runs_clearW sXW r₁₀ S₁₀
  obtain ⟨r₁₂, S₁₂, hok₁₂, hRow₁₂, hfr₁₂, hr₁₂⟩ := runs_clearW sRow r₁₁ S₁₁
  have hfrAll : AgreeExceptW
      [sHR, sRows, sCtrl, sStopCtrl, sRow, sOp, sSaved, sTmp1, sTmp2, sTmp3,
       sXW, sCfgRev, sCfg, sStopRev, sStop] S S₁₂ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr17 (agreeExceptW_trans hfr₈ (agreeExceptW_trans hfr₉
        (agreeExceptW_trans hfr₁₀ (agreeExceptW_trans hfr₁₁ hfr₁₂)))))
      (by decide)
  have hRows12 : getW S₁₂ sRows = getW S₁ sHR := by
    rw [hfr₁₂.2 sRows (by decide), hfr₁₁.2 sRows (by decide), hfr₁₀.2 sRows (by decide),
      hfr₉.2 sRows (by decide), hfr₈.2 sRows (by decide), hfr₇.2 sRows (by decide),
      hfr₆.2 sRows (by decide), hfr₅.2 sRows (by decide), hfr₄.2 sRows (by decide), hRows₃]
  have hCtrl12 : getW S₁₂ sCtrl = getW S₄ sCtrl := by
    rw [hfr₁₂.2 sCtrl (by decide), hfr₁₁.2 sCtrl (by decide), hfr₁₀.2 sCtrl (by decide),
      hfr₉.2 sCtrl (by decide), hfr₈.2 sCtrl (by decide), hfr₇.2 sCtrl (by decide),
      hfr₆.2 sCtrl (by decide), hfr₅.2 sCtrl (by decide)]
  have hSC12 : getW S₁₂ sStopCtrl = getW S₅ sStopCtrl := by
    rw [hfr₁₂.2 sStopCtrl (by decide), hfr₁₁.2 sStopCtrl (by decide), hfr₁₀.2 sStopCtrl (by decide),
      hfr₉.2 sStopCtrl (by decide), hfr₈.2 sStopCtrl (by decide), hfr₇.2 sStopCtrl (by decide),
      hfr₆.2 sStopCtrl (by decide)]
  have hCfg12 : getW S₁₂ sCfg = (getW S₈ sCfgRev).reverse := by
    rw [hfr₁₂.2 sCfg (by decide), hfr₁₁.2 sCfg (by decide), hfr₁₀.2 sCfg (by decide), hCfg₉]
    have h8cfg : getW S₈ sCfg = [] :=
      (hfr₈.2 sCfg (by decide)).trans ((hfr17.2 sCfg (by decide)).trans (hEmpty.2 sCfg (by decide)))
    rw [h8cfg, List.append_nil]
  have hStop12 : getW S₁₂ sStop = (getW S₈ sStopRev).reverse := by
    rw [hfr₁₂.2 sStop (by decide), hfr₁₁.2 sStop (by decide), hStop₁₀]
    have h9sr : getW S₉ sStopRev = getW S₈ sStopRev := hfr₉.2 sStopRev (by decide)
    have h9st : getW S₉ sStop = [] :=
      (hfr₉.2 sStop (by decide)).trans ((hfr₈.2 sStop (by decide)).trans
        ((hfr17.2 sStop (by decide)).trans (hEmpty.2 sStop (by decide))))
    rw [h9sr, h9st, List.append_nil]
  have hT12 : getW S₁₂ sT = getW S sT := hfrAll.2 sT (by decide)
  have hZ12 : getW S₁₂ sZ = getW S sZ := hfrAll.2 sZ (by decide)
  have hS₇xw : getW S₇ sXW = getW S sXW := hfr17.2 sXW (by decide)
  have hS₇cfgR : getW S₇ sCfgRev = [] := (hfr17.2 sCfgRev (by decide)).trans (hEmpty.2 sCfgRev (by decide))
  have hS₇stopR : getW S₇ sStopRev = [] := (hfr17.2 sStopRev (by decide)).trans (hEmpty.2 sStopRev (by decide))
  have hok_tail : r₁₂.ok = r₈.ok := hok₁₂.trans (hok₁₁.trans (hok₁₀.trans hok₉))
  have hRow7_le : (getW S₇ sRow).length ≤ N := by rw [hRow₇]; rw [hS₃t1] at hsum₄; omega
  have hCfg8_le : (getW S₈ sCfgRev).length ≤ 10 * (N + 1) * (N + 1) * (N + 1) := by
    rw [hS₇cfgR, hS₇xw] at hlCfg₈
    simp only [List.length_nil, Nat.zero_add] at hlCfg₈
    have h1 : (getW S₇ sRow).length * ((getW S sXW).length + 1) * ((getW S₇ sRow).length + 1) ≤
        N * (9 * N + 2) * (N + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hRow7_le (by omega)) (by omega)
    nlinarith
  have hStop8_le : (getW S₈ sStopRev).length ≤ 2 * N := by
    rw [hS₇stopR] at hlStop₈; simp only [List.length_nil, Nat.zero_add] at hlStop₈; omega
  refine ⟨r₁₂, S₁₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT12, hZ12, ?_, ?_⟩
  · intro hf
    have h1 := (hok₁f hf).1
    have h3 : r₃.ok = false := hok₃.trans (hok₂.trans h1)
    have h4 := (hok₄f h3).1
    have h5 := (hok₅f h4).1
    have h7 : r₇.ok = false := hok₇.trans (hok₆.trans h5)
    have h8 := (hok₈f h7).1
    exact hok_tail.trans h8
  · intro h rows xw hok hhr hxw
    have hs1 := hspec₁ hok
    rw [hhr, bitEncode_prod, undelimitSym_ofBits_delimit] at hs1
    rcases hs1 with ⟨h1ok, h1hr, h1t1, _⟩
    have h3ok : r₃.ok = true := hok₃.trans (hok₂.trans h1ok)
    have hs4 := hspec₄ h3ok
    rw [hS₃t1, h1t1, bitEncode_prod, undelimitSym_ofBits_delimit] at hs4
    rcases hs4 with ⟨h4ok, h4t1, h4ctrl, _⟩
    have hs5 := hspec₅ h4ok
    rw [h4t1, bitEncode_prod, undelimitSym_ofBits_delimit] at hs5
    rcases hs5 with ⟨h5ok, h5t1, h5sc, _⟩
    have h7ok : r₇.ok = true := hok₇.trans (hok₆.trans h5ok)
    obtain ⟨h8ok, _, h8cfg, h8stop⟩ := hspec₈ h.2.2 xw h7ok (hRow₇.trans h5t1) (hS₇xw.trans hxw)
    rw [hS₇cfgR, List.append_nil] at h8cfg
    rw [hS₇stopR, List.append_nil] at h8stop
    refine ⟨hok_tail.trans h8ok, hRows12.trans h1hr, hCtrl12.trans h4ctrl, hSC12.trans h5sc,
      ?_, ?_, hT12, hZ12⟩
    · rw [hCfg12, h8cfg, List.reverse_reverse]
    · rw [hStop12, h8stop, List.reverse_reverse]
  · rw [hRows12]; omega
  · rw [hCtrl12]; rw [hS₃t1] at hsum₄; omega
  · rw [hSC12]; rw [hS₃t1] at hsum₄; omega
  · rw [hCfg12, List.length_reverse]; exact hCfg8_le
  · rw [hStop12, List.length_reverse]; exact hStop8_le
  · refine ⟨hfrAll.1.trans hEmpty.1, fun k hk => ?_⟩
    by_cases h1 : k = sHR
    · subst h1
      exact (hfr₁₂.2 sHR (by decide)).trans ((hfr₁₁.2 sHR (by decide)).trans
        ((hfr₁₀.2 sHR (by decide)).trans ((hfr₉.2 sHR (by decide)).trans
          ((hfr₈.2 sHR (by decide)).trans ((hfr₇.2 sHR (by decide)).trans
            ((hfr₆.2 sHR (by decide)).trans ((hfr₅.2 sHR (by decide)).trans
              ((hfr₄.2 sHR (by decide)).trans ((hfr₃.2 sHR (by decide)).trans hHR₂)))))))))
    · by_cases h2 : k = sRow
      · subst h2; exact hRow₁₂
      · by_cases h3 : k = sXW
        · subst h3; exact (hfr₁₂.2 sXW (by decide)).trans hXW₁₁
        · by_cases h4 : k = sCfgRev
          · subst h4
            exact (hfr₁₂.2 sCfgRev (by decide)).trans ((hfr₁₁.2 sCfgRev (by decide)).trans
              ((hfr₁₀.2 sCfgRev (by decide)).trans hCfgRev₉))
          · by_cases h5 : k = sStopRev
            · subst h5
              exact (hfr₁₂.2 sStopRev (by decide)).trans ((hfr₁₁.2 sStopRev (by decide)).trans hStopRev₁₀)
            · by_cases h6 : k = sOp
              · subst h6
                exact (hfr₁₂.2 sOp (by decide)).trans ((hfr₁₁.2 sOp (by decide)).trans
                  ((hfr₁₀.2 sOp (by decide)).trans ((hfr₉.2 sOp (by decide)).trans hop₈)))
              · by_cases h7 : k = sSaved
                · subst h7
                  exact (hfr₁₂.2 sSaved (by decide)).trans ((hfr₁₁.2 sSaved (by decide)).trans
                    ((hfr₁₀.2 sSaved (by decide)).trans ((hfr₉.2 sSaved (by decide)).trans hsav₈)))
                · by_cases h8 : k = sTmp1
                  · subst h8
                    exact (hfr₁₂.2 sTmp1 (by decide)).trans ((hfr₁₁.2 sTmp1 (by decide)).trans
                      ((hfr₁₀.2 sTmp1 (by decide)).trans ((hfr₉.2 sTmp1 (by decide)).trans ht1₈)))
                  · by_cases h9 : k = sTmp2
                    · subst h9
                      exact (hfr₁₂.2 sTmp2 (by decide)).trans ((hfr₁₁.2 sTmp2 (by decide)).trans
                        ((hfr₁₀.2 sTmp2 (by decide)).trans ((hfr₉.2 sTmp2 (by decide)).trans ht2₈)))
                    · by_cases h10 : k = sTmp3
                      · subst h10
                        exact (hfr₁₂.2 sTmp3 (by decide)).trans ((hfr₁₁.2 sTmp3 (by decide)).trans
                          ((hfr₁₀.2 sTmp3 (by decide)).trans ((hfr₉.2 sTmp3 (by decide)).trans ht3₈)))
                      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
                        rcases hk with ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
                        have hnot : k ∉ [sHR, sRows, sCtrl, sStopCtrl, sRow, sOp, sSaved,
                            sTmp1, sTmp2, sTmp3, sXW, sCfgRev, sCfg, sStopRev, sStop] := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨h1, hk1, hk2, hk3, h2, h6, h7, h8, h9, h10, h3, h4, hk4, h5, hk5⟩
                        have hnot2 : k ∉ [sHR, sXW, sT, sZ] := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨h1, h3, hk6, hk7⟩
                        exact (hfrAll.2 k hnot).trans (hEmpty.2 k hnot2)
  · rw [hS₇xw] at hr₈
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅
      (runs_seq hr₆ (runs_seq hr₇ (runs_seq hr₈ (runs_seq hr₉ (runs_seq hr₁₀ (runs_seq hr₁₁ hr₁₂))))))))))
    have ht2_2 : (getW S₂ sTmp2).length ≤ N := by rw [ht2₂, List.length_reverse]; omega
    have ht1_3 : (getW S₃ sTmp1).length ≤ N := by rw [hS₃t1]; omega
    have ht1_4 : (getW S₄ sTmp1).length ≤ N := by rw [hS₃t1] at hsum₄; omega
    have ht1_5 : (getW S₅ sTmp1).length ≤ N := by rw [hS₃t1] at hsum₄; omega
    have ht2_6 : (getW S₆ sTmp2).length ≤ N := by rw [ht2₆, List.length_reverse]; omega
    have hsr9 : (getW S₉ sStopRev).length ≤ 2 * N := by rw [hfr₉.2 sStopRev (by decide)]; exact hStop8_le
    have hxw10 : (getW S₁₀ sXW).length ≤ 9 * N + 1 := by
      rw [hfr₁₀.2 sXW (by decide), hfr₉.2 sXW (by decide), hxw₈, hS₇xw]; exact hXW
    have hrow11 : (getW S₁₁ sRow).length ≤ N := by
      rw [hfr₁₁.2 sRow (by decide), hfr₁₀.2 sRow (by decide), hfr₉.2 sRow (by decide)]; omega
    refine runs_mono hrun ?_
    have hr8_le :
        (getW S₇ sRow).length *
          (8 * (getW S₇ sRow).length * (getW S₇ sRow).length +
           (9 * (getW S₇ sRow).length + 16) * (getW S sXW).length +
           100 * (getW S₇ sRow).length + 125) ≤
        N * (8 * N * N + (9 * N + 16) * (9 * N + 1) + 100 * N + 125) := by
      apply Nat.mul_le_mul hRow7_le
      have h1 : 8 * (getW S₇ sRow).length * (getW S₇ sRow).length ≤ 8 * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hRow7_le) hRow7_le
      have h2 : (9 * (getW S₇ sRow).length + 16) * (getW S sXW).length ≤ (9 * N + 16) * (9 * N + 1) :=
        Nat.mul_le_mul (by omega) hXW
      omega
    have hpoly :
        N * (8 * N * N + (9 * N + 16) * (9 * N + 1) + 100 * N + 125) +
        4 * (10 * (N + 1) * (N + 1) * (N + 1)) + 120 * N + 200 ≤
        700 * (N + 1) * (N + 1) * (N + 1) + 200 := by
      have hN1 : N * N * N ≤ (N + 1) * (N + 1) * (N + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hN2 : N * N ≤ (N + 1) * (N + 1) * (N + 1) := by
        calc N * N = N * N * 1 := by ring
          _ ≤ (N + 1) * (N + 1) * (N + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hN3 : N ≤ (N + 1) * (N + 1) * (N + 1) := by
        calc N = N * 1 * 1 := by ring
          _ ≤ (N + 1) * (N + 1) * (N + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hexp :
          N * (8 * N * N + (9 * N + 16) * (9 * N + 1) + 100 * N + 125) =
          89 * (N * N * N) + 253 * (N * N) + 141 * N := by ring
      have h700 : 700 * (N + 1) * (N + 1) * (N + 1) = 700 * ((N + 1) * (N + 1) * (N + 1)) := by ring
      have h10 : 10 * (N + 1) * (N + 1) * (N + 1) = 10 * ((N + 1) * (N + 1) * (N + 1)) := by ring
      omega
    omega

/- ## Section 5: Phase 3 — Simulation Loop (`pSimLoop`) -/

/-- Pure parser for one unary index `1^i ++ [false]` from a bitstring. -/
def splitUnary : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (splitUnary rest).map fun p => (p.1 + 1, p.2)
  | [] => none

lemma splitUnary_eq_some_iff (z : List Bool) (i : ℕ) (rest : List Bool) :
    splitUnary z = some (i, rest) ↔ z = List.replicate i true ++ [false] ++ rest := by
  induction i generalizing z with
  | zero =>
    cases z with
    | nil => simp [splitUnary]
    | cons b bs =>
      cases b with
      | false => simp [splitUnary]
      | true =>
        simp only [splitUnary, Option.map_eq_some_iff, Prod.mk.injEq, List.replicate_zero,
          List.nil_append, List.singleton_append, List.cons.injEq, Bool.true_eq_false, false_and,
          iff_false, not_exists, not_and]
        intro p _ h _; omega
  | succ i ih =>
    cases z with
    | nil => simp [splitUnary, List.replicate_succ]
    | cons b bs =>
      cases b with
      | false => simp [splitUnary, List.replicate_succ]
      | true =>
        simp only [splitUnary, Option.map_eq_some_iff, Prod.mk.injEq, Nat.add_right_cancel_iff,
          List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
        constructor
        · rintro ⟨⟨j, r⟩, hj, rfl, rfl⟩
          exact (ih bs).mp hj
        · intro hbs
          exact ⟨(i, rest), (ih bs).mpr hbs, rfl, rfl⟩

/-- Pure recursive version of the top-of-stack check in `H1`. -/
def checkTopSpec : List ℕ → List ℕ → Bool
  | [], _ => true
  | e :: es, [] => decide (0 = e) && checkTopSpec es []
  | e :: es, x :: xs => decide (x = e) && checkTopSpec es xs

lemma checkTopSpec_eq_zipIdx_aux (pat : List ℕ) :
    ∀ (s : List ℕ) (k : ℕ),
      checkTopSpec pat (s.drop k) =
        (pat.zipIdx k).all (fun e => (s[e.2]?).getD 0 == e.1) := by
  induction pat with
  | nil => intro s k; simp [checkTopSpec]
  | cons e es ih =>
    intro s k
    simp only [List.zipIdx_cons, List.all_cons]
    have hget : (s.drop k)[0]? = s[k]? := by simp
    have htail : (s.drop k).tail = s.drop (k + 1) := by simp [List.tail_drop]
    cases h : s.drop k with
    | nil =>
      rw [h] at hget htail
      have hsk : s[k]? = none := hget.symm
      have hdrop1 : s.drop (k + 1) = [] := htail.symm
      rw [hsk, ← ih s (k + 1), hdrop1]
      rfl
    | cons x xs =>
      rw [h] at hget htail
      have hsk : s[k]? = some x := hget.symm
      have hdrop1 : s.drop (k + 1) = xs := htail.symm
      rw [hsk, ← ih s (k + 1), hdrop1]
      rfl

lemma checkTopSpec_eq_zipIdx_all (pat s : List ℕ) :
    checkTopSpec pat s = pat.zipIdx.all (fun e => (s[e.2]?).getD 0 == e.1) := by
  simpa using checkTopSpec_eq_zipIdx_aux pat s 0

/-- Pure recursive stack-list update for one table row. -/
def applyOpsSpec : List (List ℕ) → List (List ℕ × ℕ × List ℕ) → Option (List (List ℕ))
  | [], [] => some []
  | s :: cs, op :: ops =>
      if checkTopSpec op.1 s = true then
        (applyOpsSpec cs ops).map fun rest => (op.2.2 ++ s.drop op.2.1) :: rest
      else none
  | _, _ => none

lemma applyOpsSpec_eq (cs : List (List ℕ)) (ops : List (List ℕ × ℕ × List ℕ)) :
    applyOpsSpec cs ops =
      let pairs := cs.zip ops
      if cs.length = ops.length ∧
          pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
      then some (pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
      else none := by
  induction cs generalizing ops with
  | nil =>
    cases ops with
    | nil => simp [applyOpsSpec]
    | cons op ops => simp [applyOpsSpec]
  | cons s cs ih =>
    cases ops with
    | nil => simp [applyOpsSpec]
    | cons op ops =>
      simp only [applyOpsSpec, List.zip_cons_cons, List.length_cons, Nat.add_right_cancel_iff,
        List.all_cons, List.map_cons, Bool.and_eq_true, ← checkTopSpec_eq_zipIdx_all]
      by_cases hchk : checkTopSpec op.1 s = true
      · rw [if_pos hchk, ih ops]
        simp only [hchk, true_and, checkTopSpec_eq_zipIdx_all]
        split_ifs <;> rfl
      · rw [if_neg hchk, if_neg (fun h => hchk h.2.1)]

lemma undelimitSym_nil : undelimitSym [] = none := rfl

/-- Single transition step matching `H1`. -/
def rowStep (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
    (c : ℕ × List (List ℕ)) (i : ℕ) : Option (ℕ × List (List ℕ)) :=
  (rows[i]?).bind (fun row =>
    let pairs := c.2.zip row.2.2
    if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
        pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
    then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
    else none)

lemma rowStep_eq_applyOpsSpec (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
    (c : ℕ × List (List ℕ)) (i : ℕ) :
    rowStep rows c i =
      (rows[i]?).bind (fun row =>
        if c.1 = row.1 then
          (applyOpsSpec c.2 row.2.2).map (fun cs' => (row.2.1, cs'))
        else none) := by
  unfold rowStep
  cases h : rows[i]? with
  | none => rfl
  | some row =>
    simp only [Option.bind_some, applyOpsSpec_eq]
    by_cases hc : c.1 = row.1
    · rw [if_pos hc]
      simp only [hc, true_and]
      split_ifs <;> rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1)]

/- ### 5.1 Locate the `i`-th row from `sRows` using unary index `i` from `sZ` -/

def pSkipRows : Prog :=
  whenOk
    (.seq (setFlg true)
      (.while (fun r => r.ok && r.flg)
        (.seq (popA sZ)
          (.ite (fun r => decide (r.a = some .b1))
            (.seq (undelimitRev sRowsW sTmp1) (.seq (clearW sTmp1) (setFlg true)))
            (.ite (fun r => decide (r.a = some .b0))
              (setFlg false)
              setOkFalse)))))

lemma runs_pSkipRows (r : Reg) (S : Stk) (ht1 : getW S sTmp1 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (rs : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))) (z : List Bool),
        r.ok = true →
        getW S sRowsW = ofBits (bitEncode rs) →
        getW S sZ = ofBits z →
        match splitUnary z with
        | none => r'.ok = false
        | some (i, zrest) =>
            if i ≤ rs.length then
              r'.ok = true ∧ getW S' sZ = ofBits zrest ∧
              getW S' sRowsW = ofBits (bitEncode (rs.drop i))
            else r'.ok = false) ∧
      (getW S' sZ).length ≤ (getW S sZ).length ∧
      (getW S' sRowsW).length ≤ (getW S sRowsW).length ∧
      getW S' sTmp1 = [] ∧
      AgreeExceptW [sZ, sRowsW, sTmp1] S S' ∧
      Runs pSkipRows r S r' S' ((11 * (getW S sRowsW).length + 22) * (getW S sZ).length + 12) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ h => Bool.noConfusion h, le_rfl, le_rfl, ht1,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (zs : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.flg = true → getW S₀ sZ = zs → getW S₀ sTmp1 = [] →
        ∃ r' S',
          (r₀.ok = false → r'.ok = false ∧ S' = S₀) ∧
          (∀ (rs : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))) (z : List Bool),
            r₀.ok = true →
            getW S₀ sRowsW = ofBits (bitEncode rs) →
            zs = ofBits z →
            match splitUnary z with
            | none => r'.ok = false
            | some (i, zrest) =>
                if i ≤ rs.length then
                  r'.ok = true ∧ getW S' sZ = ofBits zrest ∧
                  getW S' sRowsW = ofBits (bitEncode (rs.drop i))
                else r'.ok = false) ∧
          (getW S' sZ).length ≤ zs.length ∧
          (getW S' sRowsW).length ≤ (getW S₀ sRowsW).length ∧
          getW S' sTmp1 = [] ∧
          AgreeExceptW [sZ, sRowsW, sTmp1] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.flg)
              (.seq (popA sZ)
                (.ite (fun r => decide (r.a = some .b1))
                  (.seq (undelimitRev sRowsW sTmp1) (.seq (clearW sTmp1) (setFlg true)))
                  (.ite (fun r => decide (r.a = some .b0))
                    (setFlg false)
                    setOkFalse))))
            r₀ S₀ r' S' ((11 * (getW S₀ sRowsW).length + 22) * zs.length + 9) := by
      intro zs
      induction zs with
      | nil =>
        intro r₀ S₀ hflg hZ hT1
        cases hok₀ : r₀.ok with
        | false =>
          exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ h => Bool.noConfusion h,
            by simp [hZ], le_rfl, hT1, agreeExceptW_refl _ _,
            runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
        | true =>
          set S₁ := setW S₀ sZ []
          have hpop := runs_popA_nil sZ r₀ S₀ hZ
          refine ⟨{ r₀ with a := none, ok := false }, S₁, fun h => Bool.noConfusion h, ?_,
            by simp [S₁, getW_setW_self], by rw [getW_setW_ne S₀ (by decide) _],
            (getW_setW_ne S₀ (by decide) _).trans hT1,
            agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
          · intro rs z _ _ hz
            cases z with
            | nil => simp [splitUnary]
            | cons _ _ => simp at hz
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
              (runs_while_false (by simp))) (by omega)
      | cons x rest ih =>
        intro r₀ S₀ hflg hZ hT1
        cases hok₀ : r₀.ok with
        | false =>
          exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ h => Bool.noConfusion h,
            by simp [hZ], le_rfl, hT1, agreeExceptW_refl _ _,
            runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
        | true =>
          set S₁ := setW S₀ sZ rest
          have hpop := runs_popA_cons sZ r₀ S₀ hZ
          have hS₁rw : getW S₁ sRowsW = getW S₀ sRowsW := getW_setW_ne _ (by decide) _
          have hS₁t1 : getW S₁ sTmp1 = [] := (getW_setW_ne _ (by decide) _).trans hT1
          cases x with
          | b1 =>
            obtain ⟨r₂, S₂, _, hspec₂, _, hlRW₂, _, hsum₂, hfr₂, hr₂⟩ :=
              runs_undelimitRev sRowsW sTmp1 (by decide) { r₀ with a := some .b1 } S₁
            rw [hS₁rw, hS₁t1, List.length_nil, Nat.zero_add] at hsum₂
            rw [hS₁rw] at hlRW₂ hr₂
            obtain ⟨r₃, S₃, hok₃, ht1₃, hfr₃, hr₃⟩ := runs_clearW sTmp1 r₂ S₂
            have hS₃z : getW S₃ sZ = rest :=
              (hfr₃.2 sZ (by decide)).trans ((hfr₂.2 sZ (by decide)).trans (getW_setW_self _ _ _))
            have hS₃rw : getW S₃ sRowsW = getW S₂ sRowsW := hfr₃.2 sRowsW (by decide)
            have hset := runs_load (fun r => { r with flg := true }) r₃ S₃
            obtain ⟨r', S', hokf', hspec', hlZ', hlRW', ht1', hfr', hrest⟩ :=
              ih { r₃ with flg := true } S₃ rfl hS₃z ht1₃
            refine ⟨r', S', fun h => Bool.noConfusion h, ?_, by simp; omega,
              by rw [hS₃rw] at hlRW'; omega, ht1',
              agreeExceptW_mono
                (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃ hfr')))
                (by decide), ?_⟩
            · intro rs z _ hRS hz
              cases z with
              | nil => simp at hz
              | cons b bs =>
                cases b with
                | false => simp [bitToSym] at hz
                | true =>
                  rcases List.cons.inj hz with ⟨_, rfl⟩
                  simp only [splitUnary]
                  cases hsu : splitUnary bs with
                  | none =>
                    cases h2ok : r₂.ok with
                    | false => exact (hokf' (hok₃.trans h2ok)).1
                    | true =>
                      cases rs with
                      | nil =>
                        have hs2 := hspec₂ hok₀
                        rw [hS₁rw, hRS, bitEncode_list_nil, ofBits_nil, undelimitSym_nil] at hs2
                        exact Bool.noConfusion (h2ok.symm.trans hs2)
                      | cons r0 rs' =>
                        have hs2 := hspec₂ hok₀
                        rw [hS₁rw, hRS, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs2
                        have hr' := hspec' rs' bs (hok₃.trans hs2.1) (hS₃rw.trans hs2.2.1) rfl
                        rw [hsu] at hr'
                        exact hr'
                  | some p =>
                    rcases p with ⟨i, zrest⟩
                    simp only [Option.map_some]
                    cases rs with
                    | nil =>
                      have hs2 := hspec₂ hok₀
                      rw [hS₁rw, hRS, bitEncode_list_nil, ofBits_nil, undelimitSym_nil] at hs2
                      have hnot : ¬(i + 1 ≤ ([] : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))).length) := by simp
                      rw [if_neg hnot]
                      exact (hokf' (hok₃.trans hs2)).1
                    | cons r0 rs' =>
                      have hs2 := hspec₂ hok₀
                      rw [hS₁rw, hRS, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs2
                      have hr' := hspec' rs' bs (hok₃.trans hs2.1) (hS₃rw.trans hs2.2.1) rfl
                      rw [hsu] at hr'
                      simp only [List.length_cons, Nat.add_le_add_iff_right, List.drop_succ_cons]
                      exact hr'
            · have hstep := runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop (runs_ite_true rfl (runs_seq hr₂ (runs_seq hr₃ hset)))) hrest
              refine runs_mono hstep ?_
              have hmono : (11 * (getW S₃ sRowsW).length + 22) * rest.length ≤
                  (11 * (getW S₀ sRowsW).length + 22) * rest.length :=
                Nat.mul_le_mul_right _ (by rw [hS₃rw]; omega)
              have hdist : (11 * (getW S₀ sRowsW).length + 22) * (rest.length + 1) =
                  (11 * (getW S₀ sRowsW).length + 22) * rest.length +
                  (11 * (getW S₀ sRowsW).length + 22) := by ring
              simp only [List.length_cons]
              omega
          | b0 =>
            refine ⟨{ r₀ with a := some .b0, flg := false }, S₁, fun h => Bool.noConfusion h, ?_,
              by simp [S₁, getW_setW_self], by rw [hS₁rw], hS₁t1,
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
            · intro rs z _ hRS hz
              cases z with
              | nil => simp at hz
              | cons b bs =>
                cases b with
                | true => simp [bitToSym] at hz
                | false =>
                  rcases List.cons.inj hz with ⟨_, rfl⟩
                  simp [splitUnary, hok₀, S₁, getW_setW_self, hS₁rw, hRS, ofBits]
            · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop (runs_ite_false rfl (runs_ite_true rfl (runs_load _ _ _))))
                (runs_while_false (by simp))) (by omega)
          | sep =>
            refine ⟨{ r₀ with a := some .sep, ok := false }, S₁, fun h => Bool.noConfusion h, ?_,
              by simp [S₁, getW_setW_self], by rw [hS₁rw], hS₁t1,
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
            · intro rs z _ _ hz
              cases z with
              | nil => simp at hz
              | cons b _ => cases b <;> simp [bitToSym] at hz
            · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
                (runs_while_false (by simp))) (by omega)
          | endS =>
            refine ⟨{ r₀ with a := some .endS, ok := false }, S₁, fun h => Bool.noConfusion h, ?_,
              by simp [S₁, getW_setW_self], by rw [hS₁rw], hS₁t1,
              agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
            · intro rs z _ _ hz
              cases z with
              | nil => simp at hz
              | cons b _ => cases b <;> simp [bitToSym] at hz
            · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop (runs_ite_false rfl (runs_ite_false rfl (runs_load _ _ _))))
                (runs_while_false (by simp))) (by omega)
    obtain ⟨r', S', _, hspec', hlZ', hlRW', ht1', hfr', hr'⟩ :=
      hloop (getW S sZ) { r with flg := true } S rfl rfl ht1
    exact ⟨r', S', fun h => Bool.noConfusion h,
      fun rs z _ hRS hZ => hspec' rs z hok hRS hZ,
      hlZ', hlRW', ht1', hfr',
      runs_mono (runs_whenOk_true hok (runs_seq (runs_load _ r S) hr')) (by omega)⟩

def pLocateRow : Prog :=
  .seq (whenOk (copyFwd sRows sRowsW sTmp1))
    (.seq pSkipRows
      (.seq (undelimitFwd sRowsW sRow sTmp1)
        (clearW sRowsW)))

lemma runs_pLocateRow (r : Reg) (S : Stk)
    (hrw : getW S sRowsW = []) (hrow : getW S sRow = []) (ht1 : getW S sTmp1 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))) (z : List Bool),
        r.ok = true →
        getW S sRows = ofBits (bitEncode rows) →
        getW S sZ = ofBits z →
        match splitUnary z with
        | none => r'.ok = false
        | some (i, zrest) =>
            match rows[i]? with
            | none => r'.ok = false
            | some row =>
                r'.ok = true ∧ getW S' sZ = ofBits zrest ∧
                getW S' sRow = ofBits (bitEncode row)) ∧
      getW S' sRows = getW S sRows ∧
      (getW S' sZ).length ≤ (getW S sZ).length ∧
      (getW S' sRow).length ≤ (getW S sRows).length ∧
      getW S' sRowsW = [] ∧
      getW S' sTmp1 = [] ∧
      AgreeExceptW [sRows, sRowsW, sZ, sRow, sTmp1] S S' ∧
      Runs pLocateRow r S r' S'
        ((11 * (getW S sRows).length + 22) * (getW S sZ).length + 24 * (getW S sRows).length + 40) := by
  -- Step 1: whenOk (copyFwd sRows sRowsW sTmp1)
  have h1 : ∃ r₁ S₁,
      r₁.ok = r.ok ∧
      getW S₁ sRows = getW S sRows ∧
      (r.ok = true → getW S₁ sRowsW = getW S sRows) ∧
      (getW S₁ sRowsW).length ≤ (getW S sRows).length ∧
      getW S₁ sTmp1 = [] ∧
      AgreeExceptW [sRows, sRowsW, sTmp1] S S₁ ∧
      Runs (whenOk (copyFwd sRows sRowsW sTmp1)) r S r₁ S₁ (9 * (getW S sRows).length + 6) := by
    cases hok : r.ok with
    | false =>
      exact ⟨r, S, hok, rfl, fun h => Bool.noConfusion h, by rw [hrw]; simp, ht1,
        agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
    | true =>
      obtain ⟨r₁, S₁, hok₁, hR₁, hRW₁, ht1₁, hfr₁, hr₁⟩ :=
        runs_copyFwd sRows sRowsW sTmp1 (by decide) (by decide) (by decide) r S ht1
      rw [hrw, List.append_nil] at hRW₁
      exact ⟨r₁, S₁, hok₁.trans hok, hR₁, fun _ => hRW₁, by rw [hRW₁], ht1₁, hfr₁,
        runs_mono (runs_whenOk_true hok hr₁) (by omega)⟩
  obtain ⟨r₁, S₁, hok₁, hR₁, hRW₁eq, hlRW₁, ht1₁, hfr₁, hr₁⟩ := h1
  have hS₁z : getW S₁ sZ = getW S sZ := hfr₁.2 sZ (by decide)
  have hS₁row : getW S₁ sRow = [] := (hfr₁.2 sRow (by decide)).trans hrow
  obtain ⟨r₂, S₂, hok₂f, hspec₂, hlZ₂, hlRW₂, ht1₂, hfr₂, hr₂⟩ := runs_pSkipRows r₁ S₁ ht1₁
  have hS₂row : getW S₂ sRow = [] := (hfr₂.2 sRow (by decide)).trans hS₁row
  obtain ⟨r₃, S₃, hok₃f, hspec₃, _, hsum₃, ht1₃, hfr₃, hr₃⟩ :=
    runs_undelimitFwd sRowsW sRow sTmp1 (by decide) (by decide) (by decide) r₂ S₂ hS₂row ht1₂
  obtain ⟨r₄, S₄, hok₄, hRW₄, hfr₄, hr₄⟩ := runs_clearW sRowsW r₃ S₃
  have hR₄ : getW S₄ sRows = getW S sRows := by
    rw [hfr₄.2 sRows (by decide), hfr₃.2 sRows (by decide), hfr₂.2 sRows (by decide), hR₁]
  have hZ₄ : getW S₄ sZ = getW S₂ sZ := by
    rw [hfr₄.2 sZ (by decide), hfr₃.2 sZ (by decide)]
  have hRow₄ : getW S₄ sRow = getW S₃ sRow := hfr₄.2 sRow (by decide)
  have hT1₄ : getW S₄ sTmp1 = [] := (hfr₄.2 sTmp1 (by decide)).trans ht1₃
  have hfrAll : AgreeExceptW [sRows, sRowsW, sZ, sRow, sTmp1] S S₄ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃ hfr₄)))
      (by decide)
  refine ⟨r₄, S₄, ?_, ?_, hR₄, by rw [hZ₄, ← hS₁z]; exact hlZ₂,
    by rw [hRow₄]; omega, hRW₄, hT1₄, hfrAll, ?_⟩
  · intro hf
    exact hok₄.trans (hok₃f (hok₂f (hok₁.trans hf)).1).1
  · intro rows z hok hrows hz
    have h1ok : r₁.ok = true := hok₁.trans hok
    have hs2 := hspec₂ rows z h1ok ((hRW₁eq hok).trans hrows) (hS₁z.trans hz)
    cases hsu : splitUnary z with
    | none =>
      rw [hsu] at hs2
      exact hok₄.trans (hok₃f hs2).1
    | some p =>
      rcases p with ⟨i, zrest⟩
      rw [hsu] at hs2
      dsimp only at hs2 ⊢
      by_cases hi : i < rows.length
      · have hle : i ≤ rows.length := Nat.le_of_lt hi
        rw [if_pos hle] at hs2
        rcases hs2 with ⟨h2ok, h2z, h2rw⟩
        have hget : rows[i]? = some rows[i] := List.getElem?_eq_getElem hi
        rw [hget]
        dsimp only
        have hdrop : rows.drop i = rows[i] :: rows.drop (i + 1) := List.drop_eq_getElem_cons hi
        have hs3 := hspec₃ h2ok
        rw [h2rw, hdrop, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs3
        exact ⟨hok₄.trans hs3.1, hZ₄.trans h2z, hRow₄.trans hs3.2.2.1⟩
      · have hget : rows[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        rw [hget]
        dsimp only
        by_cases heq : i = rows.length
        · subst heq
          rw [if_pos le_rfl] at hs2
          rcases hs2 with ⟨h2ok, _, h2rw⟩
          have hs3 := hspec₃ h2ok
          rw [h2rw, List.drop_length, bitEncode_list_nil, ofBits_nil, undelimitSym_nil] at hs3
          exact hok₄.trans hs3
        · have hnotle : ¬(i ≤ rows.length) := by omega
          rw [if_neg hnotle] at hs2
          exact hok₄.trans (hok₃f hs2).1
  · rw [hS₁z] at hr₂
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ hr₄))
    refine runs_mono hrun ?_
    have hmul : (11 * (getW S₁ sRowsW).length + 22) * (getW S sZ).length ≤
        (11 * (getW S sRows).length + 22) * (getW S sZ).length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/- ### 5.2 Verify `c.1 = row.1` and update `sCtrl := row.2.1` -/

def pUpdateCtrl : Prog :=
  .seq (undelimitFwd sRow sTmp1 sTmp2)
    (.seq (whenOk (eqStacks sCtrl sTmp1))
      (.seq (clearW sCtrl)
        (.seq (clearW sTmp1)
          (undelimitFwd sRow sCtrl sTmp2))))

lemma runs_pUpdateCtrl (r : Reg) (S : Stk)
    (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (c1 : ℕ) (row : ℕ × ℕ × List (List ℕ × ℕ × List ℕ)),
        r.ok = true →
        getW S sCtrl = ofBits (bitEncode c1) →
        getW S sRow = ofBits (bitEncode row) →
        if c1 = row.1 then
          r'.ok = true ∧ getW S' sCtrl = ofBits (bitEncode row.2.1) ∧
          getW S' sRow = ofBits (bitEncode row.2.2)
        else r'.ok = false) ∧
      (getW S' sCtrl).length + (getW S' sRow).length ≤ (getW S sRow).length ∧
      getW S' sTmp1 = [] ∧
      getW S' sTmp2 = [] ∧
      AgreeExceptW [sRow, sCtrl, sTmp1, sTmp2] S S' ∧
      Runs pUpdateCtrl r S r' S' (27 * (getW S sRow).length + 9 * (getW S sCtrl).length + 50) := by
  obtain ⟨r₁, S₁, hok₁f, hspec₁, _, hsum₁, ht2₁, hfr₁, hr₁⟩ :=
    runs_undelimitFwd sRow sTmp1 sTmp2 (by decide) (by decide) (by decide) r S ht1 ht2
  have hS₁ctrl : getW S₁ sCtrl = getW S sCtrl := hfr₁.2 sCtrl (by decide)
  -- Step 2: whenOk (eqStacks sCtrl sTmp1)
  have h2 : ∃ r₂ S₂,
      r₂.ok = (r₁.ok && decide (getW S₁ sCtrl = getW S₁ sTmp1)) ∧
      (getW S₂ sCtrl).length ≤ (getW S₁ sCtrl).length ∧
      (getW S₂ sTmp1).length ≤ (getW S₁ sTmp1).length ∧
      AgreeExceptW [sCtrl, sTmp1] S₁ S₂ ∧
      Runs (whenOk (eqStacks sCtrl sTmp1)) r₁ S₁ r₂ S₂ (6 * (getW S₁ sCtrl).length + 10) := by
    cases h1 : r₁.ok with
    | false =>
      exact ⟨r₁, S₁, by simp [h1], le_rfl, le_rfl, agreeExceptW_refl _ _,
        runs_mono (runs_whenOk_false h1) (by omega)⟩
    | true =>
      obtain ⟨r₂, S₂, hok₂, hlc, hlt, hfr₂, hr₂⟩ := runs_eqStacks sCtrl sTmp1 (by decide) r₁ S₁
      exact ⟨r₂, S₂, by rw [hok₂, h1], hlc, hlt, hfr₂, runs_mono (runs_whenOk_true h1 hr₂) (by omega)⟩
  obtain ⟨r₂, S₂, hok₂, hlCtrl₂, hlT1₂, hfr₂, hr₂⟩ := h2
  obtain ⟨r₃, S₃, hok₃, hCtrl₃, hfr₃, hr₃⟩ := runs_clearW sCtrl r₂ S₂
  obtain ⟨r₄, S₄, hok₄, hT1₄, hfr₄, hr₄⟩ := runs_clearW sTmp1 r₃ S₃
  have hS₄ctrl : getW S₄ sCtrl = [] := (hfr₄.2 sCtrl (by decide)).trans hCtrl₃
  have hS₄t2 : getW S₄ sTmp2 = [] :=
    (hfr₄.2 sTmp2 (by decide)).trans ((hfr₃.2 sTmp2 (by decide)).trans
      ((hfr₂.2 sTmp2 (by decide)).trans ht2₁))
  have hS₄row : getW S₄ sRow = getW S₁ sRow :=
    (hfr₄.2 sRow (by decide)).trans ((hfr₃.2 sRow (by decide)).trans (hfr₂.2 sRow (by decide)))
  obtain ⟨r₅, S₅, hok₅f, hspec₅, _, hsum₅, ht2₅, hfr₅, hr₅⟩ :=
    runs_undelimitFwd sRow sCtrl sTmp2 (by decide) (by decide) (by decide) r₄ S₄ hS₄ctrl hS₄t2
  have hT1₅ : getW S₅ sTmp1 = [] := (hfr₅.2 sTmp1 (by decide)).trans hT1₄
  have hfrAll : AgreeExceptW [sRow, sCtrl, sTmp1, sTmp2] S S₅ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂
        (agreeExceptW_trans hfr₃ (agreeExceptW_trans hfr₄ hfr₅))))
      (by decide)
  refine ⟨r₅, S₅, ?_, ?_, by rw [hS₄row] at hsum₅; omega, hT1₅, ht2₅, hfrAll, ?_⟩
  · intro hf
    have h1 := (hok₁f hf).1
    have h4 : r₄.ok = false := by rw [hok₄, hok₃, hok₂, h1]; rfl
    exact (hok₅f h4).1
  · intro c1 row hok hc hrow
    have hs1 := hspec₁ hok
    rw [hrow, bitEncode_prod, undelimitSym_ofBits_delimit] at hs1
    rcases hs1 with ⟨h1ok, h1row, h1t1, _⟩
    have hcmp : decide (getW S₁ sCtrl = getW S₁ sTmp1) = decide (c1 = row.1) := by
      rw [hS₁ctrl, hc, h1t1]
      exact decide_eq_decide.mpr
        ⟨fun h => bitEncode_injective (ofBits_injective h), fun h => by rw [h]⟩
    have h4ok_eq : r₄.ok = decide (c1 = row.1) := by
      rw [hok₄, hok₃, hok₂, h1ok, hcmp]; simp
    by_cases hceq : c1 = row.1
    · rw [if_pos hceq]
      have h4t : r₄.ok = true := by rw [h4ok_eq]; exact decide_eq_true hceq
      have hs5 := hspec₅ h4t
      rw [hS₄row, h1row, bitEncode_prod, undelimitSym_ofBits_delimit] at hs5
      exact ⟨hs5.1, hs5.2.2.1, hs5.2.1⟩
    · rw [if_neg hceq]
      have h4f : r₄.ok = false := by rw [h4ok_eq]; exact decide_eq_false hceq
      exact (hok₅f h4f).1
  · have hT1₃ : getW S₃ sTmp1 = getW S₂ sTmp1 := hfr₃.2 sTmp1 (by decide)
    rw [hS₁ctrl] at hr₂ hlCtrl₂
    rw [hT1₃] at hr₄
    rw [hS₄row] at hr₅
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ hr₅)))
    exact runs_mono hrun (by omega)

/- ### 5.3 Top-of-stack matching (`pMatchOneNat`, `pCheckTop`) -/

def pMatchOneNat : Prog :=
  .seq (setFlg true)
    (.while (fun r => r.ok && r.flg)
      (.seq (popA sCheck)
        (.seq (popB sCfg)
          (.ite (fun r => decide (r.a = r.b) && r.a.isSome)
            (.seq (pushW sSaved (fun r => r.b.getD .b0))
              (.ite (fun r => decide (r.a = some .sep)) (setFlg false) .noop))
            (.seq (.ite (fun r => r.b.isSome) (pushW sSaved (fun r => r.b.getD .b0)) .noop)
              setOkFalse)))))

lemma runs_pMatchOneNat (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (e x : ℕ) (cr yr : List Sym),
        r.ok = true →
        getW S sCheck = encNat e ++ cr →
        getW S sCfg = encNat x ++ yr →
        if x = e then
          r'.ok = true ∧ getW S' sCheck = cr ∧ getW S' sCfg = yr
        else r'.ok = false) ∧
      (r.ok = true → (getW S sCheck).length > 0 → (getW S' sCheck).length < (getW S sCheck).length) ∧
      (getW S' sCheck).length ≤ (getW S sCheck).length ∧
      (getW S' sSaved).length ≤ (getW S sSaved).length + ((getW S sCheck).length - (getW S' sCheck).length) + 1 ∧
      (getW S' sSaved).reverse ++ getW S' sCfg = (getW S sSaved).reverse ++ getW S sCfg ∧
      AgreeExceptW [sCheck, sCfg, sSaved] S S' ∧
      Runs pMatchOneNat r S r' S'
        (9 * ((getW S sCheck).length - (getW S' sCheck).length) + 10) := by
  have hloop : ∀ (xs ys : List Sym) (r₀ : Reg) (S₀ : Stk),
      r₀.flg = true → getW S₀ sCheck = xs → getW S₀ sCfg = ys →
      ∃ r' S',
        (r₀.ok = false → r'.ok = false ∧ S' = S₀) ∧
        (∀ (a b cr yr : List Sym),
          r₀.ok = true →
          (∀ s ∈ a, s ≠ .sep) → (∀ s ∈ b, s ≠ .sep) →
          xs = a ++ .sep :: cr → ys = b ++ .sep :: yr →
          if a = b then r'.ok = true ∧ getW S' sCheck = cr ∧ getW S' sCfg = yr
          else r'.ok = false) ∧
        (r₀.ok = true → xs.length > 0 → (getW S' sCheck).length < xs.length) ∧
        (getW S' sCheck).length ≤ xs.length ∧
        (getW S' sSaved).length ≤ (getW S₀ sSaved).length + (xs.length - (getW S' sCheck).length) + 1 ∧
        (getW S' sSaved).reverse ++ getW S' sCfg = (getW S₀ sSaved).reverse ++ ys ∧
        AgreeExceptW [sCheck, sCfg, sSaved] S₀ S' ∧
        Runs (.while (fun r => r.ok && r.flg)
            (.seq (popA sCheck)
              (.seq (popB sCfg)
                (.ite (fun r => decide (r.a = r.b) && r.a.isSome)
                  (.seq (pushW sSaved (fun r => r.b.getD .b0))
                    (.ite (fun r => decide (r.a = some .sep)) (setFlg false) .noop))
                  (.seq (.ite (fun r => r.b.isSome) (pushW sSaved (fun r => r.b.getD .b0)) .noop)
                    setOkFalse)))))
          r₀ S₀ r' S' (9 * (xs.length - (getW S' sCheck).length) + 9) := by
    intro xs
    induction xs with
    | nil =>
      intro ys r₀ S₀ hflg hChk hCfg
      cases hok₀ : r₀.ok with
      | false =>
        exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ _ _ h => Bool.noConfusion h,
          by simp, by simp [hChk], by omega, by simp [hCfg], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
      | true =>
        set S₁ := setW S₀ sCheck []
        have hpop1 := runs_popA_nil sCheck r₀ S₀ hChk
        have hS₁cfg : getW S₁ sCfg = ys := (getW_setW_ne S₀ (by decide) _).trans hCfg
        have hS₁sav : getW S₁ sSaved = getW S₀ sSaved := getW_setW_ne S₀ (by decide) _
        cases ys with
        | nil =>
          set S₂ := setW S₁ sCfg []
          have hpop2 := runs_popB_nil sCfg { r₀ with a := none } S₁ hS₁cfg
          have hS₂chk : getW S₂ sCheck = [] := (getW_setW_ne S₁ (by decide) _).trans (getW_setW_self _ _ _)
          have hS₂sav : getW S₂ sSaved = getW S₀ sSaved := (getW_setW_ne S₁ (by decide) _).trans hS₁sav
          have hS₂cfg : getW S₂ sCfg = [] := getW_setW_self _ _ _
          refine ⟨{ r₀ with a := none, b := none, ok := false }, S₂, fun h => Bool.noConfusion h,
            ?_, by simp, by rw [hS₂chk], by rw [hS₂sav]; omega,
            by rw [hS₂sav, hS₂cfg],
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by decide), ?_⟩
          · intro a _ _ _ _ _ _ ha _; cases a <;> simp at ha
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop1 (runs_seq hpop2
                (runs_ite_false rfl (runs_seq (runs_ite_false rfl (runs_noop _ _)) (runs_load _ _ _)))))
              (runs_while_false (by simp))) (by omega)
        | cons y ys' =>
          set S₂ := setW S₁ sCfg ys'
          set S₃ := setW S₂ sSaved (y :: getW S₀ sSaved)
          have hpop2 := runs_popB_cons sCfg { r₀ with a := none } S₁ hS₁cfg
          have hpush := runs_pushW_eq sSaved (fun r => r.b.getD .b0)
            { r₀ with a := none, b := some y } S₂ rfl ((getW_setW_ne S₁ (by decide) _).trans hS₁sav)
          have hS₃chk : getW S₃ sCheck = [] :=
            (getW_setW_ne S₂ (by decide) _).trans ((getW_setW_ne S₁ (by decide) _).trans (getW_setW_self _ _ _))
          have hS₃cfg : getW S₃ sCfg = ys' := (getW_setW_ne S₂ (by decide) _).trans (getW_setW_self _ _ _)
          have hS₃sav : getW S₃ sSaved = y :: getW S₀ sSaved := getW_setW_self _ _ _
          refine ⟨{ r₀ with a := none, b := some y, ok := false }, S₃, fun h => Bool.noConfusion h,
            ?_, by simp, by rw [hS₃chk], by rw [hS₃sav]; simp,
            by rw [hS₃sav, hS₃cfg, List.reverse_cons]; simp,
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_trans (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _))) (by decide), ?_⟩
          · intro a _ _ _ _ _ _ ha _; cases a <;> simp at ha
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop1 (runs_seq hpop2
                (runs_ite_false rfl (runs_seq (runs_ite_true rfl hpush) (runs_load _ _ _)))))
              (runs_while_false (by simp))) (by omega)
    | cons x xs' ih =>
      intro ys r₀ S₀ hflg hChk hCfg
      cases hok₀ : r₀.ok with
      | false =>
        exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ _ _ h => Bool.noConfusion h,
          fun h => Bool.noConfusion h, by simp [hChk], by omega, by simp [hCfg], agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
      | true =>
        set S₁ := setW S₀ sCheck xs'
        have hpop1 := runs_popA_cons sCheck r₀ S₀ hChk
        have hS₁cfg : getW S₁ sCfg = ys := (getW_setW_ne S₀ (by decide) _).trans hCfg
        have hS₁sav : getW S₁ sSaved = getW S₀ sSaved := getW_setW_ne S₀ (by decide) _
        cases ys with
        | nil =>
          set S₂ := setW S₁ sCfg []
          have hpop2 := runs_popB_nil sCfg { r₀ with a := some x } S₁ hS₁cfg
          have hS₂chk : getW S₂ sCheck = xs' := (getW_setW_ne S₁ (by decide) _).trans (getW_setW_self _ _ _)
          have hS₂sav : getW S₂ sSaved = getW S₀ sSaved := (getW_setW_ne S₁ (by decide) _).trans hS₁sav
          have hS₂cfg : getW S₂ sCfg = [] := getW_setW_self _ _ _
          refine ⟨{ r₀ with a := some x, b := none, ok := false }, S₂, fun h => Bool.noConfusion h,
            ?_, fun _ _ => by rw [hS₂chk]; simp, by rw [hS₂chk]; simp,
            by rw [hS₂sav]; omega, by rw [hS₂sav, hS₂cfg],
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by decide), ?_⟩
          · intro _ b _ _ _ _ _ _ hb; cases b <;> simp at hb
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop1 (runs_seq hpop2
                (runs_ite_false rfl (runs_seq (runs_ite_false rfl (runs_noop _ _)) (runs_load _ _ _)))))
              (runs_while_false (by simp))) (by rw [hS₂chk]; simp)
        | cons y ys' =>
          set S₂ := setW S₁ sCfg ys'
          set S₃ := setW S₂ sSaved (y :: getW S₀ sSaved)
          have hpop2 := runs_popB_cons sCfg { r₀ with a := some x } S₁ hS₁cfg
          have hpush := runs_pushW_eq sSaved (fun r => r.b.getD .b0)
            { r₀ with a := some x, b := some y } S₂ rfl ((getW_setW_ne S₁ (by decide) _).trans hS₁sav)
          have hS₃chk : getW S₃ sCheck = xs' :=
            (getW_setW_ne S₂ (by decide) _).trans ((getW_setW_ne S₁ (by decide) _).trans (getW_setW_self _ _ _))
          have hS₃cfg : getW S₃ sCfg = ys' :=
            (getW_setW_ne S₂ (by decide) _).trans (getW_setW_self _ _ _)
          have hS₃sav : getW S₃ sSaved = y :: getW S₀ sSaved := getW_setW_self _ _ _
          by_cases hxy : x = y
          · subst hxy
            by_cases hxsep : x = .sep
            · subst hxsep
              refine ⟨{ r₀ with a := some .sep, b := some .sep, flg := false }, S₃,
                fun h => Bool.noConfusion h, ?_, fun _ _ => by rw [hS₃chk]; simp,
                by rw [hS₃chk]; simp,
                by rw [hS₃sav, hS₃chk]; simp,
                by rw [hS₃sav, hS₃cfg, List.reverse_cons]; simp,
                agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_trans (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _)))
                  (by decide), ?_⟩
              · intro a b cr yr _ ha hb hax hby
                cases a with
                | cons a0 as =>
                  have : a0 = .sep := (List.cons.inj hax).1.symm
                  exact absurd this (ha a0 (by simp))
                | nil =>
                  cases b with
                  | cons bhd bs =>
                    have : bhd = .sep := (List.cons.inj hby).1.symm
                    exact absurd this (hb bhd (by simp))
                  | nil =>
                    rcases List.cons.inj hax with ⟨_, rfl⟩
                    rcases List.cons.inj hby with ⟨_, rfl⟩
                    simp [hok₀, hS₃chk, hS₃cfg]
              · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                  (runs_seq hpop1 (runs_seq hpop2
                    (runs_ite_true rfl (runs_seq hpush (runs_ite_true rfl (runs_load _ _ _))))))
                  (runs_while_false (by simp))) (by rw [hS₃chk]; simp)
            · have hnotsep : decide (some x = some Sym.sep) = false :=
                decide_eq_false (fun h => hxsep (Option.some.inj h))
              obtain ⟨r', S', _, hspec', _, hlChk', hlSav', hrestSav, hfr', hrest⟩ :=
                ih ys' { r₀ with a := some x, b := some x } S₃ hflg hS₃chk hS₃cfg
              refine ⟨r', S', fun h => Bool.noConfusion h, ?_, fun _ _ => by simp; omega,
                by simp; omega,
                by rw [hS₃sav] at hlSav'; simp only [List.length_cons] at hlSav' ⊢; omega,
                ?_,
                agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                  (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                    (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr'))) (by decide), ?_⟩
              · intro a b cr yr _ ha hb hax hby
                cases a with
                | nil => exact absurd (List.cons.inj hax).1 hxsep
                | cons a0 as =>
                  cases b with
                  | nil => exact absurd (List.cons.inj hby).1 hxsep
                  | cons bhd bs =>
                    rcases List.cons.inj hax with ⟨rfl, rfl⟩
                    rcases List.cons.inj hby with ⟨hba, rfl⟩
                    subst hba
                    have hih := hspec' as bs cr yr hok₀
                      (fun s hs => ha s (by simp [hs])) (fun s hs => hb s (by simp [hs])) rfl rfl
                    simp only [List.cons.injEq, true_and]
                    exact hih
              · rw [hrestSav, hS₃sav, List.reverse_cons, List.append_assoc]; rfl
              · have hstep := runs_while_true (by simp [hok₀, hflg])
                  (runs_seq hpop1 (runs_seq hpop2
                    (runs_ite_true (by simp) (runs_seq hpush (runs_ite_false hnotsep (runs_noop _ _))))))
                  hrest
                refine runs_mono hstep ?_
                simp only [List.length_cons]
                omega
          · have hneq : (decide (some x = some y) && (some x).isSome) = false := by
              simp [hxy]
            refine ⟨{ r₀ with a := some x, b := some y, ok := false }, S₃,
              fun h => Bool.noConfusion h, ?_, fun _ _ => by rw [hS₃chk]; simp,
              by rw [hS₃chk]; simp,
              by rw [hS₃sav, hS₃chk]; simp,
              by rw [hS₃sav, hS₃cfg, List.reverse_cons]; simp,
              agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
                (agreeExceptW_trans (agreeExceptW_setW _ _ _) (agreeExceptW_setW _ _ _)))
                (by decide), ?_⟩
            · intro a b cr yr _ ha hb hax hby
              have hne : a ≠ b := by
                intro hab; subst hab
                cases a with
                | nil => exact hxy ((List.cons.inj hax).1.trans (List.cons.inj hby).1.symm)
                | cons a0 _ => exact hxy ((List.cons.inj hax).1.trans (List.cons.inj hby).1.symm)
              rw [if_neg hne]
            · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
                (runs_seq hpop1 (runs_seq hpop2
                  (runs_ite_false hneq (runs_seq (runs_ite_true rfl hpush) (runs_load _ _ _)))))
                (runs_while_false (by simp))) (by rw [hS₃chk]; simp)
  obtain ⟨r', S', hokf', hspec', hlt', hlChk', hlSav', hrev', hfr', hr'⟩ :=
    hloop (getW S sCheck) (getW S sCfg) { r with flg := true } S rfl rfl rfl
  refine ⟨r', S', hokf', ?_, hlt', hlChk', hlSav', hrev', hfr',
    runs_mono (runs_seq (runs_load _ r S) hr') (by omega)⟩
  intro e x cr yr hok he hx
  have h1 := hspec' (ofBits (bitEncode e)) (ofBits (bitEncode x)) cr yr hok
    (fun _ hs => mem_ofBits_ne_sep hs) (fun _ hs => mem_ofBits_ne_sep hs)
    (by simpa [encNat, List.append_assoc] using he)
    (by simpa [encNat, List.append_assoc] using hx)
  by_cases hxe : x = e
  · subst hxe; rw [if_pos rfl] at h1; rw [if_pos rfl]; exact h1
  · have hne : ofBits (bitEncode e) ≠ ofBits (bitEncode x) :=
      fun h => hxe (bitEncode_injective (ofBits_injective h)).symm
    rw [if_neg hne] at h1; rw [if_neg hxe]; exact h1

def pCheckTop : Prog :=
  .seq
    (whenOk
      (.seq (peekA sCheck)
        (.while (fun r => r.ok && r.a.isSome)
          (.seq (peekB sCfg)
            (.ite (fun r => decide (r.b = some .endS))
              (.seq (popA sCheck)
                (.ite (fun r => decide (r.a = some .sep)) (peekA sCheck) setOkFalse))
              (.ite (fun r => r.b.isSome)
                (.seq pMatchOneNat (peekA sCheck))
                setOkFalse))))))
    (revMove sSaved sCfg)

lemma runs_pCheckTop (r : Reg) (S : Stk) (hsav : getW S sSaved = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (pat s : List ℕ) (cfgRest : List Sym),
        r.ok = true →
        getW S sCheck = encStack pat →
        getW S sCfg = encStack s ++ .endS :: cfgRest →
        r'.ok = checkTopSpec pat s ∧ getW S' sCfg = encStack s ++ .endS :: cfgRest) ∧
      (getW S' sCheck).length ≤ (getW S sCheck).length ∧
      getW S' sCfg = getW S sCfg ∧
      getW S' sSaved = [] ∧
      AgreeExceptW [sCheck, sCfg, sSaved] S S' ∧
      Runs pCheckTop r S r' S' (32 * (getW S sCheck).length + 14) := by
  have h1 : ∃ r₁ S₁,
      (r.ok = false → r₁.ok = false ∧ S₁ = S) ∧
      (∀ (pat s : List ℕ) (cfgRest : List Sym),
        r.ok = true →
        getW S sCheck = encStack pat →
        getW S sCfg = encStack s ++ .endS :: cfgRest →
        r₁.ok = checkTopSpec pat s) ∧
      (getW S₁ sCheck).length ≤ (getW S sCheck).length ∧
      (getW S₁ sSaved).length ≤ 2 * (getW S sCheck).length ∧
      (getW S₁ sSaved).reverse ++ getW S₁ sCfg = getW S sCfg ∧
      AgreeExceptW [sCheck, sCfg, sSaved] S S₁ ∧
      Runs (whenOk (.seq (peekA sCheck)
          (.while (fun r => r.ok && r.a.isSome)
            (.seq (peekB sCfg)
              (.ite (fun r => decide (r.b = some .endS))
                (.seq (popA sCheck)
                  (.ite (fun r => decide (r.a = some .sep)) (peekA sCheck) setOkFalse))
                (.ite (fun r => r.b.isSome)
                  (.seq pMatchOneNat (peekA sCheck))
                  setOkFalse))))))
        r S r₁ S₁ (24 * (getW S sCheck).length + 10) := by
    cases hok : r.ok with
    | false =>
      exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ _ h => Bool.noConfusion h,
        le_rfl, by rw [hsav]; simp, by rw [hsav]; simp, agreeExceptW_refl _ _,
        runs_mono (runs_whenOk_false hok) (by omega)⟩
    | true =>
      have hloop : ∀ (n : ℕ) (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
          xs.length ≤ n → r₀.a = xs.head? → getW S₀ sCheck = xs →
          ∃ r' S',
            (r₀.ok = false → r'.ok = false ∧ S' = S₀) ∧
            (∀ (pat s : List ℕ) (cfgRest : List Sym),
              r₀.ok = true →
              xs = encStack pat →
              getW S₀ sCfg = encStack s ++ .endS :: cfgRest →
              r'.ok = checkTopSpec pat s) ∧
            (getW S' sCheck).length ≤ xs.length ∧
            (getW S' sSaved).length ≤ (getW S₀ sSaved).length + 2 * (xs.length - (getW S' sCheck).length) ∧
            (getW S' sSaved).reverse ++ getW S' sCfg = (getW S₀ sSaved).reverse ++ getW S₀ sCfg ∧
            AgreeExceptW [sCheck, sCfg, sSaved] S₀ S' ∧
            Runs (.while (fun r => r.ok && r.a.isSome)
                (.seq (peekB sCfg)
                  (.ite (fun r => decide (r.b = some .endS))
                    (.seq (popA sCheck)
                      (.ite (fun r => decide (r.a = some .sep)) (peekA sCheck) setOkFalse))
                    (.ite (fun r => r.b.isSome)
                      (.seq pMatchOneNat (peekA sCheck))
                      setOkFalse))))
              r₀ S₀ r' S' (24 * (xs.length - (getW S' sCheck).length) + 8) := by
        intro n
        induction n with
        | zero =>
          intro xs r₀ S₀ hlen ha hChk
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
          subst hnil
          refine ⟨r₀, S₀, fun h => ⟨h, rfl⟩, ?_, by simp [hChk], by simp, rfl,
            agreeExceptW_refl _ _, runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
          intro pat s _ hok₀ hpat _
          cases pat with
          | nil => exact hok₀
          | cons e es =>
            have : (encStack (e :: es)).length = 0 := by rw [← hpat]; rfl
            simp [encStack, encNat] at this
        | succ n ih =>
          intro xs r₀ S₀ hlen ha hChk
          cases xs with
          | nil => exact ih [] r₀ S₀ (Nat.zero_le _) ha hChk
          | cons x rest =>
            cases hok₀ : r₀.ok with
            | false =>
              exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ _ h => Bool.noConfusion h,
                by simp [hChk], by simp, rfl, agreeExceptW_refl _ _,
                runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
            | true =>
              have hpeekB := runs_peekB sCfg r₀ S₀
              cases hcfg : (getW S₀ sCfg).head? with
              | none =>
                have hnilCfg : getW S₀ sCfg = [] := List.head?_eq_none_iff.mp hcfg
                rw [hcfg] at hpeekB
                refine ⟨{ r₀ with b := none, ok := false }, S₀, fun h => Bool.noConfusion h, ?_,
                  by simp [hChk], by simp, rfl, agreeExceptW_refl _ _, ?_⟩
                · intro _ s cfgRest _ _ hs
                  rw [hs] at hnilCfg
                  have : (encStack s ++ .endS :: cfgRest).length = 0 := by rw [hnilCfg]; rfl
                  simp at this
                · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                    (runs_seq hpeekB (runs_ite_false rfl
                      (runs_ite_false rfl (runs_load _ _ _))))
                    (runs_while_false (by simp))) (by rw [hChk]; omega)
              | some bsym =>
                cases bsym with
                | endS =>
                  rw [hcfg] at hpeekB
                  set S₁ := setW S₀ sCheck rest
                  have hpop := runs_popA_cons sCheck { r₀ with b := some .endS } S₀ hChk
                  have hS₁cfg : getW S₁ sCfg = getW S₀ sCfg := getW_setW_ne _ (by decide) _
                  have hS₁sav : getW S₁ sSaved = getW S₀ sSaved := getW_setW_ne _ (by decide) _
                  have hS₁chk : getW S₁ sCheck = rest := getW_setW_self _ _ _
                  cases x with
                  | sep =>
                    have hpeekA := runs_peekA_eq sCheck { r₀ with b := some .endS, a := some .sep } S₁ hS₁chk
                    obtain ⟨r', S', _, hspec', hlChk', hlSav', hrev', hfr', hrest⟩ :=
                      ih rest { r₀ with b := some .endS, a := rest.head? } S₁ (by simp at hlen; omega) rfl hS₁chk
                    refine ⟨r', S', fun h => Bool.noConfusion h, ?_, by simp; omega,
                      by rw [hS₁sav] at hlSav'; simp only [List.length_cons]; omega,
                      by rw [hrev', hS₁sav, hS₁cfg],
                      agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr') (by decide), ?_⟩
                    · intro pat s cfgRest _ hpat hs
                      cases pat with
                      | nil => simp [encStack] at hpat
                      | cons e es =>
                        have hsNil : s = [] := by
                          cases s with
                          | nil => rfl
                          | cons s0 ss =>
                            have hhd : (encStack (s0 :: ss) ++ .endS :: cfgRest).head? = some .endS := by
                              rw [← hs]; exact hcfg
                            cases henc : encStack (s0 :: ss) with
                            | nil =>
                              have : (encStack (s0 :: ss)).length = 0 := by rw [henc]; rfl
                              simp [encStack, encNat] at this
                            | cons c cs =>
                              rw [henc] at hhd
                              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                              exact absurd hhd (mem_encStack_ne_endS (by rw [henc]; simp))
                        subst hsNil
                        have he0 : e = 0 := by
                          cases hbe : bitEncode e with
                          | nil => exact bitEncode_injective hbe
                          | cons bit bs =>
                            have h1 : encStack (e :: es) = bitToSym bit :: (ofBits bs ++ .sep :: encStack es) := by
                              simp [encStack, encNat, hbe]
                            rw [h1] at hpat
                            have : bitToSym bit = .sep := (List.cons.inj hpat).1.symm
                            cases bit <;> cases this
                        subst he0
                        have hrest_eq : rest = encStack es := by
                          change Sym.sep :: rest = Sym.sep :: encStack es at hpat
                          exact (List.cons.inj hpat).2
                        have hih := hspec' es [] cfgRest hok₀ hrest_eq (hS₁cfg.trans hs)
                        simpa [checkTopSpec] using hih
                    · have hstep := runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpeekB (runs_ite_true rfl
                          (runs_seq hpop (runs_ite_true rfl hpeekA)))) hrest
                      refine runs_mono hstep ?_
                      simp only [List.length_cons]
                      omega
                  | b0 =>
                    refine ⟨{ r₀ with b := some .endS, a := some .b0, ok := false }, S₁,
                      fun h => Bool.noConfusion h, ?_, by rw [hS₁chk]; simp,
                      by rw [hS₁sav, hS₁chk]; omega, by rw [hS₁sav, hS₁cfg],
                      agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
                    · intro pat s cfgRest _ hpat hs
                      cases pat with
                      | nil => simp [encStack] at hpat
                      | cons e es =>
                        have hsNil : s = [] := by
                          cases s with
                          | nil => rfl
                          | cons s0 ss =>
                            have hhd : (encStack (s0 :: ss) ++ .endS :: cfgRest).head? = some .endS := by
                              rw [← hs]; exact hcfg
                            cases henc : encStack (s0 :: ss) with
                            | nil =>
                              have : (encStack (s0 :: ss)).length = 0 := by rw [henc]; rfl
                              simp [encStack, encNat] at this
                            | cons c cs =>
                              rw [henc] at hhd
                              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                              exact absurd hhd (mem_encStack_ne_endS (by rw [henc]; simp))
                        subst hsNil
                        have hne0 : e ≠ 0 := by
                          intro h0; subst h0
                          change Sym.b0 :: rest = Sym.sep :: encStack es at hpat
                          cases hpat
                        simp [checkTopSpec, Ne.symm hne0]
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpeekB (runs_ite_true rfl
                          (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))))
                        (runs_while_false (by simp))) (by rw [hS₁chk]; simp only [List.length_cons]; omega)
                  | b1 =>
                    refine ⟨{ r₀ with b := some .endS, a := some .b1, ok := false }, S₁,
                      fun h => Bool.noConfusion h, ?_, by rw [hS₁chk]; simp,
                      by rw [hS₁sav, hS₁chk]; omega, by rw [hS₁sav, hS₁cfg],
                      agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
                    · intro pat s cfgRest _ hpat hs
                      cases pat with
                      | nil => simp [encStack] at hpat
                      | cons e es =>
                        have hsNil : s = [] := by
                          cases s with
                          | nil => rfl
                          | cons s0 ss =>
                            have hhd : (encStack (s0 :: ss) ++ .endS :: cfgRest).head? = some .endS := by
                              rw [← hs]; exact hcfg
                            cases henc : encStack (s0 :: ss) with
                            | nil =>
                              have : (encStack (s0 :: ss)).length = 0 := by rw [henc]; rfl
                              simp [encStack, encNat] at this
                            | cons c cs =>
                              rw [henc] at hhd
                              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                              exact absurd hhd (mem_encStack_ne_endS (by rw [henc]; simp))
                        subst hsNil
                        have hne0 : e ≠ 0 := by
                          intro h0; subst h0
                          change Sym.b1 :: rest = Sym.sep :: encStack es at hpat
                          cases hpat
                        simp [checkTopSpec, Ne.symm hne0]
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpeekB (runs_ite_true rfl
                          (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))))
                        (runs_while_false (by simp))) (by rw [hS₁chk]; simp only [List.length_cons]; omega)
                  | endS =>
                    refine ⟨{ r₀ with b := some .endS, a := some .endS, ok := false }, S₁,
                      fun h => Bool.noConfusion h, ?_, by rw [hS₁chk]; simp,
                      by rw [hS₁sav, hS₁chk]; omega, by rw [hS₁sav, hS₁cfg],
                      agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
                    · intro pat _ _ _ hpat _
                      have hmem : .endS ∈ encStack pat := by rw [← hpat]; simp
                      exact absurd rfl (mem_encStack_ne_endS hmem)
                    · exact runs_mono (runs_while_true (by simp [hok₀, ha])
                        (runs_seq hpeekB (runs_ite_true rfl
                          (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))))
                        (runs_while_false (by simp))) (by rw [hS₁chk]; simp only [List.length_cons]; omega)
                | b0 | b1 | sep =>
                  have hnotEnd : decide ((getW S₀ sCfg).head? = some Sym.endS) = false := by
                    rw [hcfg]; decide
                  have hsome : ((getW S₀ sCfg).head?).isSome = true := by rw [hcfg]; rfl
                  obtain ⟨r₁, S₁, _, hspec₁, hlt₁, hlChk₁, hlSav₁, hrev₁, hfr₁, hr₁⟩ :=
                    runs_pMatchOneNat { r₀ with b := (getW S₀ sCfg).head? } S₀
                  rw [hChk] at hlt₁ hlChk₁ hlSav₁ hr₁
                  have hlt' : (getW S₁ sCheck).length < (x :: rest).length := hlt₁ hok₀ (by simp)
                  have hpeekA := runs_peekA sCheck r₁ S₁
                  obtain ⟨r', S', hokf', hspec', hlChk', hlSav', hrev', hfr', hrest⟩ :=
                    ih (getW S₁ sCheck) { r₁ with a := (getW S₁ sCheck).head? } S₁
                      (by omega) rfl rfl
                  refine ⟨r', S', fun h => Bool.noConfusion h, ?_, by omega, by omega,
                    hrev'.trans hrev₁,
                    agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr') (by decide), ?_⟩
                  · intro pat s cfgRest _ hpat hs
                    cases pat with
                    | nil => simp [encStack] at hpat
                    | cons e es =>
                      cases s with
                      | nil =>
                        simp [encStack] at hs
                        rw [hs] at hcfg
                        simp at hcfg
                      | cons s0 ss =>
                        have hm := hspec₁ e s0 (encStack es) (encStack ss ++ .endS :: cfgRest)
                          hok₀ (hChk.trans (by simpa [encStack] using hpat))
                          (by simpa [encStack, List.append_assoc] using hs)
                        by_cases hse : s0 = e
                        · rw [if_pos hse] at hm
                          have hih := hspec' es ss cfgRest hm.1 hm.2.1 hm.2.2
                          simpa [checkTopSpec, hse] using hih
                        · rw [if_neg hse] at hm
                          have hf := (hokf' hm).1
                          simpa [checkTopSpec, hse] using hf
                  · have hstep := runs_while_true (by simp [hok₀, ha])
                      (runs_seq hpeekB (runs_ite_false hnotEnd
                        (runs_ite_true hsome (runs_seq hr₁ hpeekA)))) hrest
                    exact runs_mono hstep (by omega)
      obtain ⟨r₁, S₁, _, hspec₁, hlChk₁, hlSav₁, hrev₁, hfr₁, hr₁⟩ :=
        hloop (getW S sCheck).length (getW S sCheck) { r with a := (getW S sCheck).head? } S
          le_rfl rfl rfl
      rw [hsav] at hlSav₁ hrev₁
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] at hlSav₁ hrev₁
      exact ⟨r₁, S₁, fun h => Bool.noConfusion h, fun pat s cr _ hp hs => hspec₁ pat s cr hok hp hs,
        hlChk₁, by omega, hrev₁, hfr₁,
        runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA sCheck r S) hr₁)) (by omega)⟩
  obtain ⟨r₁, S₁, hok₁f, hspec₁, hlChk₁, hlSav₁, hrev₁, hfr₁, hr₁⟩ := h1
  obtain ⟨r₂, S₂, hok₂, hSav₂, hCfg₂, hfr₂, hr₂⟩ := runs_revMove sSaved sCfg (by decide) r₁ S₁
  have hChk₂ : getW S₂ sCheck = getW S₁ sCheck := hfr₂.2 sCheck (by decide)
  have hCfg₂' : getW S₂ sCfg = getW S sCfg := hCfg₂.trans hrev₁
  refine ⟨r₂, S₂, fun hf => hok₂.trans (hok₁f hf).1, ?_, by rw [hChk₂]; exact hlChk₁,
    hCfg₂', hSav₂, agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by decide),
    runs_mono (runs_seq hr₁ hr₂) (by omega)⟩
  intro pat s cfgRest hok hpat hs
  exact ⟨hok₂.trans (hspec₁ pat s cfgRest hok hpat hs), hCfg₂'.trans hs⟩

/- ### 5.4 Drop cells (`pPopOneNat`, `pDropCells`) and move remaining stack (`pMoveOneStack`) -/

def pPopOneNat : Prog :=
  .seq (setFlg true)
    (.while (fun r => r.flg)
      (.seq (peekA sCfg)
        (.ite (fun r => decide (r.a = some .endS) || r.a.isNone)
          (setFlg false)
          (.seq (popA sCfg)
            (.ite (fun r => decide (r.a = some .sep)) (setFlg false) .noop)))))

lemma runs_pPopOneNat (r : Reg) (S : Stk) :
    ∃ r' S',
      r'.ok = r.ok ∧
      (∀ (x : ℕ) (rest : List Sym),
        getW S sCfg = encNat x ++ rest → getW S' sCfg = rest) ∧
      ((getW S sCfg).head?.isSome = true →
        (getW S sCfg).head? ≠ some .endS →
        (getW S' sCfg).length < (getW S sCfg).length) ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length ∧
      AgreeExceptW [sCfg] S S' ∧
      Runs pPopOneNat r S r' S' (7 * ((getW S sCfg).length - (getW S' sCfg).length) + 8) := by
  have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
      r₀.flg = true → getW S₀ sCfg = xs →
      ∃ r' S',
        r'.ok = r₀.ok ∧
        (∀ (a rest : List Sym),
          (∀ s ∈ a, s ≠ .sep ∧ s ≠ .endS) →
          xs = a ++ .sep :: rest → getW S' sCfg = rest) ∧
        (xs.head?.isSome = true → xs.head? ≠ some .endS → (getW S' sCfg).length < xs.length) ∧
        (getW S' sCfg).length ≤ xs.length ∧
        AgreeExceptW [sCfg] S₀ S' ∧
        Runs (.while (fun r => r.flg)
            (.seq (peekA sCfg)
              (.ite (fun r => decide (r.a = some .endS) || r.a.isNone)
                (setFlg false)
                (.seq (popA sCfg)
                  (.ite (fun r => decide (r.a = some .sep)) (setFlg false) .noop)))))
          r₀ S₀ r' S' (7 * (xs.length - (getW S' sCfg).length) + 7) := by
    intro xs
    induction xs with
    | nil =>
      intro r₀ S₀ hflg hCfg
      have hpeek := runs_peekA_eq sCfg r₀ S₀ hCfg
      refine ⟨{ r₀ with a := none, flg := false }, S₀, rfl, ?_, by simp, by simp [hCfg],
        agreeExceptW_refl _ _, ?_⟩
      · intro a _ _ ha; cases a <;> simp at ha
      · exact runs_mono (runs_while_true hflg
          (runs_seq hpeek (runs_ite_true rfl (runs_load _ _ _)))
          (runs_while_false rfl)) (by omega)
    | cons x rest ih =>
      intro r₀ S₀ hflg hCfg
      have hpeek := runs_peekA_eq sCfg r₀ S₀ hCfg
      cases x with
      | endS =>
        refine ⟨{ r₀ with a := some .endS, flg := false }, S₀, rfl, ?_, by simp, by simp [hCfg],
          agreeExceptW_refl _ _, ?_⟩
        · intro a _ ha hax
          cases a with
          | nil => simp at hax
          | cons a0 _ => exact absurd (List.cons.inj hax).1.symm (ha a0 (by simp)).2
        · exact runs_mono (runs_while_true hflg
            (runs_seq hpeek (runs_ite_true rfl (runs_load _ _ _)))
            (runs_while_false rfl)) (by omega)
      | sep =>
        set S₁ := setW S₀ sCfg rest
        have hpop := runs_popA_cons sCfg { r₀ with a := some .sep } S₀ hCfg
        have hS₁ : getW S₁ sCfg = rest := getW_setW_self _ _ _
        refine ⟨{ r₀ with a := some .sep, flg := false }, S₁, rfl, ?_,
          fun _ _ => by rw [hS₁]; simp, by rw [hS₁]; simp, agreeExceptW_setW _ _ _, ?_⟩
        · intro a rrest ha hax
          cases a with
          | nil => rcases List.cons.inj hax with ⟨_, rfl⟩; exact hS₁
          | cons a0 _ => exact absurd (List.cons.inj hax).1.symm (ha a0 (by simp)).1
        · exact runs_mono (runs_while_true hflg
            (runs_seq hpeek (runs_ite_false rfl (runs_seq hpop (runs_ite_true rfl (runs_load _ _ _)))))
            (runs_while_false rfl)) (by rw [hS₁]; simp)
      | b0 | b1 =>
        set S₁ := setW S₀ sCfg rest
        have hpop := runs_popA_cons sCfg { r₀ with a := (getW S₀ sCfg).head? } S₀ hCfg
        have hS₁ : getW S₁ sCfg = rest := getW_setW_self _ _ _
        have hcond1 : (decide ((getW S₀ sCfg).head? = some Sym.endS) || (getW S₀ sCfg).head?.isNone) = false := by
          rw [hCfg]; rfl
        have hnotsep : decide ((getW S₀ sCfg).head? = some Sym.sep) = false := by
          rw [hCfg]; rfl
        obtain ⟨r', S', hok', hspec', _, hlCfg', hfr', hrest⟩ :=
          ih { r₀ with a := (getW S₀ sCfg).head? } S₁ hflg hS₁
        refine ⟨r', S', hok', ?_, fun _ _ => by simp; omega, by simp; omega,
          agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr') (by decide), ?_⟩
        · intro a rrest ha hax
          cases a with
          | nil =>
            have h1 := (List.cons.inj hax).1
            cases h1
          | cons a0 as =>
            rcases List.cons.inj hax with ⟨_, rfl⟩
            exact hspec' as rrest (fun s hs => ha s (by simp [hs])) rfl
        · have hpop' : Runs (popA sCfg) { r₀ with a := (getW S₀ sCfg).head? } S₀
              { r₀ with a := (getW S₀ sCfg).head? } S₁ 1 := by
            rw [hCfg] at hpop ⊢; exact hpop
          have hstep := runs_while_true hflg
            (runs_seq (runs_peekA sCfg r₀ S₀)
              (runs_ite_false hcond1 (runs_seq hpop' (runs_ite_false hnotsep (runs_noop _ _)))))
            hrest
          refine runs_mono hstep ?_
          simp only [List.length_cons]
          omega
  obtain ⟨r', S', hok', hspec', hlt', hlCfg', hfr', hr'⟩ :=
    hloop (getW S sCfg) { r with flg := true } S rfl rfl
  refine ⟨r', S', hok', ?_, hlt', hlCfg', hfr',
    runs_mono (runs_seq (runs_load _ r S) hr') (by omega)⟩
  intro x rest hx
  exact hspec' (ofBits (bitEncode x)) rest
    (fun s hs => ⟨mem_ofBits_ne_sep hs, mem_ofBits_ne_endS hs⟩)
    (by simpa [encNat, List.append_assoc] using hx)

def pDropCells : Prog :=
  whenOk
    (.seq (peekA sDrop)
      (.seq (peekB sCfg)
        (.while (fun r => r.a.isSome && r.b.isSome && !(decide (r.b = some .endS)))
          (.seq pPopOneNat
            (.seq (decBinary sDrop sTmp1)
              (.seq (peekA sDrop) (peekB sCfg)))))))

lemma runs_pDropCells (r : Reg) (S : Stk) (ht1 : getW S sTmp1 = []) :
    ∃ r' S',
      r'.ok = r.ok ∧
      (∀ (d : ℕ) (s : List ℕ) (cfgRest : List Sym),
        r.ok = true →
        getW S sDrop = ofBits (bitEncode d) →
        getW S sCfg = encStack s ++ .endS :: cfgRest →
        getW S' sCfg = encStack (s.drop d) ++ .endS :: cfgRest) ∧
      (getW S' sDrop).length ≤ (getW S sDrop).length ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length ∧
      getW S' sTmp1 = [] ∧
      AgreeExceptW [sDrop, sCfg, sTmp1] S S' ∧
      Runs pDropCells r S r' S'
        ((11 * (getW S sDrop).length + 30) * (getW S sCfg).length + 10) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, hok, fun _ _ _ h => Bool.noConfusion h, le_rfl, le_rfl, ht1,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (cs : List Sym) (r₀ : Reg) (S₀ : Stk),
        cs.length ≤ n → r₀.ok = true →
        r₀.a = (getW S₀ sDrop).head? → r₀.b = cs.head? →
        getW S₀ sCfg = cs → getW S₀ sTmp1 = [] →
        ∃ r' S',
          r'.ok = true ∧
          (∀ (d : ℕ) (s : List ℕ) (cfgRest : List Sym),
            getW S₀ sDrop = ofBits (bitEncode d) →
            cs = encStack s ++ .endS :: cfgRest →
            getW S' sCfg = encStack (s.drop d) ++ .endS :: cfgRest) ∧
          (getW S' sDrop).length ≤ (getW S₀ sDrop).length ∧
          (getW S' sCfg).length ≤ cs.length ∧
          getW S' sTmp1 = [] ∧
          AgreeExceptW [sDrop, sCfg, sTmp1] S₀ S' ∧
          Runs (.while (fun r => r.a.isSome && r.b.isSome && !(decide (r.b = some .endS)))
              (.seq pPopOneNat
                (.seq (decBinary sDrop sTmp1)
                  (.seq (peekA sDrop) (peekB sCfg)))))
            r₀ S₀ r' S' ((11 * (getW S₀ sDrop).length + 30) * cs.length + 1) := by
      intro n
      induction n with
      | zero =>
        intro cs r₀ S₀ hlen hok₀ ha hb hCfg hT1
        have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨r₀, S₀, hok₀, ?_, le_rfl, by simp [hCfg], hT1, agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hb])) (by omega)⟩
        intro _ s cfgRest _ hs
        have : (encStack s ++ .endS :: cfgRest).length = 0 := by rw [← hs]; rfl
        simp at this
      | succ n ih =>
        intro cs r₀ S₀ hlen hok₀ ha hb hCfg hT1
        by_cases hcond : (r₀.a.isSome && r₀.b.isSome && !(decide (r₀.b = some .endS))) = true
        · have hb_some : cs.head?.isSome = true := by
            rw [← hb]; simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
          have hb_ne : cs.head? ≠ some .endS := by
            rw [← hb]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
            exact hcond.2
          obtain ⟨r₁, S₁, hok₁, hpopSpec, hlt₁, hlCfg₁, hfr₁, hr₁⟩ := runs_pPopOneNat r₀ S₀
          rw [hCfg] at hlt₁ hlCfg₁ hr₁
          have hlt' : (getW S₁ sCfg).length < cs.length := hlt₁ hb_some hb_ne
          have hS₁drop : getW S₁ sDrop = getW S₀ sDrop := hfr₁.2 sDrop (by decide)
          have hS₁t1 : getW S₁ sTmp1 = [] := (hfr₁.2 sTmp1 (by decide)).trans hT1
          obtain ⟨r₂, S₂, hok₂, hDrop₂, hT1₂, hfr₂, hr₂⟩ :=
            runs_decBinary sDrop sTmp1 (by decide) r₁ S₁ hS₁t1
          have hS₂cfg : getW S₂ sCfg = getW S₁ sCfg := hfr₂.2 sCfg (by decide)
          have hpeekA := runs_peekA sDrop r₂ S₂
          have hpeekB := runs_peekB sCfg { r₂ with a := (getW S₂ sDrop).head? } S₂
          obtain ⟨r', S', hok', hspec', hlDrop', hlCfg', hT1', hfr', hrest⟩ :=
            ih (getW S₂ sCfg) { r₂ with a := (getW S₂ sDrop).head?, b := (getW S₂ sCfg).head? } S₂
              (by rw [hS₂cfg]; omega) (hok₂.trans (hok₁.trans hok₀)) rfl rfl rfl hT1₂
          have hDrop2_le : (getW S₂ sDrop).length ≤ (getW S₀ sDrop).length := by
            rw [hDrop₂, hS₁drop]; exact decLE_length_le _
          refine ⟨r', S', hok', ?_, hlDrop'.trans hDrop2_le, by rw [hS₂cfg] at hlCfg'; omega, hT1',
            agreeExceptW_mono (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ hfr')) (by decide), ?_⟩
          · intro d s cfgRest hd hs
            cases d with
            | zero =>
              change getW S₀ sDrop = [] at hd
              rw [hd] at ha
              simp [ha] at hcond
            | succ d' =>
              cases s with
              | nil =>
                simp [encStack] at hs
                rw [hs] at hb_ne
                exact absurd rfl hb_ne
              | cons s0 ss =>
                have hcfg1 : getW S₁ sCfg = encStack ss ++ .endS :: cfgRest :=
                  hpopSpec s0 (encStack ss ++ .endS :: cfgRest)
                    (hCfg.trans (by simpa [encStack, List.append_assoc] using hs))
                have hdrop2 : getW S₂ sDrop = ofBits (bitEncode d') := by
                  rw [hDrop₂, hS₁drop, hd]; exact decLE_ofBits_encodeNat d'
                exact hspec' d' ss cfgRest hdrop2 (hS₂cfg.trans hcfg1)
          · rw [hS₁drop] at hr₂
            have hlen2 : (getW S₂ sCfg).length = (getW S₁ sCfg).length := congrArg List.length hS₂cfg
            rw [hlen2] at hrest
            have hstep := runs_while_true hcond
              (runs_seq hr₁ (runs_seq hr₂ (runs_seq hpeekA hpeekB))) hrest
            refine runs_mono hstep ?_
            have hdiff : (getW S₁ sCfg).length + (cs.length - (getW S₁ sCfg).length) = cs.length := by omega
            have hmul1 : (11 * (getW S₂ sDrop).length + 30) * (getW S₁ sCfg).length ≤
                (11 * (getW S₀ sDrop).length + 30) * (getW S₁ sCfg).length :=
              Nat.mul_le_mul_right _ (by omega)
            have hmul2 : 11 * (getW S₀ sDrop).length + 7 * (cs.length - (getW S₁ sCfg).length) + 23 ≤
                (11 * (getW S₀ sDrop).length + 30) * (cs.length - (getW S₁ sCfg).length) := by
              have hge1 : 1 ≤ cs.length - (getW S₁ sCfg).length := by omega
              have h3 : (11 * (getW S₀ sDrop).length + 23) * 1 ≤
                  (11 * (getW S₀ sDrop).length + 23) * (cs.length - (getW S₁ sCfg).length) :=
                Nat.mul_le_mul_left _ hge1
              have h4 : (11 * (getW S₀ sDrop).length + 30) * (cs.length - (getW S₁ sCfg).length) =
                  (11 * (getW S₀ sDrop).length + 23) * (cs.length - (getW S₁ sCfg).length) +
                  7 * (cs.length - (getW S₁ sCfg).length) := by ring
              omega
            have hdiff2 : (cs.length - (getW S₁ sCfg).length) + (getW S₁ sCfg).length = cs.length := by omega
            have hdist :
                (11 * (getW S₀ sDrop).length + 30) * (cs.length - (getW S₁ sCfg).length) +
                (11 * (getW S₀ sDrop).length + 30) * (getW S₁ sCfg).length =
                (11 * (getW S₀ sDrop).length + 30) * cs.length := by
              rw [← Nat.mul_add, hdiff2]
            omega
        · have hcondf : (r₀.a.isSome && r₀.b.isSome && !(decide (r₀.b = some .endS))) = false :=
            Bool.eq_false_iff.mpr hcond
          refine ⟨r₀, S₀, hok₀, ?_, le_rfl, by simp [hCfg], hT1, agreeExceptW_refl _ _,
            runs_mono (runs_while_false hcondf) (by omega)⟩
          intro d s cfgRest hd hs
          cases d with
          | zero => simpa using hCfg.trans hs
          | succ d' =>
            cases s with
            | nil => simpa using hCfg.trans hs
            | cons s0 ss =>
              have ha_some : r₀.a.isSome = true := by
                rw [ha, hd]
                have hne : bitEncode (d' + 1) ≠ [] := by
                  intro h0
                  have : d' + 1 = 0 := bitEncode_injective h0
                  omega
                cases hbe : bitEncode (d' + 1) with
                | nil => exact absurd hbe hne
                | cons _ _ => simp
              have hcs_ne : cs.head? ≠ some .endS ∧ cs.head?.isSome = true := by
                rw [hs]
                cases henc : encStack (s0 :: ss) with
                | nil =>
                  have : (encStack (s0 :: ss)).length = 0 := by rw [henc]; rfl
                  simp [encStack, encNat] at this
                | cons c cs' =>
                  have hne : c ≠ .endS := mem_encStack_ne_endS (by rw [henc]; simp)
                  simp [hne]
              rw [ha_some, hb, hcs_ne.2, decide_eq_false hcs_ne.1] at hcondf
              cases hcondf
    have hpeekA := runs_peekA sDrop r S
    have hpeekB := runs_peekB sCfg { r with a := (getW S sDrop).head? } S
    obtain ⟨r', S', hok', hspec', hlDrop', hlCfg', hT1', hfr', hr'⟩ :=
      hloop (getW S sCfg).length (getW S sCfg)
        { r with a := (getW S sDrop).head?, b := (getW S sCfg).head? } S
        le_rfl hok rfl rfl rfl ht1
    exact ⟨r', S', hok', fun d s cr _ hd hs => hspec' d s cr hd hs,
      hlDrop', hlCfg', hT1', hfr',
      runs_mono (runs_whenOk_true hok (runs_seq hpeekA (runs_seq hpeekB hr'))) (by omega)⟩

def pMoveOneStack : Prog :=
  whenOk
    (.seq (setFlg true)
      (.while (fun r => r.ok && r.flg)
        (.seq (popA sCfg)
          (.ite (fun r => r.a.isSome)
            (.seq (pushW sCfgRev (fun r => r.a.getD .b0))
              (.ite (fun r => decide (r.a = some .endS)) (setFlg false) .noop))
            setOkFalse))))

lemma runs_pMoveOneStack (r : Reg) (S : Stk) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (s : List ℕ) (cfgRest : List Sym),
        r.ok = true →
        getW S sCfg = encStack s ++ .endS :: cfgRest →
        r'.ok = true ∧ getW S' sCfg = cfgRest ∧
        getW S' sCfgRev = (encStack s ++ [Sym.endS]).reverse ++ getW S sCfgRev) ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length ∧
      (getW S' sCfg).length + (getW S' sCfgRev).length = (getW S sCfg).length + (getW S sCfgRev).length ∧
      AgreeExceptW [sCfg, sCfgRev] S S' ∧
      Runs pMoveOneStack r S r' S' (7 * ((getW S sCfg).length - (getW S' sCfg).length) + 10) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ h => Bool.noConfusion h, le_rfl, rfl,
      agreeExceptW_refl _ _, runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (xs : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.ok = true → r₀.flg = true → getW S₀ sCfg = xs →
        ∃ r' S',
          (∀ (a cfgRest : List Sym),
            (∀ y ∈ a, y ≠ .endS) →
            xs = a ++ .endS :: cfgRest →
            r'.ok = true ∧ getW S' sCfg = cfgRest ∧
            getW S' sCfgRev = (a ++ [Sym.endS]).reverse ++ getW S₀ sCfgRev) ∧
          (getW S' sCfg).length ≤ xs.length ∧
          (getW S' sCfg).length + (getW S' sCfgRev).length = xs.length + (getW S₀ sCfgRev).length ∧
          AgreeExceptW [sCfg, sCfgRev] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.flg)
              (.seq (popA sCfg)
                (.ite (fun r => r.a.isSome)
                  (.seq (pushW sCfgRev (fun r => r.a.getD .b0))
                    (.ite (fun r => decide (r.a = some .endS)) (setFlg false) .noop))
                  setOkFalse)))
            r₀ S₀ r' S' (7 * (xs.length - (getW S' sCfg).length) + 7) := by
      intro xs
      induction xs with
      | nil =>
        intro r₀ S₀ hok₀ hflg hCfg
        set S₁ := setW S₀ sCfg []
        have hpop := runs_popA_nil sCfg r₀ S₀ hCfg
        have hS₁cfg : getW S₁ sCfg = [] := getW_setW_self _ _ _
        have hS₁rev : getW S₁ sCfgRev = getW S₀ sCfgRev := getW_setW_ne S₀ (by decide) _
        refine ⟨{ r₀ with a := none, ok := false }, S₁, ?_,
          by rw [hS₁cfg], by rw [hS₁cfg, hS₁rev],
          agreeExceptW_mono (agreeExceptW_setW _ _ _) (by decide), ?_⟩
        · intro a _ _ ha; cases a <;> simp at ha
        · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
            (runs_seq hpop (runs_ite_false rfl (runs_load _ _ _)))
            (runs_while_false (by simp))) (by omega)
      | cons x rest ih =>
        intro r₀ S₀ hok₀ hflg hCfg
        set S₁ := setW S₀ sCfg rest
        set S₂ := setW S₁ sCfgRev (x :: getW S₀ sCfgRev)
        have hpop := runs_popA_cons sCfg r₀ S₀ hCfg
        have hpush := runs_pushW_eq sCfgRev (fun r => r.a.getD .b0)
          { r₀ with a := some x } S₁ rfl (getW_setW_ne S₀ (by decide) _)
        have hS₂cfg : getW S₂ sCfg = rest := (getW_setW_ne S₁ (by decide) _).trans (getW_setW_self _ _ _)
        have hS₂rev : getW S₂ sCfgRev = x :: getW S₀ sCfgRev := getW_setW_self _ _ _
        by_cases hx : x = .endS
        · subst hx
          refine ⟨{ r₀ with a := some .endS, flg := false }, S₂, ?_,
            by rw [hS₂cfg]; simp, by rw [hS₂cfg, hS₂rev]; simp; omega,
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_setW _ _ _)) (by decide), ?_⟩
          · intro a cr ha hax
            cases a with
            | nil =>
              rcases List.cons.inj hax with ⟨_, rfl⟩
              exact ⟨hok₀, hS₂cfg, by simp [hS₂rev]⟩
            | cons a0 _ => exact absurd (List.cons.inj hax).1.symm (ha a0 (by simp))
          · exact runs_mono (runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_true rfl (runs_seq hpush (runs_ite_true rfl (runs_load _ _ _)))))
              (runs_while_false (by simp))) (by rw [hS₂cfg]; simp)
        · have hnotEnd : decide (some x = some Sym.endS) = false :=
            decide_eq_false (fun h => hx (Option.some.inj h))
          obtain ⟨r', S', hspec', hlCfg', hsum', hfr', hrest⟩ :=
            ih { r₀ with a := some x } S₂ hok₀ hflg hS₂cfg
          refine ⟨r', S', ?_, by simp; omega,
            by rw [hS₂rev] at hsum'; simp only [List.length_cons] at hsum' ⊢; omega,
            agreeExceptW_mono (agreeExceptW_trans (agreeExceptW_setW _ _ _)
              (agreeExceptW_trans (agreeExceptW_setW _ _ _) hfr')) (by decide), ?_⟩
          · intro a cr ha hax
            cases a with
            | nil => exact absurd (List.cons.inj hax).1 hx
            | cons a0 as =>
              rcases List.cons.inj hax with ⟨rfl, rfl⟩
              obtain ⟨h1, h2, h3⟩ := hspec' as cr (fun y hy => ha y (by simp [hy])) rfl
              refine ⟨h1, h2, ?_⟩
              rw [h3, hS₂rev]
              simp [List.reverse_append]
          · have hstep := runs_while_true (by simp [hok₀, hflg])
              (runs_seq hpop (runs_ite_true rfl (runs_seq hpush (runs_ite_false hnotEnd (runs_noop _ _)))))
              hrest
            refine runs_mono hstep ?_
            simp only [List.length_cons]
            omega
    obtain ⟨r', S', hspec', hlCfg', hsum', hfr', hr'⟩ :=
      hloop (getW S sCfg) { r with flg := true } S hok rfl rfl
    refine ⟨r', S', fun h => Bool.noConfusion h, ?_, hlCfg', hsum', hfr',
      runs_mono (runs_whenOk_true hok (runs_seq (runs_load _ r S) hr')) (by omega)⟩
    intro s cr _ hs
    exact hspec' (encStack s) cr (fun _ hy => mem_encStack_ne_endS hy) hs

/- ### 5.5 Single stack operation (`pOneOp`) and all operations in a row (`pApplyOps`) -/

def pOneOp : Prog :=
  .seq (undelimitFwd sRow sOp sTmp2)
    (.seq (undelimitFwd sOp sTmp1 sTmp2)
      (.seq (decodeNatListFwd sTmp1 sCheck sTmp2)
        (.seq (clearW sTmp1)
          (.seq (undelimitFwd sOp sDrop sTmp2)
            (.seq pCheckTop
              (.seq pDropCells
                (.seq (decodeNatListRev sOp sCfgRev)
                  (.seq pMoveOneStack
                    (.seq (clearW sOp)
                      (.seq (clearW sCheck) (clearW sDrop)))))))))))

lemma runs_pOneOp (r : Reg) (S : Stk)
    (hop : getW S sOp = []) (hchk : getW S sCheck = []) (hdrop : getW S sDrop = [])
    (hsav : getW S sSaved = []) (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (op : List ℕ × ℕ × List ℕ) (ops : List (List ℕ × ℕ × List ℕ))
         (s : List ℕ) (cfgRest : List Sym),
        r.ok = true →
        getW S sRow = ofBits (bitEncode (op :: ops)) →
        getW S sCfg = encStack s ++ .endS :: cfgRest →
        if checkTopSpec op.1 s = true then
          r'.ok = true ∧ getW S' sRow = ofBits (bitEncode ops) ∧
          getW S' sCfg = cfgRest ∧
          getW S' sCfgRev = (encStack (op.2.2 ++ s.drop op.2.1) ++ [Sym.endS]).reverse ++ getW S sCfgRev
        else r'.ok = false) ∧
      (r.ok = true → (getW S sRow).length > 0 → (getW S' sRow).length < (getW S sRow).length) ∧
      (getW S' sRow).length ≤ (getW S sRow).length ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length ∧
      (getW S' sCfg).length + (getW S' sCfgRev).length + (getW S' sRow).length ≤
        (getW S sCfg).length + (getW S sCfgRev).length + (getW S sRow).length ∧
      getW S' sOp = [] ∧ getW S' sCheck = [] ∧ getW S' sDrop = [] ∧
      getW S' sSaved = [] ∧ getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧
      AgreeExceptW [sRow, sOp, sCheck, sDrop, sSaved, sTmp1, sTmp2, sCfg, sCfgRev] S S' ∧
      Runs pOneOp r S r' S'
        (16 * (getW S sRow).length * (getW S sRow).length +
         (11 * (getW S sRow).length + 37) * (getW S sCfg).length +
         120 * (getW S sRow).length + 150) := by
  obtain ⟨r₁, S₁, hok₁f, hspec₁, hlt₁, hsum₁, ht2₁, hfr₁, hr₁⟩ :=
    runs_undelimitFwd sRow sOp sTmp2 (by decide) (by decide) (by decide) r S hop ht2
  have hS₁t1 : getW S₁ sTmp1 = [] := (hfr₁.2 sTmp1 (by decide)).trans ht1
  obtain ⟨r₂, S₂, hok₂f, hspec₂, _, hsum₂, ht2₂, hfr₂, hr₂⟩ :=
    runs_undelimitFwd sOp sTmp1 sTmp2 (by decide) (by decide) (by decide) r₁ S₁ hS₁t1 ht2₁
  have hS₂chk : getW S₂ sCheck = [] :=
    (hfr₂.2 sCheck (by decide)).trans ((hfr₁.2 sCheck (by decide)).trans hchk)
  obtain ⟨r₃, S₃, hok₃f, hspec₃, hlT1₃, hlChk₃, ht2₃, hfr₃, hr₃⟩ :=
    runs_decodeNatListFwd sTmp1 sCheck sTmp2 (by decide) (by decide) (by decide) r₂ S₂ hS₂chk ht2₂
  obtain ⟨r₄, S₄, hok₄, hT1₄, hfr₄, hr₄⟩ := runs_clearW sTmp1 r₃ S₃
  have hS₄drop : getW S₄ sDrop = [] :=
    (hfr₄.2 sDrop (by decide)).trans ((hfr₃.2 sDrop (by decide)).trans
      ((hfr₂.2 sDrop (by decide)).trans ((hfr₁.2 sDrop (by decide)).trans hdrop)))
  have hS₄t2 : getW S₄ sTmp2 = [] := (hfr₄.2 sTmp2 (by decide)).trans ht2₃
  have hS₄op : getW S₄ sOp = getW S₂ sOp :=
    (hfr₄.2 sOp (by decide)).trans (hfr₃.2 sOp (by decide))
  obtain ⟨r₅, S₅, hok₅f, hspec₅, _, hsum₅, ht2₅, hfr₅, hr₅⟩ :=
    runs_undelimitFwd sOp sDrop sTmp2 (by decide) (by decide) (by decide) r₄ S₄ hS₄drop hS₄t2
  have hS₅sav : getW S₅ sSaved = [] :=
    (hfr₅.2 sSaved (by decide)).trans ((hfr₄.2 sSaved (by decide)).trans
      ((hfr₃.2 sSaved (by decide)).trans ((hfr₂.2 sSaved (by decide)).trans
        ((hfr₁.2 sSaved (by decide)).trans hsav))))
  have hS₅cfg : getW S₅ sCfg = getW S sCfg := by
    rw [hfr₅.2 sCfg (by decide), hfr₄.2 sCfg (by decide), hfr₃.2 sCfg (by decide),
      hfr₂.2 sCfg (by decide), hfr₁.2 sCfg (by decide)]
  have hS₅chk : getW S₅ sCheck = getW S₃ sCheck :=
    (hfr₅.2 sCheck (by decide)).trans (hfr₄.2 sCheck (by decide))
  obtain ⟨r₆, S₆, hok₆f, hspec₆, hlChk₆, hCfg₆, hSav₆, hfr₆, hr₆⟩ := runs_pCheckTop r₅ S₅ hS₅sav
  have hS₆t1 : getW S₆ sTmp1 = [] :=
    (hfr₆.2 sTmp1 (by decide)).trans ((hfr₅.2 sTmp1 (by decide)).trans hT1₄)
  have hS₆drop : getW S₆ sDrop = getW S₅ sDrop := hfr₆.2 sDrop (by decide)
  obtain ⟨r₇, S₇, hok₇, hspec₇, hlDrop₇, hlCfg₇, hT1₇, hfr₇, hr₇⟩ := runs_pDropCells r₆ S₆ hS₆t1
  have hS₇op : getW S₇ sOp = getW S₅ sOp :=
    (hfr₇.2 sOp (by decide)).trans (hfr₆.2 sOp (by decide))
  have hS₇cfgRev : getW S₇ sCfgRev = getW S sCfgRev := by
    rw [hfr₇.2 sCfgRev (by decide), hfr₆.2 sCfgRev (by decide), hfr₅.2 sCfgRev (by decide),
      hfr₄.2 sCfgRev (by decide), hfr₃.2 sCfgRev (by decide), hfr₂.2 sCfgRev (by decide),
      hfr₁.2 sCfgRev (by decide)]
  obtain ⟨r₈, S₈, hok₈f, hspec₈, hlOp₈, hsum₈, hfr₈, hr₈⟩ :=
    runs_decodeNatListRev sOp sCfgRev (by decide) r₇ S₇
  have hS₈cfg : getW S₈ sCfg = getW S₇ sCfg := hfr₈.2 sCfg (by decide)
  obtain ⟨r₉, S₉, hok₉f, hspec₉, hlCfg₉, hsum₉, hfr₉, hr₉⟩ := runs_pMoveOneStack r₈ S₈
  obtain ⟨r₁₀, S₁₀, hok₁₀, hOp₁₀, hfr₁₀, hr₁₀⟩ := runs_clearW sOp r₉ S₉
  obtain ⟨r₁₁, S₁₁, hok₁₁, hChk₁₁, hfr₁₁, hr₁₁⟩ := runs_clearW sCheck r₁₀ S₁₀
  obtain ⟨r₁₂, S₁₂, hok₁₂, hDrop₁₂, hfr₁₂, hr₁₂⟩ := runs_clearW sDrop r₁₁ S₁₁
  have hfrAll : AgreeExceptW [sRow, sOp, sCheck, sDrop, sSaved, sTmp1, sTmp2, sCfg, sCfgRev] S S₁₂ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr₁ (agreeExceptW_trans hfr₂ (agreeExceptW_trans hfr₃
        (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ (agreeExceptW_trans hfr₆
          (agreeExceptW_trans hfr₇ (agreeExceptW_trans hfr₈ (agreeExceptW_trans hfr₉
            (agreeExceptW_trans hfr₁₀ (agreeExceptW_trans hfr₁₁ hfr₁₂)))))))))))
      (by decide)
  have hRow12 : getW S₁₂ sRow = getW S₁ sRow := by
    rw [hfr₁₂.2 sRow (by decide), hfr₁₁.2 sRow (by decide), hfr₁₀.2 sRow (by decide),
      hfr₉.2 sRow (by decide), hfr₈.2 sRow (by decide), hfr₇.2 sRow (by decide),
      hfr₆.2 sRow (by decide), hfr₅.2 sRow (by decide), hfr₄.2 sRow (by decide),
      hfr₃.2 sRow (by decide), hfr₂.2 sRow (by decide)]
  have hCfg12 : getW S₁₂ sCfg = getW S₉ sCfg := by
    rw [hfr₁₂.2 sCfg (by decide), hfr₁₁.2 sCfg (by decide), hfr₁₀.2 sCfg (by decide)]
  have hCfgRev12 : getW S₁₂ sCfgRev = getW S₉ sCfgRev := by
    rw [hfr₁₂.2 sCfgRev (by decide), hfr₁₁.2 sCfgRev (by decide), hfr₁₀.2 sCfgRev (by decide)]
  have hOp12 : getW S₁₂ sOp = [] :=
    (hfr₁₂.2 sOp (by decide)).trans ((hfr₁₁.2 sOp (by decide)).trans hOp₁₀)
  have hChk12 : getW S₁₂ sCheck = [] := (hfr₁₂.2 sCheck (by decide)).trans hChk₁₁
  have hSav12 : getW S₁₂ sSaved = [] := by
    rw [hfr₁₂.2 sSaved (by decide), hfr₁₁.2 sSaved (by decide), hfr₁₀.2 sSaved (by decide),
      hfr₉.2 sSaved (by decide), hfr₈.2 sSaved (by decide), hfr₇.2 sSaved (by decide), hSav₆]
  have hT112 : getW S₁₂ sTmp1 = [] := by
    rw [hfr₁₂.2 sTmp1 (by decide), hfr₁₁.2 sTmp1 (by decide), hfr₁₀.2 sTmp1 (by decide),
      hfr₉.2 sTmp1 (by decide), hfr₈.2 sTmp1 (by decide), hT1₇]
  have hT212 : getW S₁₂ sTmp2 = [] := by
    rw [hfr₁₂.2 sTmp2 (by decide), hfr₁₁.2 sTmp2 (by decide), hfr₁₀.2 sTmp2 (by decide),
      hfr₉.2 sTmp2 (by decide), hfr₈.2 sTmp2 (by decide), hfr₇.2 sTmp2 (by decide),
      hfr₆.2 sTmp2 (by decide), ht2₅]
  have hok_tail : r₁₂.ok = r₉.ok := hok₁₂.trans (hok₁₁.trans hok₁₀)
  refine ⟨r₁₂, S₁₂, ?_, ?_, ?_, ?_, ?_, ?_, hOp12, hChk12, hDrop₁₂, hSav12, hT112, hT212, hfrAll, ?_⟩
  · intro hf
    have h1 := (hok₁f hf).1
    have h2 := (hok₂f h1).1
    have h3 := (hok₃f h2).1
    have h5 := (hok₅f (hok₄.trans h3)).1
    have h6 := hok₆f h5
    have h8 := (hok₈f (hok₇.trans h6)).1
    exact hok_tail.trans (hok₉f h8).1
  · intro op ops s cfgRest hok hrow hcfg
    have hs1 := hspec₁ hok
    rw [hrow, bitEncode_list_cons, undelimitSym_ofBits_delimit] at hs1
    rcases hs1 with ⟨h1ok, h1row, h1op, _⟩
    have hs2 := hspec₂ h1ok
    rw [h1op, bitEncode_prod, undelimitSym_ofBits_delimit] at hs2
    rcases hs2 with ⟨h2ok, h2op, h2t1, _⟩
    obtain ⟨h3ok, _, h3chk⟩ := hspec₃ op.1 h2ok h2t1
    have hs5 := hspec₅ (hok₄.trans h3ok)
    rw [hS₄op, h2op, bitEncode_prod, undelimitSym_ofBits_delimit] at hs5
    rcases hs5 with ⟨h5ok, h5op, h5drop, _⟩
    obtain ⟨h6ok, h6cfg⟩ := hspec₆ op.1 s cfgRest h5ok (hS₅chk.trans h3chk) (hS₅cfg.trans hcfg)
    by_cases hchkT : checkTopSpec op.1 s = true
    · rw [if_pos hchkT]
      have h6t : r₆.ok = true := h6ok.trans hchkT
      have h7cfg := hspec₇ op.2.1 s cfgRest h6t (hS₆drop.trans h5drop) h6cfg
      obtain ⟨h8ok, _, h8rev⟩ := hspec₈ op.2.2 (hok₇.trans h6t) (hS₇op.trans h5op)
      obtain ⟨h9ok, h9cfg, h9rev⟩ := hspec₉ (s.drop op.2.1) cfgRest h8ok (hS₈cfg.trans h7cfg)
      refine ⟨hok_tail.trans h9ok, hRow12.trans h1row, hCfg12.trans h9cfg, ?_⟩
      rw [hCfgRev12, h9rev, h8rev, hS₇cfgRev]
      simp [encStack, List.reverse_append]
    · rw [if_neg hchkT]
      have h6f : r₆.ok = false := h6ok.trans (Bool.eq_false_iff.mpr hchkT)
      have h8f := (hok₈f (hok₇.trans h6f)).1
      exact hok_tail.trans (hok₉f h8f).1
  · intro hok hpos; rw [hRow12]; exact hlt₁ hok hpos
  · rw [hRow12]; omega
  · rw [hCfg12]; rw [hS₈cfg] at hlCfg₉; rw [hCfg₆, hS₅cfg] at hlCfg₇; omega
  · rw [hCfg12, hCfgRev12, hRow12]
    rw [hS₈cfg] at hsum₉
    rw [hCfg₆, hS₅cfg] at hlCfg₇
    rw [hS₇op, hS₇cfgRev] at hsum₈
    rw [hS₄op] at hsum₅
    omega
  · have hOp9 : getW S₉ sOp = getW S₈ sOp := hfr₉.2 sOp (by decide)
    have hChk10 : getW S₁₀ sCheck = getW S₆ sCheck := by
      rw [hfr₁₀.2 sCheck (by decide), hfr₉.2 sCheck (by decide), hfr₈.2 sCheck (by decide),
        hfr₇.2 sCheck (by decide)]
    have hDrop11 : getW S₁₁ sDrop = getW S₇ sDrop := by
      rw [hfr₁₁.2 sDrop (by decide), hfr₁₀.2 sDrop (by decide), hfr₉.2 sDrop (by decide),
        hfr₈.2 sDrop (by decide)]
    rw [hS₄op] at hr₅ hsum₅
    rw [hS₅chk] at hr₆ hlChk₆
    rw [hS₆drop, hCfg₆, hS₅cfg] at hr₇
    rw [hS₆drop] at hlDrop₇
    rw [hS₇op] at hr₈ hlOp₈
    rw [hS₈cfg] at hr₉
    rw [hOp9] at hr₁₀
    rw [hChk10] at hr₁₁
    rw [hDrop11] at hr₁₂
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅
      (runs_seq hr₆ (runs_seq hr₇ (runs_seq hr₈ (runs_seq hr₉ (runs_seq hr₁₀ (runs_seq hr₁₁ hr₁₂))))))))))
    refine runs_mono hrun ?_
    have hle1 : (getW S₁ sOp).length ≤ (getW S sRow).length := by omega
    have hle2 : (getW S₂ sTmp1).length ≤ (getW S sRow).length := by omega
    have hle2o : (getW S₂ sOp).length ≤ (getW S sRow).length := by omega
    have hle5o : (getW S₅ sOp).length ≤ (getW S sRow).length := by omega
    have hle5d : (getW S₅ sDrop).length ≤ (getW S sRow).length := by omega
    have hle3c : (getW S₃ sCheck).length ≤ (getW S sRow).length := by omega
    have hsq1 : 8 * (getW S₂ sTmp1).length * (getW S₂ sTmp1).length ≤
        8 * (getW S sRow).length * (getW S sRow).length :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hle2) hle2
    have hsq2 : 8 * (getW S₅ sOp).length * (getW S₅ sOp).length ≤
        8 * (getW S sRow).length * (getW S sRow).length :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hle5o) hle5o
    have hmul : (11 * (getW S₅ sDrop).length + 30) * (getW S sCfg).length ≤
        (11 * (getW S sRow).length + 30) * (getW S sCfg).length :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd_cfg : (11 * (getW S sRow).length + 30) * (getW S sCfg).length + 7 * (getW S sCfg).length =
        (11 * (getW S sRow).length + 37) * (getW S sCfg).length := by ring
    have hadd_sq : 8 * (getW S sRow).length * (getW S sRow).length +
        8 * (getW S sRow).length * (getW S sRow).length =
        16 * (getW S sRow).length * (getW S sRow).length := by ring
    rw [hCfg₆, hS₅cfg] at hlCfg₇
    omega

def pApplyOps : Prog :=
  whenOk
    (.seq (peekA sCfg)
      (.seq (peekB sRow)
        (.seq
          (.while (fun r => r.ok && r.a.isSome && r.b.isSome)
            (.seq pOneOp (.seq (peekA sCfg) (peekB sRow))))
          (.seq (whenOk (checkEmpty sCfg))
            (whenOk (checkEmpty sRow))))))

lemma runs_pApplyOps (r : Reg) (S : Stk)
    (hop : getW S sOp = []) (hchk : getW S sCheck = []) (hdrop : getW S sDrop = [])
    (hsav : getW S sSaved = []) (ht1 : getW S sTmp1 = []) (ht2 : getW S sTmp2 = []) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (cs : List (List ℕ)) (ops : List (List ℕ × ℕ × List ℕ)),
        r.ok = true →
        getW S sCfg = encStacks cs →
        getW S sRow = ofBits (bitEncode ops) →
        match applyOpsSpec cs ops with
        | none => r'.ok = false
        | some cs' =>
            r'.ok = true ∧ getW S' sCfg = [] ∧ getW S' sRow = [] ∧
            getW S' sCfgRev = (encStacks cs').reverse ++ getW S sCfgRev) ∧
      (getW S' sRow).length ≤ (getW S sRow).length ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length ∧
      (getW S' sCfg).length + (getW S' sCfgRev).length + (getW S' sRow).length ≤
        (getW S sCfg).length + (getW S sCfgRev).length + (getW S sRow).length ∧
      getW S' sOp = [] ∧ getW S' sCheck = [] ∧ getW S' sDrop = [] ∧
      getW S' sSaved = [] ∧ getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧
      AgreeExceptW [sRow, sOp, sCheck, sDrop, sSaved, sTmp1, sTmp2, sCfg, sCfgRev] S S' ∧
      Runs pApplyOps r S r' S'
        ((getW S sRow).length *
          (16 * (getW S sRow).length * (getW S sRow).length +
           (11 * (getW S sRow).length + 37) * (getW S sCfg).length +
           120 * (getW S sRow).length + 155) + 20) := by
  cases hok : r.ok with
  | false =>
    refine ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ h => Bool.noConfusion h, le_rfl, le_rfl, le_rfl,
      hop, hchk, hdrop, hsav, ht1, ht2, agreeExceptW_refl _ _,
      runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (n : ℕ) (rs : List Sym) (r₀ : Reg) (S₀ : Stk),
        rs.length ≤ n → r₀.a = (getW S₀ sCfg).head? → r₀.b = rs.head? → getW S₀ sRow = rs →
        getW S₀ sOp = [] → getW S₀ sCheck = [] → getW S₀ sDrop = [] →
        getW S₀ sSaved = [] → getW S₀ sTmp1 = [] → getW S₀ sTmp2 = [] →
        ∃ r' S',
          (r₀.ok = false → r'.ok = false ∧ S' = S₀) ∧
          (∀ (cs : List (List ℕ)) (ops : List (List ℕ × ℕ × List ℕ)),
            r₀.ok = true →
            getW S₀ sCfg = encStacks cs →
            rs = ofBits (bitEncode ops) →
            match applyOpsSpec cs ops with
            | none => r'.ok = false ∨ getW S' sCfg ≠ [] ∨ getW S' sRow ≠ []
            | some cs' =>
                r'.ok = true ∧ getW S' sCfg = [] ∧ getW S' sRow = [] ∧
                getW S' sCfgRev = (encStacks cs').reverse ++ getW S₀ sCfgRev) ∧
          (getW S' sRow).length ≤ rs.length ∧
          (getW S' sCfg).length ≤ (getW S₀ sCfg).length ∧
          (getW S' sCfg).length + (getW S' sCfgRev).length + (getW S' sRow).length ≤
            (getW S₀ sCfg).length + (getW S₀ sCfgRev).length + rs.length ∧
          getW S' sOp = [] ∧ getW S' sCheck = [] ∧ getW S' sDrop = [] ∧
          getW S' sSaved = [] ∧ getW S' sTmp1 = [] ∧ getW S' sTmp2 = [] ∧
          AgreeExceptW [sRow, sOp, sCheck, sDrop, sSaved, sTmp1, sTmp2, sCfg, sCfgRev] S₀ S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome && r.b.isSome)
              (.seq pOneOp (.seq (peekA sCfg) (peekB sRow))))
            r₀ S₀ r' S'
            (rs.length *
              (16 * rs.length * rs.length +
               (11 * rs.length + 37) * (getW S₀ sCfg).length +
               120 * rs.length + 155) + 1) := by
      intro n
      induction n with
      | zero =>
        intro rs r₀ S₀ hlen ha hb hRow hOp hChk hDr hSav hT1 hT2
        have hnil : rs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨r₀, S₀, fun h => ⟨h, rfl⟩, ?_, by simp [hRow], le_rfl, by simp [hRow],
          hOp, hChk, hDr, hSav, hT1, hT2, agreeExceptW_refl _ _,
          runs_mono (runs_while_false (by simp [hb])) (by omega)⟩
        intro cs ops hok₀ hcfg hops
        cases ops with
        | cons op ops' =>
          have : (ofBits (bitEncode (op :: ops'))).length = 0 := by rw [← hops]; rfl
          simp [bitEncode_list_cons, length_delimit] at this
        | nil =>
          cases cs with
          | nil => exact ⟨hok₀, hcfg, hRow, by simp [encStacks]⟩
          | cons s cs' =>
            right; left
            rw [hcfg]
            intro h0
            have : (encStacks (s :: cs')).length = 0 := by rw [h0]; rfl
            simp [encStacks] at this
      | succ n ih =>
        intro rs r₀ S₀ hlen ha hb hRow hOp hChk hDr hSav hT1 hT2
        by_cases hcond : (r₀.ok && r₀.a.isSome && r₀.b.isSome) = true
        · have hok₀ : r₀.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1
          have hb_some : rs.head?.isSome = true := by
            rw [← hb]; simp only [Bool.and_eq_true] at hcond; exact hcond.2
          have hrs_pos : rs.length > 0 := by
            cases rs with
            | nil => simp at hb_some
            | cons _ _ => simp
          obtain ⟨r₁, S₁, _, hspec₁, hlt₁, hlRow₁, hlCfg₁, hsum₁,
            hop₁, hchk₁, hdr₁, hsav₁, ht1₁, ht2₁, hfr₁, hr₁⟩ :=
            runs_pOneOp r₀ S₀ hOp hChk hDr hSav hT1 hT2
          rw [hRow] at hlt₁ hlRow₁ hsum₁ hr₁
          have hlt' : (getW S₁ sRow).length < rs.length := hlt₁ hok₀ hrs_pos
          have hpeekA := runs_peekA sCfg r₁ S₁
          have hpeekB := runs_peekB sRow { r₁ with a := (getW S₁ sCfg).head? } S₁
          obtain ⟨r', S', hokf', hspec', hlRow', hlCfg', hsum',
            hop', hchk', hdr', hsav', ht1', ht2', hfr', hrest⟩ :=
            ih (getW S₁ sRow) { r₁ with a := (getW S₁ sCfg).head?, b := (getW S₁ sRow).head? } S₁
              (by omega) rfl rfl rfl hop₁ hchk₁ hdr₁ hsav₁ ht1₁ ht2₁
          refine ⟨r', S', fun hf => Bool.noConfusion (hok₀.symm.trans hf), ?_,
            by omega, by omega, by omega,
            hop', hchk', hdr', hsav', ht1', ht2',
            agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr') (by decide), ?_⟩
          · intro cs ops _ hcfg hops
            cases cs with
            | nil =>
              simp [encStacks] at hcfg
              rw [hcfg] at ha
              simp [ha] at hcond
            | cons s cs' =>
              cases ops with
              | nil => rw [hops] at hrs_pos; simp at hrs_pos
              | cons op ops' =>
                have h1 := hspec₁ op ops' s (encStacks cs') hok₀ (hRow.trans hops)
                  (by simpa [encStacks, List.append_assoc] using hcfg)
                simp only [applyOpsSpec]
                by_cases hchkT : checkTopSpec op.1 s = true
                · rw [if_pos hchkT] at h1 ⊢
                  rcases h1 with ⟨h1ok, h1row, h1cfg, h1rev⟩
                  have h2 := hspec' cs' ops' h1ok h1cfg h1row
                  cases haos : applyOpsSpec cs' ops' with
                  | none => rw [haos] at h2; exact h2
                  | some res =>
                    rw [haos] at h2
                    rcases h2 with ⟨h2ok, h2cfg, h2row, h2rev⟩
                    refine ⟨h2ok, h2cfg, h2row, ?_⟩
                    rw [h2rev, h1rev]
                    simp [encStacks, List.reverse_append]
                · rw [if_neg hchkT] at h1 ⊢
                  left; exact (hokf' h1).1
          · have hstep := runs_while_true hcond (runs_seq hr₁ (runs_seq hpeekA hpeekB)) hrest
            refine runs_mono hstep ?_
            set A := rs.length
            set B := (getW S₁ sRow).length
            set C := (getW S₀ sCfg).length
            set C1 := (getW S₁ sCfg).length
            have hL1 : B + 1 ≤ A := by omega
            have hinner :
                16 * B * B + (11 * B + 37) * C1 + 120 * B + 155 ≤
                16 * A * A + (11 * A + 37) * C + 120 * A + 155 := by
              have h1 : 16 * B * B ≤ 16 * A * A :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
              have h2 : (11 * B + 37) * C1 ≤ (11 * A + 37) * C :=
                Nat.mul_le_mul (by omega) hlCfg₁
              omega
            have hmul1 : B * (16 * B * B + (11 * B + 37) * C1 + 120 * B + 155) ≤
                B * (16 * A * A + (11 * A + 37) * C + 120 * A + 155) :=
              Nat.mul_le_mul_left B hinner
            have hmul2 : (B + 1) * (16 * A * A + (11 * A + 37) * C + 120 * A + 155) ≤
                A * (16 * A * A + (11 * A + 37) * C + 120 * A + 155) :=
              Nat.mul_le_mul_right _ hL1
            have hdist :
                (16 * A * A + (11 * A + 37) * C + 120 * A + 155) +
                B * (16 * A * A + (11 * A + 37) * C + 120 * A + 155) =
                (B + 1) * (16 * A * A + (11 * A + 37) * C + 120 * A + 155) := by ring
            omega
        · have hcondf : (r₀.ok && r₀.a.isSome && r₀.b.isSome) = false :=
            Bool.eq_false_iff.mpr hcond
          refine ⟨r₀, S₀, fun h => ⟨h, rfl⟩, ?_, by simp [hRow], le_rfl, by simp [hRow],
            hOp, hChk, hDr, hSav, hT1, hT2, agreeExceptW_refl _ _,
            runs_mono (runs_while_false hcondf) (by omega)⟩
          intro cs ops hok₀ hcfg hops
          rw [hok₀, Bool.true_and] at hcondf
          cases cs with
          | nil =>
            cases ops with
            | nil => exact ⟨hok₀, hcfg, hRow.trans hops, by simp [encStacks]⟩
            | cons op ops' =>
              right; right
              rw [hRow, hops]
              intro h0
              have : (ofBits (bitEncode (op :: ops'))).length = 0 := by rw [h0]; rfl
              simp [bitEncode_list_cons, length_delimit] at this
          | cons s cs' =>
            cases ops with
            | nil =>
              right; left
              rw [hcfg]
              intro h0
              have : (encStacks (s :: cs')).length = 0 := by rw [h0]; rfl
              simp [encStacks] at this
            | cons op ops' =>
              have ha_some : r₀.a.isSome = true := by
                rw [ha, hcfg]
                cases henc : encStacks (s :: cs') with
                | nil =>
                  have : (encStacks (s :: cs')).length = 0 := by rw [henc]; rfl
                  simp [encStacks] at this
                | cons _ _ => rfl
              have hb_some : r₀.b.isSome = true := by
                rw [hb, hops]
                cases hbe : ofBits (bitEncode (op :: ops')) with
                | nil =>
                  have : (ofBits (bitEncode (op :: ops'))).length = 0 := by rw [hbe]; rfl
                  simp [bitEncode_list_cons, length_delimit] at this
                | cons _ _ => rfl
              rw [ha_some, hb_some] at hcondf
              cases hcondf
    have hpeekA := runs_peekA sCfg r S
    have hpeekB := runs_peekB sRow { r with a := (getW S sCfg).head? } S
    obtain ⟨r₁, S₁, _, hspec₁, hlRow₁, hlCfg₁, hsum₁,
      hop₁, hchk₁, hdr₁, hsav₁, ht1₁, ht2₁, hfr₁, hr₁⟩ :=
      hloop (getW S sRow).length (getW S sRow)
        { r with a := (getW S sCfg).head?, b := (getW S sRow).head? } S
        le_rfl rfl rfl rfl hop hchk hdrop hsav ht1 ht2
    -- Check sCfg empty (whenOk)
    have hchkCfg : ∃ r₂, r₂.ok = (r₁.ok && (getW S₁ sCfg).isEmpty) ∧
        Runs (whenOk (checkEmpty sCfg)) r₁ S₁ r₂ S₁ 4 := by
      cases h1 : r₁.ok with
      | false =>
        exact ⟨r₁, by simp [h1], runs_mono (runs_whenOk_false h1) (by omega)⟩
      | true =>
        obtain ⟨r₂, hok₂, hr₂⟩ := runs_checkEmpty sCfg r₁ S₁
        exact ⟨r₂, by rw [hok₂, h1], runs_mono (runs_whenOk_true h1 hr₂) (by omega)⟩
    obtain ⟨r₂, hok₂, hr₂⟩ := hchkCfg
    -- Check sRow empty (whenOk)
    have hchkRow : ∃ r₃, r₃.ok = (r₂.ok && (getW S₁ sRow).isEmpty) ∧
        Runs (whenOk (checkEmpty sRow)) r₂ S₁ r₃ S₁ 4 := by
      cases h2 : r₂.ok with
      | false =>
        exact ⟨r₂, by simp [h2], runs_mono (runs_whenOk_false h2) (by omega)⟩
      | true =>
        obtain ⟨r₃, hok₃, hr₃⟩ := runs_checkEmpty sRow r₂ S₁
        exact ⟨r₃, by rw [hok₃, h2], runs_mono (runs_whenOk_true h2 hr₃) (by omega)⟩
    obtain ⟨r₃, hok₃, hr₃⟩ := hchkRow
    refine ⟨r₃, S₁, fun h => Bool.noConfusion h, ?_, hlRow₁, hlCfg₁, hsum₁,
      hop₁, hchk₁, hdr₁, hsav₁, ht1₁, ht2₁, hfr₁,
      runs_mono (runs_whenOk_true hok
        (runs_seq hpeekA (runs_seq hpeekB (runs_seq hr₁ (runs_seq hr₂ hr₃))))) (by omega)⟩
    intro cs ops _ hcfg hops
    have hs := hspec₁ cs ops hok hcfg hops
    cases haos : applyOpsSpec cs ops with
    | none =>
      rw [haos] at hs
      rw [hok₃, hok₂]
      rcases hs with h | h | h
      · simp [h]
      · cases hc : getW S₁ sCfg with
        | nil => exact absurd hc h
        | cons _ _ => simp
      · cases hrw : getW S₁ sRow with
        | nil => exact absurd hrw h
        | cons _ _ => simp
    | some cs' =>
      rw [haos] at hs
      rcases hs with ⟨h1ok, h1cfg, h1row, h1rev⟩
      exact ⟨by simp [hok₃, hok₂, h1ok, h1cfg, h1row], h1cfg, h1row, h1rev⟩

/- ### 5.6 Single step (`pSimStep`) and full simulation loop (`pSimLoop`) -/

def pSimStep : Prog :=
  .seq pLocateRow
    (.seq pUpdateCtrl
      (.seq pApplyOps
        (.seq (clearW sCfg)
          (.seq (revMove sCfgRev sCfg)
            (clearW sRow)))))

lemma runs_pSimStep (r : Reg) (S : Stk) (N : ℕ)
    (hRows : (getW S sRows).length ≤ N)
    (hCtrl : (getW S sCtrl).length ≤ N)
    (hZ : (getW S sZ).length ≤ N)
    (hCfg : (getW S sCfg).length ≤ 11 * (N + 1) * (N + 1) * (N + 1))
    (hEmpty : AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S) :
    ∃ r' S',
      (r.ok = false → r'.ok = false) ∧
      (∀ (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
         (c : ℕ × List (List ℕ)) (z : List Bool),
        r.ok = true →
        getW S sRows = ofBits (bitEncode rows) →
        getW S sCtrl = ofBits (bitEncode c.1) →
        getW S sCfg = encStacks c.2 →
        getW S sZ = ofBits z →
        match splitUnary z with
        | none => r'.ok = false
        | some (i, zrest) =>
            match rowStep rows c i with
            | none => r'.ok = false
            | some c' =>
                r'.ok = true ∧ getW S' sCtrl = ofBits (bitEncode c'.1) ∧
                getW S' sCfg = encStacks c'.2 ∧ getW S' sZ = ofBits zrest) ∧
      getW S' sRows = getW S sRows ∧
      getW S' sStopCtrl = getW S sStopCtrl ∧
      getW S' sStop = getW S sStop ∧
      getW S' sT = getW S sT ∧
      (getW S' sCtrl).length ≤ N ∧
      (getW S' sZ).length ≤ N ∧
      (getW S' sCfg).length ≤ (getW S sCfg).length + N ∧
      AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S' ∧
      Runs pSimStep r S r' S'
        (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 500) := by
  obtain ⟨r₁, S₁, hok₁f, hspec₁, hR₁, hlZ₁, hlRow₁, hRW₁, hT1₁, hfr₁, hr₁⟩ :=
    runs_pLocateRow r S (hEmpty.2 sRowsW (by decide)) (hEmpty.2 sRow (by decide)) (hEmpty.2 sTmp1 (by decide))
  have hS₁t2 : getW S₁ sTmp2 = [] := (hfr₁.2 sTmp2 (by decide)).trans (hEmpty.2 sTmp2 (by decide))
  have hS₁ctrl : getW S₁ sCtrl = getW S sCtrl := hfr₁.2 sCtrl (by decide)
  obtain ⟨r₂, S₂, hok₂f, hspec₂, hsum₂, hT1₂, hT2₂, hfr₂, hr₂⟩ :=
    runs_pUpdateCtrl r₁ S₁ hT1₁ hS₁t2
  have hfr12 : AgreeExceptW [sRows, sRowsW, sZ, sRow, sCtrl, sTmp1, sTmp2] S S₂ :=
    agreeExceptW_mono (agreeExceptW_trans hfr₁ hfr₂) (by decide)
  have hS₂cfg : getW S₂ sCfg = getW S sCfg := hfr12.2 sCfg (by decide)
  have hS₂cfgRev : getW S₂ sCfgRev = [] := (hfr12.2 sCfgRev (by decide)).trans (hEmpty.2 sCfgRev (by decide))
  obtain ⟨r₃, S₃, hok₃f, hspec₃, hlRow₃, hlCfg₃, hsum₃,
    hOp₃, hChk₃, hDr₃, hSav₃, hT1₃, hT2₃, hfr₃, hr₃⟩ :=
    runs_pApplyOps r₂ S₂
      ((hfr12.2 sOp (by decide)).trans (hEmpty.2 sOp (by decide)))
      ((hfr12.2 sCheck (by decide)).trans (hEmpty.2 sCheck (by decide)))
      ((hfr12.2 sDrop (by decide)).trans (hEmpty.2 sDrop (by decide)))
      ((hfr12.2 sSaved (by decide)).trans (hEmpty.2 sSaved (by decide)))
      hT1₂ hT2₂
  obtain ⟨r₄, S₄, hok₄, hCfg₄, hfr₄, hr₄⟩ := runs_clearW sCfg r₃ S₃
  obtain ⟨r₅, S₅, hok₅, hCfgRev₅, hCfg₅, hfr₅, hr₅⟩ := runs_revMove sCfgRev sCfg (by decide) r₄ S₄
  obtain ⟨r₆, S₆, hok₆, hRow₆, hfr₆, hr₆⟩ := runs_clearW sRow r₅ S₅
  have hfrAll : AgreeExceptW
      [sRows, sRowsW, sZ, sRow, sCtrl, sTmp1, sTmp2, sOp, sCheck, sDrop, sSaved, sCfg, sCfgRev] S S₆ :=
    agreeExceptW_mono
      (agreeExceptW_trans hfr12 (agreeExceptW_trans hfr₃
        (agreeExceptW_trans hfr₄ (agreeExceptW_trans hfr₅ hfr₆))))
      (by decide)
  have hRows6 : getW S₆ sRows = getW S sRows := by
    rw [hfr₆.2 sRows (by decide), hfr₅.2 sRows (by decide), hfr₄.2 sRows (by decide),
      hfr₃.2 sRows (by decide), hfr₂.2 sRows (by decide), hR₁]
  have hSC6 : getW S₆ sStopCtrl = getW S sStopCtrl := hfrAll.2 sStopCtrl (by decide)
  have hStop6 : getW S₆ sStop = getW S sStop := hfrAll.2 sStop (by decide)
  have hT6 : getW S₆ sT = getW S sT := hfrAll.2 sT (by decide)
  have hCtrl6 : getW S₆ sCtrl = getW S₂ sCtrl := by
    rw [hfr₆.2 sCtrl (by decide), hfr₅.2 sCtrl (by decide), hfr₄.2 sCtrl (by decide),
      hfr₃.2 sCtrl (by decide)]
  have hZ6 : getW S₆ sZ = getW S₁ sZ := by
    rw [hfr₆.2 sZ (by decide), hfr₅.2 sZ (by decide), hfr₄.2 sZ (by decide),
      hfr₃.2 sZ (by decide), hfr₂.2 sZ (by decide)]
  have hS₄cfgRev : getW S₄ sCfgRev = getW S₃ sCfgRev := hfr₄.2 sCfgRev (by decide)
  have hCfg6 : getW S₆ sCfg = (getW S₃ sCfgRev).reverse := by
    rw [hfr₆.2 sCfg (by decide), hCfg₅, hS₄cfgRev, hCfg₄, List.append_nil]
  have hok_tail : r₆.ok = r₃.ok := hok₆.trans (hok₅.trans hok₄)
  have hlRow2 : (getW S₂ sRow).length ≤ N := by omega
  have hlCtrl2 : (getW S₂ sCtrl).length ≤ N := by omega
  have hlCfgRev3 : (getW S₃ sCfgRev).length ≤ (getW S sCfg).length + N := by
    rw [hS₂cfg, hS₂cfgRev, List.length_nil] at hsum₃; omega
  refine ⟨r₆, S₆, ?_, ?_, hRows6, hSC6, hStop6, hT6,
    by rw [hCtrl6]; exact hlCtrl2, by rw [hZ6]; omega,
    by rw [hCfg6, List.length_reverse]; exact hlCfgRev3, ?_, ?_⟩
  · intro hf
    exact hok_tail.trans (hok₃f (hok₂f (hok₁f hf))).1
  · intro rows c z hok hrows hc hcfg hz
    have hs1 := hspec₁ rows z hok hrows hz
    cases hsu : splitUnary z with
    | none =>
      rw [hsu] at hs1
      exact hok_tail.trans (hok₃f (hok₂f hs1)).1
    | some p =>
      rcases p with ⟨i, zrest⟩
      rw [hsu] at hs1
      dsimp only at hs1 ⊢
      rw [rowStep_eq_applyOpsSpec]
      cases hri : rows[i]? with
      | none =>
        rw [hri] at hs1
        exact hok_tail.trans (hok₃f (hok₂f hs1)).1
      | some row =>
        rw [hri] at hs1
        rcases hs1 with ⟨h1ok, h1z, h1row⟩
        simp only [Option.bind_some]
        have hs2 := hspec₂ c.1 row h1ok (hS₁ctrl.trans hc) h1row
        by_cases hceq : c.1 = row.1
        · rw [if_pos hceq] at hs2 ⊢
          rcases hs2 with ⟨h2ok, h2ctrl, h2row⟩
          have hs3 := hspec₃ c.2 row.2.2 h2ok (hS₂cfg.trans hcfg) h2row
          cases haos : applyOpsSpec c.2 row.2.2 with
          | none =>
            rw [haos] at hs3
            exact hok_tail.trans hs3
          | some cs' =>
            rw [haos] at hs3
            rcases hs3 with ⟨h3ok, _, _, h3rev⟩
            rw [hS₂cfgRev, List.append_nil] at h3rev
            exact ⟨hok_tail.trans h3ok, hCtrl6.trans h2ctrl,
              by rw [hCfg6, h3rev, List.reverse_reverse], hZ6.trans h1z⟩
        · rw [if_neg hceq] at hs2 ⊢
          exact hok_tail.trans (hok₃f hs2).1
  · refine ⟨hfrAll.1.trans hEmpty.1, fun k hk => ?_⟩
    by_cases h1 : k = sRowsW
    · subst h1
      rw [hfr₆.2 sRowsW (by decide), hfr₅.2 sRowsW (by decide), hfr₄.2 sRowsW (by decide),
        hfr₃.2 sRowsW (by decide), hfr₂.2 sRowsW (by decide)]; exact hRW₁
    · by_cases h2 : k = sRow
      · subst h2; exact hRow₆
      · by_cases h3 : k = sTmp1
        · subst h3
          rw [hfr₆.2 sTmp1 (by decide), hfr₅.2 sTmp1 (by decide), hfr₄.2 sTmp1 (by decide)]; exact hT1₃
        · by_cases h4 : k = sTmp2
          · subst h4
            rw [hfr₆.2 sTmp2 (by decide), hfr₅.2 sTmp2 (by decide), hfr₄.2 sTmp2 (by decide)]; exact hT2₃
          · by_cases h5 : k = sOp
            · subst h5
              rw [hfr₆.2 sOp (by decide), hfr₅.2 sOp (by decide), hfr₄.2 sOp (by decide)]; exact hOp₃
            · by_cases h6 : k = sCheck
              · subst h6
                rw [hfr₆.2 sCheck (by decide), hfr₅.2 sCheck (by decide), hfr₄.2 sCheck (by decide)]; exact hChk₃
              · by_cases h7 : k = sDrop
                · subst h7
                  rw [hfr₆.2 sDrop (by decide), hfr₅.2 sDrop (by decide), hfr₄.2 sDrop (by decide)]; exact hDr₃
                · by_cases h8 : k = sSaved
                  · subst h8
                    rw [hfr₆.2 sSaved (by decide), hfr₅.2 sSaved (by decide), hfr₄.2 sSaved (by decide)]; exact hSav₃
                  · by_cases h9 : k = sCfgRev
                    · subst h9; exact (hfr₆.2 sCfgRev (by decide)).trans hCfgRev₅
                    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
                      rcases hk with ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
                      have hnot : k ∉ [sRows, sRowsW, sZ, sRow, sCtrl, sTmp1, sTmp2,
                          sOp, sCheck, sDrop, sSaved, sCfg, sCfgRev] := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                        exact ⟨hk1, h1, hk7, h2, hk2, h3, h4, h5, h6, h7, h8, hk4, h9⟩
                      have hnot0 : k ∉ [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                        exact ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
                      exact (hfrAll.2 k hnot).trans (hEmpty.2 k hnot0)
  · have hRow5 : getW S₅ sRow = getW S₃ sRow :=
      (hfr₅.2 sRow (by decide)).trans (hfr₄.2 sRow (by decide))
    rw [hS₁ctrl] at hr₂
    rw [hS₂cfg] at hr₃ hlCfg₃
    rw [hS₄cfgRev] at hr₅
    rw [hRow5] at hr₆
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅ hr₆))))
    refine runs_mono hrun ?_
    set P := N + 1
    have hP1 : N ≤ P := by omega
    have hP2 : P ≤ P * P := Nat.le_mul_of_pos_right P (by omega)
    have hP3 : P * P ≤ P * P * P := Nat.le_mul_of_pos_right (P * P) (by omega)
    have hP4 : P * P * P ≤ P * P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hP5 : P * P * P * P ≤ P * P * P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hr1_le : (11 * (getW S sRows).length + 22) * (getW S sZ).length ≤ 33 * (P * P) := by
      calc (11 * (getW S sRows).length + 22) * (getW S sZ).length
          ≤ (11 * P + 22 * P) * P := Nat.mul_le_mul (by omega) (by omega)
        _ = 33 * (P * P) := by ring
    have hr3_inner :
        16 * (getW S₂ sRow).length * (getW S₂ sRow).length +
        (11 * (getW S₂ sRow).length + 37) * (getW S sCfg).length +
        120 * (getW S₂ sRow).length + 155 ≤
        820 * (P * P * P * P) := by
      have ha : 16 * (getW S₂ sRow).length * (getW S₂ sRow).length ≤ 16 * (P * P) := by
        calc 16 * (getW S₂ sRow).length * (getW S₂ sRow).length
            ≤ 16 * P * P := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
          _ = 16 * (P * P) := by ring
      have hb : (11 * (getW S₂ sRow).length + 37) * (getW S sCfg).length ≤ 528 * (P * P * P * P) := by
        calc (11 * (getW S₂ sRow).length + 37) * (getW S sCfg).length
            ≤ (48 * P) * (11 * P * P * P) := Nat.mul_le_mul (by omega) hCfg
          _ = 528 * (P * P * P * P) := by ring
      have h155 : 155 ≤ 155 * (P * P * P * P) :=
        Nat.le_mul_of_pos_right 155
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
      omega
    have hr3_le :
        (getW S₂ sRow).length *
          (16 * (getW S₂ sRow).length * (getW S₂ sRow).length +
           (11 * (getW S₂ sRow).length + 37) * (getW S sCfg).length +
           120 * (getW S₂ sRow).length + 155) ≤
        820 * (P * P * P * P * P) := by
      calc (getW S₂ sRow).length *
            (16 * (getW S₂ sRow).length * (getW S₂ sRow).length +
             (11 * (getW S₂ sRow).length + 37) * (getW S sCfg).length +
             120 * (getW S₂ sRow).length + 155)
          ≤ P * (820 * (P * P * P * P)) := Nat.mul_le_mul (by omega) hr3_inner
        _ = 820 * (P * P * P * P * P) := by ring
    have h11 : 11 * P * P * P = 11 * (P * P * P) := by ring
    have h1200 : 1200 * P * P * P * P * P = 1200 * (P * P * P * P * P) := by ring
    omega

/-- Pure `t`-step simulation matching `pSimLoop`. -/
def simSteps (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))) :
    ℕ → (ℕ × List (List ℕ)) → List Bool → Option ((ℕ × List (List ℕ)) × List Bool)
  | 0, c, z => some (c, z)
  | t + 1, c, z =>
      (splitUnary z).bind fun p =>
        (rowStep rows c p.1).bind fun c' =>
          simSteps rows t c' p.2

lemma simSteps_eq_some_iff (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
    (t : ℕ) (c c_end : ℕ × List (List ℕ)) (z zrest : List Bool) :
    simSteps rows t c z = some (c_end, zrest) ↔
    ∃ ids : List ℕ, ids.length = t ∧ (∀ i ∈ ids, i < rows.length) ∧
      z = ids.flatMap (fun i => List.replicate i true ++ [false]) ++ zrest ∧
      ids.foldlM (rowStep rows) c = some c_end := by
  induction t generalizing c z with
  | zero =>
    constructor
    · intro h
      simp only [simSteps, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, by simp, by simp, rfl⟩
    · rintro ⟨ids, hlen, _, hz, hfold⟩
      have hnil : ids = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [List.flatMap_nil, List.nil_append] at hz
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
      subst hz; subst hfold; rfl
  | succ t ih =>
    constructor
    · intro h
      simp only [simSteps, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨i, z₁⟩, hsu, c₁, hstep, hsim⟩
      have hi : i < rows.length := by
        unfold rowStep at hstep
        cases hget : rows[i]? with
        | none => rw [hget] at hstep; cases hstep
        | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨ids', hlen', hmem', hz₁, hfold'⟩ := (ih c₁ z₁).mp hsim
      refine ⟨i :: ids', by simp [hlen'], ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hi
        · exact hmem' j hj'
      · rw [(splitUnary_eq_some_iff z i z₁).mp hsu, hz₁]
        simp [List.flatMap_cons, List.append_assoc]
      · simp [List.foldlM_cons, hstep, hfold']
    · rintro ⟨ids, hlen, hmem, hz, hfold⟩
      cases ids with
      | nil => simp at hlen
      | cons i ids' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.foldlM_cons] at hfold
        cases hstep : rowStep rows c i with
        | none => rw [hstep] at hfold; cases hfold
        | some c₁ =>
          rw [hstep] at hfold
          change ids'.foldlM (rowStep rows) c₁ = some c_end at hfold
          simp only [List.flatMap_cons, List.append_assoc] at hz
          have hsu : splitUnary z = some (i, ids'.flatMap (fun j => List.replicate j true ++ [false]) ++ zrest) :=
            (splitUnary_eq_some_iff z i _).mpr (by simpa [List.append_assoc] using hz)
          have hsim := (ih c₁ (ids'.flatMap (fun j => List.replicate j true ++ [false]) ++ zrest)).mpr
            ⟨ids', hlen, fun j hj => hmem j (List.mem_cons_of_mem i hj), rfl, hfold⟩
          simp [simSteps, hsu, hstep, hsim]

def pSimLoop : Prog :=
  whenOk
    (.seq (peekA sT)
      (.while (fun r => r.ok && r.a.isSome)
        (.seq (popA sT)
          (.seq pSimStep (peekA sT)))))

lemma runs_pSimLoop (r : Reg) (S : Stk) (N : ℕ)
    (hRows : (getW S sRows).length ≤ N)
    (hCtrl : (getW S sCtrl).length ≤ N)
    (hZ : (getW S sZ).length ≤ N)
    (hInv : (getW S sCfg).length + (getW S sT).length * N ≤ 11 * (N + 1) * (N + 1) * (N + 1))
    (hEmpty : AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S) :
    ∃ r' S',
      (r.ok = false → r'.ok = false ∧ S' = S) ∧
      (∀ (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
         (c : ℕ × List (List ℕ)) (t : ℕ) (z : List Bool),
        r.ok = true →
        getW S sRows = ofBits (bitEncode rows) →
        getW S sCtrl = ofBits (bitEncode c.1) →
        getW S sCfg = encStacks c.2 →
        getW S sT = List.replicate t .b1 →
        getW S sZ = ofBits z →
        match simSteps rows t c z with
        | none => r'.ok = false
        | some (c', zrest) =>
            r'.ok = true ∧ getW S' sCtrl = ofBits (bitEncode c'.1) ∧
            getW S' sCfg = encStacks c'.2 ∧ getW S' sZ = ofBits zrest) ∧
      getW S' sRows = getW S sRows ∧
      getW S' sStopCtrl = getW S sStopCtrl ∧
      getW S' sStop = getW S sStop ∧
      (getW S' sT).length ≤ (getW S sT).length ∧
      (getW S' sCtrl).length ≤ N ∧
      (getW S' sZ).length ≤ N ∧
      (getW S' sCfg).length ≤ 11 * (N + 1) * (N + 1) * (N + 1) ∧
      AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S' ∧
      Runs pSimLoop r S r' S'
        ((getW S sT).length *
          (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 510) + 10) := by
  cases hok : r.ok with
  | false =>
    exact ⟨r, S, fun _ => ⟨hok, rfl⟩, fun _ _ _ _ h => Bool.noConfusion h,
      rfl, rfl, rfl, le_rfl, hCtrl, hZ, by omega, hEmpty,
      runs_mono (runs_whenOk_false hok) (by omega)⟩
  | true =>
    have hloop : ∀ (ts : List Sym) (r₀ : Reg) (S₀ : Stk),
        r₀.a = ts.head? → getW S₀ sT = ts →
        (getW S₀ sRows).length ≤ N → (getW S₀ sCtrl).length ≤ N → (getW S₀ sZ).length ≤ N →
        (getW S₀ sCfg).length + ts.length * N ≤ 11 * (N + 1) * (N + 1) * (N + 1) →
        AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S₀ →
        ∃ r' S',
          (r₀.ok = false → r'.ok = false ∧ S' = S₀) ∧
          (∀ (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
             (c : ℕ × List (List ℕ)) (t : ℕ) (z : List Bool),
            r₀.ok = true →
            getW S₀ sRows = ofBits (bitEncode rows) →
            getW S₀ sCtrl = ofBits (bitEncode c.1) →
            getW S₀ sCfg = encStacks c.2 →
            ts = List.replicate t .b1 →
            getW S₀ sZ = ofBits z →
            match simSteps rows t c z with
            | none => r'.ok = false
            | some (c', zrest) =>
                r'.ok = true ∧ getW S' sCtrl = ofBits (bitEncode c'.1) ∧
                getW S' sCfg = encStacks c'.2 ∧ getW S' sZ = ofBits zrest) ∧
          getW S' sRows = getW S₀ sRows ∧
          getW S' sStopCtrl = getW S₀ sStopCtrl ∧
          getW S' sStop = getW S₀ sStop ∧
          (getW S' sT).length ≤ ts.length ∧
          (getW S' sCtrl).length ≤ N ∧
          (getW S' sZ).length ≤ N ∧
          (getW S' sCfg).length ≤ 11 * (N + 1) * (N + 1) * (N + 1) ∧
          AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S' ∧
          Runs (.while (fun r => r.ok && r.a.isSome) (.seq (popA sT) (.seq pSimStep (peekA sT))))
            r₀ S₀ r' S'
            (ts.length *
              (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 510) + 1) := by
      intro ts
      induction ts with
      | nil =>
        intro r₀ S₀ ha hT hR hC hZ₀ hI hE
        refine ⟨r₀, S₀, fun h => ⟨h, rfl⟩, ?_, rfl, rfl, rfl, by simp [hT], hC, hZ₀, by omega, hE,
          runs_mono (runs_while_false (by simp [ha])) (by omega)⟩
        intro rows c t z hok₀ _ hctrl hcfg ht hz
        cases t with
        | zero => exact ⟨hok₀, hctrl, hcfg, hz⟩
        | succ t' => simp [List.replicate_succ] at ht
      | cons x rest ih =>
        intro r₀ S₀ ha hT hR hC hZ₀ hI hE
        cases hok₀ : r₀.ok with
        | false =>
          exact ⟨r₀, S₀, fun _ => ⟨hok₀, rfl⟩, fun _ _ _ _ h => Bool.noConfusion h,
            rfl, rfl, rfl, by simp [hT], hC, hZ₀, by omega, hE,
            runs_mono (runs_while_false (by simp [hok₀])) (by omega)⟩
        | true =>
          set S₁ := setW S₀ sT rest
          have hpop := runs_popA_cons sT r₀ S₀ hT
          have hS₁eq : ∀ k : Work, k ≠ sT → getW S₁ k = getW S₀ k :=
            fun k hk => getW_setW_ne S₀ hk _
          have hS₁T : getW S₁ sT = rest := getW_setW_self _ _ _
          have hS₁E : AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S₁ :=
            ⟨hE.1, fun k hk => by
              have hne : k ≠ sT := fun h => hk (by rw [h]; decide)
              exact (hS₁eq k hne).trans (hE.2 k hk)⟩
          have hS₁cfg : (getW S₁ sCfg).length ≤ 11 * (N + 1) * (N + 1) * (N + 1) := by
            rw [hS₁eq sCfg (by decide)]; omega
          obtain ⟨r₂, S₂, hok₂f, hspec₂, hR₂, hSC₂, hStop₂, hT₂, hC₂, hZ₂, hCfg₂, hE₂, hr₂⟩ :=
            runs_pSimStep { r₀ with a := some x } S₁ N
              (by rw [hS₁eq sRows (by decide)]; exact hR)
              (by rw [hS₁eq sCtrl (by decide)]; exact hC)
              (by rw [hS₁eq sZ (by decide)]; exact hZ₀)
              hS₁cfg hS₁E
          have hpeek := runs_peekA_eq sT r₂ S₂ (hT₂.trans hS₁T)
          have hInv₂ : (getW S₂ sCfg).length + rest.length * N ≤ 11 * (N + 1) * (N + 1) * (N + 1) := by
            rw [hS₁eq sCfg (by decide)] at hCfg₂
            simp only [List.length_cons] at hI
            have hmul : (rest.length + 1) * N = rest.length * N + N := by ring
            omega
          obtain ⟨r', S', hokf', hspec', hR', hSC', hStop', hT', hC', hZ', hCfg', hE', hrest⟩ :=
            ih { r₂ with a := rest.head? } S₂ rfl (hT₂.trans hS₁T)
              (by rw [hR₂, hS₁eq sRows (by decide)]; exact hR) hC₂ hZ₂ hInv₂ hE₂
          refine ⟨r', S', fun hf => Bool.noConfusion hf, ?_,
            hR'.trans (hR₂.trans (hS₁eq sRows (by decide))),
            hSC'.trans (hSC₂.trans (hS₁eq sStopCtrl (by decide))),
            hStop'.trans (hStop₂.trans (hS₁eq sStop (by decide))),
            by simp; omega, hC', hZ', hCfg', hE', ?_⟩
          · intro rows c t z _ hrows hctrl hcfg ht hz
            cases t with
            | zero => simp at ht
            | succ t' =>
              simp only [List.replicate_succ, List.cons.injEq] at ht
              have hs2 := hspec₂ rows c z hok₀
                ((hS₁eq sRows (by decide)).trans hrows)
                ((hS₁eq sCtrl (by decide)).trans hctrl)
                ((hS₁eq sCfg (by decide)).trans hcfg)
                ((hS₁eq sZ (by decide)).trans hz)
              simp only [simSteps]
              cases hsu : splitUnary z with
              | none =>
                rw [hsu] at hs2
                exact (hokf' hs2).1
              | some p =>
                rcases p with ⟨i, z₁⟩
                rw [hsu] at hs2
                dsimp only at hs2
                simp only [Option.bind_some]
                cases hrs : rowStep rows c i with
                | none =>
                  rw [hrs] at hs2
                  exact (hokf' hs2).1
                | some c₁ =>
                  rw [hrs] at hs2
                  rcases hs2 with ⟨h2ok, h2ctrl, h2cfg, h2z⟩
                  simp only [Option.bind_some]
                  exact hspec' rows c₁ t' z₁ h2ok
                    (hR₂.trans ((hS₁eq sRows (by decide)).trans hrows))
                    h2ctrl h2cfg ht.2 h2z
          · have hstep := runs_while_true (by simp [hok₀, ha])
              (runs_seq hpop (runs_seq hr₂ hpeek)) hrest
            refine runs_mono hstep ?_
            simp only [List.length_cons]
            have hmul : (rest.length + 1) * (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 510) =
                rest.length * (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 510) +
                (1200 * (N + 1) * (N + 1) * (N + 1) * (N + 1) * (N + 1) + 510) := by ring
            omega
    obtain ⟨r', S', _, hspec', hR', hSC', hStop', hT', hC', hZ', hCfg', hE', hr'⟩ :=
      hloop (getW S sT) { r with a := (getW S sT).head? } S rfl rfl hRows hCtrl hZ hInv hEmpty
    exact ⟨r', S', fun h => Bool.noConfusion h,
      fun rows c t z _ hrows hctrl hcfg ht hz => hspec' rows c t z hok hrows hctrl hcfg ht hz,
      hR', hSC', hStop', hT', hC', hZ', hCfg', hE',
      runs_mono (runs_whenOk_true hok (runs_seq (runs_peekA sT r S) hr')) (by omega)⟩

/- ## Section 6: Phase 4 (Final Check & Cleanup), Main Program, and `OMA.solution` -/

def pFinalCheck : Prog :=
  .seq (whenOk (checkEmpty sZ))
    (.seq (whenOk (eqStacks sCtrl sStopCtrl))
      (whenOk (eqStacks sCfg sStop)))

lemma runs_pFinalCheck (r : Reg) (S : Stk) (N : ℕ)
    (hRows : (getW S sRows).length ≤ N)
    (hCtrl : (getW S sCtrl).length ≤ N)
    (hSC : (getW S sStopCtrl).length ≤ N)
    (hCfg : (getW S sCfg).length ≤ 11 * (N + 1) * (N + 1) * (N + 1))
    (hStop : (getW S sStop).length ≤ 2 * N)
    (hT : (getW S sT).length ≤ N)
    (hZ : (getW S sZ).length ≤ N)
    (hEmpty : AllEmptyExcept [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] S) :
    ∃ r' S',
      r'.ok = (r.ok && (getW S sZ).isEmpty &&
        decide (getW S sCtrl = getW S sStopCtrl) &&
        decide (getW S sCfg = getW S sStop)) ∧
      S' none = [] ∧
      (∀ k : Work, (getW S' k).length ≤ 11 * (N + 1) * (N + 1) * (N + 1)) ∧
      Runs pFinalCheck r S r' S' (72 * (N + 1) * (N + 1) * (N + 1) + 30) := by
  have h1 : ∃ r₁, r₁.ok = (r.ok && (getW S sZ).isEmpty) ∧
      Runs (whenOk (checkEmpty sZ)) r S r₁ S 4 := by
    cases hok : r.ok with
    | false =>
      exact ⟨r, by simp [hok], runs_mono (runs_whenOk_false hok) (by omega)⟩
    | true =>
      obtain ⟨r₁, hok₁, hr₁⟩ := runs_checkEmpty sZ r S
      exact ⟨r₁, by rw [hok₁, hok], runs_mono (runs_whenOk_true hok hr₁) (by omega)⟩
  obtain ⟨r₁, hok₁, hr₁⟩ := h1
  have h2 : ∃ r₂ S₂,
      r₂.ok = (r₁.ok && decide (getW S sCtrl = getW S sStopCtrl)) ∧
      (getW S₂ sCtrl).length ≤ (getW S sCtrl).length ∧
      (getW S₂ sStopCtrl).length ≤ (getW S sStopCtrl).length ∧
      AgreeExceptW [sCtrl, sStopCtrl] S S₂ ∧
      Runs (whenOk (eqStacks sCtrl sStopCtrl)) r₁ S r₂ S₂ (6 * (getW S sCtrl).length + 10) := by
    cases h1ok : r₁.ok with
    | false =>
      exact ⟨r₁, S, by simp [h1ok], le_rfl, le_rfl, agreeExceptW_refl _ _,
        runs_mono (runs_whenOk_false h1ok) (by omega)⟩
    | true =>
      obtain ⟨r₂, S₂, hok₂, hlc, hlsc, hfr₂, hr₂⟩ := runs_eqStacks sCtrl sStopCtrl (by decide) r₁ S
      exact ⟨r₂, S₂, by rw [hok₂, h1ok], hlc, hlsc, hfr₂, runs_mono (runs_whenOk_true h1ok hr₂) (by omega)⟩
  obtain ⟨r₂, S₂, hok₂, hlCtrl₂, hlSC₂, hfr₂, hr₂⟩ := h2
  have hS₂cfg : getW S₂ sCfg = getW S sCfg := hfr₂.2 sCfg (by decide)
  have hS₂stop : getW S₂ sStop = getW S sStop := hfr₂.2 sStop (by decide)
  have h3 : ∃ r₃ S₃,
      r₃.ok = (r₂.ok && decide (getW S₂ sCfg = getW S₂ sStop)) ∧
      (getW S₃ sCfg).length ≤ (getW S₂ sCfg).length ∧
      (getW S₃ sStop).length ≤ (getW S₂ sStop).length ∧
      AgreeExceptW [sCfg, sStop] S₂ S₃ ∧
      Runs (whenOk (eqStacks sCfg sStop)) r₂ S₂ r₃ S₃ (6 * (getW S₂ sCfg).length + 10) := by
    cases h2ok : r₂.ok with
    | false =>
      exact ⟨r₂, S₂, by simp [h2ok], le_rfl, le_rfl, agreeExceptW_refl _ _,
        runs_mono (runs_whenOk_false h2ok) (by omega)⟩
    | true =>
      obtain ⟨r₃, S₃, hok₃, hlc, hls, hfr₃, hr₃⟩ := runs_eqStacks sCfg sStop (by decide) r₂ S₂
      exact ⟨r₃, S₃, by rw [hok₃, h2ok], hlc, hls, hfr₃, runs_mono (runs_whenOk_true h2ok hr₃) (by omega)⟩
  obtain ⟨r₃, S₃, hok₃, hlCfg₃, hlStop₃, hfr₃, hr₃⟩ := h3
  have hfr23 : AgreeExceptW [sCtrl, sStopCtrl, sCfg, sStop] S S₃ :=
    agreeExceptW_mono (agreeExceptW_trans hfr₂ hfr₃) (by decide)
  have hN_le : 2 * N ≤ 11 * (N + 1) * (N + 1) * (N + 1) := by
    have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h11 : 11 * (N + 1) * (N + 1) * (N + 1) = 11 * ((N + 1) * (N + 1) * (N + 1)) := by ring
    omega
  refine ⟨r₃, S₃, ?_, hfr23.1.trans hEmpty.1, ?_, ?_⟩
  · rw [hok₃, hok₂, hok₁, hS₂cfg, hS₂stop]
  · intro k
    by_cases h1 : k = sCtrl
    · subst h1; rw [hfr₃.2 sCtrl (by decide)]; omega
    · by_cases h2 : k = sStopCtrl
      · subst h2; rw [hfr₃.2 sStopCtrl (by decide)]; omega
      · by_cases h3 : k = sCfg
        · subst h3; rw [hS₂cfg] at hlCfg₃; omega
        · by_cases h4 : k = sStop
          · subst h4; rw [hS₂stop] at hlStop₃; omega
          · have hnot : k ∉ [sCtrl, sStopCtrl, sCfg, sStop] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨h1, h2, h3, h4⟩
            rw [hfr23.2 k hnot]
            by_cases h5 : k = sRows
            · subst h5; omega
            · by_cases h6 : k = sT
              · subst h6; omega
              · by_cases h7 : k = sZ
                · subst h7; omega
                · have hnot0 : k ∉ [sRows, sCtrl, sStopCtrl, sCfg, sStop, sT, sZ] := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                    exact ⟨h5, h1, h2, h3, h4, h6, h7⟩
                  rw [hEmpty.2 k hnot0]; simp
  · rw [hS₂cfg] at hr₃
    have hrun := runs_seq hr₁ (runs_seq hr₂ hr₃)
    refine runs_mono hrun ?_
    have hN3 : N ≤ (N + 1) * (N + 1) * (N + 1) := by
      have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h11 : 11 * (N + 1) * (N + 1) * (N + 1) = 11 * ((N + 1) * (N + 1) * (N + 1)) := by ring
    have h72 : 72 * (N + 1) * (N + 1) * (N + 1) = 72 * ((N + 1) * (N + 1) * (N + 1)) := by ring
    omega

def clearWorkBelow : (n : ℕ) → n ≤ 26 → Prog
  | 0, _ => .noop
  | n + 1, hn => .seq (clearWorkBelow n (Nat.le_of_succ_le hn)) (clearW ⟨n, hn⟩)

lemma runs_clearWorkBelow (n : ℕ) (hn : n ≤ 26) (r : Reg) (S : Stk) (M : ℕ)
    (hM : ∀ k : Work, (getW S k).length ≤ M) :
    ∃ r' S',
      r'.ok = r.ok ∧
      S' none = S none ∧
      (∀ k : Work, k.val < n → getW S' k = []) ∧
      (∀ k : Work, (getW S' k).length ≤ M) ∧
      Runs (clearWorkBelow n hn) r S r' S' (n * (3 * M + 2)) := by
  induction n with
  | zero =>
    exact ⟨r, S, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hM,
      runs_mono (runs_noop r S) (by simp)⟩
  | succ n ih =>
    obtain ⟨r₁, S₁, hok₁, hio₁, hcl₁, hM₁, hr₁⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨r₂, S₂, hok₂, hcl₂, hfr₂, hr₂⟩ := runs_clearW ⟨n, hn⟩ r₁ S₁
    refine ⟨r₂, S₂, hok₂.trans hok₁, hfr₂.1.trans hio₁, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkn : k = ⟨n, hn⟩
      · subst hkn; exact hcl₂
      · have hlt : k.val < n := by
          have hne : k.val ≠ n := fun h => hkn (Fin.ext h)
          omega
        exact (hfr₂.2 k (by simp [hkn])).trans (hcl₁ k hlt)
    · intro k
      by_cases hkn : k = ⟨n, hn⟩
      · subst hkn; rw [hcl₂]; simp
      · rw [hfr₂.2 k (by simp [hkn])]; exact hM₁ k
    · have hlen := hM₁ ⟨n, hn⟩
      have hrun := runs_seq hr₁ hr₂
      refine runs_mono hrun ?_
      simp only [Nat.succ_mul]
      omega

def clearAllWork : Prog := clearWorkBelow 26 le_rfl

def pFinish : Prog :=
  .seq clearAllWork
    (.seq (.push none (fun r => r.ok))
      (.load (fun _ => initReg)))

lemma runs_pFinish (r : Reg) (S : Stk) (M : ℕ)
    (hio : S none = []) (hM : ∀ k : Work, (getW S k).length ≤ M) :
    ∃ S',
      S' none = [r.ok] ∧
      (∀ k : Work, getW S' k = []) ∧
      Runs pFinish r S initReg S' (78 * M + 54) := by
  obtain ⟨r₁, S₁, hok₁, hio₁, hcl₁, _, hr₁⟩ := runs_clearWorkBelow 26 le_rfl r S M hM
  set S₂ : Stk := Function.update S₁ none (r₁.ok :: S₁ none)
  have hpush := runs_push none (fun r => r.ok) r₁ S₁
  have hload := runs_load (fun _ => initReg) r₁ S₂
  refine ⟨S₂, ?_, ?_, runs_mono (runs_seq hr₁ (runs_seq hpush hload)) (by omega)⟩
  · change r₁.ok :: S₁ none = [r.ok]
    rw [hok₁, hio₁, hio]
    rfl
  · intro k
    have hget : getW S₂ k = getW S₁ k := by
      dsimp [getW, S₂, Function.update]
    exact hget.trans (hcl₁ k k.isLt)

/-- Complete verifier program combining Phases 0–4 and output cleanup. -/
def mainProg : Prog :=
  .seq pDecodeInput
    (.seq pParseOuter
      (.seq pInitHeader
        (.seq pSimLoop
          (.seq pFinalCheck pFinish))))

noncomputable def timePoly : Polynomial ℕ :=
  Polynomial.C 4000 * (Polynomial.X + 1) ^ 6 + Polynomial.C 1000

lemma timePoly_eval (N : ℕ) : timePoly.eval N = 4000 * (N + 1) ^ 6 + 1000 := by
  simp [timePoly]

lemma initList_stk_none (L : List Bool) :
    (initList mainProg.toFinTM2 L).stk none = L := rfl

lemma initList_stk_some (L : List Bool) (k : Work) :
    getW (initList mainProg.toFinTM2 L).stk k = [] := rfl

lemma stk_eq_haltList (S : Stk) (b : Bool)
    (hio : S none = [b]) (hwork : ∀ k : Work, getW S k = []) :
    S = (haltList mainProg.toFinTM2 [b]).stk := by
  funext k
  cases k with
  | none => exact hio
  | some w => exact hwork w

/-- Main theorem for `mainProg`: halts on EVERY input `L : List Bool` in polynomial time,
and returns the exact Boolean specification on well-formed outer instances. -/
lemma runs_mainProg (L : List Bool) :
    ∃ (b : Bool) (n : ℕ),
      n ≤ timePoly.eval L.length ∧
      (flip bind mainProg.toFinTM2.step)^[n] (some (initList mainProg.toFinTM2 L)) =
        some (haltList mainProg.toFinTM2 [b]) ∧
      (∀ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ))
         (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
         (x : List Bool) (bBound t : ℕ) (z : List Bool),
        L = bitEncode (delimit (bitEncode (h, rows)) ++ delimit x ++
          List.replicate bBound true ++ [false] ++ List.replicate t true, z) →
        (b = true ↔
          ∃ (w : List Bool) (ids : List ℕ), w.length ≤ bBound ∧ ids.length = t ∧
            (∀ i ∈ ids, i < rows.length) ∧
            z = delimit w ++ ids.flatMap (fun i => List.replicate i true ++ [false]) ∧
            let start : ℕ × List (List ℕ) := (h.1, h.2.2.map (fun spec =>
              if spec.1 then (bitEncode (x, w)).map (fun (bit : Bool) => if bit then spec.2.2.1 else spec.2.1)
              else []))
            let stop : ℕ × List (List ℕ) := (h.2.1, h.2.2.map (fun spec => spec.2.2.2))
            ids.foldlM (rowStep rows) start = some stop)) := by
  set S₀ := (initList mainProg.toFinTM2 L).stk
  set N := L.length
  obtain ⟨r₁, S₁, hspec₁, hlen₁, hE₁, hr₁⟩ :=
    runs_pDecodeInput L S₀ (initList_stk_none L) (initList_stk_some L)
  obtain ⟨r₂, S₂, hok₂f, hspec₂, hHR₂, hXW₂, hT₂, hZ₂, hE₂, hr₂⟩ :=
    runs_pParseOuter r₁ S₁ N hlen₁ hE₁
  obtain ⟨r₃, S₃, hok₃f, hspec₃, hRows₃, hCtrl₃, hSC₃, hCfg₃, hStop₃, hT₃eq, hZ₃eq, hE₃, hr₃⟩ :=
    runs_pInitHeader r₂ S₂ N hHR₂ hXW₂ hE₂
  have hInv₃ : (getW S₃ sCfg).length + (getW S₃ sT).length * N ≤ 11 * (N + 1) * (N + 1) * (N + 1) := by
    rw [hT₃eq]
    have hTN : (getW S₂ sT).length * N ≤ (N + 1) * (N + 1) * (N + 1) := by
      calc (getW S₂ sT).length * N ≤ N * N := Nat.mul_le_mul_right N hT₂
        _ = N * N * 1 := by ring
        _ ≤ (N + 1) * (N + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h10 : 10 * (N + 1) * (N + 1) * (N + 1) = 10 * ((N + 1) * (N + 1) * (N + 1)) := by ring
    have h11 : 11 * (N + 1) * (N + 1) * (N + 1) = 11 * ((N + 1) * (N + 1) * (N + 1)) := by ring
    omega
  obtain ⟨r₄, S₄, hok₄f, hspec₄, hRows₄eq, hSC₄eq, hStop₄eq, hT₄le, hCtrl₄, hZ₄, hCfg₄, hE₄, hr₄⟩ :=
    runs_pSimLoop r₃ S₃ N hRows₃ hCtrl₃ (by rw [hZ₃eq]; exact hZ₂) hInv₃ hE₃
  obtain ⟨r₅, S₅, hok₅, hio₅, hM₅, hr₅⟩ :=
    runs_pFinalCheck r₄ S₄ N
      (by rw [hRows₄eq]; exact hRows₃) hCtrl₄
      (by rw [hSC₄eq]; exact hSC₃) hCfg₄
      (by rw [hStop₄eq]; exact hStop₃)
      (by rw [hT₃eq] at hT₄le; omega) hZ₄ hE₄
  obtain ⟨S₆, hio₆, hwork₆, hr₆⟩ :=
    runs_pFinish r₅ S₅ (11 * (N + 1) * (N + 1) * (N + 1)) hio₅ hM₅
  have hS₆_eq : S₆ = (haltList mainProg.toFinTM2 [r₅.ok]).stk := stk_eq_haltList S₆ r₅.ok hio₆ hwork₆
  have hrun_all : Runs mainProg initReg S₀ initReg (haltList mainProg.toFinTM2 [r₅.ok]).stk
      (4000 * (N + 1) ^ 6 + 999) := by
    rw [← hS₆_eq]
    have hrun := runs_seq hr₁ (runs_seq hr₂ (runs_seq hr₃ (runs_seq hr₄ (runs_seq hr₅ hr₆))))
    refine runs_mono hrun ?_
    set P := N + 1
    have hP1 : N ≤ P := by omega
    have hP2 : P ≤ P * P := Nat.le_mul_of_pos_right P (by omega)
    have hP3 : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hP4 : P * P * P ≤ P * P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hP5 : P * P * P * P ≤ P * P * P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hP6 : P * P * P * P * P ≤ P * P * P * P * P * P := Nat.le_mul_of_pos_right _ (by omega)
    have hpow6 : P ^ 6 = P * P * P * P * P * P := by ring
    have hloop_le :
        (getW S₃ sT).length * (1200 * P * P * P * P * P + 510) ≤
        1200 * (P * P * P * P * P * P) + 510 * P := by
      have hT3 : (getW S₃ sT).length ≤ P := by rw [hT₃eq]; omega
      calc (getW S₃ sT).length * (1200 * P * P * P * P * P + 510)
          ≤ P * (1200 * P * P * P * P * P + 510) := Nat.mul_le_mul_right _ hT3
        _ = 1200 * (P * P * P * P * P * P) + 510 * P := by ring
    have h700 : 700 * P * P * P = 700 * (P * P * P) := by ring
    have h72 : 72 * P * P * P = 72 * (P * P * P) := by ring
    have h858 : 78 * (11 * P * P * P) = 858 * (P * P * P) := by ring
    rw [hpow6]
    omega
  obtain ⟨n, hn, heval⟩ := runs_to_evals mainProg L [r₅.ok] (4000 * (N + 1) ^ 6 + 999) hrun_all
  refine ⟨r₅.ok, n, by rw [timePoly_eval]; omega, heval, ?_⟩
  intro h rows x bBound t z hL
  obtain ⟨h1ok, h1inst, h1z⟩ := hspec₁ _ z hL
  have hs2 := hspec₂ (bitEncode (h, rows)) x bBound t z h1ok h1inst h1z
  cases huz : undelimit z with
  | none =>
    rw [huz] at hs2
    have h3f := hok₃f hs2
    have h4f := (hok₄f h3f).1
    have h5f : r₅.ok = false := by rw [hok₅, h4f]; rfl
    rw [h5f]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w ids _ _ _ hz _
    rw [hz, undelimit_delimit] at huz
    cases huz
  | some wz =>
    rcases wz with ⟨w, z₁⟩
    rw [huz] at hs2
    dsimp only at hs2
    by_cases hwb : w.length ≤ bBound
    · rw [if_pos hwb] at hs2
      rcases hs2 with ⟨h2ok, h2hr, h2xw, h2t, h2z⟩
      obtain ⟨h3ok, h3rows, h3ctrl, h3sc, h3cfg, h3stop, h3t, h3z⟩ :=
        hspec₃ h rows (bitEncode (x, w)) h2ok h2hr h2xw
      let startW : ℕ × List (List ℕ) := (h.1, h.2.2.map (fun spec =>
        if spec.1 then (bitEncode (x, w)).map (fun (bit : Bool) => if bit then spec.2.2.1 else spec.2.1)
        else []))
      let stopW : ℕ × List (List ℕ) := (h.2.1, h.2.2.map (fun spec => spec.2.2.2))
      have hs4 := hspec₄ rows startW t z₁ h3ok h3rows h3ctrl h3cfg (h3t.trans h2t) (h3z.trans h2z)
      have hz_eq : z = delimit w ++ z₁ := (undelimit_eq_some_iff z w z₁).mp huz
      cases hsim : simSteps rows t startW z₁ with
      | none =>
        rw [hsim] at hs4
        have h5f : r₅.ok = false := by rw [hok₅, hs4]; rfl
        rw [h5f]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro w' ids _ hlen hmem hz' hfold
        have hu' : undelimit z = some (w', ids.flatMap (fun i => List.replicate i true ++ [false])) := by
          rw [hz', undelimit_delimit]
        have hp := Option.some.inj (huz.symm.trans hu')
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        have hsome := (simSteps_eq_some_iff rows t startW stopW
          (ids.flatMap (fun i => List.replicate i true ++ [false])) []).mpr
          ⟨ids, hlen, hmem, by simp, hfold⟩
        rw [hsome] at hsim
        cases hsim
      | some res =>
        rcases res with ⟨c_end, z₂⟩
        rw [hsim] at hs4
        rcases hs4 with ⟨h4ok, h4ctrl, h4cfg, h4z⟩
        have h5_iff : r₅.ok = true ↔ z₂ = [] ∧ c_end = stopW := by
          rw [hok₅, h4ok, h4z, h4ctrl, h4cfg, hSC₄eq, h3sc, hStop₄eq, h3stop]
          simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hz2e, hc1⟩, hc2⟩
            refine ⟨?_, Prod.ext (bitEncode_injective (ofBits_injective hc1)) (encStacks_injective hc2)⟩
            cases z₂ with
            | nil => rfl
            | cons _ _ => simp [ofBits] at hz2e
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl⟩, rfl⟩
        rw [h5_iff]
        constructor
        · rintro ⟨rfl, rfl⟩
          obtain ⟨ids, hlen, hmem, hz₁, hfold⟩ :=
            (simSteps_eq_some_iff rows t startW stopW z₁ []).mp hsim
          simp only [List.append_nil] at hz₁
          exact ⟨w, ids, hwb, hlen, hmem, by rw [hz_eq, hz₁], hfold⟩
        · rintro ⟨w', ids, _, hlen, hmem, hz', hfold⟩
          have hu' : undelimit z = some (w', ids.flatMap (fun i => List.replicate i true ++ [false])) := by
            rw [hz', undelimit_delimit]
          have hp := Option.some.inj (huz.symm.trans hu')
          rcases Prod.mk.inj hp with ⟨rfl, hz₁_eq⟩
          have hsome := (simSteps_eq_some_iff rows t startW stopW z₁ []).mpr
            ⟨ids, hlen, hmem, by simp [hz₁_eq], hfold⟩
          have hpair := Option.some.inj (hsim.symm.trans hsome)
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
    · rw [if_neg hwb] at hs2
      have h3f := hok₃f hs2
      have h4f := (hok₄f h3f).1
      have h5f : r₅.ok = false := by rw [hok₅, h4f]; rfl
      rw [h5f]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w' ids hw' _ _ hz' _
      have hu' : undelimit z = some (w', ids.flatMap (fun i => List.replicate i true ++ [false])) := by
        rw [hz', undelimit_delimit]
      have hp := Option.some.inj (huz.symm.trans hu')
      rcases Prod.mk.inj hp with ⟨rfl, _⟩
      exact hwb hw'

/-- The polynomial-time verifier function `V`, defined as the unique halting output of `mainProg`. -/
noncomputable def V (p : List Bool × List Bool) : Bool :=
  Classical.choose (runs_mainProg (bitEncode p))

lemma isPolyTime_V : IsPolyTime V := by
  refine ⟨{
    tm := mainProg.toFinTM2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun p => ?_
  }⟩
  have hspec := Classical.choose_spec (runs_mainProg (bitEncode p))
  have hn := Classical.choose_spec hspec
  refine ⟨⟨Classical.choose hspec, ?_⟩, hn.1⟩
  have h1 : (List.map (Equiv.refl Bool).invFun (bitEncode p) :
      List (mainProg.toFinTM2.Γ mainProg.toFinTM2.k₀)) = bitEncode p := List.map_id _
  have h2 : (List.map (Equiv.refl Bool).invFun (bitEncode (V p)) :
      List (mainProg.toFinTM2.Γ mainProg.toFinTM2.k₁)) = [V p] := by
    change List.map id [V p] = [V p]
    exact List.map_id _
  exact (congrArg (fun l => (flip bind mainProg.toFinTM2.step)^[Classical.choose hspec]
      (some (initList mainProg.toFinTM2 l))) h1).trans
    (hn.2.1.trans (congrArg (fun l => some (haltList mainProg.toFinTM2 l)) h2.symm))

lemma V_correct
    (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ))
    (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
    (x : List Bool) (b t : ℕ) (z : List Bool) :
    (V (delimit (bitEncode (h, rows)) ++ delimit x ++ List.replicate b true ++ [false] ++
      List.replicate t true, z) = true ↔
    ∃ (w : List Bool) (ids : List ℕ), w.length ≤ b ∧ ids.length = t ∧
      (∀ i ∈ ids, i < rows.length) ∧
      z = delimit w ++ ids.flatMap (fun i => List.replicate i true ++ [false]) ∧
      let start : ℕ × List (List ℕ) := (h.1, h.2.2.map (fun spec =>
        if spec.1 then (bitEncode (x, w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
        else []))
      let stop : ℕ × List (List ℕ) := (h.2.1, h.2.2.map (fun spec => spec.2.2.2))
      let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
        (rows[i]?).bind (fun row =>
          let pairs := c.2.zip row.2.2
          if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
              pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
          then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
          else none)
      ids.foldlM step start = some stop) := by
  have hspec := Classical.choose_spec
    (runs_mainProg (bitEncode (delimit (bitEncode (h, rows)) ++ delimit x ++
      List.replicate b true ++ [false] ++ List.replicate t true, z)))
  rcases hspec with ⟨_, _, _, hcorr⟩
  exact hcorr h rows x b t z rfl

end RowVerifier

theorem OMA.solution :
    OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1.H1 :=
  ⟨RowVerifier.V, RowVerifier.isPolyTime_V, RowVerifier.V_correct⟩
