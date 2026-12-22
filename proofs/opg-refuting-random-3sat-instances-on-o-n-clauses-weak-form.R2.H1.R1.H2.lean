import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1.H2: hypothesis H2 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1
-- Credit: @MK-Henry
-- Method: a structured stack program (four stacks over Bool, control state Option Bool, no
-- library calls) reads the unary counter, copies the two self-delimiting headers, copies one
-- clause per counter token, drains the rest of the input and reverses the buffer onto the
-- output stack. Its execution from the input store to the output store is proved for every
-- input, with at most 100 (|x|+1)^2 source instructions; the substitution compiler below turns
-- this into a Mathlib TM2ComputableInPolyTime witness.
-- The compiler (sections marked with ===== file names) is embedded from @szymtor's
-- compositional-polytime (Apache-2.0): concepts/Lax218471 and proofs/Lax218471Proofs, with the
-- concept-file axioms dropped (only definitions kept), a hand-written Fintype instance for
-- Call.Phase, and small simp/rfl adjustments so that it compiles on the platform toolchain
-- without nonstandard options.


-- ===== concepts/Lax218471/PolynomialTime.lean =====
section
/-!
---
title: Polynomial-time implementations of encoded functions and contracts
type: definition
---
Polynomial time is measured in the length of the specified input encoding.
An implementation contains an actual finite TM2 and a polynomial time bound.
A contract may restrict the valid inputs: callers must establish the contract
at every call. This permits direct use of algorithms whose correctness is
known only on well-formed encodings.
-/

namespace Lax218471.PolynomialTime

open Turing

/-- Existence of a finite machine computing an encoded function in polynomial time. -/
def Polytime {α β A B : Type} (ea : α → List A) (eb : β → List B) (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

/-- A finite machine and a time bound realizing every input/output pair of a contract. -/
structure Implementation {A : Type} (R : List A → List A → Prop) extends
    TM2ComputableAux A A where
  time : Polynomial ℕ
  correct : ∀ x y, R x y →
    Nonempty (TM2OutputsInTime tm (x.map inputAlphabet.symm)
      (some (y.map outputAlphabet.symm)) (time.eval x.length))

/-- The input/output relation of an encoded function. -/
def Graph {α β A : Type} (ea : α → List A) (eb : β → List A) (f : α → β)
    (x y : List A) : Prop := ∃ a, ea a = x ∧ eb (f a) = y

end Lax218471.PolynomialTime
end

-- ===== concepts/Lax218471/Subroutine.lean =====
section
/-!
---
title: Finite stack subroutines and their interfaces
type: definition
---
A subroutine has access to the caller's stacks and finite control, together
with a private finite collection of working stacks and private finite control.
At entry and return its private stacks are empty and its private control is
reset. Execution counts actual TM2 transitions. This interface makes repeated
calls and preservation of unrelated caller data explicit.
-/

namespace Lax218471.Subroutine

open Turing

/-- The data visible to a caller between subroutine calls. -/
structure Store {K : Type} (Γ : K → Type) (σ : Type) where
  state : σ
  stk : ∀ k, List (Γ k)

/-- An ordinary finite TM2 program with a private working region. -/
structure Routine {K : Type} (Γ : K → Type) (σ : Type) where
  W : Type
  [workEq : DecidableEq W]
  [workFin : Fintype W]
  Δ : W → Type
  τ : Type
  [stateFin : Fintype τ]
  initial : τ
  Label : Type
  [labelFin : Fintype Label]
  entry : Label
  code : Label → TM2.Stmt (Sum.elim Γ Δ) Label (σ × τ)

namespace Routine

variable {K σ : Type} {Γ : K → Type} (p : Routine Γ σ)

instance : DecidableEq p.W := p.workEq
instance : Fintype p.W := p.workFin
instance : Fintype p.τ := p.stateFin
instance : Fintype p.Label := p.labelFin

/-- A boundary configuration contains no private working data. -/
def boundary (l : Option p.Label) (s : Store Γ σ) :
    TM2.Cfg (Sum.elim Γ p.Δ) p.Label (σ × p.τ) where
  l := l
  var := (s.state, p.initial)
  stk := fun | .inl k => s.stk k | .inr _ => []

/-- Exact execution from a clean entry to a clean return. -/
def Executes [DecidableEq K] (s t : Store Γ σ) (n : ℕ) : Prop :=
  (fun c => c.bind (TM2.step p.code))^[n] (some (p.boundary (some p.entry) s)) =
    some (p.boundary none t)

end Routine
end Lax218471.Subroutine
end

-- ===== concepts/Lax218471/Programs.lean =====
section
/-!
---
title: Structured stack programs with black-box calls
type: definition
---
Programs use stack operations, finite control, sequencing, conditionals,
while loops, and calls to a fixed library of contracts. A call replaces one
stack with its result and preserves every other stack and the caller's control.
The execution relation records the number of source instructions and a bound
on all call argument and result lengths. In particular, a polynomial bound
on the number of iterations alone does not assert polynomial time.
-/

namespace Lax218471.Programs

open Subroutine

variable {K A σ I : Type}

/-- One local operation; the control type is finite when programs are compiled. -/
inductive Op (K A σ : Type)
  | push (k : K) (f : σ → A)
  | pop (k : K) (f : σ → Option A → σ)
  | peek (k : K) (f : σ → Option A → σ)
  | load (f : σ → σ)

/-- A finite program with named library calls. Loops retain their body as finite code. -/
inductive Program (K A σ I : Type)
  | atom (o : Op K A σ)
  | call (i : I) (port : K)
  | seq (p q : Program K A σ I)
  | branch (b : σ → Bool) (p q : Program K A σ I)
  | loop (b : σ → Bool) (p : Program K A σ I)

def Op.apply [DecidableEq K] (o : Op K A σ) (s : Store (fun _ : K => A) σ) :
    Store (fun _ : K => A) σ :=
  match o with
  | .push k f => ⟨s.state, Function.update s.stk k (f s.state :: s.stk k)⟩
  | .pop k f => ⟨f s.state (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | .peek k f => ⟨f s.state (s.stk k).head?, s.stk⟩
  | .load f => ⟨f s.state, s.stk⟩

/-- Source execution, with a bound on the length of every argument and reply. -/
inductive Executes [DecidableEq K] (R : I → List A → List A → Prop) (size : ℕ) :
    Program K A σ I → Store (fun _ : K => A) σ → Store (fun _ : K => A) σ → ℕ → Prop
  | atom (o) (s) : Executes R size (.atom o) s (o.apply s) 1
  | call (i) (port) (s) (y) : R i (s.stk port) y →
      (s.stk port).length ≤ size → y.length ≤ size →
      Executes R size (.call i port) s ⟨s.state, Function.update s.stk port y⟩ 1
  | seq {p q s u t a b} : Executes R size p s u a → Executes R size q u t b →
      Executes R size (.seq p q) s t (a + b)
  | branch_true {p q s t a} {b : σ → Bool} : b s.state = true →
      Executes R size p s t a → Executes R size (.branch b p q) s t (a + 1)
  | branch_false {p q s t a} {b : σ → Bool} : b s.state = false →
      Executes R size q s t a → Executes R size (.branch b p q) s t (a + 1)
  | loop_false {p s} {b : σ → Bool} : b s.state = false →
      Executes R size (.loop b p) s s 1
  | loop_true {p s u t a c} {b : σ → Bool} : b s.state = true →
      Executes R size p s u a → Executes R size (.loop b p) u t c →
      Executes R size (.loop b p) s t (a + c + 1)

end Lax218471.Programs
end

-- ===== concepts/Lax218471/Substitution.lean =====
section
/-!
---
title: Polynomial-time substitution of black-box subroutines
type: theorem
---
A structured program with a fixed library of polynomial-time subroutines
compiles to an ordinary finite stack Turing machine. Every call includes
argument transfer, execution of the supplied machine, output transfer, and
cleanup of private storage. A bound on source instructions and on every
argument and reply yields a polynomial bound on actual machine execution.

The library is chosen before the input. Its implementations may be supplied
existentially by other theorems. Calls may be adaptive and may occur inside
loops, provided the execution proof supplies the stated uniform size bound.
-/

namespace Lax218471.Substitution

open Subroutine Programs PolynomialTime

/-- The caller's initial or final store, with a single designated data stack. -/
def ioStore {K A σ : Type} [DecidableEq K]
    (port : K) (initial : σ) (xs : List A) : Store (fun _ : K => A) σ :=
  ⟨initial, Function.update (fun _ => []) port xs⟩

end Lax218471.Substitution
end

-- ===== proofs/Lax218471Proofs/Runs.lean =====
section
namespace Lax218471Proofs

/-- A finite run, recording the exact number of successful transitions. -/
inductive Runs {α : Type} (step : α → Option α) : α → α → ℕ → Prop
  | refl (a) : Runs step a a 0
  | cons {a b c n} : step a = some b → Runs step b c n → Runs step a c (n + 1)

namespace Runs

variable {α : Type} {step : α → Option α}

theorem trans {a b c : α} {m n : ℕ}
    (h : Runs step a b m) (h' : Runs step b c n) : Runs step a c (m + n) := by
  induction h with
  | refl => simpa using h'
  | cons hab _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cons hab (ih h')

theorem one {a b : α} (h : step a = some b) : Runs step a b 1 :=
  cons h (refl b)

theorem iterate {a b : α} {n : ℕ} (h : Runs step a b n) :
    (fun x => x.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hab _ ih => simpa [Function.iterate_succ_apply, hab] using ih

theorem iterate_none (n : ℕ) : (fun x => x.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply] using ih

theorem of_iterate {a b : α} {n : ℕ}
    (h : (fun x => x.bind step)^[n] (some a) = some b) : Runs step a b n := by
  induction n generalizing a with
  | zero => cases Option.some.inj h; exact .refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply, Option.bind_some] at h
      cases hs : step a with
      | none =>
          rw [hs] at h
          simp [iterate_none] at h
      | some c => exact .cons hs (ih (by simpa [hs] using h))

end Runs
end Lax218471Proofs
end

-- ===== proofs/Lax218471Proofs/PolynomialBounds.lean =====
section
namespace Lax218471Proofs.PolynomialBounds

/-- Natural-coefficient polynomial bounds are monotone on natural inputs. -/
theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial d c =>
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

end Lax218471Proofs.PolynomialBounds
end

-- ===== proofs/Lax218471Proofs/Embedding.lean =====
section
namespace Lax218471Proofs

open Turing

variable {K J S V F L N : Type} {Γ : K → Type} {Δ : J → Type}

/-- A stack injection and a decomposition of the larger finite control into
the callee's control and an untouched frame. -/
structure Embedding (Γ : K → Type) (Δ : J → Type) (S V F : Type) where
  stack : K ↪ J
  symbol : ∀ k, Γ k ≃ Δ (stack k)
  state : V ≃ S × F

namespace Embedding

variable (e : Embedding Γ Δ S V F)

noncomputable def liftStacks (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) : List (Δ j) := by
  classical
  exact if h : ∃ k, e.stack k = j then
    let k := Classical.choose h
    (s k).map (fun a => cast (congrArg Δ (Classical.choose_spec h)) (e.symbol k a))
  else base j

theorem liftStacks_apply (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) :
    e.liftStacks base s (e.stack k) = (s k).map (e.symbol k) := by
  classical
  unfold liftStacks
  rw [dif_pos ⟨k, rfl⟩]
  dsimp only
  have h : ∀ (a : K) (ha : e.stack a = e.stack k),
      (s a).map (fun b => cast (congrArg Δ ha) (e.symbol a b)) =
        (s k).map (e.symbol k) := by
    intro a ha
    have hak := e.stack.injective ha
    subst a
    rfl
  exact h _ (Classical.choose_spec (show ∃ a, e.stack a = e.stack k from ⟨k, rfl⟩))

theorem liftStacks_outside (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) (h : ∀ k, e.stack k ≠ j) : e.liftStacks base s j = base j := by
  classical
  simp [liftStacks, not_exists.mpr h]

theorem liftStacks_eq (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (target : ∀ j, List (Δ j))
    (hin : ∀ k, target (e.stack k) = (s k).map (e.symbol k))
    (hout : ∀ j, (∀ k, e.stack k ≠ j) → target j = base j) :
    e.liftStacks base s = target := by
  classical
  funext j
  by_cases h : ∃ k, e.stack k = j
  · obtain ⟨k, rfl⟩ := h
    exact (e.liftStacks_apply base s k).trans (hin k).symm
  · exact (e.liftStacks_outside base s j (not_exists.mp h)).trans
      (hout j (not_exists.mp h)).symm

theorem liftStacks_update [DecidableEq K] [DecidableEq J]
    (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) (xs : List (Γ k)) :
    e.liftStacks base (Function.update s k xs) =
      Function.update (e.liftStacks base s) (e.stack k) (xs.map (e.symbol k)) := by
  classical
  funext j
  by_cases h : ∃ a, e.stack a = j
  · obtain ⟨a, rfl⟩ := h
    by_cases ha : a = k
    · subst a; simp [liftStacks_apply]
    · have hne : e.stack a ≠ e.stack k := fun h => ha (e.stack.injective h)
      simp [liftStacks_apply, Function.update_of_ne, ha, hne]
  · have hj : ∀ a, e.stack a ≠ j := not_exists.mp h
    have hne : j ≠ e.stack k := Ne.symm (hj k)
    simp [liftStacks_outside, hj, Function.update_of_ne, hne]

def stmt (label : L → N) (next : Option N) :
    TM2.Stmt Γ L S → TM2.Stmt Δ N V
  | .push k f q => .push (e.stack k) (fun v => e.symbol k (f (e.state v).1))
      (stmt label next q)
  | .peek k f q => .peek (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .pop k f q => .pop (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .load f q => .load (fun v => e.state.symm (f (e.state v).1, (e.state v).2))
      (stmt label next q)
  | .branch b p q => .branch (fun v => b (e.state v).1)
      (stmt label next p) (stmt label next q)
  | .goto f => .goto (fun v => label (f (e.state v).1))
  | .halt => match next with | none => .halt | some n => .goto (fun _ => n)

noncomputable def cfg (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (c : TM2.Cfg Γ L S) : TM2.Cfg Δ N V where
  l := c.l.elim next (fun l => some (label l))
  var := e.state.symm (c.var, frame)
  stk := e.liftStacks base c.stk

theorem stepAux [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k, List (Γ k)) :
    TM2.stepAux (e.stmt label next q) (e.state.symm (v, frame)) (e.liftStacks base s) =
      e.cfg label next frame base (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_update, liftStacks_apply] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, List.head?_map, Option.map_map,
        Function.comp_def] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, liftStacks_update, List.head?_map,
        List.map_tail, Option.map_map, Function.comp_def] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa [stmt, TM2.stepAux] using ih (f v) s
  | branch b p q ihp ihq =>
      cases hb : b v <;> simp [stmt, TM2.stepAux, hb, ihp, ihq]
  | goto f => simp [stmt, TM2.stepAux, cfg]
  | halt => cases next <;> rfl

theorem runs [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (small : L → TM2.Stmt Γ L S)
    (big : N → TM2.Stmt Δ N V)
    (hcode : ∀ l, big (label l) = e.stmt label next (small l))
    {a b : TM2.Cfg Γ L S} {n : ℕ} (h : Runs (TM2.step small) a b n) :
    Runs (TM2.step big) (e.cfg label next frame base a)
      (e.cfg label next frame base b) n := by
  induction h with
  | refl => exact .refl _
  | @cons a b c n hab hbc ih =>
      apply Runs.cons _ ih
      cases a with
      | mk l v s =>
          cases l with
          | none => simp [TM2.step] at hab
          | some l =>
              have hb : TM2.stepAux (small l) v s = b := Option.some.inj hab
              change some (TM2.stepAux (big (label l)) (e.state.symm (v, frame))
                (e.liftStacks base s)) = some (e.cfg label next frame base b)
              rw [hcode, e.stepAux, hb]

end Embedding
end Lax218471Proofs
end

-- ===== proofs/Lax218471Proofs/RoutineComposition.lean =====
section
namespace Lax218471Proofs.RoutineComposition

open Turing Lax218471.Subroutine

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

theorem cfg_ext {J Λ S : Type} {A : J → Type} {c d : TM2.Cfg A Λ S}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

def left (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ p.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × p.τ) (σ × (p.τ × q.τ)) q.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inl w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state := (Equiv.prodAssoc σ p.τ q.τ).symm

def right (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ q.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × q.τ) (σ × (p.τ × q.τ)) p.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inr w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state :=
    { toFun := fun v => ((v.1, v.2.2), v.2.1)
      invFun := fun v => (v.1.1, (v.2, v.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def seq (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code := Sum.elim
    (fun l => (left p q).stmt Sum.inl (some (.inr q.entry)) (p.code l))
    (fun l => (right p q).stmt Sum.inr none (q.code l))

theorem left_boundary (p q : Routine Γ σ) (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg Sum.inl (some (.inr q.entry)) q.initial (fun _ => [])
      (p.boundary l s) =
    (seq p q).boundary (l.elim (some (.inr q.entry)) (fun l => some (.inl l))) s := by
  apply cfg_ext
  · rfl
  · rfl
  apply Embedding.liftStacks_eq
  · intro k
    cases k with
    | inl k => change s.stk k = (s.stk k).map id; simp
    | inr _ => rfl
  · intro j hj
    cases j with
    | inl k => exact False.elim (hj (.inl k) rfl)
    | inr w =>
        cases w with
        | inl w => exact False.elim (hj (.inr w) rfl)
        | inr w => rfl

theorem right_boundary (p q : Routine Γ σ) (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg Sum.inr none p.initial (fun _ => []) (q.boundary l s) =
    (seq p q).boundary (l.map Sum.inr) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  apply Embedding.liftStacks_eq
  · intro k
    cases k with
    | inl k => change s.stk k = (s.stk k).map id; simp
    | inr _ => rfl
  · intro j hj
    cases j with
    | inl k => exact False.elim (hj (.inl k) rfl)
    | inr w =>
        cases w with
        | inl w => rfl
        | inr w => exact False.elim (hj (.inr w) rfl)

theorem seq_executes (p q : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (hp : p.Executes s u m) (hq : q.Executes u t n) :
    (seq p q).Executes s t (m + n) := by
  have hp' := (left p q).runs Sum.inl (some (.inr q.entry)) q.initial
    (fun _ => []) p.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hp)
  have hq' := (right p q).runs Sum.inr none p.initial
    (fun _ => []) q.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [left_boundary, left_boundary] at hp'
  rw [right_boundary, right_boundary] at hq'
  exact (hp'.trans hq').iterate

end Lax218471Proofs.RoutineComposition
end

-- ===== proofs/Lax218471Proofs/Transfer.lean =====
section
namespace Lax218471Proofs.Transfer

open Turing RoutineComposition

variable {J S F A L : Type} {Δ : J → Type} [DecidableEq J] [Inhabited A]

def jump (next : Option L) : TM2.Stmt Δ L S :=
  match next with | none => .halt | some l => .goto (fun _ => l)

def stmt (reg : S ≃ F × Option A) (src dst : J)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L) :
    TM2.Stmt Δ L S :=
  .peek src (fun v a => reg.symm ((reg v).1, a.map read))
    (.branch (fun v => (reg v).2.isSome)
      (.pop src (fun v _ => v)
        (.push dst (fun v => write ((reg v).2.getD default)) (.goto (fun _ => self))))
      (jump next))

def data (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : ∀ j, List (Δ j) :=
  Function.update (Function.update base src xs) dst ys

theorem data_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys src = xs := by
  simp [data, hne]

theorem data_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys dst = ys := by
  simp [data]

theorem update_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs zs : List (Δ src)) (ys : List (Δ dst)) :
    Function.update (data base src dst xs ys) src zs = data base src dst zs ys := by
  funext j
  by_cases hs : j = src
  · subst j; simp [data, hne]
  · by_cases hd : j = dst
    · subst j; simp [data, hne, Ne.symm hne]
    · simp [data, hs, hd]

theorem update_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys zs : List (Δ dst)) :
    Function.update (data base src dst xs ys) dst zs = data base src dst xs zs := by
  simp [data]

def cfg (reg : S ≃ F × Option A) (src dst : J) (base : ∀ j, List (Δ j))
    (l : Option L) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) : TM2.Cfg Δ L S :=
  ⟨l, reg.symm (frame, scratch), data base src dst xs ys⟩

theorem step_nil (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst [] ys) =
      cfg reg src dst base next frame none [] ys := by
  cases next <;> simp [stmt, TM2.stepAux, data_src, hne, jump, cfg]

theorem step_cons (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (x : Δ src) (xs : List (Δ src)) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst (x :: xs) ys) =
      cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys) := by
  simp [stmt, TM2.stepAux, data_src, data_dst, update_src, update_dst, hne, cfg]

theorem runs (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (code : L → TM2.Stmt Δ L S) (hcode : code self = stmt reg src dst read write self next)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) :
    Runs (TM2.step code) (cfg reg src dst base (some self) frame scratch xs ys)
      (cfg reg src dst base next frame none [] ((xs.map (write ∘ read)).reverse ++ ys))
      (xs.length + 1) := by
  induction xs generalizing scratch ys with
  | nil =>
      apply Runs.one
      simp only [cfg, TM2.step, hcode]
      congr 1
      exact step_nil reg src dst hne read write self next base frame scratch ys
  | cons x xs ih =>
      have hs : TM2.step code (cfg reg src dst base (some self) frame scratch (x :: xs) ys) =
          some (cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys)) := by
        simp only [cfg, TM2.step, hcode]
        congr 1
        exact step_cons reg src dst hne read write self next base frame scratch x xs ys
      have hh := Runs.cons hs (ih (some (read x)) (write (read x) :: ys))
      simpa [List.reverse_cons, List.append_assoc] using hh

end Lax218471Proofs.Transfer
end

-- ===== proofs/Lax218471Proofs/Call.lean =====
section
namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

inductive Phase | inputReverse | inputRestore | outputReverse | outputRestore
  deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.inputReverse, .inputRestore, .outputReverse, .outputRestore]
    (fun x => by cases x <;> simp)

abbrev Work (m : TM2ComputableAux A A) := Unit ⊕ m.tm.K
abbrev Alphabet (m : TM2ComputableAux A A) : K ⊕ Work m → Type :=
  Sum.elim (fun _ => A) (Sum.elim (fun _ => A) m.tm.Γ)
abbrev Control (m : TM2ComputableAux A A) := σ × (m.tm.σ × Option A)
abbrev Label (m : TM2ComputableAux A A) := Phase ⊕ m.tm.Λ

def register (m : TM2ComputableAux A A) : Control (σ := σ) m ≃ (σ × m.tm.σ) × Option A :=
  (Equiv.prodAssoc σ m.tm.σ (Option A)).symm

def embedding (m : TM2ComputableAux A A) :
    Embedding m.tm.Γ (Alphabet (K := K) m) m.tm.σ (Control (σ := σ) m) (σ × Option A) where
  stack := ⟨fun k => .inr (.inr k), by intro a b h; simpa using h⟩
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v.2.1, (v.1, v.2.2))
      invFun := fun v => (v.2.1, (v.1, v.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def code (m : TM2ComputableAux A A) (port : K) :
    Label m → TM2.Stmt (Alphabet (K := K) m) (Label m) (Control (σ := σ) m)
  | .inl .inputReverse => Transfer.stmt (register m) (.inl port) (.inr (.inl ()))
      id id (.inl .inputReverse) (some (.inl .inputRestore))
  | .inl .inputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀))
      id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main))
  | .inl .outputReverse => Transfer.stmt (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ()))
      m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore))
  | .inl .outputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inl port)
      id id (.inl .outputRestore) none
  | .inr l => (embedding m).stmt Sum.inr (some (.inl .outputReverse)) (m.tm.m l)

abbrev routine (m : TM2ComputableAux A A) (port : K) : Routine (fun _ : K => A) σ := by
  letI := m.tm.kFin
  letI := m.tm.σFin
  letI := m.tm.ΛFin
  exact
    { W := Work m
      Δ := Sum.elim (fun _ => A) m.tm.Γ
      τ := m.tm.σ × Option A
      initial := (m.tm.initialState, none)
      Label := Label m
      entry := .inl .inputReverse
      code := code m port }

def base (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ) :
    ∀ j, List (Alphabet (K := K) m j)
  | .inl k => s.stk k
  | .inr _ => []

def clear (port : K) (s : Store (fun _ : K => A) σ) : Store (fun _ : K => A) σ :=
  ⟨s.state, Function.update s.stk port []⟩

def inputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inl port) (.inr (.inl ())) (base m s)
    l (s.state, m.tm.initialState) none xs ys

def loadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List A) (ys : List (m.tm.Γ m.tm.k₀)) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def unloadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List (m.tm.Γ m.tm.k₁)) (ys : List A) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def outputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inl port) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

theorem entry_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ) :
    (routine m port).boundary (some (routine m port).entry) s =
      inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [Function.update, Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine]
        · simp [Function.update, Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine, h]
    | inr w => cases w <;> simp [Function.update, Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine]

theorem input_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    inputCfg m port s (some (.inl .inputRestore)) [] xs =
      loadCfg m port s (some (.inl .inputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [Function.update, inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, clear]
        · simp [Function.update, inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, clear, h]
    | inr w =>
        cases w with
        | inl u => cases u; simp [Function.update, inputCfg, loadCfg, Transfer.cfg, Transfer.data, base]
        | inr k =>
            by_cases h : k = m.tm.k₀
            · subst k; simp [Function.update, inputCfg, loadCfg, Transfer.cfg, Transfer.data, base]
            · simp [Function.update, inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, h]

theorem output_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    unloadCfg m port s (some (.inl .outputRestore)) [] xs =
      outputCfg m port s (some (.inl .outputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [Function.update, unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, clear]
        · simp [Function.update, unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, clear, h]
    | inr w =>
        cases w with
        | inl u => cases u; simp [Function.update, unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base]
        | inr k =>
            by_cases h : k = m.tm.k₁
            · subst k; simp [Function.update, unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base]
            · simp [Function.update, unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, h]

theorem return_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List A) :
    outputCfg m port s none [] ys =
      (routine m port).boundary none ⟨s.state, Function.update s.stk port ys⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [Function.update, outputCfg, Transfer.cfg, Transfer.data, base, clear, Routine.boundary, routine]
        · simp [Function.update, outputCfg, Transfer.cfg, Transfer.data, base, clear, Routine.boundary, routine, h]
    | inr w => cases w <;> simp [Function.update, outputCfg, Transfer.cfg, Transfer.data, base, Routine.boundary, routine]

end Lax218471Proofs.Call
end

-- ===== proofs/Lax218471Proofs/CallSimulation.lean =====
section
namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

def combined (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (c : m.tm.Cfg) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) where
  l := l
  var := (s.state, (c.var, none))
  stk := fun
    | .inl k => s.stk k
    | .inr (.inl _) => []
    | .inr (.inr k) => c.stk k

theorem embedding_cfg (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (c : m.tm.Cfg) :
    (embedding m).cfg Sum.inr (some (.inl .outputReverse)) (s.state, none) (base m s) c =
      combined m s (c.l.elim (some (.inl .outputReverse)) (fun l => some (.inr l))) c := by
  apply cfg_ext
  · rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      change c.stk k = (c.stk k).map id
      simp
    · intro j hj
      cases j with
      | inl k => rfl
      | inr w =>
          cases w with
          | inl u => rfl
          | inr k => exact False.elim (hj k rfl)

theorem load_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List (m.tm.Γ m.tm.k₀)) :
    loadCfg m port s (some (.inr m.tm.main)) [] xs =
      combined m (clear port s) (some (.inr m.tm.main)) (initList m.tm xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k => simp [Function.update, loadCfg, Transfer.cfg, Transfer.data, base, combined]
    | inr w =>
        cases w with
        | inl u => cases u; simp [Function.update, loadCfg, Transfer.cfg, Transfer.data, base, combined]
        | inr k =>
            by_cases h : k = m.tm.k₀
            · subst k; simp [Function.update, loadCfg, Transfer.cfg, Transfer.data, base, combined, initList]
            · simp [Function.update, loadCfg, Transfer.cfg, Transfer.data, base, combined, initList, h]

theorem unload_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List (m.tm.Γ m.tm.k₁)) :
    unloadCfg m port s (some (.inl .outputReverse)) ys [] =
      combined m (clear port s) (some (.inl .outputReverse)) (haltList m.tm ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k => simp [Function.update, unloadCfg, Transfer.cfg, Transfer.data, base, combined]
    | inr w =>
        cases w with
        | inl u => cases u; simp [Function.update, unloadCfg, Transfer.cfg, Transfer.data, base, combined]
        | inr k =>
            by_cases h : k = m.tm.k₁
            · subst k; simp [Function.update, unloadCfg, Transfer.cfg, Transfer.data, base, combined, haltList]
            · simp [Function.update, unloadCfg, Transfer.cfg, Transfer.data, base, combined, haltList, h]

theorem callee_runs (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (xs : List (m.tm.Γ m.tm.k₀))
    (ys : List (m.tm.Γ m.tm.k₁)) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm xs) (haltList m.tm ys) n) :
    Runs (TM2.step (code m port))
      (loadCfg m port s (some (.inr m.tm.main)) [] xs)
      (unloadCfg m port s (some (.inl .outputReverse)) ys []) n := by
  have hh := (embedding m).runs Sum.inr (some (.inl .outputReverse))
    (s.state, none) (base m (clear port s)) m.tm.m (code m port) (fun _ => rfl) h
  have he : s.state = (clear port s).state := rfl
  rw [he, embedding_cfg, embedding_cfg] at hh
  rw [load_eq, unload_eq]
  exact hh

/-- A call uses the callee's exact run plus four linear transfers. Every
other caller stack and the caller's finite state are preserved. -/
theorem executes (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (ys : List A) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm ((s.stk port).map m.inputAlphabet.symm))
      (haltList m.tm (ys.map m.outputAlphabet.symm)) n) :
    (routine m port).Executes s ⟨s.state, Function.update s.stk port ys⟩
      (n + 2 * (s.stk port).length + 2 * ys.length + 4) := by
  have h₁ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inl port) (.inr (.inl ())) (by simp)
    id id (.inl .inputReverse) (some (.inl .inputRestore)) (code m port) rfl
    (base m s) (s.state, m.tm.initialState) none (s.stk port) []
  change Runs (TM2.step (code m port))
    (inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [])
    (inputCfg m port s (some (.inl .inputRestore)) []
      (((s.stk port).map (id ∘ id)).reverse ++ ([] : List A))) ((s.stk port).length + 1) at h₁
  simp only [Function.comp_id, List.map_id, List.append_nil, input_join] at h₁
  have h₂ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (by simp)
    id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (s.stk port).reverse []
  change Runs (TM2.step (code m port))
    (loadCfg m port s (some (.inl .inputRestore)) (s.stk port).reverse [])
    (loadCfg m port s (some (.inr m.tm.main)) []
      ((((s.stk port).reverse).map (m.inputAlphabet.symm ∘ id)).reverse ++ ([] : List (m.tm.Γ m.tm.k₀))))
    ((s.stk port).reverse.length + 1) at h₂
  simp only [Function.comp_id, List.map_reverse, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h₂
  have h₃ := callee_runs m port s _ _ n h
  have h₄ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (by simp)
    m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (ys.map m.outputAlphabet.symm) []
  change Runs (TM2.step (code m port))
    (unloadCfg m port s (some (.inl .outputReverse)) (ys.map m.outputAlphabet.symm) [])
    (unloadCfg m port s (some (.inl .outputRestore)) []
      (((ys.map m.outputAlphabet.symm).map (id ∘ m.outputAlphabet)).reverse ++ ([] : List A)))
    ((ys.map m.outputAlphabet.symm).length + 1) at h₄
  simp only [Function.id_comp, List.map_map, Equiv.apply_symm_apply, Function.comp_def,
    List.map_id_fun, List.append_nil, List.length_map, output_join] at h₄
  have h₅ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inl port) (by simp)
    id id (.inl .outputRestore) none (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none ys.reverse []
  change Runs (TM2.step (code m port))
    (outputCfg m port s (some (.inl .outputRestore)) ys.reverse [])
    (outputCfg m port s none [] ((ys.reverse.map (id ∘ id)).reverse ++ ([] : List A)))
    (ys.reverse.length + 1) at h₅
  simp only [Function.comp_id, List.map_id, List.reverse_reverse, List.append_nil,
    List.length_reverse, return_eq] at h₅
  have hh := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  rw [← entry_eq] at hh
  have htime : (s.stk port).length + 1 + ((s.stk port).length + 1 +
      (n + (ys.length + 1 + (ys.length + 1)))) =
      n + 2 * (s.stk port).length + 2 * ys.length + 4 := by omega
  rw [htime] at hh
  exact hh.iterate

end Lax218471Proofs.Call
end

-- ===== proofs/Lax218471Proofs/Atom.lean =====
section
namespace Lax218471Proofs.Atom

open Turing Lax218471.Subroutine Lax218471.Programs RoutineComposition

variable {K A σ : Type} [DecidableEq K]

def stmt (o : Op K A σ) :
    TM2.Stmt (Sum.elim (fun _ : K => A) (fun _ : Empty => A)) Unit (σ × Unit) :=
  match o with
  | .push k f => .push (.inl k) (fun v => f v.1) .halt
  | .pop k f => .pop (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .peek k f => .peek (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .load f => .load (fun v => (f v.1, ())) .halt

def routine (o : Op K A σ) : Routine (fun _ : K => A) σ where
  W := Empty
  Δ := fun _ => A
  τ := Unit
  initial := ()
  Label := Unit
  entry := ()
  code _ := stmt o

theorem executes (o : Op K A σ) (s : Store (fun _ : K => A) σ) :
    (routine o).Executes s (o.apply s) 1 := by
  apply Runs.iterate
  apply Runs.one
  change some (TM2.stepAux (stmt o) (s.state, ())
    ((routine o).boundary (some ()) s).stk) = some ((routine o).boundary none (o.apply s))
  congr 1
  cases o with
  | push k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j; simp [Function.update, stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
            · simp [Function.update, stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
        | inr j => exact j.elim
  | pop k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j; simp [Function.update, stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
            · simp [Function.update, stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
        | inr j => exact j.elim
  | peek k f => rfl
  | load f => rfl

end Lax218471Proofs.Atom
end

-- ===== proofs/Lax218471Proofs/RoutineControl.lean =====
section
namespace Lax218471Proofs.RoutineControl

open Turing Lax218471.Subroutine RoutineComposition

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

def identity {J S : Type} (A : J → Type) : Embedding A A S S Unit where
  stack := Function.Embedding.refl J
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v, ())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨v, u⟩; cases u; rfl }

def loop (b : σ → Bool) (p : Routine Γ σ) : Routine Γ σ where
  W := p.W
  Δ := p.Δ
  τ := p.τ
  initial := p.initial
  Label := Option p.Label
  entry := none
  code := fun
    | none => .branch (fun v => b v.1) (.goto (fun _ => some p.entry)) .halt
    | some l => (identity (Sum.elim Γ p.Δ)).stmt some (some none) (p.code l)

theorem loop_boundary (b : σ → Bool) (p : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (identity (Sum.elim Γ p.Δ)).cfg some (some none) () (fun _ => [])
      (p.boundary l s) =
    (loop b p).boundary (some l) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k =>
          change s.stk k = (s.stk k).map (Equiv.refl _)
          exact (List.map_id _).symm
      | inr _ => rfl
    · intro j hj; exact False.elim (hj j rfl)

theorem loop_body (b : σ → Bool) (p : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : p.Executes s t n) :
    Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some (some p.entry)) s)
      ((loop b p).boundary (some none) t) n := by
  have hh := (identity (Sum.elim Γ p.Δ)).runs some (some none) () (fun _ => [])
    p.code (loop b p).code (fun _ => rfl) (Runs.of_iterate h)
  rw [loop_boundary, loop_boundary] at hh
  exact hh

theorem loop_false (b : σ → Bool) (p : Routine Γ σ) (s : Store Γ σ)
    (h : b s.state = false) : (loop b p).Executes s s 1 := by
  apply Runs.iterate
  apply Runs.one
  simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]

theorem loop_true (b : σ → Bool) (p : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (h : b s.state = true) (hp : p.Executes s u m) (hq : (loop b p).Executes u t n) :
    (loop b p).Executes s t (m + n + 1) := by
  have hstart : Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some none) s)
      ((loop b p).boundary (some (some p.entry)) s) 1 := by
    apply Runs.one
    simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]
  have hh := hstart.trans ((loop_body b p hp).trans (Runs.of_iterate hq))
  unfold Routine.Executes
  convert hh.iterate using 1 <;> simp only [loop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def branch (b : σ → Bool) (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := Option (p.Label ⊕ q.Label)
  entry := none
  code := fun
    | none => .branch (fun v => b v.1)
        (.goto (fun _ => some (.inl p.entry))) (.goto (fun _ => some (.inr q.entry)))
    | some (.inl l) => (left p q).stmt (some ∘ Sum.inl) none (p.code l)
    | some (.inr l) => (right p q).stmt (some ∘ Sum.inr) none (q.code l)

theorem branch_left_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg (some ∘ Sum.inl) none q.initial (fun _ => []) (p.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inl)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => exact False.elim (hj (.inr w) rfl)
          | inr w => rfl

theorem branch_right_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg (some ∘ Sum.inr) none p.initial (fun _ => []) (q.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inr)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => rfl
          | inr w => exact False.elim (hj (.inr w) rfl)

theorem branch_true (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = true) (hp : p.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (left p q).runs (some ∘ Sum.inl) none q.initial (fun _ => [])
    p.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hp)
  rw [branch_left_boundary, branch_left_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inl p.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

theorem branch_false (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = false) (hq : q.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (right p q).runs (some ∘ Sum.inr) none p.initial (fun _ => [])
    q.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [branch_right_boundary, branch_right_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inr q.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

end Lax218471Proofs.RoutineControl
end

-- ===== proofs/Lax218471Proofs/RoutineMachine.lean =====
section
namespace Lax218471Proofs.RoutineMachine

open Turing Lax218471.Subroutine Lax218471.Substitution RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype K] [Fintype A] [Fintype σ]

def machine (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) : FinTM2 where
  K := K ⊕ r.W
  k₀ := .inl input
  k₁ := .inl output
  Γ := Sum.elim (fun _ => A) r.Δ
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := r.Label
  main := r.entry
  σ := σ × r.τ
  initialState := (initial, r.initial)
  m := r.code

theorem init_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (xs : List A) :
    initList (machine r input output initial) xs =
      r.boundary (some r.entry) (ioStore input initial xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = input
        · subst k; simp [Function.update, initList, machine, Routine.boundary, ioStore]; rfl
        · simp [initList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [initList, machine, Routine.boundary]

theorem halt_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (ys : List A) :
    haltList (machine r input output initial) ys =
      r.boundary none (ioStore output initial ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = output
        · subst k; simp [Function.update, haltList, machine, Routine.boundary, ioStore]; rfl
        · simp [haltList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [haltList, machine, Routine.boundary]

theorem outputs (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ)
    (xs ys : List A) (n : ℕ)
    (h : r.Executes (ioStore input initial xs) (ioStore output initial ys) n) :
    Nonempty (TM2OutputsInTime (machine r input output initial) xs (some ys) n) := by
  refine ⟨⟨⟨n, ?_⟩, le_rfl⟩⟩
  change (fun c => c.bind (machine r input output initial).step)^[n]
    (some (initList (machine r input output initial) xs)) =
      some (haltList (machine r input output initial) ys)
  rw [init_eq, halt_eq]
  exact h

end Lax218471Proofs.RoutineMachine
end

-- ===== proofs/Lax218471Proofs/Compiler.lean =====
section
namespace Lax218471Proofs.Compiler

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime Polynomial

variable {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
variable {R : I → List A → List A → Prop} (lib : ∀ i, Implementation (R i))

noncomputable def routine : Program K A σ I → Routine (fun _ : K => A) σ
  | .atom o => Atom.routine o
  | .call i port => Call.routine (lib i).toTM2ComputableAux port
  | .seq p q => RoutineComposition.seq (routine p) (routine q)
  | .branch b p q => RoutineControl.branch b (routine p) (routine q)
  | .loop b p => RoutineControl.loop b (routine p)

noncomputable def overhead : Program K A σ I → Polynomial ℕ
  | .atom _ => 1
  | .call i _ => (lib i).time + 4 * X + 4
  | .seq p q => overhead p + overhead q
  | .branch _ p q => overhead p + overhead q + 1
  | .loop _ p => overhead p + 1

theorem correct {p : Program K A σ I} {size n : ℕ} {s t : Store (fun _ : K => A) σ}
    (h : Executes R size p s t n) :
    ∃ m ≤ n * (overhead lib p).eval size, (routine lib p).Executes s t m := by
  induction h with
  | atom o s => exact ⟨1, by simp [overhead], Atom.executes o s⟩
  | call i port s y hr hx hy =>
      obtain ⟨htm⟩ := (lib i).correct (s.stk port) y hr
      have hrun := Call.executes (lib i).toTM2ComputableAux port s y htm.steps
        (Runs.of_iterate htm.evals_in_steps)
      refine ⟨_, ?_, hrun⟩
      have ht := htm.steps_le_m
      have hp := PolynomialBounds.eval_mono (lib i).time hx
      simp only [overhead, one_mul, eval_add, eval_mul, eval_ofNat, eval_X]
      omega
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrq⟩ := ihq
      refine ⟨m + n, ?_, RoutineComposition.seq_executes _ _ hrp hrq⟩
      simp only [overhead, eval_add]
      nlinarith
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_true b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | @branch_false p q s t a b hb hq ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_false b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | loop_false hb =>
      refine ⟨1, ?_, RoutineControl.loop_false _ _ _ hb⟩
      simp [overhead]
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrloop⟩ := ihloop
      refine ⟨m + n + 1, ?_, RoutineControl.loop_true b _ hb hrp hrloop⟩
      simp only [overhead, eval_add, eval_one] at hn ⊢
      nlinarith

end Lax218471Proofs.Compiler
end

-- ===== proofs/Lax218471Proofs/Substitution.lean =====
section
namespace Lax218471Proofs.Substitution

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

/--
---
conclusion: Lax218471.Substitution.compile
---
-/
theorem compile {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I) :
    ∃ (r : Routine (fun _ : K => A) σ) (overhead : Polynomial ℕ),
      ∀ size s t n, Executes R size p s t n →
        ∃ m ≤ n * overhead.eval size, r.Executes s t m := by
  let lib := fun i => Classical.choice (library i)
  exact ⟨Compiler.routine lib p, Compiler.overhead lib p, fun _ _ _ _ h => Compiler.correct lib h⟩

/--
---
conclusion: Lax218471.Substitution.polytime
---
-/
theorem polytime {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    [Fintype K] [Fintype σ] {α β : Type}
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I)
    (input output : K) (initial : σ) (ea : α → List A) (eb : β → List A) (f : α → β)
    (steps size : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ steps.eval (ea a).length,
      Executes R (size.eval (ea a).length) p
        (ioStore input initial (ea a)) (ioStore output initial (eb (f a))) n) :
    Polytime ea eb f := by
  obtain ⟨r, overhead, hc⟩ := compile R library p
  classical
  have hout : ∀ a, Nonempty (TM2OutputsInTime
      (RoutineMachine.machine r input output initial) (ea a) (some (eb (f a)))
      ((steps * overhead.comp size).eval (ea a).length)) := by
    intro a
    obtain ⟨n, hn, he⟩ := h a
    obtain ⟨m, hm, hr⟩ := hc _ _ _ _ he
    obtain ⟨htm⟩ := RoutineMachine.outputs r input output initial (ea a) (eb (f a)) m hr
    have hb : m ≤ (steps * overhead.comp size).eval (ea a).length := by
      simpa only [eval_mul, eval_comp] using
        hm.trans (Nat.mul_le_mul_right (overhead.eval (size.eval (ea a).length)) hn)
    exact ⟨{ htm with steps_le_m := htm.steps_le_m.trans hb }⟩
  refine ⟨{
    tm := RoutineMachine.machine r input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := steps * overhead.comp size
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime (RoutineMachine.machine r input output initial)
    ((ea a).map id) (some ((eb (f a)).map id)) ((steps * overhead.comp size).eval (ea a).length)
  erw [List.map_id, List.map_id]
  exact Classical.choice (hout a)

end Lax218471Proofs.Substitution
end


namespace H2Parse

open Lax218471.Subroutine Lax218471.Programs

abbrev St := Store (fun _ : Fin 4 => Bool) (Option Bool)
abbrev P := Program (Fin 4) Bool (Option Bool) Empty

def RR : Empty → List Bool → List Bool → Prop := fun _ _ _ => False

def st (r : Option Bool) (a b c d : List Bool) : St := ⟨r, (![a, b, c, d] : Fin 4 → List Bool)⟩

def Run (z : ℕ) (p : P) (s t : St) (B : ℕ) : Prop := ∃ n ≤ B, Executes RR z p s t n

theorem run_mono {z : ℕ} {p : P} {s t : St} {B B' : ℕ} (h : Run z p s t B) (hb : B ≤ B') :
    Run z p s t B' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hb, he⟩

theorem run_seq {z : ℕ} {p q : P} {s u t : St} {B C : ℕ} (h1 : Run z p s u B)
    (h2 : Run z q u t C) : Run z (.seq p q) s t (B + C) := by
  obtain ⟨m, hm, e1⟩ := h1
  obtain ⟨n, hn, e2⟩ := h2
  exact ⟨m + n, Nat.add_le_add hm hn, Executes.seq e1 e2⟩

theorem run_atom {z : ℕ} {o : Op (Fin 4) Bool (Option Bool)} {s t : St} (h : o.apply s = t) :
    Run z (.atom o) s t 1 :=
  ⟨1, le_rfl, h ▸ Executes.atom o s⟩

theorem run_loop_false {z : ℕ} {b : Option Bool → Bool} {p : P} {s : St} (h : b s.state = false) :
    Run z (.loop b p) s s 1 :=
  ⟨1, le_rfl, Executes.loop_false h⟩

theorem run_loop_true {z : ℕ} {b : Option Bool → Bool} {p : P} {s u t : St} {B C : ℕ}
    (h : b s.state = true) (h1 : Run z p s u B) (h2 : Run z (.loop b p) u t C) :
    Run z (.loop b p) s t (B + C + 1) := by
  obtain ⟨m, hm, e1⟩ := h1
  obtain ⟨n, hn, e2⟩ := h2
  exact ⟨m + n + 1, by omega, Executes.loop_true h e1 e2⟩

def popR (k : Fin 4) : P := .atom (.pop k (fun _ a => a))
def popD (k : Fin 4) : P := .atom (.pop k (fun s _ => s))
def peekR (k : Fin 4) : P := .atom (.peek k (fun _ a => a))
def pushB (k : Fin 4) (v : Bool) : P := .atom (.push k (fun _ => v))
def pushR (k : Fin 4) : P := .atom (.push k (fun s => s.getD false))

theorem rpopR0 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (popR 0) (st r a b c d) (st a.head? a.tail b c d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpopR2 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (popR 2) (st r a b c d) (st c.head? a b c.tail d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpopD0 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (popD 0) (st r a b c d) (st r a.tail b c d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpopD1 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (popD 1) (st r a b c d) (st r a b.tail c d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpeekR0 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (peekR 0) (st r a b c d) (st a.head? a b c d) 1 :=
  run_atom rfl

theorem rpeekR1 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (peekR 1) (st r a b c d) (st b.head? a b c d) 1 :=
  run_atom rfl

theorem rpeekR2 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (peekR 2) (st r a b c d) (st c.head? a b c d) 1 :=
  run_atom rfl

theorem rpushB1 (z : ℕ) (v : Bool) (r : Option Bool) (a b c d : List Bool) :
    Run z (pushB 1 v) (st r a b c d) (st r a (v :: b) c d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpushB2 (z : ℕ) (v : Bool) (r : Option Bool) (a b c d : List Bool) :
    Run z (pushB 2 v) (st r a b c d) (st r a b (v :: c) d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpushR2 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (pushR 2) (st r a b c d) (st r a b (r.getD false :: c) d) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

theorem rpushR3 (z : ℕ) (r : Option Bool) (a b c d : List Bool) :
    Run z (pushR 3) (st r a b c d) (st r a b c (r.getD false :: d)) 1 :=
  run_atom (by
    show Store.mk _ _ = Store.mk _ _
    congr 1
    funext i; fin_cases i <;> rfl)

def isT (r : Option Bool) : Bool := r.getD false
def isS (r : Option Bool) : Bool := r.isSome

def Ph (z : ℕ) (p : P) (L c b o L' c' b' o' : List Bool) (B : ℕ) : Prop :=
  ∀ r, ∃ r', Run z p (st r L c b o) (st r' L' c' b' o') B

theorem ph_seq {z : ℕ} {p q : P} {L c b o L1 c1 b1 o1 L2 c2 b2 o2 : List Bool} {B C : ℕ}
    (h1 : Ph z p L c b o L1 c1 b1 o1 B) (h2 : Ph z q L1 c1 b1 o1 L2 c2 b2 o2 C) :
    Ph z (.seq p q) L c b o L2 c2 b2 o2 (B + C) := by
  intro r
  obtain ⟨r1, e1⟩ := h1 r
  obtain ⟨r2, e2⟩ := h2 r1
  exact ⟨r2, run_seq e1 e2⟩

theorem ph_mono {z : ℕ} {p : P} {L c b o L' c' b' o' : List Bool} {B B' : ℕ}
    (h : Ph z p L c b o L' c' b' o' B) (hb : B ≤ B') : Ph z p L c b o L' c' b' o' B' := by
  intro r
  obtain ⟨r', e⟩ := h r
  exact ⟨r', run_mono e hb⟩

theorem ph_congr {z : ℕ} {p : P} {L c b o L' c' b' o' L'' c'' b'' o'' : List Bool} {B : ℕ}
    (h : Ph z p L c b o L' c' b' o' B) (h1 : L' = L'') (h2 : c' = c'') (h3 : b' = b'')
    (h4 : o' = o'') : Ph z p L c b o L'' c'' b'' o'' B := by
  subst h1 h2 h3 h4; exact h

/-! Phase 1: read the unary counter. -/

def bodyU : P := .seq (pushB 1 true) (popR 0)
def unary : P := .seq (popR 0) (.loop isT bodyU)

def fU : List Bool → ℕ × List Bool
  | true :: l => ((fU l).1 + 1, (fU l).2)
  | false :: l => (0, false :: l)
  | [] => (0, [])

theorem fU_le : ∀ L : List Bool, (fU L).1 ≤ L.length ∧ (fU L).2.length ≤ L.length
  | true :: l => by have := fU_le l; simp only [fU, List.length_cons]; omega
  | false :: l => by simp [fU]
  | [] => by simp [fU]

theorem loopU (z : ℕ) : ∀ (L cn b o : List Bool), Run z (.loop isT bodyU) (st L.head? L.tail cn b o)
    (st (fU L).2.head? (fU L).2.tail (List.replicate (fU L).1 true ++ cn) b o) (3 * L.length + 1)
  | true :: l, cn, b, o => by
      have ih := loopU z l (true :: cn) b o
      have e1 := run_seq (rpushB1 z true (some true) l cn b o) (rpopR0 z (some true) l (true :: cn) b o)
      have e := run_loop_true (b := isT) (p := bodyU) rfl e1 ih
      have hr : List.replicate (fU l).1 true ++ true :: cn = List.replicate ((fU l).1 + 1) true ++ cn := by
        simp [List.replicate_succ']
      rw [hr] at e
      refine run_mono e ?_
      simp only [List.length_cons]; omega
  | false :: l, cn, b, o => run_mono (run_loop_false rfl) (by omega)
  | [], cn, b, o => run_mono (run_loop_false rfl) (by omega)

theorem phU (z : ℕ) (x cn b o : List Bool) :
    Ph z unary x cn b o (fU x).2.tail (List.replicate (fU x).1 true ++ cn) b o (3 * x.length + 2) :=
  fun r => ⟨_, run_mono (run_seq (rpopR0 z r x cn b o) (loopU z x cn b o)) (by omega)⟩

/-! Copying one self-delimiting number. -/

def bodyN : P := .seq (pushB 2 true) (.seq (popR 0) (.seq (pushR 2) (popR 0)))
def cpNum : P :=
  .seq (popR 0) (.seq (.loop isT bodyN) (.seq (pushB 2 false) (.seq (pushB 2 false) (popD 0))))

def fL : List Bool → List Bool × List Bool
  | true :: v :: l => (true :: v :: (fL l).1, (fL l).2)
  | [true] => ([true, false], [])
  | false :: l => ([], false :: l)
  | [] => ([], [])

theorem fL_le : ∀ L : List Bool, (fL L).1.length ≤ L.length + 1 ∧ (fL L).2.length ≤ L.length
  | true :: v :: l => by have := fL_le l; simp only [fL, List.length_cons]; omega
  | [true] => by simp [fL]
  | false :: l => by simp [fL]
  | [] => by simp [fL]

theorem loopN (z : ℕ) : ∀ (L c b o : List Bool), Run z (.loop isT bodyN) (st L.head? L.tail c b o)
    (st (fL L).2.head? (fL L).2.tail c ((fL L).1.reverse ++ b) o) (3 * L.length + 3)
  | true :: v :: l, c, b, o => by
      have ih := loopN z l c (v :: true :: b) o
      have e1 := run_seq (rpushB2 z true (some true) (v :: l) c b o)
        (run_seq (rpopR0 z (some true) (v :: l) c (true :: b) o)
          (run_seq (rpushR2 z (some v) l c (true :: b) o)
            (rpopR0 z (some v) l c (v :: true :: b) o)))
      have e := run_loop_true (b := isT) (p := bodyN) rfl e1 ih
      have hr : (fL l).1.reverse ++ v :: true :: b = (true :: v :: (fL l).1).reverse ++ b := by simp
      rw [hr] at e
      refine run_mono e ?_
      simp only [List.length_cons]; omega
  | [true], c, b, o => by
      have e1 := run_seq (rpushB2 z true (some true) [] c b o)
        (run_seq (rpopR0 z (some true) [] c (true :: b) o)
          (run_seq (rpushR2 z none [] c (true :: b) o)
            (rpopR0 z none [] c (false :: true :: b) o)))
      have e := run_loop_true (b := isT) (p := bodyN) rfl e1
        (run_loop_false (b := isT) (p := bodyN) (s := st none [] c (false :: true :: b) o) rfl)
      exact run_mono e (by simp)
  | false :: l, c, b, o => run_mono (run_loop_false rfl) (by omega)
  | [], c, b, o => run_mono (run_loop_false rfl) (by omega)

def gN (L : List Bool) : List Bool × List Bool := ((fL L).1 ++ [false, false], (fL L).2.tail.tail)

/-- A copying phase: consumes input, appends its output to stack 2. -/
def CP (z : ℕ) (p : P) (g : List Bool → List Bool × List Bool) (α β γ δ : ℕ) : Prop :=
  ∀ L, ((g L).2.length ≤ L.length ∧ (g L).1.length ≤ γ * L.length + δ) ∧
    ∀ c b o, Ph z p L c b o (g L).2 c ((g L).1.reverse ++ b) o (α * L.length + β)

def gcomp (g g' : List Bool → List Bool × List Bool) (L : List Bool) : List Bool × List Bool :=
  ((g L).1 ++ (g' (g L).2).1, (g' (g L).2).2)

theorem cp_seq {z : ℕ} {p q : P} {g g' : List Bool → List Bool × List Bool}
    {α β γ δ α' β' γ' δ' : ℕ} (hp : CP z p g α β γ δ) (hq : CP z q g' α' β' γ' δ') :
    CP z (.seq p q) (gcomp g g') (α + α') (β + β') (γ + γ') (δ + δ') := by
  intro L
  obtain ⟨⟨l1, l2⟩, h1⟩ := hp L
  obtain ⟨⟨l3, l4⟩, h2⟩ := hq (g L).2
  have m1 : α' * (g L).2.length ≤ α' * L.length := Nat.mul_le_mul_left _ l1
  have m2 : γ' * (g L).2.length ≤ γ' * L.length := Nat.mul_le_mul_left _ l1
  refine ⟨⟨?_, ?_⟩, fun c b o => ?_⟩
  · simp only [gcomp]; omega
  · simp only [gcomp, List.length_append]; nlinarith
  · refine ph_mono (ph_congr (ph_seq (h1 c b o) (h2 c ((g L).1.reverse ++ b) o)) rfl rfl ?_ rfl) ?_
    · simp [gcomp]
    · nlinarith

theorem cpNum_cp (z : ℕ) : CP z cpNum gN 3 7 1 3 := by
  intro L
  have hl := fL_le L
  refine ⟨⟨?_, ?_⟩, fun c b o r => ?_⟩
  · simp only [gN, List.length_tail]; omega
  · simp only [gN, List.length_append, List.length_cons, List.length_nil]; omega
  · have hb : (gN L).1.reverse ++ b = false :: false :: ((fL L).1.reverse ++ b) := by simp [gN]
    rw [hb]
    refine ⟨_, run_mono (run_seq (rpopR0 z r L c b o) (run_seq (loopN z L c b o)
      (run_seq (rpushB2 z false _ _ c _ o) (run_seq (rpushB2 z false _ _ c _ o)
        (rpopD0 z _ _ c _ o))))) ?_⟩
    · omega

/-! Copying literals and clauses. -/

def cpSign : P := .seq (popR 0) (pushR 2)
def gS (L : List Bool) : List Bool × List Bool := ([L.head?.getD false], L.tail)

theorem cpSign_cp (z : ℕ) : CP z cpSign gS 0 2 0 1 := by
  intro L
  refine ⟨⟨by simp [gS], by simp [gS]⟩, fun c b o r => ⟨L.head?, ?_⟩⟩
  have e := run_seq (rpopR0 z r L c b o) (rpushR2 z L.head? L.tail c b o)
  exact run_mono e (by omega)

def cpLit : P := .seq cpSign cpNum
def gLit : List Bool → List Bool × List Bool := gcomp gS gN

theorem cpLit_cp (z : ℕ) : CP z cpLit gLit 3 9 1 4 := cp_seq (cpSign_cp z) (cpNum_cp z)

def cpClause : P := .seq cpLit (.seq cpLit cpLit)
def gCl : List Bool → List Bool × List Bool := gcomp gLit (gcomp gLit gLit)

theorem cpClause_cp (z : ℕ) : CP z cpClause gCl 9 27 3 12 :=
  cp_seq (cpLit_cp z) (cp_seq (cpLit_cp z) (cpLit_cp z))

/-! Phase: copy as many clauses as the counter says. -/

def bodyC : P := .seq (popD 1) (.seq cpClause (peekR 1))
def clauses : P := .seq (peekR 1) (.loop isS bodyC)

def gCls : ℕ → List Bool → List Bool × List Bool
  | 0, L => ([], L)
  | k + 1, L => gcomp gCl (gCls k) L

theorem gCls_le : ∀ (k : ℕ) (L : List Bool),
    (gCls k L).2.length ≤ L.length ∧ (gCls k L).1.length ≤ k * (3 * L.length + 12)
  | 0, L => by simp [gCls]
  | k + 1, L => by
      obtain ⟨⟨l1, l2⟩, _⟩ := cpClause_cp 0 L
      obtain ⟨l3, l4⟩ := gCls_le k (gCl L).2
      have m : k * (3 * (gCl L).2.length + 12) ≤ k * (3 * L.length + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [gCls, gcomp, List.length_append]
      constructor <;> nlinarith

theorem loopC (z : ℕ) : ∀ (k : ℕ) (L b o : List Bool),
    Run z (.loop isS bodyC) (st (List.replicate k true).head? L (List.replicate k true) b o)
      (st none (gCls k L).2 [] ((gCls k L).1.reverse ++ b) o) (k * (9 * L.length + 30) + 1)
  | 0, L, b, o => run_mono (run_loop_false rfl) (by omega)
  | k + 1, L, b, o => by
      obtain ⟨⟨l1, _⟩, hc⟩ := cpClause_cp z L
      obtain ⟨r', ec⟩ := hc (List.replicate k true) b o (some true)
      have ih := loopC z k (gCl L).2 ((gCl L).1.reverse ++ b) o
      have e1 := run_seq (rpopD1 z (some true) L (List.replicate (k + 1) true) b o)
        (run_seq ec (rpeekR1 z r' (gCl L).2 (List.replicate k true) ((gCl L).1.reverse ++ b) o))
      have e := run_loop_true (b := isS) (p := bodyC) rfl e1 ih
      have hr : (gCls k (gCl L).2).1.reverse ++ ((gCl L).1.reverse ++ b) =
          (gCls (k + 1) L).1.reverse ++ b := by simp [gCls, gcomp]
      rw [hr] at e
      refine run_mono e ?_
      have m : k * (9 * (gCl L).2.length + 30) ≤ k * (9 * L.length + 30) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

theorem phC (z : ℕ) (k : ℕ) (L b o : List Bool) :
    Ph z clauses L (List.replicate k true) b o (gCls k L).2 [] ((gCls k L).1.reverse ++ b) o
      (k * (9 * L.length + 30) + 2) :=
  fun r => ⟨none, run_mono (run_seq (rpeekR1 z r L (List.replicate k true) b o) (loopC z k L b o))
    (by omega)⟩

/-! Phase: drain the rest of the input. -/

def bodyD : P := .seq (popD 0) (peekR 0)
def drain : P := .seq (peekR 0) (.loop isS bodyD)

theorem loopD (z : ℕ) : ∀ (L c b o : List Bool),
    Run z (.loop isS bodyD) (st L.head? L c b o) (st none [] c b o) (3 * L.length + 1)
  | [], c, b, o => run_mono (run_loop_false rfl) (by simp)
  | v :: l, c, b, o => by
      have e1 := run_seq (rpopD0 z (some v) (v :: l) c b o) (rpeekR0 z (some v) l c b o)
      have e := run_loop_true (b := isS) (p := bodyD) rfl e1 (loopD z l c b o)
      exact run_mono e (by simp only [List.length_cons]; omega)

theorem phD (z : ℕ) (L c b o : List Bool) : Ph z drain L c b o [] c b o (3 * L.length + 2) :=
  fun r => ⟨none, run_mono (run_seq (rpeekR0 z r L c b o) (loopD z L c b o)) (by omega)⟩

/-! Phase: reverse the buffer onto the output stack. -/

def bodyR : P := .seq (popR 2) (.seq (pushR 3) (peekR 2))
def rev : P := .seq (peekR 2) (.loop isS bodyR)

theorem loopR (z : ℕ) : ∀ (b L c o : List Bool),
    Run z (.loop isS bodyR) (st b.head? L c b o) (st none L c [] (b.reverse ++ o)) (4 * b.length + 1)
  | [], L, c, o => run_mono (run_loop_false rfl) (by simp)
  | v :: b, L, c, o => by
      have e1 := run_seq (rpopR2 z (some v) L c (v :: b) o)
        (run_seq (rpushR3 z (some v) L c b o) (rpeekR2 z (some v) L c b (v :: o)))
      have e := run_loop_true (b := isS) (p := bodyR) rfl e1 (loopR z b L c (v :: o))
      have hr : b.reverse ++ v :: o = (v :: b).reverse ++ o := by simp
      rw [hr] at e
      exact run_mono e (by simp only [List.length_cons]; omega)

theorem phR (z : ℕ) (r : Option Bool) (L c b o : List Bool) :
    Run z rev (st r L c b o) (st none L c [] (b.reverse ++ o)) (4 * b.length + 2) :=
  run_mono (run_seq (rpeekR2 z r L c b o) (loopR z b L c o)) (by omega)

/-! The whole program. -/

def prog : P := .seq unary (.seq cpNum (.seq cpNum (.seq clauses (.seq drain rev))))

def hf (x : List Bool) : List Bool :=
  (gN (fU x).2.tail).1 ++ (gN (gN (fU x).2.tail).2).1 ++
    (gCls (fU x).1 (gN (gN (fU x).2.tail).2).2).1

theorem ph_run {z : ℕ} {p q : P} {L c b o L' c' b' o' : List Bool} {t : St} {B C : ℕ}
    (h1 : Ph z p L c b o L' c' b' o' B) (h2 : ∀ r, Run z q (st r L' c' b' o') t C) :
    ∀ r, Run z (.seq p q) (st r L c b o) t (B + C) := by
  intro r
  obtain ⟨r', e⟩ := h1 r
  exact run_seq e (h2 r')

theorem prog_run (z : ℕ) (x : List Bool) :
    Run z prog (st none x [] [] []) (st none [] [] [] (hf x)) (100 * (x.length + 1) ^ 2) := by
  obtain ⟨hk, hx1⟩ := fU_le x
  have hX1 : (fU x).2.tail.length ≤ x.length := by simp only [List.length_tail]; omega
  obtain ⟨⟨a2, a1⟩, hA⟩ := cpNum_cp z (fU x).2.tail
  obtain ⟨⟨b2, b1⟩, hB⟩ := cpNum_cp z (gN (fU x).2.tail).2
  obtain ⟨c2, c1⟩ := gCls_le (fU x).1 (gN (gN (fU x).2.tail).2).2
  have p1 := phU z x [] [] []
  rw [List.append_nil] at p1
  have p2 := hA (List.replicate (fU x).1 true) [] []
  have p3 := hB (List.replicate (fU x).1 true) ((gN (fU x).2.tail).1.reverse ++ []) []
  have p4 := phC z (fU x).1 (gN (gN (fU x).2.tail).2).2
    ((gN (gN (fU x).2.tail).2).1.reverse ++ ((gN (fU x).2.tail).1.reverse ++ [])) []
  have p5 := phD z (gCls (fU x).1 (gN (gN (fU x).2.tail).2).2).2 []
    ((gCls (fU x).1 (gN (gN (fU x).2.tail).2).2).1.reverse ++
      ((gN (gN (fU x).2.tail).2).1.reverse ++ ((gN (fU x).2.tail).1.reverse ++ []))) []
  have e := ph_run p1 (ph_run p2 (ph_run p3 (ph_run p4 (ph_run p5 (fun r => phR z r _ _ _ _))))) none
  have hout : ((gCls (fU x).1 (gN (gN (fU x).2.tail).2).2).1.reverse ++
      ((gN (gN (fU x).2.tail).2).1.reverse ++ ((gN (fU x).2.tail).1.reverse ++ []))).reverse ++ [] =
      hf x := by simp [hf]
  rw [hout] at e
  refine run_mono e ?_
  simp only [List.length_append, List.length_reverse, List.length_nil]
  set N := x.length
  set k := (fU x).1
  have key : k * (gN (gN (fU x).2.tail).2).2.length ≤ N * N := Nat.mul_le_mul hk (by omega)
  nlinarith

/-! Behaviour on well-formed inputs. -/

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem fU_spec (R : List Bool) : ∀ t : ℕ, fU (List.replicate t true ++ false :: R) = (t, false :: R)
  | 0 => rfl
  | t + 1 => by simp [List.replicate_succ, fU, fU_spec R t]

theorem fL_spec (R : List Bool) : ∀ bs : List Bool,
    fL (bs.flatMap (fun v => [true, v]) ++ false :: false :: R) =
      (bs.flatMap (fun v => [true, v]), false :: false :: R)
  | [] => rfl
  | v :: bs => by simp [fL, fL_spec R bs]

theorem gN_spec (m : ℕ) (R : List Bool) : gN (encNat m ++ R) = (encNat m, R) := by
  have := fL_spec R (Nat.bits m)
  have he : encNat m ++ R = (Nat.bits m).flatMap (fun v => [true, v]) ++ false :: false :: R := by
    simp [encNat]
  rw [he]
  simp [gN, this, encNat]

theorem gLit_spec (v : Bool) (m : ℕ) (R : List Bool) :
    gLit (v :: (encNat m ++ R)) = (v :: encNat m, R) := by
  simp [gLit, gcomp, gS, gN_spec]

def E (c : Fin 3 → ℕ × Bool) : List Bool :=
  (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)

theorem gCl_spec (c : Fin 3 → ℕ × Bool) (R : List Bool) : gCl (E c ++ R) = (E c, R) := by
  have hE : E c = (c 0).2 :: (encNat (c 0).1 ++ ((c 1).2 :: (encNat (c 1).1 ++
      ((c 2).2 :: encNat (c 2).1)))) := by
    simp [E, List.finRange_succ]
  rw [hE]
  simp [gCl, gcomp, gLit_spec]

theorem gCls_spec : ∀ (cs : List (Fin 3 → ℕ × Bool)) (k : ℕ), k ≤ cs.length →
    gCls k (cs.flatMap E) = ((cs.take k).flatMap E, (cs.drop k).flatMap E)
  | cs, 0, _ => by simp [gCls]
  | [], k + 1, hk => by simp at hk
  | c :: cs, k + 1, hk => by
      have ih := gCls_spec cs k (by simp at hk; omega)
      simp [gCls, gcomp, gCl_spec, ih]

theorem hf_spec (n t : ℕ) (cs : List (Fin 3 → ℕ × Bool)) (ht : t ≤ cs.length) :
    hf (List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ cs.flatMap E) =
      encNat n ++ encNat t ++ (cs.take t).flatMap E := by
  have hx : List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ cs.flatMap E =
      List.replicate t true ++ false :: (encNat n ++ (encNat t ++ cs.flatMap E)) := by
    simp [List.append_assoc]
  rw [hx]
  simp [hf, fU_spec, gN_spec, gCls_spec cs t ht]

theorem io0 (x : List Bool) :
    (Lax218471.Substitution.ioStore (0 : Fin 4) (none : Option Bool) x : St) = st none x [] [] [] := by
  show Store.mk _ _ = Store.mk _ _
  congr 1
  funext i; fin_cases i <;> rfl

theorem io3 (x : List Bool) :
    (Lax218471.Substitution.ioStore (3 : Fin 4) (none : Option Bool) x : St) = st none [] [] [] x := by
  show Store.mk _ _ = Store.mk _ _
  congr 1
  funext i; fin_cases i <;> rfl

end H2Parse

open H2Parse in
theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1.H2 := by
  refine ⟨hf, ?_, fun n t cs ht => hf_spec n t cs ht⟩
  have key : ∀ x : List Bool, ∃ n ≤ (100 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (id x).length,
      Lax218471.Programs.Executes RR ((0 : Polynomial ℕ).eval (id x).length) prog
        (Lax218471.Substitution.ioStore 0 none (id x))
        (Lax218471.Substitution.ioStore 3 none (id (hf x))) n := by
    intro x
    obtain ⟨n, hn, he⟩ := prog_run ((0 : Polynomial ℕ).eval (id x).length) x
    refine ⟨n, ?_, ?_⟩
    · simpa using hn
    · simp only [id]
      rw [io0, io3]
      exact he
  exact Lax218471Proofs.Substitution.polytime RR (fun i => i.elim) prog 0 3 none id id hf _ 0 key
