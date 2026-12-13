import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1.H1: hypothesis H1 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1
-- Credit: @MK-Henry
-- Method: for delta = p/q in lowest terms, a structured stack program (twelve stacks over Bool,
-- control state Option Bool, no library calls) parses n and keeps its bits and its encoding,
-- skips the second header, moves the body aside while laying down one fuel token per body
-- symbol, converts n to unary by doubling with the fuel as a cap (so the unary value is
-- min n |body|, which is n on well-formed inputs since n <= d*n <= |body|), multiplies by p and
-- divides by q in unary, converts t back to binary by repeated halving, and finally writes
-- unary t, the separator, encNat n, encNat t and the body onto the output stack. Its execution
-- is proved for every input with at most 100 ((p+q+1)(|x|+1))^2 source instructions, and on
-- well-formed inputs t = p*n/q = floor(delta*n).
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


namespace H1Arith

open Lax218471.Subroutine Lax218471.Programs

inductive K | I | N | En | Bd | F | U | X | W | T | Tu | Et | O
  deriving DecidableEq

instance : Fintype K :=
  Fintype.ofList [.I, .N, .En, .Bd, .F, .U, .X, .W, .T, .Tu, .Et, .O] (fun x => by cases x <;> simp)

abbrev St := Store (fun _ : K => Bool) (Option Bool)
abbrev P := Program K Bool (Option Bool) Empty

def RR : Empty → List Bool → List Bool → Prop := fun _ _ _ => False

def Run (z : ℕ) (p : P) (s t : St) (B : ℕ) : Prop := ∃ n ≤ B, Executes RR z p s t n

theorem run_mono {z : ℕ} {p : P} {s t : St} {B B' : ℕ} (h : Run z p s t B) (hb : B ≤ B') :
    Run z p s t B' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hb, he⟩

theorem run_congr {z : ℕ} {p : P} {s t t' : St} {B : ℕ} (h : Run z p s t B) (e : t = t') :
    Run z p s t' B := e ▸ h

theorem run_seq {z : ℕ} {p q : P} {s u t : St} {B C : ℕ} (h1 : Run z p s u B)
    (h2 : Run z q u t C) : Run z (.seq p q) s t (B + C) := by
  obtain ⟨m, hm, e1⟩ := h1
  obtain ⟨n, hn, e2⟩ := h2
  exact ⟨m + n, Nat.add_le_add hm hn, Executes.seq e1 e2⟩

theorem run_atom {z : ℕ} {o : Op K Bool (Option Bool)} {s t : St} (h : o.apply s = t) :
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

theorem run_branch_true {z : ℕ} {b : Option Bool → Bool} {p q : P} {s t : St} {B : ℕ}
    (h : b s.state = true) (h1 : Run z p s t B) : Run z (.branch b p q) s t (B + 1) := by
  obtain ⟨m, hm, e1⟩ := h1
  exact ⟨m + 1, by omega, Executes.branch_true h e1⟩

theorem run_branch_false {z : ℕ} {b : Option Bool → Bool} {p q : P} {s t : St} {B : ℕ}
    (h : b s.state = false) (h1 : Run z q s t B) : Run z (.branch b p q) s t (B + 1) := by
  obtain ⟨m, hm, e1⟩ := h1
  exact ⟨m + 1, by omega, Executes.branch_false h e1⟩

theorem st_eq {r r' : Option Bool} {s s' : K → List Bool} (hr : r = r') (hs : ∀ i, s i = s' i) :
    (⟨r, s⟩ : St) = ⟨r', s'⟩ := by
  subst hr; congr 1; funext i; exact hs i

def popR (k : K) : P := .atom (.pop k (fun _ a => a))
def popD (k : K) : P := .atom (.pop k (fun s _ => s))
def peekR (k : K) : P := .atom (.peek k (fun _ a => a))
def pushB (k : K) (v : Bool) : P := .atom (.push k (fun _ => v))
def pushR (k : K) : P := .atom (.push k (fun s => s.getD false))
def pushS (k : K) : P := .atom (.push k (fun s => s.isSome))
def setF : P := .atom (.load (fun _ => some false))
def skip : P := .atom (.load id)

theorem rpopR (z : ℕ) (k : K) (r : Option Bool) (s : K → List Bool) :
    Run z (popR k) ⟨r, s⟩ ⟨(s k).head?, Function.update s k (s k).tail⟩ 1 := run_atom rfl
theorem rpopD (z : ℕ) (k : K) (r : Option Bool) (s : K → List Bool) :
    Run z (popD k) ⟨r, s⟩ ⟨r, Function.update s k (s k).tail⟩ 1 := run_atom rfl
theorem rpeekR (z : ℕ) (k : K) (r : Option Bool) (s : K → List Bool) :
    Run z (peekR k) ⟨r, s⟩ ⟨(s k).head?, s⟩ 1 := run_atom rfl
theorem rpushB (z : ℕ) (k : K) (v : Bool) (r : Option Bool) (s : K → List Bool) :
    Run z (pushB k v) ⟨r, s⟩ ⟨r, Function.update s k (v :: s k)⟩ 1 := run_atom rfl
theorem rpushR (z : ℕ) (k : K) (r : Option Bool) (s : K → List Bool) :
    Run z (pushR k) ⟨r, s⟩ ⟨r, Function.update s k (r.getD false :: s k)⟩ 1 := run_atom rfl
theorem rpushS (z : ℕ) (k : K) (r : Option Bool) (s : K → List Bool) :
    Run z (pushS k) ⟨r, s⟩ ⟨r, Function.update s k (r.isSome :: s k)⟩ 1 := run_atom rfl
theorem rsetF (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z setF ⟨r, s⟩ ⟨some false, s⟩ 1 := run_atom rfl
theorem rskip (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z skip ⟨r, s⟩ ⟨r, s⟩ 1 := run_atom rfl

def isT (r : Option Bool) : Bool := r.getD false
def isS (r : Option Bool) : Bool := r.isSome

abbrev rep (k : ℕ) : List Bool := List.replicate k true

/-! Generic loops over two distinct stacks. -/

def mvTokBody (a b : K) : P := .seq (popD a) (.seq (pushB b true) (peekR a))

theorem mvTokLoop (z : ℕ) (a b : K) (hab : a ≠ b) : ∀ (k : ℕ) (s : K → List Bool), s a = rep k →
    Run z (.loop isS (mvTokBody a b)) ⟨(rep k).head?, s⟩
      ⟨none, Function.update (Function.update s a []) b (rep k ++ s b)⟩ (4 * k + 1)
  | 0, s, h => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      simp only [Function.update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp_all))
  | k + 1, s, h => by
      have e1 : Run z (mvTokBody a b) ⟨some true, s⟩ ⟨(rep k).head?,
          Function.update (Function.update s a (rep k)) b (true :: s b)⟩ 3 :=
        run_congr (run_seq (rpopD z a _ s) (run_seq (rpushB z b true _ _) (rpeekR z a _ _)))
          (st_eq (by simp [Function.update_apply, h, hab]) (fun i => by
            simp [Function.update_apply, h, hab.symm]))
      have ih := mvTokLoop z a b hab k (Function.update (Function.update s a (rep k)) b (true :: s b))
        (by simp [Function.update_apply, hab])
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by omega)) (st_eq rfl (fun i => ?_))
      simp only [Function.update_apply]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all [List.replicate_succ']

def mvValBody (a b : K) : P := .seq (popR a) (.seq (pushR b) (peekR a))

theorem mvValLoop (z : ℕ) (a b : K) (hab : a ≠ b) : ∀ (L : List Bool) (s : K → List Bool), s a = L →
    Run z (.loop isS (mvValBody a b)) ⟨L.head?, s⟩
      ⟨none, Function.update (Function.update s a []) b (L.reverse ++ s b)⟩ (4 * L.length + 1)
  | [], s, h => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      simp only [Function.update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp_all))
  | v :: l, s, h => by
      have e1 : Run z (mvValBody a b) ⟨some v, s⟩ ⟨l.head?,
          Function.update (Function.update s a l) b (v :: s b)⟩ 3 :=
        run_congr (run_seq (rpopR z a _ s) (run_seq (rpushR z b _ _) (rpeekR z a _ _)))
          (st_eq (by simp [Function.update_apply, h, hab]) (fun i => by
            simp [Function.update_apply, h, hab.symm]))
      have ih := mvValLoop z a b hab l (Function.update (Function.update s a l) b (v :: s b))
        (by simp [Function.update_apply, hab])
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by simp; omega)) (st_eq rfl (fun i => ?_))
      simp only [Function.update_apply]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all

def drainBody (a : K) : P := .seq (popD a) (peekR a)

theorem drainLoop (z : ℕ) (a : K) : ∀ (L : List Bool) (s : K → List Bool), s a = L →
    Run z (.loop isS (drainBody a)) ⟨L.head?, s⟩ ⟨none, Function.update s a []⟩ (3 * L.length + 1)
  | [], s, h => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      simp only [Function.update_apply]; split_ifs with h1 <;> subst_vars <;> simp_all))
  | v :: l, s, h => by
      have e1 : Run z (drainBody a) ⟨some v, s⟩ ⟨l.head?, Function.update s a l⟩ 2 :=
        run_congr (run_seq (rpopD z a _ s) (rpeekR z a _ _))
          (st_eq (by simp [h]) (fun i => by simp [Function.update_apply, h]))
      have ih := drainLoop z a l (Function.update s a l) (by simp)
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by simp; omega)) (st_eq rfl (fun i => ?_))
      simp only [Function.update_apply]; split_ifs <;> rfl

/-! Phase A: parse the first number, keeping its bits (stack N, most significant on top)
and its encoding (stack En, reversed). -/

def bodyA : P :=
  .seq (pushB .En true) (.seq (popR .I) (.seq (pushR .En) (.seq (pushR .N) (popR .I))))

def fP : List Bool → List Bool × List Bool
  | true :: v :: l => (v :: (fP l).1, (fP l).2)
  | [true] => ([false], [])
  | false :: l => ([], false :: l)
  | [] => ([], [])

def pairs (bs : List Bool) : List Bool := bs.flatMap (fun v => [true, v])

theorem fP_le : ∀ L : List Bool, (fP L).1.length ≤ L.length ∧ (fP L).2.length ≤ L.length
  | true :: v :: l => by have := fP_le l; simp only [fP, List.length_cons]; omega
  | [true] => by simp [fP]
  | false :: l => by simp [fP]
  | [] => by simp [fP]

theorem loopA (z : ℕ) : ∀ (L : List Bool) (s : K → List Bool), s .I = L.tail →
    Run z (.loop isT bodyA) ⟨L.head?, s⟩
      ⟨(fP L).2.head?, Function.update (Function.update (Function.update s .I (fP L).2.tail) .En
        ((pairs (fP L).1).reverse ++ s .En)) .N ((fP L).1.reverse ++ s .N)⟩ (3 * L.length + 4)
  | true :: v :: l, s, h => by
      have e1 : Run z bodyA ⟨some true, s⟩ ⟨l.head?, Function.update (Function.update
          (Function.update s .I l.tail) .En (v :: true :: s .En)) .N (v :: s .N)⟩ 5 :=
        run_congr (run_seq (rpushB z .En true _ s) (run_seq (rpopR z .I _ _)
          (run_seq (rpushR z .En _ _) (run_seq (rpushR z .N _ _) (rpopR z .I _ _)))))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      have ih := loopA z l (Function.update (Function.update (Function.update s .I l.tail) .En
        (v :: true :: s .En)) .N (v :: s .N)) rfl
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by simp; omega)) (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, fP, pairs]
  | [true], s, h => by
      have e1 : Run z bodyA ⟨some true, s⟩ ⟨none, Function.update (Function.update
          (Function.update s .I []) .En (false :: true :: s .En)) .N (false :: s .N)⟩ 5 :=
        run_congr (run_seq (rpushB z .En true _ s) (run_seq (rpopR z .I _ _)
          (run_seq (rpushR z .En _ _) (run_seq (rpushR z .N _ _) (rpopR z .I _ _)))))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      refine run_congr (run_mono (run_loop_true rfl e1 (run_loop_false rfl)) (by simp))
        (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, fP, pairs]
  | false :: l, s, h => run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, fP, pairs, h]))
  | [], s, h => run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, fP, pairs, h]))

def phA : P :=
  .seq (popR .I) (.seq (.loop isT bodyA) (.seq (pushB .En false) (.seq (pushB .En false) (popD .I))))

theorem phA_run (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z phA ⟨r, s⟩ ⟨(fP (s .I)).2.head?, Function.update (Function.update (Function.update s .I
      (fP (s .I)).2.tail.tail) .En ((pairs (fP (s .I)).1 ++ [false, false]).reverse ++ s .En)) .N
      ((fP (s .I)).1.reverse ++ s .N)⟩ (3 * (s .I).length + 8) := by
  have e0 := rpopR z .I r s
  have e1 := loopA z (s .I) (Function.update s .I (s .I).tail) rfl
  refine run_congr (run_mono (run_seq e0 (run_seq e1 (run_seq (rpushB z .En false _ _)
    (run_seq (rpushB z .En false _ _) (rpopD z .I _ _))))) (by omega)) (st_eq rfl (fun i => ?_))
  cases i <;> simp [Function.update_apply]

/-! Phase B: skip the second number. -/

def bodyB : P := .seq (popD .I) (popR .I)

theorem loopB (z : ℕ) : ∀ (L : List Bool) (s : K → List Bool), s .I = L.tail →
    Run z (.loop isT bodyB) ⟨L.head?, s⟩
      ⟨(fP L).2.head?, Function.update s .I (fP L).2.tail⟩ (2 * L.length + 2)
  | true :: v :: l, s, h => by
      have e1 : Run z bodyB ⟨some true, s⟩ ⟨l.head?, Function.update s .I l.tail⟩ 2 :=
        run_congr (run_seq (rpopD z .I _ s) (rpopR z .I _ _))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      have ih := loopB z l (Function.update s .I l.tail) rfl
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by simp; omega)) (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, fP]
  | [true], s, h => by
      have e1 : Run z bodyB ⟨some true, s⟩ ⟨none, Function.update s .I []⟩ 2 :=
        run_congr (run_seq (rpopD z .I _ s) (rpopR z .I _ _))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      refine run_congr (run_mono (run_loop_true rfl e1 (run_loop_false rfl)) (by simp))
        (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, fP]
  | false :: l, s, h => run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, fP, h]))
  | [], s, h => run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, fP, h]))

def phB : P := .seq (popR .I) (.seq (.loop isT bodyB) (popD .I))

theorem phB_run (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z phB ⟨r, s⟩ ⟨(fP (s .I)).2.head?, Function.update s .I (fP (s .I)).2.tail.tail⟩
      (2 * (s .I).length + 4) := by
  refine run_congr (run_mono (run_seq (rpopR z .I r s) (run_seq (loopB z (s .I) (Function.update s .I (s .I).tail) rfl)
    (rpopD z .I _ _))) (by omega)) (st_eq rfl (fun i => ?_))
  cases i <;> simp [Function.update_apply]

/-! Phase C: move the body to Bd (reversed) and make one fuel token per body symbol. -/

def bodyC : P := .seq (popR .I) (.seq (pushR .Bd) (.seq (pushB .F true) (peekR .I)))

theorem loopC (z : ℕ) : ∀ (L : List Bool) (s : K → List Bool), s .I = L →
    Run z (.loop isS bodyC) ⟨L.head?, s⟩
      ⟨none, Function.update (Function.update (Function.update s .I []) .Bd (L.reverse ++ s .Bd)) .F
        (rep L.length ++ s .F)⟩ (5 * L.length + 1)
  | [], s, h => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, h]))
  | v :: l, s, h => by
      have e1 : Run z bodyC ⟨some v, s⟩ ⟨l.head?, Function.update (Function.update
          (Function.update s .I l) .Bd (v :: s .Bd)) .F (true :: s .F)⟩ 4 :=
        run_congr (run_seq (rpopR z .I _ s) (run_seq (rpushR z .Bd _ _)
          (run_seq (rpushB z .F true _ _) (rpeekR z .I _ _))))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      have ih := loopC z l (Function.update (Function.update (Function.update s .I l) .Bd
        (v :: s .Bd)) .F (true :: s .F)) rfl
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by simp; omega)) (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, List.replicate_succ']

def phC : P := .seq (peekR .I) (.loop isS bodyC)

theorem phC_run (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z phC ⟨r, s⟩ ⟨none, Function.update (Function.update (Function.update s .I []) .Bd
      ((s .I).reverse ++ s .Bd)) .F (rep (s .I).length ++ s .F)⟩ (5 * (s .I).length + 2) :=
  run_mono (run_seq (rpeekR z .I r s) (loopC z (s .I) s rfl)) (by omega)

theorem rep_one (m : ℕ) (Y : List Bool) : rep m ++ true :: Y = rep (m + 1) ++ Y := by
  simp [List.replicate_add]
theorem rep_two (m : ℕ) (Y : List Bool) : rep m ++ true :: true :: Y = rep (m + 2) ++ Y := by
  simp [List.replicate_add]
theorem rep_app (a b : ℕ) (Y : List Bool) : rep a ++ (rep b ++ Y) = rep (a + b) ++ Y := by
  show List.replicate a true ++ (List.replicate b true ++ Y) = List.replicate (a + b) true ++ Y
  rw [List.replicate_add, List.append_assoc]

/-! Phase D: binary (most significant bit on top of N) to unary on U, capped by the fuel F. -/

def addOne : P := .seq (popR .F) (.branch isS (pushB .U true) skip)
def dblBody : P :=
  .seq (popD .U) (.seq (pushB .X true) (.seq (popR .F)
    (.seq (.branch isS (pushB .X true) skip) (peekR .U))))
def dbl : P :=
  .seq (peekR .U) (.seq (.loop isS dblBody) (.seq (peekR .X) (.loop isS (mvTokBody .X .U))))
def bodyD : P := .seq dbl (.seq (popR .N) (.seq (.branch isT addOne skip) (peekR .N)))
def phD : P := .seq (peekR .N) (.loop isS bodyD)

theorem dblLoop (z : ℕ) : ∀ (u f : ℕ) (s : K → List Bool), s .U = rep u → s .F = rep f →
    Run z (.loop isS dblBody) ⟨(rep u).head?, s⟩
      ⟨none, Function.update (Function.update (Function.update s .U []) .X
        (rep (u + min u f) ++ s .X)) .F (rep (f - min u f))⟩ (7 * u + 1)
  | 0, f, s, hu, hf => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, hu, hf]))
  | u + 1, f + 1, s, hu, hf => by
      have e1 : Run z dblBody ⟨some true, s⟩ ⟨(rep u).head?, Function.update (Function.update
          (Function.update s .U (rep u)) .X (true :: true :: s .X)) .F (rep f)⟩ 6 :=
        run_congr (run_seq (rpopD z .U _ s) (run_seq (rpushB z .X true _ _) (run_seq (rpopR z .F _ _)
          (run_seq (run_branch_true (by simp [isS, Function.update_apply, hf]) (rpushB z .X true _ _))
            (rpeekR z .U _ _))))) (st_eq (by simp [Function.update_apply, hu]) (fun i => by
            cases i <;> simp [Function.update_apply, hu, hf]))
      have ih := dblLoop z u f (Function.update (Function.update (Function.update s .U (rep u)) .X
        (true :: true :: s .X)) .F (rep f)) rfl rfl
      have hA : rep (u + min u f) ++ true :: true :: s .X =
          rep (u + 1 + min (u + 1) (f + 1)) ++ s .X := by
        rw [rep_two]; congr 2; omega
      have hB : rep (f - min u f) = rep (f + 1 - min (u + 1) (f + 1)) := by congr 1; omega
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by omega)) (st_eq rfl (fun i => ?_))
      cases i <;> first | rfl | exact hA | exact hB
  | u + 1, 0, s, hu, hf => by
      have e1 : Run z dblBody ⟨some true, s⟩ ⟨(rep u).head?, Function.update (Function.update
          (Function.update s .U (rep u)) .X (true :: s .X)) .F []⟩ 6 :=
        run_congr (run_seq (rpopD z .U _ s) (run_seq (rpushB z .X true _ _) (run_seq (rpopR z .F _ _)
          (run_seq (run_branch_false (by simp [isS, Function.update_apply, hf]) (rskip z _ _))
            (rpeekR z .U _ _))))) (st_eq (by simp [Function.update_apply, hu]) (fun i => by
            cases i <;> simp [Function.update_apply, hu, hf]))
      have ih := dblLoop z u 0 (Function.update (Function.update (Function.update s .U (rep u)) .X
        (true :: s .X)) .F []) rfl rfl
      have hA : rep (u + min u 0) ++ true :: s .X = rep (u + 1 + min (u + 1) 0) ++ s .X := by
        rw [rep_one]; congr 2; omega
      have hB : rep (0 - min u 0) = rep (0 - min (u + 1) 0) := by simp
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by omega)) (st_eq rfl (fun i => ?_))
      cases i <;> first | rfl | exact hA | exact hB

theorem dbl_run (z : ℕ) (r : Option Bool) (u f : ℕ) (s : K → List Bool) (hu : s .U = rep u)
    (hf : s .F = rep f) (hx : s .X = []) :
    Run z dbl ⟨r, s⟩ ⟨none, Function.update (Function.update s .U (rep (u + min u f))) .F
      (rep (f - min u f))⟩ (15 * u + 4) := by
  have e0 : Run z (peekR .U) ⟨r, s⟩ ⟨(rep u).head?, s⟩ 1 := run_congr (rpeekR z .U r s) (by rw [hu])
  have e1 := dblLoop z u f s hu hf
  have e2 : Run z (peekR .X) ⟨none, Function.update (Function.update (Function.update s .U []) .X
        (rep (u + min u f) ++ s .X)) .F (rep (f - min u f))⟩
      ⟨(rep (u + min u f)).head?, Function.update (Function.update (Function.update s .U []) .X
        (rep (u + min u f) ++ s .X)) .F (rep (f - min u f))⟩ 1 :=
    run_congr (rpeekR z .X _ _) (by simp [Function.update_apply, hx])
  have e3 := mvTokLoop z .X .U (by decide) (u + min u f) (Function.update (Function.update
    (Function.update s .U []) .X (rep (u + min u f) ++ s .X)) .F (rep (f - min u f)))
    (by simp [Function.update_apply, hx])
  refine run_congr (run_mono (run_seq e0 (run_seq e1 (run_seq e2 e3))) (by omega))
    (st_eq rfl (fun i => ?_))
  cases i <;> simp [Function.update_apply, hx]

def addB (b : Bool) (u f : ℕ) : ℕ × ℕ := if b = true ∧ 0 < f then (u + 1, f - 1) else (u, f)
def stepD (b : Bool) (u f : ℕ) : ℕ × ℕ := addB b (u + min u f) (f - min u f)
def gD : List Bool → ℕ → ℕ → ℕ × ℕ
  | [], u, f => (u, f)
  | b :: bs, u, f => gD bs (stepD b u f).1 (stepD b u f).2

theorem stepD_sum (b : Bool) (u f : ℕ) : (stepD b u f).1 + (stepD b u f).2 = u + f := by
  simp only [stepD, addB]; split_ifs <;> simp <;> omega

theorem addOne_run (z : ℕ) (r : Option Bool) (u f : ℕ) (s : K → List Bool) (hu : s .U = rep u)
    (hf : s .F = rep f) :
    Run z addOne ⟨r, s⟩ ⟨(rep f).head?, Function.update (Function.update s .U
      (rep (addB true u f).1)) .F (rep (addB true u f).2)⟩ 3 := by
  cases f with
  | zero =>
      refine run_congr (run_seq (rpopR z .F r s) (run_branch_false (by simp [isS, hf])
        (rskip z _ _))) (st_eq (by simp [hf]) (fun i => ?_))
      cases i <;> simp [Function.update_apply, hu, hf, addB]
  | succ f =>
      refine run_congr (run_seq (rpopR z .F r s) (run_branch_true (by simp [isS, hf])
        (rpushB z .U true _ _))) (st_eq (by simp [hf]) (fun i => ?_))
      cases i <;> simp [Function.update_apply, hu, hf, addB, List.replicate_succ]

theorem bodyD_run (z : ℕ) (b : Bool) (bs : List Bool) (u f : ℕ) (s : K → List Bool)
    (hn : s .N = b :: bs) (hu : s .U = rep u) (hf : s .F = rep f) (hx : s .X = []) :
    Run z bodyD ⟨some b, s⟩ ⟨bs.head?, Function.update (Function.update (Function.update s .N bs) .U
      (rep (stepD b u f).1)) .F (rep (stepD b u f).2)⟩ (15 * (u + f) + 10) := by
  have e1 := dbl_run z (some b) u f s hu hf hx
  have e2 : Run z (popR .N) ⟨none, Function.update (Function.update s .U (rep (u + min u f))) .F
      (rep (f - min u f))⟩ ⟨some b, Function.update (Function.update (Function.update s .U
      (rep (u + min u f))) .F (rep (f - min u f))) .N bs⟩ 1 :=
    run_congr (rpopR z .N none _) (st_eq (by simp [Function.update_apply, hn]) (fun i => by
      cases i <;> simp [Function.update_apply, hn]))
  cases b with
  | false =>
      have e3 := run_branch_false (p := addOne) (b := isT) (s := ⟨some false, Function.update
        (Function.update (Function.update s .U (rep (u + min u f))) .F (rep (f - min u f))) .N bs⟩)
        rfl (rskip z _ _)
      refine run_congr (run_mono (run_seq e1 (run_seq e2 (run_seq e3 (rpeekR z .N _ _))))
        (by omega)) (st_eq (by simp [Function.update_apply]) (fun i => ?_))
      cases i <;> simp [Function.update_apply, stepD, addB]
  | true =>
      have e3 := run_branch_true (q := skip) (b := isT) (s := ⟨some true, Function.update
        (Function.update (Function.update s .U (rep (u + min u f))) .F (rep (f - min u f))) .N bs⟩)
        rfl (addOne_run z (some true) (u + min u f) (f - min u f) _ rfl rfl)
      refine run_congr (run_mono (run_seq e1 (run_seq e2 (run_seq e3 (rpeekR z .N _ _))))
        (by omega)) (st_eq (by simp [Function.update_apply]) (fun i => ?_))
      cases i <;> simp [Function.update_apply, stepD]

theorem loopD (z : ℕ) : ∀ (bs : List Bool) (u f : ℕ) (s : K → List Bool), s .N = bs →
    s .U = rep u → s .F = rep f → s .X = [] →
    Run z (.loop isS bodyD) ⟨bs.head?, s⟩ ⟨none, Function.update (Function.update
      (Function.update s .N []) .U (rep (gD bs u f).1)) .F (rep (gD bs u f).2)⟩
      (bs.length * (15 * (u + f) + 11) + 1)
  | [], u, f, s, hn, hu, hf, hx => run_congr (run_mono (run_loop_false rfl) (by simp))
      (st_eq rfl (fun i => by cases i <;> simp [Function.update_apply, hn, hu, hf, gD]))
  | b :: bs, u, f, s, hn, hu, hf, hx => by
      have e1 := bodyD_run z b bs u f s hn hu hf hx
      have ih := loopD z bs (stepD b u f).1 (stepD b u f).2 (Function.update (Function.update
        (Function.update s .N bs) .U (rep (stepD b u f).1)) .F (rep (stepD b u f).2)) rfl rfl rfl hx
      have hsum := stepD_sum b u f
      refine run_congr (run_mono (run_loop_true rfl e1 ih) ?_) (st_eq rfl (fun i => ?_))
      · rw [hsum]; simp only [List.length_cons]; nlinarith
      · cases i <;> simp [Function.update_apply, gD]

theorem phD_run (z : ℕ) (r : Option Bool) (bs : List Bool) (C : ℕ) (s : K → List Bool)
    (hn : s .N = bs) (hu : s .U = []) (hf : s .F = rep C) (hx : s .X = []) :
    Run z phD ⟨r, s⟩ ⟨none, Function.update (Function.update (Function.update s .N []) .U
      (rep (gD bs 0 C).1)) .F (rep (gD bs 0 C).2)⟩ (bs.length * (15 * C + 11) + 2) :=
  run_mono (run_seq (run_congr (rpeekR z .N r s) (by rw [hn])) (loopD z bs 0 C s hn hu hf hx))
    (by simp only [Nat.zero_add]; omega)

/-! Phase E: unary multiplication by p (onto W), then unary division by q (onto T and Tu). -/

def pushes (k : K) : ℕ → P
  | 0 => skip
  | m + 1 => .seq (pushB k true) (pushes k m)

theorem pushes_run (z : ℕ) (k : K) : ∀ (m : ℕ) (r : Option Bool) (s : K → List Bool),
    Run z (pushes k m) ⟨r, s⟩ ⟨r, Function.update s k (rep m ++ s k)⟩ (m + 1)
  | 0, r, s => run_congr (rskip z r s) (st_eq rfl (fun i => by simp))
  | m + 1, r, s => run_congr (run_mono (run_seq (rpushB z k true r s) (pushes_run z k m r _))
      (by omega)) (st_eq rfl (fun i => by
        simp only [Function.update_apply]; split_ifs <;> simp [List.replicate_succ']))

def mulBody (p : ℕ) : P := .seq (popD .U) (.seq (pushes .W p) (peekR .U))
def phE1 (p : ℕ) : P := .seq (peekR .U) (.loop isS (mulBody p))

theorem mulLoop (z p : ℕ) : ∀ (u : ℕ) (s : K → List Bool), s .U = rep u →
    Run z (.loop isS (mulBody p)) ⟨(rep u).head?, s⟩
      ⟨none, Function.update (Function.update s .U []) .W (rep (p * u) ++ s .W)⟩ ((p + 4) * u + 1)
  | 0, s, h => run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, h]))
  | u + 1, s, h => by
      have e1 : Run z (mulBody p) ⟨some true, s⟩ ⟨(rep u).head?, Function.update
          (Function.update s .U (rep u)) .W (rep p ++ s .W)⟩ (p + 3) :=
        run_congr (run_mono (run_seq (rpopD z .U _ s) (run_seq (pushes_run z .W p _ _)
          (rpeekR z .U _ _))) (by omega)) (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      have ih := mulLoop z p u (Function.update (Function.update s .U (rep u)) .W (rep p ++ s .W)) rfl
      have hA : rep (p * u) ++ (rep p ++ s .W) = rep (p * (u + 1)) ++ s .W := by
        rw [rep_app, Nat.mul_add_one]
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by nlinarith)) (st_eq rfl (fun i => ?_))
      cases i <;> first | rfl | exact hA

theorem phE1_run (z p : ℕ) (r : Option Bool) (u : ℕ) (s : K → List Bool) (h : s .U = rep u) :
    Run z (phE1 p) ⟨r, s⟩ ⟨none, Function.update (Function.update s .U []) .W (rep (p * u) ++ s .W)⟩
      ((p + 4) * u + 2) :=
  run_mono (run_seq (run_congr (rpeekR z .U r s) (by rw [h])) (mulLoop z p u s h)) (by omega)

def pops (k : K) : ℕ → P
  | 0 => skip
  | m + 1 => .seq (popR k) (pops k m)

theorem pops_run (z : ℕ) (k : K) : ∀ (m w : ℕ) (r : Option Bool) (s : K → List Bool),
    s k = rep w → Run z (pops k (m + 1)) ⟨r, s⟩
      ⟨if m + 1 ≤ w then some true else none, Function.update s k (rep (w - (m + 1)))⟩ (m + 2)
  | 0, w, r, s, h => run_congr (run_mono (run_seq (rpopR z k r s) (rskip z _ _)) (by omega))
      (st_eq (by rw [h]; cases w <;> first | rfl | (simp; done) | (simp; rfl)) (fun i => by rw [h]; simp))
  | m + 1, w, r, s, h => by
      have ih := pops_run z k m (w - 1) (s k).head? (Function.update s k (s k).tail) (by simp [h])
      refine run_congr (run_mono (run_seq (rpopR z k r s) ih) (by omega)) (st_eq ?_ (fun i => ?_))
      · split_ifs <;> first | rfl | (exfalso; omega)
      · simp only [Function.update_apply]; split_ifs
        · congr 1; omega
        · rfl

def divBody (q : ℕ) : P :=
  .seq (pops .W q) (.seq (.branch isS (.seq (pushB .T true) (pushB .Tu true)) skip) (peekR .W))
def phE2 (q : ℕ) : P := .seq (peekR .W) (.loop isS (divBody q))

theorem divLoop (z q' : ℕ) : ∀ (w : ℕ) (s : K → List Bool), s .W = rep w →
    Run z (.loop isS (divBody (q' + 1))) ⟨(rep w).head?, s⟩
      ⟨none, Function.update (Function.update (Function.update s .W []) .T
        (rep (w / (q' + 1)) ++ s .T)) .Tu (rep (w / (q' + 1)) ++ s .Tu)⟩
      ((q' + 7) * w + (q' + 8)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro s h
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      exact run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
        cases i <;> simp [Function.update_apply, h]))
    · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have e0 := pops_run z .W q' (w' + 1) (some true) s h
      by_cases hq : q' + 1 ≤ w' + 1
      · rw [if_pos hq] at e0
        have e1 : Run z (divBody (q' + 1)) ⟨some true, s⟩ ⟨(rep (w' + 1 - (q' + 1))).head?,
            Function.update (Function.update (Function.update s .W (rep (w' + 1 - (q' + 1)))) .T
              (true :: s .T)) .Tu (true :: s .Tu)⟩ (q' + 6) :=
          run_congr (run_mono (run_seq e0 (run_seq (run_branch_true rfl (run_seq
            (rpushB z .T true _ _) (rpushB z .Tu true _ _))) (rpeekR z .W _ _))) (by omega))
            (st_eq rfl (fun i => by cases i <;> rfl))
        have ih2 := ih (w' + 1 - (q' + 1)) (by omega) (Function.update (Function.update
          (Function.update s .W (rep (w' + 1 - (q' + 1)))) .T (true :: s .T)) .Tu (true :: s .Tu)) rfl
        have hd : (w' + 1) / (q' + 1) = (w' + 1 - (q' + 1)) / (q' + 1) + 1 :=
          Nat.div_eq_sub_div (by omega) hq
        have hA : rep ((w' + 1 - (q' + 1)) / (q' + 1)) ++ true :: s .T =
            rep ((w' + 1) / (q' + 1)) ++ s .T := by rw [rep_one, hd]
        have hB : rep ((w' + 1 - (q' + 1)) / (q' + 1)) ++ true :: s .Tu =
            rep ((w' + 1) / (q' + 1)) ++ s .Tu := by rw [rep_one, hd]
        obtain ⟨d, hdd⟩ : ∃ d, w' + 1 = d + (q' + 1) := ⟨w' + 1 - (q' + 1), by omega⟩
        have hsub : w' + 1 - (q' + 1) = d := by omega
        refine run_congr (run_mono (run_loop_true rfl e1 ih2) ?_) (st_eq rfl (fun i => ?_))
        · rw [hsub, hdd]; nlinarith
        · cases i <;> first | rfl | exact hA | exact hB
      · rw [if_neg hq] at e0
        have h0 : w' + 1 - (q' + 1) = 0 := by omega
        have e1 := run_seq e0 (run_seq (run_branch_false (b := isS) (p := .seq (pushB .T true) (pushB .Tu true))
          rfl (rskip z _ _)) (rpeekR z .W _ _))
        have ef := run_loop_true (b := isS) rfl e1 (run_loop_false (by simp [isS, h0]))
        have hdz : (w' + 1) / (q' + 1) = 0 := Nat.div_eq_of_lt (by omega)
        refine run_congr (run_mono ef (by omega)) (st_eq (by simp [h0]) (fun i => ?_))
        cases i <;> simp [Function.update_apply, h0, hdz]

theorem phE2_run (z q' : ℕ) (r : Option Bool) (w : ℕ) (s : K → List Bool) (h : s .W = rep w) :
    Run z (phE2 (q' + 1)) ⟨r, s⟩ ⟨none, Function.update (Function.update (Function.update s .W [])
      .T (rep (w / (q' + 1)) ++ s .T)) .Tu (rep (w / (q' + 1)) ++ s .Tu)⟩ ((q' + 7) * w + (q' + 9)) :=
  run_mono (run_seq (run_congr (rpeekR z .W r s) (by rw [h])) (divLoop z q' w s h)) (by omega)

/-! Phase F: unary T back to binary, written as pairs on Et (reversed). -/

def halveBody : P :=
  .seq (popD .T) (.seq (popR .T) (.branch isS (.seq (pushB .X true) (peekR .T)) setF))
def outerF : P :=
  .seq (peekR .T) (.seq (.loop isT halveBody) (.seq (pushB .Et true) (.seq (pushS .Et)
    (.seq (peekR .X) (.seq (.loop isS (mvTokBody .X .T)) (peekR .T))))))
def phF : P := .seq (peekR .T) (.seq (.loop isS outerF) (.seq (pushB .Et false) (pushB .Et false)))

theorem halveLoop (z : ℕ) : ∀ (t : ℕ) (s : K → List Bool), s .T = rep t →
    Run z (.loop isT halveBody) ⟨(rep t).head?, s⟩ ⟨if t % 2 = 1 then some false else none,
      Function.update (Function.update s .T []) .X (rep (t / 2) ++ s .X)⟩ (3 * t + 3)
  | 0, s, h => run_congr (run_mono (run_loop_false rfl) (by omega)) (st_eq rfl (fun i => by
      cases i <;> simp [Function.update_apply, h]))
  | 1, s, h => by
      have e1 := run_seq (rpopD z .T (some true) s) (run_seq (rpopR z .T _ _)
        (run_branch_false (b := isS) (p := .seq (pushB .X true) (peekR .T))
          (by simp [isS, Function.update_apply, h]) (rsetF z _ _)))
      refine run_congr (run_mono (run_loop_true rfl e1 (run_loop_false rfl)) (by omega))
        (st_eq rfl (fun i => ?_))
      cases i <;> simp [Function.update_apply, h]
  | t + 2, s, h => by
      have e1 : Run z halveBody ⟨some true, s⟩ ⟨(rep t).head?, Function.update
          (Function.update s .T (rep t)) .X (true :: s .X)⟩ 5 :=
        run_congr (run_seq (rpopD z .T _ s) (run_seq (rpopR z .T _ _)
          (run_branch_true (by simp [isS, Function.update_apply, h])
            (run_seq (rpushB z .X true _ _) (rpeekR z .T _ _)))))
          (st_eq (by simp [Function.update_apply, h]) (fun i => by
            cases i <;> simp [Function.update_apply, h]))
      have ih := halveLoop z t (Function.update (Function.update s .T (rep t)) .X (true :: s .X)) rfl
      have hm : (if t % 2 = 1 then some false else none) =
          (if (t + 2) % 2 = 1 then some false else (none : Option Bool)) := by
        rw [Nat.add_mod_right]
      have hA : rep (t / 2) ++ true :: s .X = rep ((t + 2) / 2) ++ s .X := by
        rw [rep_one, Nat.add_div_right t (by omega)]
      refine run_congr (run_mono (run_loop_true rfl e1 ih) (by omega)) (st_eq hm (fun i => ?_))
      cases i <;> first | rfl | exact hA

theorem bits_pos (t : ℕ) (ht : 0 < t) : Nat.bits t = decide (t % 2 = 1) :: Nat.bits (t / 2) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have e : t = 2 * (t / 2) := by omega
    have hne : t / 2 ≠ 0 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit0_bits _ hne]; simp [h]
  · have e : t = 2 * (t / 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit1_bits]; simp [h]

theorem outerLoop (z : ℕ) : ∀ (t : ℕ) (s : K → List Bool), s .T = rep t → s .X = [] →
    Run z (.loop isS outerF) ⟨(rep t).head?, s⟩
      ⟨none, Function.update (Function.update s .T []) .Et ((pairs (Nat.bits t)).reverse ++ s .Et)⟩
      ((5 * t + 10) * t + 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro s h hx
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      exact run_congr (run_loop_false rfl) (st_eq rfl (fun i => by
        cases i <;> simp [Function.update_apply, h, pairs]))
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have e0 : Run z (peekR .T) ⟨some true, s⟩ ⟨(rep (t' + 1)).head?, s⟩ 1 :=
        run_congr (rpeekR z .T _ s) (by rw [h])
      have e1 := halveLoop z (t' + 1) s h
      set k := (t' + 1) / 2 with hk
      set bit : Option Bool := (if (t' + 1) % 2 = 1 then some false else none) with hbit
      have hb : bit.isSome = decide ((t' + 1) % 2 = 1) := by
        rw [hbit]; split_ifs <;> simp_all
      set S1 := Function.update (Function.update s .T []) .X (rep k ++ s .X) with hS1
      set S2 := Function.update S1 .Et (true :: S1 .Et) with hS2
      set S3 := Function.update S2 .Et (bit.isSome :: S2 .Et) with hS3
      have e3 : Run z (peekR .X) ⟨bit, S3⟩ ⟨(rep k).head?, S3⟩ 1 :=
        run_congr (rpeekR z .X _ _) (by simp [hS3, hS2, hS1, Function.update_apply, hx])
      have e4 := mvTokLoop z .X .T (by decide) k S3
        (by simp [hS3, hS2, hS1, Function.update_apply, hx])
      set S4 := Function.update (Function.update S3 .X []) .T (rep k ++ S3 .T) with hS4
      have e5 : Run z (peekR .T) ⟨none, S4⟩ ⟨(rep k).head?, S4⟩ 1 :=
        run_congr (rpeekR z .T _ _) (by simp [hS4, hS3, hS2, hS1, Function.update_apply])
      have eb : Run z outerF ⟨some true, s⟩ ⟨(rep k).head?, Function.update (Function.update
          (Function.update s .T (rep k)) .X []) .Et (decide ((t' + 1) % 2 = 1) :: true :: s .Et)⟩
          (5 * (t' + 1) + 9) :=
        run_congr (run_mono (run_seq e0 (run_seq e1 (run_seq (rpushB z .Et true bit S1)
          (run_seq (rpushS z .Et bit S2) (run_seq e3 (run_seq e4 e5)))))) (by omega))
          (st_eq rfl (fun i => by
            cases i <;> simp [hS4, hS3, hS2, hS1, hb, Function.update_apply, hx]))
      have ih2 := ih k (by omega) (Function.update (Function.update (Function.update s
        .T (rep k)) .X []) .Et (decide ((t' + 1) % 2 = 1) :: true :: s .Et)) rfl rfl
      have hE : (pairs (Nat.bits k)).reverse ++ decide ((t' + 1) % 2 = 1) :: true :: s .Et
          = (pairs (Nat.bits (t' + 1))).reverse ++ s .Et := by
        rw [bits_pos (t' + 1) (by omega)]; simp [pairs, hk]
      have hm1 : k + 1 ≤ t' + 1 := by omega
      refine run_congr (run_mono (run_loop_true rfl eb ih2) ?_) (st_eq rfl (fun i => ?_))
      · nlinarith [Nat.mul_le_mul_right k (show 5 * k + 10 ≤ 5 * (t' + 1) + 10 by omega),
          Nat.mul_le_mul_left (5 * (t' + 1) + 10) hm1]
      · cases i <;> first | rfl | exact hE | exact hx.symm

theorem phF_run (z : ℕ) (r : Option Bool) (t : ℕ) (s : K → List Bool) (h : s .T = rep t)
    (hx : s .X = []) :
    Run z phF ⟨r, s⟩ ⟨none, Function.update (Function.update s .T []) .Et
      ((pairs (Nat.bits t) ++ [false, false]).reverse ++ s .Et)⟩ ((5 * t + 10) * t + 4) := by
  refine run_congr (run_mono (run_seq (run_congr (rpeekR z .T r s) (by rw [h]))
    (run_seq (outerLoop z t s h hx) (run_seq (rpushB z .Et false _ _) (rpushB z .Et false _ _))))
    (by omega)) (st_eq rfl (fun i => ?_))
  cases i <;> simp [Function.update_apply]

/-! Phase G and H: drop leftover fuel, then assemble the output. -/

def phG : P := .seq (peekR .F) (.loop isS (drainBody .F))

theorem phG_run (z : ℕ) (r : Option Bool) (s : K → List Bool) :
    Run z phG ⟨r, s⟩ ⟨none, Function.update s .F []⟩ (3 * (s .F).length + 2) :=
  run_mono (run_seq (rpeekR z .F r s) (drainLoop z .F (s .F) s rfl)) (by omega)

def phH : P :=
  .seq (peekR .Bd) (.seq (.loop isS (mvValBody .Bd .O)) (.seq (peekR .Et)
    (.seq (.loop isS (mvValBody .Et .O)) (.seq (peekR .En) (.seq (.loop isS (mvValBody .En .O))
      (.seq (pushB .O false) (.seq (peekR .Tu) (.loop isS (mvTokBody .Tu .O)))))))))

theorem phH_run (z : ℕ) (r : Option Bool) (k : ℕ) (s : K → List Bool) (hk : s .Tu = rep k) :
    Run z phH ⟨r, s⟩ ⟨none, Function.update (Function.update (Function.update (Function.update
      (Function.update s .Bd []) .Et []) .En []) .Tu []) .O
      (rep k ++ false :: ((s .En).reverse ++ ((s .Et).reverse ++ ((s .Bd).reverse ++ s .O))))⟩
      (4 * (s .Bd).length + 4 * (s .Et).length + 4 * (s .En).length + 4 * k + 10) := by
  set S1 := Function.update (Function.update s .Bd []) .O ((s .Bd).reverse ++ s .O) with hS1
  set S2 := Function.update (Function.update S1 .Et []) .O ((S1 .Et).reverse ++ S1 .O) with hS2
  set S3 := Function.update (Function.update S2 .En []) .O ((S2 .En).reverse ++ S2 .O) with hS3
  set S4 := Function.update S3 .O (false :: S3 .O) with hS4
  have e1 := mvValLoop z .Bd .O (by decide) (s .Bd) s rfl
  have e2 := mvValLoop z .Et .O (by decide) (S1 .Et) S1 rfl
  have e3 := mvValLoop z .En .O (by decide) (S2 .En) S2 rfl
  have e4 := mvTokLoop z .Tu .O (by decide) k S4
    (by simp [hS4, hS3, hS2, hS1, Function.update_apply, hk])
  have e5 : Run z (peekR .Tu) ⟨none, S4⟩ ⟨(rep k).head?, S4⟩ 1 :=
    run_congr (rpeekR z .Tu _ _) (by simp [hS4, hS3, hS2, hS1, Function.update_apply, hk])
  refine run_congr (run_mono (run_seq (rpeekR z .Bd r s) (run_seq e1 (run_seq (rpeekR z .Et _ _)
    (run_seq e2 (run_seq (rpeekR z .En _ _) (run_seq e3 (run_seq (rpushB z .O false _ _)
    (run_seq e5 e4)))))))) ?_) (st_eq rfl (fun i => ?_))
  · simp [hS2, hS1, Function.update_apply]; omega
  · cases i <;> simp [hS4, hS3, hS2, hS1, Function.update_apply]

/-! The whole program and its running time. -/

def prog (p q' : ℕ) : P :=
  .seq phA (.seq phB (.seq phC (.seq phD (.seq (phE1 p) (.seq (phE2 (q' + 1))
    (.seq phF (.seq phG phH)))))))

def bodyOf (x : List Bool) : List Bool := (fP (fP x).2.tail.tail).2.tail.tail
def uVal (x : List Bool) : ℕ := (gD (fP x).1.reverse 0 (bodyOf x).length).1
def fVal (x : List Bool) : ℕ := (gD (fP x).1.reverse 0 (bodyOf x).length).2
def tVal (p q' : ℕ) (x : List Bool) : ℕ := p * uVal x / (q' + 1)

def hf (p q' : ℕ) (x : List Bool) : List Bool :=
  rep (tVal p q' x) ++ false :: ((pairs (fP x).1 ++ [false, false]) ++
    ((pairs (Nat.bits (tVal p q' x)) ++ [false, false]) ++ bodyOf x))

theorem gD_sum : ∀ (bs : List Bool) (u f : ℕ), (gD bs u f).1 + (gD bs u f).2 = u + f
  | [], u, f => rfl
  | b :: bs, u, f => by rw [gD, gD_sum bs, stepD_sum]

theorem pairs_length : ∀ bs : List Bool, (pairs bs).length = 2 * bs.length
  | [] => rfl
  | b :: bs => by simp [pairs] at *; have := pairs_length bs; simp [pairs] at this; omega

theorem bits_len_le (t : ℕ) : (Nat.bits t).length ≤ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp
    · rw [bits_pos t h, List.length_cons]
      have := ih (t / 2) (by omega)
      omega

theorem prog_run (z p q' : ℕ) (x : List Bool) :
    Run z (prog p q') ⟨none, Function.update (fun _ => []) .I x⟩
      ⟨none, Function.update (fun _ => []) .O (hf p q' x)⟩
      (100 * ((p + q' + 2) * (x.length + 1)) ^ 2) := by
  obtain ⟨hb1, hb2⟩ := fP_le x
  obtain ⟨hc1, hc2⟩ := fP_le (fP x).2.tail.tail
  have hx1 : (fP x).2.tail.tail.length ≤ x.length := by simp only [List.length_tail]; omega
  have hC : (bodyOf x).length ≤ x.length := by simp only [bodyOf, List.length_tail]; omega
  have hsum := gD_sum (fP x).1.reverse 0 (bodyOf x).length
  have hu : uVal x ≤ x.length := by simp only [uVal]; omega
  have hfv : fVal x ≤ x.length := by simp only [fVal]; omega
  have ht : tVal p q' x ≤ p * uVal x := Nat.div_le_self _ _
  have hnt := bits_len_le (tVal p q' x)
  refine run_congr (run_mono (run_seq (run_mono (B' := 3 * x.length + 8) (phA_run z none _) ?cA)
    (run_seq (run_mono (B' := 2 * x.length + 4) (phB_run z _ _) ?cB)
    (run_seq (run_mono (B' := 5 * x.length + 2) (phC_run z _ _) ?cC)
    (run_seq (run_mono (B' := (fP x).1.length * (15 * x.length + 11) + 2)
      (phD_run z _ (fP x).1.reverse (bodyOf x).length _ ?hn ?hu0 ?hF ?hX) ?cD)
    (run_seq (phE1_run z p _ (uVal x) _ ?hU)
    (run_seq (phE2_run z q' _ (p * uVal x) _ ?hW)
    (run_seq (phF_run z _ (tVal p q' x) _ ?hT ?hX2)
    (run_seq (run_mono (B' := 3 * x.length + 2) (phG_run z _ _) ?cG)
    (run_mono (B' := 4 * x.length + 4 * (2 * (Nat.bits (tVal p q' x)).length + 2) +
      4 * (2 * (fP x).1.length + 2) + 4 * tVal p q' x + 10)
      (phH_run z _ (tVal p q' x) _ ?hTu) ?cH))))))))) ?cTot) ?fin
  case cA => simp
  case cB => simp [Function.update_apply]; omega
  case cC => simp [Function.update_apply]; simp only [bodyOf] at hC; omega
  case hn => simp [Function.update_apply]
  case hu0 => simp [Function.update_apply]
  case hF => simp [Function.update_apply, bodyOf]
  case hX => simp [Function.update_apply]
  case cD =>
    simp only [List.length_reverse]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  case hU => simp [Function.update_apply, uVal, bodyOf]
  case hW => simp [Function.update_apply]
  case hT => simp [Function.update_apply, tVal]
  case hX2 => simp [Function.update_apply]
  case cG => simp [Function.update_apply]; simp only [fVal, bodyOf] at hfv; omega
  case hTu => simp [Function.update_apply, tVal]
  case cH =>
    simp [Function.update_apply, pairs_length]; simp only [bodyOf] at hC; omega
  case cTot =>
    set M := (p + q' + 2) * (x.length + 1) with hM
    have hLM : x.length + 1 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
    have hpM : p + q' + 2 ≤ M := Nat.le_mul_of_pos_right _ (by omega)
    have hpu : p * uVal x ≤ M := Nat.mul_le_mul (by omega) (by omega)
    have ht' : tVal p q' x ≤ M := ht.trans hpu
    have h1 : (fP x).1.length * x.length ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    have h2 : q' * (p * uVal x) ≤ M * M := Nat.mul_le_mul (by omega) hpu
    have h3 : tVal p q' x * tVal p q' x ≤ M * M := Nat.mul_le_mul ht' ht'
    have h4 : M ≤ M * M := Nat.le_mul_self M
    nlinarith [h1, h2, h3, h4, hpu, ht', hnt, hb1, hu, hLM, hpM]
  case fin =>
    refine st_eq rfl (fun i => ?_)
    cases i <;> simp [Function.update_apply, hf, tVal, uVal, bodyOf]

/-! Behaviour on well-formed inputs. -/

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem fP_spec (R : List Bool) : ∀ bs : List Bool,
    fP (pairs bs ++ false :: false :: R) = (bs, false :: false :: R)
  | [] => rfl
  | v :: bs => by simp [pairs] at *; have := fP_spec R bs; simp [pairs] at this; simp [fP, this]

theorem stepD_cap (b : Bool) (v C : ℕ) :
    stepD b (min v C) (C - min v C) = (min (2 * v + b.toNat) C, C - min (2 * v + b.toNat) C) := by
  unfold stepD addB
  have e1 : min v C + min (min v C) (C - min v C) = min (2 * v) C := by omega
  have e2 : C - min v C - min (min v C) (C - min v C) = C - min (2 * v) C := by omega
  rw [e1, e2]
  cases b
  · simp
  · by_cases h : 0 < C - min (2 * v) C
    · rw [if_pos ⟨rfl, h⟩]; ext <;> simp <;> omega
    · rw [if_neg (fun h' => h h'.2)]; ext <;> simp <;> omega

theorem gD_cap : ∀ (bs : List Bool) (v C : ℕ), gD bs (min v C) (C - min v C) =
    (min (bs.foldl (fun v b => 2 * v + b.toNat) v) C,
      C - min (bs.foldl (fun v b => 2 * v + b.toNat) v) C)
  | [], v, C => rfl
  | b :: bs, v, C => by
      rw [gD, stepD_cap]
      exact gD_cap bs (2 * v + b.toNat) C

theorem bits_fold (n : ℕ) : (Nat.bits n).foldr (fun b v => 2 * v + b.toNat) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [ih, Nat.bit_val]

theorem gD_bits (n C : ℕ) : gD (Nat.bits n).reverse 0 C = (min n C, C - min n C) := by
  have := gD_cap (Nat.bits n).reverse 0 C
  simp only [Nat.zero_min, Nat.sub_zero, List.foldl_reverse, bits_fold] at this
  exact this

theorem floor_eq (δ : ℚ) (hδ : 0 < δ) (n : ℕ) : ⌊δ * n⌋.toNat = δ.num.toNat * n / δ.den := by
  have hnum : ((δ.num.toNat : ℕ) : ℤ) = δ.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hδ))
  have hq : δ * n = ((δ.num.toNat * n : ℕ) : ℚ) / ((δ.den : ℕ) : ℚ) := by
    have hd : ((δ.den : ℕ) : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hd]
    push_cast
    have h2 : ((δ.num.toNat : ℕ) : ℚ) = (δ.num : ℚ) := by exact_mod_cast hnum
    rw [h2]
    have h3 := Rat.mul_den_eq_num δ
    linear_combination (n : ℚ) * h3
  rw [hq, Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.toNat_natCast]

end H1Arith

open H1Arith OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form in
theorem OMA.solution :
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1.H1 := by
  intro δ d hδ hd
  have hden : δ.den - 1 + 1 = δ.den := by have := δ.den_pos; omega
  refine ⟨hf δ.num.toNat (δ.den - 1), ?_, ?_⟩
  · have key : ∀ x : List Bool, ∃ n ≤ (Polynomial.C (100 * (δ.num.toNat + (δ.den - 1) + 2) ^ 2) *
          (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (id x).length,
        Lax218471.Programs.Executes RR ((0 : Polynomial ℕ).eval (id x).length)
          (prog δ.num.toNat (δ.den - 1)) (Lax218471.Substitution.ioStore .I none (id x))
          (Lax218471.Substitution.ioStore .O none (id (hf δ.num.toNat (δ.den - 1) x))) n := by
      intro x
      obtain ⟨n, hn, he⟩ := prog_run ((0 : Polynomial ℕ).eval (id x).length) δ.num.toNat
        (δ.den - 1) x
      refine ⟨n, ?_, he⟩
      simp only [id, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      calc n ≤ _ := hn
        _ = _ := by ring
    exact Lax218471Proofs.Substitution.polytime RR (fun i => i.elim) (prog δ.num.toNat (δ.den - 1))
      .I .O none id id _ _ 0 key
  · intro n body hlen
    have hd1 : 0 < d := by
      have : (0 : ℚ) < d := lt_of_lt_of_le hδ hd
      exact_mod_cast this
    have hnb : n ≤ body.length := le_trans (Nat.le_mul_of_pos_left n hd1) hlen
    dsimp only
    rw [floor_eq δ hδ n]
    have hx : encNat n ++ encNat (d * n) ++ body = pairs (Nat.bits n) ++ false :: false ::
        (pairs (Nat.bits (d * n)) ++ false :: false :: body) := by
      simp [encNat, pairs]
    rw [hx]
    have h1 := fP_spec (pairs (Nat.bits (d * n)) ++ false :: false :: body) (Nat.bits n)
    have h2 := fP_spec body (Nat.bits (d * n))
    have hbody : bodyOf (pairs (Nat.bits n) ++ false :: false ::
        (pairs (Nat.bits (d * n)) ++ false :: false :: body)) = body := by
      simp [bodyOf, h1, h2]
    have hu : uVal (pairs (Nat.bits n) ++ false :: false ::
        (pairs (Nat.bits (d * n)) ++ false :: false :: body)) = n := by
      simp only [uVal, hbody, h1, gD_bits]; omega
    simp only [hf, tVal, hu, hbody, h1, hden]
    simp [encNat, pairs]
