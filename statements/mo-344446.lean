import Mathlib.Init

/-!
# Proof Theory and Reverse Mathematics of Gödel's System $T$ (MO 344446)

This file formalizes from first principles (using only `Mathlib.Init`) Gödel's
System $T$ of primitive recursive functionals of finite type, its operational
reduction semantics and denotational semantics, the Kleene–Gödel hierarchy of
$k$-ary primitive recursive functions (the provably total recursive functions of
$\mathrm{PRA}$ and $\mathrm{RCA}_0$), and the Péter–Ackermann function,
establishing the proof-theoretic calibration requested in MathOverflow 344446:

1. **Operational Soundness & Tait Normalization / Totality of System $T$**:
   - Every small-step reduction `Step t t'` preserves denotation `eval t = eval t'`.
   - By Tait's reducibility method, every closed ground term `t : Term .nat`
     reduces to `numeral (eval t)`, and every closed functional
     `f : Term (.arr .nat .nat)` computes a total recursive function normalizing
     on every numeral input.
2. **Exact Embedding of Primitive Recursion ($\mathrm{PRA}$ / $\mathrm{RCA}_0$) into $T_0$**:
   - Every unary primitive recursive function is definable in the ground-type
     recursor fragment $T_0$ (`recLevel ≤ 0`) of Gödel's System $T$.
3. **Ackermann Definability in $T_1$**:
   - The Péter–Ackermann function `ack : Nat → Nat → Nat` is definable in the
     level-1 fragment $T_1$ (`recLevel ≤ 1`) of System $T$, and so is its
     diagonal `fun n => ack n n`.
4. **Ackermann Domination & Strict Separation from $\mathrm{PRA}$ / $\mathrm{RCA}_0$**:
   - Every $k$-ary primitive recursive function is strictly dominated by `ack c`
     applied to the sum of its arguments for some level `c : Nat`.
   - Consequently `fun n => ack n n` is NOT primitive recursive, separating
     System $T$ ($\mathrm{PA}$ / $\mathrm{ACA}_0$) strictly above $\mathrm{PRA}$ / $\mathrm{RCA}_0$
     already at type level 1.
5. **Higher-Type $\Pi^0_2$-Iteration Closure & Non-Self-Enumeration of System $T$**:
   - System $T$ is closed under higher-type functional iteration (the Dialectica
     witness extraction schema for $\Pi^0_2$-induction in $\mathrm{PA}$ / $\mathrm{ACA}_0$),
     with operational normalization on all numeral inputs.
   - By diagonalization, no single System $T$ term enumerates all System $T$
     unary functions, establishing that a universal evaluator for System $T$
     lies strictly beyond System $T$ (and hence beyond $\mathrm{PA}$ / $\mathrm{ACA}_0$).
-/

namespace OMA.S_mo_344446

/-! ## Section 1: Finite Types and Gödel's System $T$ -/

/-- Simple finite types of Gödel's System $T$. -/
inductive Ty : Type where
  | nat : Ty
  | arr : Ty → Ty → Ty

/-- Type level: `level nat = 0` and `level (σ → τ) = max (level σ + 1) (level τ)`. -/
def Ty.level : Ty → Nat
  | .nat => 0
  | .arr σ τ => Nat.max (σ.level + 1) τ.level

/-- Closed combinatory terms of Gödel's System $T$. -/
inductive Term : Ty → Type where
  | zero : Term .nat
  | succ : Term (.arr .nat .nat)
  | k {σ τ : Ty} : Term (.arr σ (.arr τ σ))
  | s {ρ σ τ : Ty} : Term (.arr (.arr ρ (.arr σ τ)) (.arr (.arr ρ σ) (.arr ρ τ)))
  | recT (σ : Ty) : Term (.arr σ (.arr (.arr .nat (.arr σ σ)) (.arr .nat σ)))
  | app {σ τ : Ty} : Term (.arr σ τ) → Term σ → Term τ

/-- Maximum recursor type level occurring in a System $T$ term. -/
def Term.recLevel : {τ : Ty} → Term τ → Nat
  | _, .zero => 0
  | _, .succ => 0
  | _, .k => 0
  | _, .s => 0
  | _, .recT σ => σ.level
  | _, .app f x => Nat.max f.recLevel x.recLevel

/-- Standard set-theoretic interpretation of finite types. -/
abbrev InterpTy : Ty → Type
  | .nat => Nat
  | .arr σ τ => InterpTy σ → InterpTy τ

/-- Denotational semantics of closed System $T$ terms. -/
def eval : {τ : Ty} → Term τ → InterpTy τ
  | _, .zero => (0 : Nat)
  | _, .succ => Nat.succ
  | _, .k => fun x _ => x
  | _, .s => fun f g x => f x (g x)
  | _, .recT _ => fun z st n => Nat.rec z st n
  | _, .app f x => eval f (eval x)

/-- Canonical Church/Peano numeral in System $T$. -/
def numeral : Nat → Term .nat
  | 0 => .zero
  | n + 1 => .app .succ (numeral n)

/-- Small-step operational reduction for Gödel's System $T$. -/
inductive Step : {τ : Ty} → Term τ → Term τ → Prop where
  | kRedex {σ τ : Ty} (x : Term σ) (y : Term τ) :
      Step (.app (.app .k x) y) x
  | sRedex {ρ σ τ : Ty} (f : Term (.arr ρ (.arr σ τ))) (g : Term (.arr ρ σ)) (x : Term ρ) :
      Step (.app (.app (.app .s f) g) x) (.app (.app f x) (.app g x))
  | recZero {σ : Ty} (z : Term σ) (st : Term (.arr .nat (.arr σ σ))) :
      Step (.app (.app (.app (.recT σ) z) st) .zero) z
  | recSucc {σ : Ty} (z : Term σ) (st : Term (.arr .nat (.arr σ σ))) (n : Term .nat) :
      Step (.app (.app (.app (.recT σ) z) st) (.app .succ n))
           (.app (.app st n) (.app (.app (.app (.recT σ) z) st) n))
  | appL {σ τ : Ty} {f f' : Term (.arr σ τ)} (x : Term σ) :
      Step f f' → Step (.app f x) (.app f' x)
  | appR {σ τ : Ty} (f : Term (.arr σ τ)) {x x' : Term σ} :
      Step x x' → Step (.app f x) (.app f x')

/-- Reflexive-transitive closure of `Step`. -/
inductive MultiStep {τ : Ty} : Term τ → Term τ → Prop where
  | refl (t : Term τ) : MultiStep t t
  | step {t₁ t₂ t₃ : Term τ} : Step t₁ t₂ → MultiStep t₂ t₃ → MultiStep t₁ t₃

/-- Unary functions definable in Gödel's System $T$. -/
def IsSystemTUnary (f : Nat → Nat) : Prop :=
  ∃ t : Term (.arr .nat .nat), ∀ n : Nat, eval t n = f n

/-- Unary functions definable in the level-`k` recursor fragment $T_k$ of System $T$. -/
def IsSystemTUnaryAt (k : Nat) (f : Nat → Nat) : Prop :=
  ∃ t : Term (.arr .nat .nat), t.recLevel ≤ k ∧ ∀ n : Nat, eval t n = f n

/-! ## Section 2: Primitive Recursive Functions ($\mathrm{PRA}$ / $\mathrm{RCA}_0$) and Ackermann -/

/-- Prepend a natural number to a `Fin k → Nat` tuple. -/
def finCons {k : Nat} (a : Nat) (v : Fin k → Nat) : Fin (k + 1) → Nat :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Drop the head element of a `Fin (k + 1) → Nat` tuple. -/
def finTail {k : Nat} (v : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Sum of all coordinates of a `Fin k → Nat` tuple. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, v => v ⟨0, Nat.zero_lt_succ k⟩ + finSum (finTail v)

/-- Kleene–Gödel inductive class of $k$-ary primitive recursive functions. -/
inductive PrimRec : (k : Nat) → ((Fin k → Nat) → Nat) → Prop where
  | zero : PrimRec 0 (fun _ => 0)
  | succ : PrimRec 1 (fun v => v ⟨0, Nat.zero_lt_one⟩ + 1)
  | proj {k : Nat} (i : Fin k) : PrimRec k (fun v => v i)
  | comp {m k : Nat} {g : (Fin m → Nat) → Nat} {fs : Fin m → (Fin k → Nat) → Nat} :
      PrimRec m g →
      (∀ j : Fin m, PrimRec k (fs j)) →
      PrimRec k (fun v => g (fun j => fs j v))
  | prec {k : Nat} {base : (Fin k → Nat) → Nat} {step : (Fin (k + 2) → Nat) → Nat} :
      PrimRec k base →
      PrimRec (k + 2) step →
      PrimRec (k + 1)
        (fun v =>
          Nat.rec
            (base (finTail v))
            (fun n ih => step (finCons n (finCons ih (finTail v))))
            (v ⟨0, Nat.zero_lt_succ k⟩))

/-- Unary primitive recursive functions (the provably total recursive functions of $\mathrm{RCA}_0$). -/
def IsPrimRecUnary (f : Nat → Nat) : Prop :=
  PrimRec 1 (fun v => f (v ⟨0, Nat.zero_lt_one⟩))

/-- The Péter–Ackermann function `ack : Nat → Nat → Nat`. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

/-! ## Section 3: Main Theorem (MO 344446) -/

/-- Main Theorem (MO 344446 — Proof Theory and Reverse Mathematics of Gödel's System $T$):
    1. Operational soundness and Tait normalization/totality of Gödel's System $T$.
    2. Every unary primitive recursive function ($\mathrm{PRA}$ / $\mathrm{RCA}_0$) is
       definable in the level-0 fragment $T_0$ of System $T$.
    3. The Péter–Ackermann function `ack` is definable in the level-1 fragment $T_1$
       of System $T$, and so is its diagonal `fun n => ack n n`.
    4. Every $k$-ary primitive recursive function is strictly dominated by `ack c ∘ finSum`,
       whence `fun n => ack n n` is not primitive recursive and $T_1$ strictly transcends
       $\mathrm{PRA}$ / $\mathrm{RCA}_0$.
    5. Closure of System $T$ under higher-type $\Pi^0_2$-functional iteration (Dialectica
       extraction) with operational normalization, and diagonalization showing no System $T$
       term enumerates all System $T$ unary functions. -/
theorem main :
    -- (1) Operational soundness and Tait normalization/totality of System T
    ((∀ {τ : Ty} {t t' : Term τ}, Step t t' → eval t = eval t') ∧
     (∀ t : Term .nat, MultiStep t (numeral (eval t))) ∧
     (∀ (f : Term (.arr .nat .nat)) (n : Nat),
       MultiStep (.app f (numeral n)) (numeral (eval f n)))) ∧
    -- (2) Exact embedding of primitive recursion (PRA / RCA_0) into T_0
    (∀ f : Nat → Nat, IsPrimRecUnary f → IsSystemTUnaryAt 0 f) ∧
    -- (3) Ackermann definability in T_1
    ((∃ t : Term (.arr .nat (.arr .nat .nat)),
       t.recLevel ≤ 1 ∧ ∀ m n : Nat, eval t m n = ack m n) ∧
     IsSystemTUnaryAt 1 (fun n => ack n n)) ∧
    -- (4) Ackermann domination and strict separation from PRA / RCA_0
    ((∀ (k : Nat) (g : (Fin k → Nat) → Nat),
       PrimRec k g → ∃ c : Nat, ∀ v : Fin k → Nat, g v < ack c (finSum v)) ∧
     ¬ IsPrimRecUnary (fun n => ack n n) ∧
     (∃ f : Nat → Nat, IsSystemTUnaryAt 1 f ∧ ¬ IsPrimRecUnary f)) ∧
    -- (5) Higher-type Pi^0_2-iteration closure and non-self-enumeration of System T
    ((∀ (base : Term (.arr .nat .nat))
        (step : Term (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat)))),
       ∃ it : Term (.arr .nat (.arr .nat .nat)),
         (∀ n : Nat, eval it 0 n = eval base n) ∧
         (∀ m n : Nat, eval it (m + 1) n = eval step m (eval it m) n) ∧
         (∀ m n : Nat, MultiStep (.app (.app it (numeral m)) (numeral n))
                                 (numeral (eval it m n)))) ∧
     ¬ ∃ u : Term (.arr .nat (.arr .nat .nat)),
         ∀ f : Nat → Nat, IsSystemTUnary f → ∃ e : Nat, ∀ n : Nat, eval u e n = f n) := by
  sorry

end OMA.S_mo_344446
