import Mathlib.Logic.Basic

namespace OMA.S_mo_265087

/-!
# Collapsing Intuitionistic vs. Classical Bounded Arithmetic Hierarchies

Formalization of the proof-theoretic and Kripke-semantic structure behind
MathOverflow 265087 (whether classical collapse of a bounded-arithmetic hierarchy
`∃ i, I E_i ⊢ I Δ_0` is equivalent to intuitionistic collapse `∃ j, iI E_j ⊢ iI Δ_0`):

1. First-order language of arithmetic with an indexed predicate family,
   capture-avoiding substitution (`freeFor`, `subst`), intuitionistic Hilbert
   deduction `IntProv`, classical Hilbert deduction `ClassProv`, and Kripke
   semantics (`KripkeModel`, `Forces`).
2. Soundness of `IntProv` in all Kripke models, unconditional reverse collapse
   (intuitionistic collapse implies classical collapse at the same level), and
   the full first-order Gödel–Gentzen negative translation theorem
   `ClassProv Γ φ ↔ IntProv (negTrans '' Γ) (negTrans φ)`.
3. The bounded-quantifier (`Δ₀`) fragment `IsDelta0` and induction axiom schema
   `indAxiom`: whenever an intuitionistic level proves `Δ₀`-LEM, every `Δ₀`
   formula and every `Δ₀`-induction axiom is intuitionistically equivalent to
   its Gödel–Gentzen negative translation, yielding the exact collapse
   equivalence `(∃ i, A i ⊢_c A_∞) ↔ (∃ j, A j ⊢_i A_∞)`.
4. Explicit 2-world Kripke model separation (`lemHierarchy`) demonstrating that
   without `Δ₀`-LEM / negative-translation stability, a cumulative hierarchy can
   collapse classically at level `0` while failing to collapse intuitionistically
   at every level `j : ℕ`.
-/

/-- First-order arithmetic terms over named variables `Nat`. -/
inductive Term : Type
  | var (x : Nat)
  | zero
  | succ (t : Term)
  | add (t1 t2 : Term)
  | mul (t1 t2 : Term)

/-- Check whether variable `y` occurs in term `t`. -/
def varInTerm (y : Nat) : Term → Bool
  | .var x => decide (x = y)
  | .zero => false
  | .succ t => varInTerm y t
  | .add t1 t2 => varInTerm y t1 || varInTerm y t2
  | .mul t1 t2 => varInTerm y t1 || varInTerm y t2

/-- Substitute term `s` for variable `x` in term `t`. -/
def substTerm (x : Nat) (s : Term) : Term → Term
  | .var y => if y = x then s else .var y
  | .zero => .zero
  | .succ t => .succ (substTerm x s t)
  | .add t1 t2 => .add (substTerm x s t1) (substTerm x s t2)
  | .mul t1 t2 => .mul (substTerm x s t1) (substTerm x s t2)

/-- First-order formulas over `(0, S, +, *, =, <)` plus indexed unary predicates `pred k t`. -/
inductive Form : Type
  | eq (t1 t2 : Term)
  | lt (t1 t2 : Term)
  | pred (k : Nat) (t : Term)
  | bot
  | and (φ ψ : Form)
  | or (φ ψ : Form)
  | imp (φ ψ : Form)
  | all (x : Nat) (φ : Form)
  | ex (x : Nat) (φ : Form)

/-- Intuitionistic negation `¬ φ := φ → ⊥`. -/
def neg (φ : Form) : Form :=
  .imp φ .bot

/-- Intuitionistic biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iffForm (φ ψ : Form) : Form :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Check whether variable `y` occurs free in formula `φ`. -/
def freeIn (y : Nat) : Form → Bool
  | .eq t1 t2 => varInTerm y t1 || varInTerm y t2
  | .lt t1 t2 => varInTerm y t1 || varInTerm y t2
  | .pred _ t => varInTerm y t
  | .bot => false
  | .and φ ψ => freeIn y φ || freeIn y ψ
  | .or φ ψ => freeIn y φ || freeIn y ψ
  | .imp φ ψ => freeIn y φ || freeIn y ψ
  | .all x φ => if x = y then false else freeIn y φ
  | .ex x φ => if x = y then false else freeIn y φ

/-- Check whether term `s` is free for variable `x` in formula `φ` (no variable capture). -/
def freeFor (x : Nat) (s : Term) : Form → Bool
  | .eq _ _ => true
  | .lt _ _ => true
  | .pred _ _ => true
  | .bot => true
  | .and φ ψ => freeFor x s φ && freeFor x s ψ
  | .or φ ψ => freeFor x s φ && freeFor x s ψ
  | .imp φ ψ => freeFor x s φ && freeFor x s ψ
  | .all y φ => if y = x then true else (!varInTerm y s || !freeIn x φ) && freeFor x s φ
  | .ex y φ => if y = x then true else (!varInTerm y s || !freeIn x φ) && freeFor x s φ

/-- Capture-avoiding substitution of term `s` for free occurrences of `x` in `φ`. -/
def substForm (x : Nat) (s : Term) : Form → Form
  | .eq t1 t2 => .eq (substTerm x s t1) (substTerm x s t2)
  | .lt t1 t2 => .lt (substTerm x s t1) (substTerm x s t2)
  | .pred k t => .pred k (substTerm x s t)
  | .bot => .bot
  | .and φ ψ => .and (substForm x s φ) (substForm x s ψ)
  | .or φ ψ => .or (substForm x s φ) (substForm x s ψ)
  | .imp φ ψ => .imp (substForm x s φ) (substForm x s ψ)
  | .all y φ => if y = x then .all y φ else .all y (substForm x s φ)
  | .ex y φ => if y = x then .ex y φ else .ex y (substForm x s φ)

/-- Gödel–Gentzen negative translation `φ^N`. -/
def negTrans : Form → Form
  | .eq t1 t2 => neg (neg (.eq t1 t2))
  | .lt t1 t2 => neg (neg (.lt t1 t2))
  | .pred k t => neg (neg (.pred k t))
  | .bot => .bot
  | .and φ ψ => .and (negTrans φ) (negTrans ψ)
  | .or φ ψ => neg (.and (neg (negTrans φ)) (neg (negTrans ψ)))
  | .imp φ ψ => .imp (negTrans φ) (negTrans ψ)
  | .all x φ => .all x (negTrans φ)
  | .ex x φ => neg (.all x (neg (negTrans φ)))

/-- First-order intuitionistic Hilbert proof system `Γ ⊢_i φ`. -/
inductive IntProv (Γ : Form → Prop) : Form → Prop
  | ax {φ : Form} : Γ φ → IntProv Γ φ
  | k (φ ψ : Form) : IntProv Γ (.imp φ (.imp ψ φ))
  | s (φ ψ χ : Form) :
      IntProv Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | andIntro (φ ψ : Form) : IntProv Γ (.imp φ (.imp ψ (.and φ ψ)))
  | andLeft (φ ψ : Form) : IntProv Γ (.imp (.and φ ψ) φ)
  | andRight (φ ψ : Form) : IntProv Γ (.imp (.and φ ψ) ψ)
  | orLeft (φ ψ : Form) : IntProv Γ (.imp φ (.or φ ψ))
  | orRight (φ ψ : Form) : IntProv Γ (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ : Form) :
      IntProv Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | exFalso (φ : Form) : IntProv Γ (.imp .bot φ)
  | allInst (x : Nat) (t : Term) (φ : Form) :
      freeFor x t φ = true → IntProv Γ (.imp (.all x φ) (substForm x t φ))
  | allGen {x : Nat} {ψ φ : Form} :
      freeIn x ψ = false → IntProv Γ (.imp ψ φ) → IntProv Γ (.imp ψ (.all x φ))
  | exIntro (x : Nat) (t : Term) (φ : Form) :
      freeFor x t φ = true → IntProv Γ (.imp (substForm x t φ) (.ex x φ))
  | exElim {x : Nat} {φ ψ : Form} :
      freeIn x ψ = false → IntProv Γ (.imp φ ψ) → IntProv Γ (.imp (.ex x φ) ψ)
  | mp {φ ψ : Form} : IntProv Γ (.imp φ ψ) → IntProv Γ φ → IntProv Γ ψ

/-- First-order classical Hilbert proof system `Γ ⊢_c φ` (`IntProv` plus double negation elimination). -/
inductive ClassProv (Γ : Form → Prop) : Form → Prop
  | ax {φ : Form} : Γ φ → ClassProv Γ φ
  | k (φ ψ : Form) : ClassProv Γ (.imp φ (.imp ψ φ))
  | s (φ ψ χ : Form) :
      ClassProv Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | andIntro (φ ψ : Form) : ClassProv Γ (.imp φ (.imp ψ (.and φ ψ)))
  | andLeft (φ ψ : Form) : ClassProv Γ (.imp (.and φ ψ) φ)
  | andRight (φ ψ : Form) : ClassProv Γ (.imp (.and φ ψ) ψ)
  | orLeft (φ ψ : Form) : ClassProv Γ (.imp φ (.or φ ψ))
  | orRight (φ ψ : Form) : ClassProv Γ (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ : Form) :
      ClassProv Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | exFalso (φ : Form) : ClassProv Γ (.imp .bot φ)
  | dne (φ : Form) : ClassProv Γ (.imp (neg (neg φ)) φ)
  | allInst (x : Nat) (t : Term) (φ : Form) :
      freeFor x t φ = true → ClassProv Γ (.imp (.all x φ) (substForm x t φ))
  | allGen {x : Nat} {ψ φ : Form} :
      freeIn x ψ = false → ClassProv Γ (.imp ψ φ) → ClassProv Γ (.imp ψ (.all x φ))
  | exIntro (x : Nat) (t : Term) (φ : Form) :
      freeFor x t φ = true → ClassProv Γ (.imp (substForm x t φ) (.ex x φ))
  | exElim {x : Nat} {φ ψ : Form} :
      freeIn x ψ = false → ClassProv Γ (.imp φ ψ) → ClassProv Γ (.imp (.ex x φ) ψ)
  | mp {φ ψ : Form} : ClassProv Γ (.imp φ ψ) → ClassProv Γ φ → ClassProv Γ ψ

/-- Constant-domain Kripke model for first-order intuitionistic logic. -/
structure KripkeModel where
  W : Type
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  D : Type
  zeroVal : D
  succVal : D → D
  addVal : D → D → D
  mulVal : D → D → D
  eqRel : W → D → D → Prop
  ltRel : W → D → D → Prop
  predRel : W → Nat → D → Prop
  eq_mono : ∀ {u v a b}, le u v → eqRel u a b → eqRel v a b
  lt_mono : ∀ {u v a b}, le u v → ltRel u a b → ltRel v a b
  pred_mono : ∀ {u v k a}, le u v → predRel u k a → predRel v k a

/-- Evaluate a term in a Kripke model under variable assignment `env`. -/
def evalKripkeTerm (M : KripkeModel) (env : Nat → M.D) : Term → M.D
  | .var x => env x
  | .zero => M.zeroVal
  | .succ t => M.succVal (evalKripkeTerm M env t)
  | .add t1 t2 => M.addVal (evalKripkeTerm M env t1) (evalKripkeTerm M env t2)
  | .mul t1 t2 => M.mulVal (evalKripkeTerm M env t1) (evalKripkeTerm M env t2)

/-- Update a variable assignment at `x`. -/
def envSet {α : Type} (x : Nat) (v : α) (env : Nat → α) : Nat → α :=
  fun y => if y = x then v else env y

/-- Kripke forcing relation `M, w ⊩_env φ`. -/
def Forces (M : KripkeModel) : M.W → (Nat → M.D) → Form → Prop
  | w, env, .eq t1 t2 => M.eqRel w (evalKripkeTerm M env t1) (evalKripkeTerm M env t2)
  | w, env, .lt t1 t2 => M.ltRel w (evalKripkeTerm M env t1) (evalKripkeTerm M env t2)
  | w, env, .pred k t => M.predRel w k (evalKripkeTerm M env t)
  | _, _, .bot => False
  | w, env, .and φ ψ => Forces M w env φ ∧ Forces M w env ψ
  | w, env, .or φ ψ => Forces M w env φ ∨ Forces M w env ψ
  | w, env, .imp φ ψ => ∀ v, M.le w v → Forces M v env φ → Forces M v env ψ
  | w, env, .all x φ => ∀ v, M.le w v → ∀ a : M.D, Forces M v (envSet x a env) φ
  | w, env, .ex x φ => ∃ a : M.D, Forces M w (envSet x a env) φ

/-- Bounded-quantifier (`Δ₀`) fragment of arithmetic formulas. -/
inductive IsDelta0 : Form → Prop
  | eq (t1 t2 : Term) : IsDelta0 (.eq t1 t2)
  | lt (t1 t2 : Term) : IsDelta0 (.lt t1 t2)
  | bot : IsDelta0 .bot
  | and {φ ψ : Form} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.and φ ψ)
  | or {φ ψ : Form} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.or φ ψ)
  | imp {φ ψ : Form} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.imp φ ψ)
  | bAll {x : Nat} {t : Term} {φ : Form} :
      varInTerm x t = false → IsDelta0 φ → IsDelta0 (.all x (.imp (.lt (.var x) t) φ))
  | bEx {x : Nat} {t : Term} {φ : Form} :
      varInTerm x t = false → IsDelta0 φ → IsDelta0 (.ex x (.and (.lt (.var x) t) φ))

/-- First-order mathematical induction axiom for `φ` along variable `x`. -/
def indAxiom (x : Nat) (φ : Form) : Form :=
  .imp (.and (substForm x .zero φ) (.all x (.imp φ (substForm x (.succ (.var x)) φ))))
    (.all x φ)

/-- Concrete cumulative hierarchy `A_n = { P_k(0) ∨ ¬P_k(0) | k < n }` for Kripke separation. -/
def lemHierarchy (n : Nat) (φ : Form) : Prop :=
  ∃ k : Nat, k < n ∧ φ = .or (.pred k .zero) (neg (.pred k .zero))

/-- Union `A_∞ = ⋃_n A_n = { P_k(0) ∨ ¬P_k(0) | k ∈ ℕ }`. -/
def lemUnion (φ : Form) : Prop :=
  ∃ k : Nat, φ = .or (.pred k .zero) (neg (.pred k .zero))

/-- Main theorem for `mo-265087`:
1. Embedding `IntProv → ClassProv`, Kripke soundness of `IntProv`, and unconditional
   reverse collapse (intuitionistic collapse implies classical collapse at the same level).
2. Full first-order Gödel–Gentzen negative translation theorem:
   `ClassProv Γ φ ↔ IntProv (negTrans '' Γ) (negTrans φ)`.
3. Bounded-arithmetic `Δ₀`-LEM bridge: if an intuitionistic theory `T` proves `Δ₀`-LEM,
   then every `Δ₀` formula and every `Δ₀`-induction axiom is intuitionistically equivalent
   to its negative translation over `T`; consequently, for any monotone hierarchy `A`
   whose union is intuitionistically equivalent to its negative translation over some
   level `A k`, classical collapse is equivalent to intuitionistic collapse.
4. Sharp Kripke-model separation: without `Δ₀`-LEM / negative-translation stability,
   `lemHierarchy` collapses classically at level `0` yet fails to collapse
   intuitionistically at every level `j : ℕ`. -/
theorem main :
    -- Part 1: Embedding, Kripke soundness, and unconditional reverse collapse
    ((∀ Γ φ, IntProv Γ φ → ClassProv Γ φ) ∧
     (∀ (M : KripkeModel) (Γ : Form → Prop) (φ : Form),
        IntProv Γ φ →
        (∀ γ, Γ γ → ∀ w env, Forces M w env γ) →
        ∀ w env, Forces M w env φ) ∧
     (∀ (A : Nat → Form → Prop),
        (∃ j : Nat, ∀ ψ, (∃ n, A n ψ) → IntProv (A j) ψ) →
        (∃ i : Nat, ∀ ψ, (∃ n, A n ψ) → ClassProv (A i) ψ))) ∧
    -- Part 2: Full first-order Gödel–Gentzen negative translation theorem
    ((∀ Γ φ, IntProv Γ (.imp (neg (neg (negTrans φ))) (negTrans φ))) ∧
     (∀ Γ φ, ClassProv Γ (iffForm (negTrans φ) φ)) ∧
     (∀ Γ φ, ClassProv Γ φ ↔
        IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) (negTrans φ))) ∧
    -- Part 3: Δ₀-LEM negative-translation stability and conditional collapse equivalence
    ((∀ (T : Form → Prop),
        (∀ θ, IsDelta0 θ → IntProv T (.or θ (neg θ))) →
        (∀ θ, IsDelta0 θ → IntProv T (iffForm (negTrans θ) θ)) ∧
        (∀ x θ, IsDelta0 θ →
          freeFor x .zero θ = true →
          freeFor x (.succ (.var x)) θ = true →
          IntProv T (iffForm (negTrans (indAxiom x θ)) (indAxiom x θ)))) ∧
     (∀ (A : Nat → Form → Prop),
        (∀ m n, m ≤ n → ∀ ψ, A m ψ → A n ψ) →
        (∃ k : Nat, ∀ ψ, (∃ n, A n ψ) → IntProv (A k) (iffForm (negTrans ψ) ψ)) →
        ((∃ i : Nat, ∀ ψ, (∃ n, A n ψ) → ClassProv (A i) ψ) ↔
         (∃ j : Nat, ∀ ψ, (∃ n, A n ψ) → IntProv (A j) ψ)))) ∧
    -- Part 4: Kripke separation without Δ₀-LEM stability
    ((∀ ψ, lemUnion ψ → ClassProv (lemHierarchy 0) ψ) ∧
     (∀ j : Nat, ¬ (∀ ψ, lemUnion ψ → IntProv (lemHierarchy j) ψ)) ∧
     ¬ ((∃ i : Nat, ∀ ψ, lemUnion ψ → ClassProv (lemHierarchy i) ψ) ↔
        (∃ j : Nat, ∀ ψ, lemUnion ψ → IntProv (lemHierarchy j) ψ))) := by
  sorry

end OMA.S_mo_265087
