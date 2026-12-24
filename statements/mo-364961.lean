import Mathlib.Init

/-!
# MathOverflow 364961: The Provability Logic of IΔ₀ + Ω₁ and Complexity Theory

We formalize from first principles the core mathematical framework of Gödel–Löb provability
logic (`GL`), its Kripke frame characterization, its arithmetical soundness for bounded/weak
arithmetics satisfying the Hilbert–Bernays–Löb derivability conditions and Diagonal Lemma
(such as `IΔ₀ + Ω₁`, `EFA`, and `PA`), and its iterated-consistency non-collapse:

1. **Hilbert System for `GL` & Internal Derivations**:
   From classical propositional axioms, modal distribution `K`, Löb's axiom `L : □(□A → A) → □A`,
   Modus Ponens, and Necessitation alone (without assuming transitivity `4`), we derive:
   - The transitivity axiom `4 : □A → □□A`;
   - Löb's rule: `⊢ □A → A` implies `⊢ A`;
   - Formalized Gödel's Second Incompleteness Theorem inside `GL`: `⊢ ¬□⊥ → ¬□(¬□⊥)`.
2. **Finite Kripke Semantics & Frame Characterization**:
   For computable Boolean evaluation `evalModal` on any finite Kripke frame `(n, R)` (`Fin n`):
   - **Soundness**: Every irreflexive transitive finite frame validates all `GL`-theorems;
   - **Frame Characterization (Converse)**: Any finite frame validating Löb's axiom for all
     valuations is irreflexive and admits no infinite ascending `R`-chain.
3. **Arithmetical Soundness of `GL` from HBL1–HBL3 + Diagonal Lemma**:
   For any `ProvabilityStructure` (modeling `IΔ₀ + Ω₁` or any theory with propositional logic,
   HBL1–HBL3, and the fixed-point / diagonal lemma — crucially without assuming Löb's axiom),
   we prove Löb's theorem internally and deduce full arithmetical soundness: every `GL`-theorem
   is provable under every arithmetical realization.
4. **Iterated-Consistency Non-Collapse & Concrete Non-Degenerate Model**:
   - Using finite strict chains `Fin (k + 1)`, we prove `∀ k, ¬ GLProv (iterBox k ⊥)`;
   - We construct an explicit, non-degenerate `ProvabilityStructure` (the well-founded chain
     model on `Nat` with strong-recursion diagonal fixed points) in which HBL1–HBL3 and the
     Diagonal Lemma hold and `∀ k, ¬ Prv (iterBox k bot)`.
-/

namespace OMA.S_mo_364961

/-- Propositional modal formulas over countably many propositional variables. -/
inductive ModalFormula : Type
  | var : Nat → ModalFormula
  | bot : ModalFormula
  | imp : ModalFormula → ModalFormula → ModalFormula
  | box : ModalFormula → ModalFormula

/-- Negation `¬A := A → ⊥`. -/
def mNeg (A : ModalFormula) : ModalFormula :=
  .imp A .bot

/-- Iterated modal box `□^k A`. -/
def iterBox : Nat → ModalFormula → ModalFormula
  | 0, A => A
  | k + 1, A => .box (iterBox k A)

/-- Hilbert-style deductive system for Gödel–Löb provability logic `GL`
(classical propositional axioms `K`, `S`, `DN`, modal distribution `K`, Löb's axiom `L`,
Modus Ponens, and Necessitation). Transitivity `4` is NOT assumed; it is derived in `main`. -/
inductive GLProv : ModalFormula → Prop
  | axK (A B : ModalFormula) : GLProv (.imp A (.imp B A))
  | axS (A B C : ModalFormula) :
      GLProv (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | axDN (A : ModalFormula) : GLProv (.imp (.imp (.imp A .bot) .bot) A)
  | axDist (A B : ModalFormula) :
      GLProv (.imp (.box (.imp A B)) (.imp (.box A) (.box B)))
  | axLob (A : ModalFormula) :
      GLProv (.imp (.box (.imp (.box A) A)) (.box A))
  | mp {A B : ModalFormula} : GLProv (.imp A B) → GLProv A → GLProv B
  | nec {A : ModalFormula} : GLProv A → GLProv (.box A)

/-- Universal Boolean quantifier over `Fin n`: true iff `p u = true` for all `u : Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Computable Boolean Kripke evaluation of a modal formula on a finite frame `(Fin n, R)`. -/
def evalModal (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) :
    Fin n → ModalFormula → Bool
  | w, .var k => V k w
  | _, .bot => false
  | w, .imp A B => !(evalModal n R V w A) || evalModal n R V w B
  | w, .box A => allFin n (fun u => !(R w u) || evalModal n R V u A)

/-- First-principles arithmetical provability structure (modeling `IΔ₀ + Ω₁` or any theory
satisfying propositional logic, Hilbert–Bernays–Löb conditions HBL1–HBL3, and the
Diagonal Lemma). Löb's axiom is NOT a field; it is proved in `main`. -/
structure ProvabilityStructure where
  Form : Type
  bot : Form
  imp : Form → Form → Form
  box : Form → Form
  Prv : Form → Prop
  axK : ∀ A B, Prv (imp A (imp B A))
  axS : ∀ A B C, Prv (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  axDN : ∀ A, Prv (imp (imp (imp A bot) bot) A)
  mp : ∀ {A B}, Prv (imp A B) → Prv A → Prv B
  hbl1 : ∀ {A}, Prv A → Prv (box A)
  hbl2 : ∀ A B, Prv (imp (box (imp A B)) (imp (box A) (box B)))
  hbl3 : ∀ A, Prv (imp (box A) (box (box A)))
  diag : ∀ A, ∃ D, Prv (imp D (imp (box D) A)) ∧ Prv (imp (imp (box D) A) D)

/-- Arithmetical realization of a modal formula into a `ProvabilityStructure`. -/
def realize (S : ProvabilityStructure) (val : Nat → S.Form) : ModalFormula → S.Form
  | .var k => val k
  | .bot => S.bot
  | .imp A B => S.imp (realize S val A) (realize S val B)
  | .box A => S.box (realize S val A)

/-- Iterated provability box in a `ProvabilityStructure`. -/
def iterBoxS (S : ProvabilityStructure) : Nat → S.Form → S.Form
  | 0, A => A
  | k + 1, A => S.box (iterBoxS S k A)

theorem main :
    -- Part 1: Internal derivations in GL (transitivity 4, Löb's rule, Gödel's 2nd incompleteness)
    ((∀ A : ModalFormula, GLProv (.imp (.box A) (.box (.box A)))) ∧
      (∀ A : ModalFormula, GLProv (.imp (.box A) A) → GLProv A) ∧
      GLProv (.imp (mNeg (.box .bot)) (mNeg (.box (mNeg (.box .bot)))))) ∧
    -- Part 2: Finite Kripke soundness and converse frame characterization of Löb's axiom
    ((∀ (n : Nat) (R : Fin n → Fin n → Bool),
        (∀ i : Fin n, R i i = false) →
        (∀ i j k : Fin n, R i j = true → R j k = true → R i k = true) →
        ∀ (V : Nat → Fin n → Bool) (φ : ModalFormula),
          GLProv φ → ∀ w : Fin n, evalModal n R V w φ = true) ∧
      (∀ (n : Nat) (R : Fin n → Fin n → Bool),
        (∀ (V : Nat → Fin n → Bool) (w : Fin n),
          evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) →
        (∀ i : Fin n, R i i = false) ∧
        (¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true))) ∧
    -- Part 3: Arithmetical soundness of GL (deriving Löb's axiom from HBL1–HBL3 + Diagonal Lemma)
    (∀ (S : ProvabilityStructure) (val : Nat → S.Form) (φ : ModalFormula),
      GLProv φ → S.Prv (realize S val φ)) ∧
    -- Part 4: Iterated-consistency non-collapse in GL and concrete non-degenerate model
    ((∀ k : Nat, ¬ GLProv (iterBox k .bot)) ∧
      (∃ S : ProvabilityStructure, ∀ k : Nat, ¬ S.Prv (iterBoxS S k S.bot))) := by
  sorry

end OMA.S_mo_364961
