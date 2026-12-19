import Mathlib.Init

/-!
# Formalization of MathOverflow 406294: Correspondence Between Principles of Omniscience and Computability Classes

MathOverflow 406294 asks whether there is a systematic correspondence between limited
principles of omniscience in constructive mathematics (such as `LPO`, `WLPO`, `LLPO`)
and classical computability classes defined relative to higher-type functionals (such as
Hinman's type-2 functional `E : {0,1}^N -> {0,1}`).

We formalize this correspondence from first principles (`import Mathlib.Init`) in four parts:
1. **Omniscience Principles & Type-2 Realizers**: `LPO`, `WLPO`, `LLPO` and their type-2
   functionals (`IsEFunctional`, `IsWLPOFunctional`, `IsLLPOFunctional`), their implication
   hierarchy, and the continuity barrier showing neither `E` nor `LLPO` is realized by any
   continuous type-2 functional (`ContTree`).
2. **Weihrauch Reducibility & Strict Separation**: `WeihrauchLe` on type-2 problems
   (`Type2Prob`) is a preorder, and `LLPO <_W LPO` (`WeihrauchLe llpoProb lpoProb` and
   `¬ WeihrauchLe lpoProb llpoProb`).
3. **Relative Computability Class via Kleene S8 Oracle Trees (`OracleTree`)**: Relative to
   any functional `E` satisfying `IsEFunctional E`, the oracle-tree computability class
   uniformly decides the entire arithmetical hierarchy `ArithPred k` (`Sigma^0_k` for all `k`).
4. **Uniform Oracle Realization**: Every continuous functional embeds into `OracleTree`,
   and both `lpoProb` and `llpoProb` are uniformly realized by `OracleTree` relative to `E`.
-/

namespace OMA.S_mo_406294

/-- Infinite binary sequences `{0, 1}^N`, with `false` representing `0` and `true` representing `1`. -/
abbrev BinSeq := Nat → Bool

/-- The Limited Principle of Omniscience (`LPO`): every binary sequence either attains `0`
(`false`) at some index or is identically `1` (`true`). -/
def LPO : Prop :=
  ∀ f : BinSeq, (∃ n : Nat, f n = false) ∨ (∀ n : Nat, f n = true)

/-- The Weak Limited Principle of Omniscience (`WLPO`). -/
def WLPO : Prop :=
  ∀ f : BinSeq, (∀ n : Nat, f n = true) ∨ ¬ (∀ n : Nat, f n = true)

/-- Predicate stating that a binary sequence attains `0` (`false`) at most once. -/
def AtMostOneFalse (f : BinSeq) : Prop :=
  ∀ i j : Nat, f i = false → f j = false → i = j

/-- The Lesser Limited Principle of Omniscience (`LLPO`). -/
def LLPO : Prop :=
  ∀ f : BinSeq, AtMostOneFalse f →
    (∀ k : Nat, f (2 * k) = true) ∨ (∀ k : Nat, f (2 * k + 1) = true)

/-- Hinman's type-2 functional `E : {0, 1}^N -> {0, 1}` realizing `LPO`:
`E f = false` iff `∃ n, f n = false`, and `E f = true` iff `∀ n, f n = true`. -/
def IsEFunctional (E : BinSeq → Bool) : Prop :=
  ∀ f : BinSeq, (E f = false ↔ ∃ n : Nat, f n = false) ∧ (E f = true ↔ ∀ n : Nat, f n = true)

/-- A type-2 functional realizing `WLPO`. -/
def IsWLPOFunctional (W : BinSeq → Bool) : Prop :=
  ∀ f : BinSeq, (W f = true ↔ ∀ n : Nat, f n = true) ∧ (W f = false ↔ ¬ (∀ n : Nat, f n = true))

/-- A type-2 functional realizing the multivalued principle `LLPO` on sequences with at most one `0`. -/
def IsLLPOFunctional (L : BinSeq → Bool) : Prop :=
  ∀ f : BinSeq, AtMostOneFalse f →
    (L f = false → ∀ k : Nat, f (2 * k) = true) ∧
    (L f = true → ∀ k : Nat, f (2 * k + 1) = true)

/-- Continuous type-2 functionals represented as well-founded query (dialogue) trees. -/
inductive ContTree (Out : Type) where
  | ret : Out → ContTree Out
  | query : Nat → (Bool → ContTree Out) → ContTree Out

/-- Evaluation of a continuous dialogue tree on a binary sequence. -/
def evalCont {Out : Type} : ContTree Out → BinSeq → Out
  | .ret y, _ => y
  | .query n k, f => evalCont (k (f n)) f

/-- A type-2 (multivalued) computational problem with domain in `BinSeq` and outputs in `Bool`. -/
structure Type2Prob where
  dom : BinSeq → Prop
  spec : BinSeq → Bool → Prop

/-- The type-2 problem corresponding to `LPO` (and Hinman's functional `E`). -/
def lpoProb : Type2Prob where
  dom := fun _ => True
  spec := fun f b => (b = false ↔ ∃ n : Nat, f n = false) ∧ (b = true ↔ ∀ n : Nat, f n = true)

/-- The type-2 multivalued problem corresponding to `LLPO`. -/
def llpoProb : Type2Prob where
  dom := AtMostOneFalse
  spec := fun f b =>
    (b = false → ∀ k : Nat, f (2 * k) = true) ∧
    (b = true → ∀ k : Nat, f (2 * k + 1) = true)

/-- Continuous Weihrauch reducibility `P <=_W Q` between type-2 problems. -/
def WeihrauchLe (P Q : Type2Prob) : Prop :=
  ∃ (H : Nat → ContTree Bool) (K : Bool → ContTree Bool),
    ∀ f : BinSeq, P.dom f →
      Q.dom (fun m => evalCont (H m) f) ∧
      ∀ b : Bool, Q.spec (fun m => evalCont (H m) f) b → P.spec f (evalCont (K b) f)

/-- Type-2 computability relative to an oracle functional `Φ : BinSeq → Bool`,
captured inductively via Kleene's S8 oracle-application dialogue trees. -/
inductive OracleTree where
  | ret : Bool → OracleTree
  | askInput : Nat → (Bool → OracleTree) → OracleTree
  | askOracle : (Nat → OracleTree) → (Bool → OracleTree) → OracleTree

/-- Evaluation of an oracle tree relative to a type-2 functional `Φ : BinSeq → Bool`. -/
def evalOracle (Φ : BinSeq → Bool) : OracleTree → BinSeq → Bool
  | .ret y, _ => y
  | .askInput n k, f => evalOracle Φ (k (f n)) f
  | .askOracle seq k, f => evalOracle Φ (k (Φ (fun m => evalOracle Φ (seq m) f))) f

/-- The arithmetical hierarchy `Sigma^0_k` of predicates on `BinSeq`,
built from clopen (`ContTree`) base predicates by iterated existential-negation steps. -/
inductive ArithPred : Nat → Type where
  | clopen : ContTree Bool → ArithPred 0
  | existsNeg : {k : Nat} → (Nat → ArithPred k) → ArithPred (k + 1)

/-- Semantics of an arithmetical predicate `ArithPred k` on a binary sequence `f`. -/
def evalArith : {k : Nat} → ArithPred k → BinSeq → Prop
  | 0, .clopen t, f => evalCont t f = false
  | _ + 1, .existsNeg g, f => ∃ n : Nat, ¬ evalArith (g n) f

/-- Main theorem establishing the correspondence between principles of omniscience
and type-2 computability classes:
1. Implication and realizer hierarchy (`IsEFunctional → LPO`, `LPO → WLPO ∧ LLPO`,
   `IsEFunctional E → IsWLPOFunctional E ∧ ∃ L, IsLLPOFunctional L`) plus the continuity
   impossibility barrier (neither `E` nor `LLPO` is realized by a continuous `ContTree`).
2. `WeihrauchLe` is a preorder on `Type2Prob` with strict separation `LLPO <_W LPO`.
3. Every arithmetical predicate `P : ArithPred k` is uniformly decided by an `OracleTree`
   relative to any `E` satisfying `IsEFunctional E`.
4. Every continuous `ContTree` embeds into `OracleTree`, and both `LPO` (`E`) and `LLPO`
   are uniformly realized by `OracleTree` relative to any `E` with `IsEFunctional E`. -/
theorem main :
    ((∀ E, IsEFunctional E → LPO) ∧
     (LPO → WLPO ∧ LLPO) ∧
     (∀ E, IsEFunctional E → IsWLPOFunctional E ∧ ∃ L, IsLLPOFunctional L) ∧
     (¬ ∃ t : ContTree Bool, IsEFunctional (evalCont t)) ∧
     (¬ ∃ t : ContTree Bool, IsLLPOFunctional (evalCont t))) ∧
    ((∀ P : Type2Prob, WeihrauchLe P P) ∧
     (∀ P Q R : Type2Prob, WeihrauchLe P Q → WeihrauchLe Q R → WeihrauchLe P R) ∧
     WeihrauchLe llpoProb lpoProb ∧
     ¬ WeihrauchLe lpoProb llpoProb) ∧
    (∀ (k : Nat) (P : ArithPred k),
      ∃ t : OracleTree,
        ∀ E : BinSeq → Bool, IsEFunctional E →
          ∀ f : BinSeq, evalOracle E t f = false ↔ evalArith P f) ∧
    ((∀ c : ContTree Bool,
        ∃ t : OracleTree, ∀ Φ f, evalOracle Φ t f = evalCont c f) ∧
     (∃ tLPO tLLPO : OracleTree,
        ∀ E : BinSeq → Bool, IsEFunctional E →
          IsEFunctional (evalOracle E tLPO) ∧ IsLLPOFunctional (evalOracle E tLLPO))) := by
  sorry

end OMA.S_mo_406294
