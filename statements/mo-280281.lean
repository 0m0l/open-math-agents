/-
Formalization of MathOverflow 280281:
"Provability in S^1_2"

We formalize Buss's bounded arithmetic S^1_2 (and full S_2 = union_i S^i_2)
from first principles over the language L_{S^1_2} = {0, S, +, *, half, |.|, #, =, <=}
and prove four core results:
1. Soundness of the first-order Hilbert proof system for L_{S^1_2}.
2. Parikh's polynomial-length bound: every L_{S^1_2}-term has bit-length bounded
   by a polynomial in the bit-lengths of its variables.
3. Parikh's Bounding Theorem for S^1_2 / S_2 (and even S_2 + Th_{Pi_1}(N)):
   if S_2 proves `forall x, exists y, phi(x, y)` for a bounded formula `phi`,
   then there exist standard `d, N` such that for all `x >= N`, there is a
   witness `y` with `|y| <= (1 + |x|)^d` satisfying `phi(x, y)` in N.
4. Unconditional unprovability of totality of exponentiation: the true sentence
   `forall x, exists y, |y| = x + 1` holds in N yet is unprovable in S^1_2
   (and in full S_2 + Th_{Pi_1}(N)).
-/

import Mathlib.Logic.Basic

namespace OMA.S_mo_280281

/-- Binary bit-length `|n| = ceil(log_2(n + 1))` on `Nat`. -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (Nat.lt_succ_self 1)
    bitLen ((n + 1) / 2) + 1

/-- Buss's smash function `x # y = 2^(|x| * |y|)`. -/
def natSmash (x y : Nat) : Nat := 2 ^ (bitLen x * bitLen y)

/-- Terms in the language `L_{S^1_2}` of Buss's bounded arithmetic. -/
inductive Term : Type where
  | var : Nat → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | half : Term → Term
  | len : Term → Term
  | smash : Term → Term → Term
  deriving DecidableEq

/-- First-order formulas in `L_{S^1_2}`, with explicit bounded universal
    quantifier `ball v t phi` representing `forall v <= t, phi`. -/
inductive Formula : Type where
  | bot : Formula
  | eq : Term → Term → Formula
  | le : Term → Term → Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ball : Nat → Term → Formula → Formula
  deriving DecidableEq

/-- Logical negation `~phi := phi -> bot`. -/
def Formula.neg (φ : Formula) : Formula := Formula.imp φ Formula.bot

/-- Existential quantifier `exists v, phi := ~(forall v, ~phi)`. -/
def Formula.ex (v : Nat) (φ : Formula) : Formula :=
  Formula.neg (Formula.all v (Formula.neg φ))

/-- Whether variable `v` occurs in term `t`. -/
def termOccurs (v : Nat) : Term → Bool
  | Term.var w => decide (w = v)
  | Term.zero => false
  | Term.succ t => termOccurs v t
  | Term.add t₁ t₂ => termOccurs v t₁ || termOccurs v t₂
  | Term.mul t₁ t₂ => termOccurs v t₁ || termOccurs v t₂
  | Term.half t => termOccurs v t
  | Term.len t => termOccurs v t
  | Term.smash t₁ t₂ => termOccurs v t₁ || termOccurs v t₂

/-- Whether variable `v` occurs free in formula `φ`. -/
def freeIn (v : Nat) : Formula → Bool
  | Formula.bot => false
  | Formula.eq t₁ t₂ => termOccurs v t₁ || termOccurs v t₂
  | Formula.le t₁ t₂ => termOccurs v t₁ || termOccurs v t₂
  | Formula.imp φ ψ => freeIn v φ || freeIn v ψ
  | Formula.all w φ => if w = v then false else freeIn v φ
  | Formula.ball w t φ => termOccurs v t || (if w = v then false else freeIn v φ)

/-- Substitute term `s` for variable `v` in term `t`. -/
def substTerm (v : Nat) (s : Term) : Term → Term
  | Term.var w => if w = v then s else Term.var w
  | Term.zero => Term.zero
  | Term.succ t => Term.succ (substTerm v s t)
  | Term.add t₁ t₂ => Term.add (substTerm v s t₁) (substTerm v s t₂)
  | Term.mul t₁ t₂ => Term.mul (substTerm v s t₁) (substTerm v s t₂)
  | Term.half t => Term.half (substTerm v s t)
  | Term.len t => Term.len (substTerm v s t)
  | Term.smash t₁ t₂ => Term.smash (substTerm v s t₁) (substTerm v s t₂)

/-- Substitute term `s` for free occurrences of variable `v` in formula `φ`. -/
def substFormula (v : Nat) (s : Term) : Formula → Formula
  | Formula.bot => Formula.bot
  | Formula.eq t₁ t₂ => Formula.eq (substTerm v s t₁) (substTerm v s t₂)
  | Formula.le t₁ t₂ => Formula.le (substTerm v s t₁) (substTerm v s t₂)
  | Formula.imp φ ψ => Formula.imp (substFormula v s φ) (substFormula v s ψ)
  | Formula.all w φ => if w = v then Formula.all w φ else Formula.all w (substFormula v s φ)
  | Formula.ball w t φ =>
    if w = v then Formula.ball w (substTerm v s t) φ
    else Formula.ball w (substTerm v s t) (substFormula v s φ)

/-- `freeFor v s φ` holds when substituting `s` for `v` in `φ` causes no
    variable capture. -/
def freeFor (v : Nat) (s : Term) : Formula → Bool
  | Formula.bot => true
  | Formula.eq _ _ => true
  | Formula.le _ _ => true
  | Formula.imp φ ψ => freeFor v s φ && freeFor v s ψ
  | Formula.all w φ =>
    if w = v then true
    else (!freeIn v φ) || ((!termOccurs w s) && freeFor v s φ)
  | Formula.ball w _ φ =>
    if w = v then true
    else (!freeIn v φ) || ((!termOccurs w s) && freeFor v s φ)

/-- A bounded formula in `L_{S^1_2}`: all quantifiers are bounded `ball w t φ`
    with `w` not occurring in the bounding term `t`. -/
def IsBounded : Formula → Prop
  | Formula.bot => True
  | Formula.eq _ _ => True
  | Formula.le _ _ => True
  | Formula.imp φ ψ => IsBounded φ ∧ IsBounded ψ
  | Formula.all _ _ => False
  | Formula.ball w t φ => termOccurs w t = false ∧ IsBounded φ

/-- A first-order structure for the language `L_{S^1_2}`. -/
structure Struct where
  Dom : Type
  zero : Dom
  succ : Dom → Dom
  add : Dom → Dom → Dom
  mul : Dom → Dom → Dom
  half : Dom → Dom
  len : Dom → Dom
  smash : Dom → Dom → Dom
  le : Dom → Dom → Prop

/-- The standard model `N` of `L_{S^1_2}`. -/
def stdStruct : Struct where
  Dom := Nat
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  half := fun n => n / 2
  len := bitLen
  smash := natSmash
  le := Nat.le

/-- Update a variable assignment `ρ` at variable `v` with value `a`. -/
def updateEnv {α : Type} (ρ : Nat → α) (v : Nat) (a : α) : Nat → α :=
  fun w => if w = v then a else ρ w

/-- Evaluate a term `t` in structure `M` under assignment `ρ`. -/
def evalTerm (M : Struct) (ρ : Nat → M.Dom) : Term → M.Dom
  | Term.var v => ρ v
  | Term.zero => M.zero
  | Term.succ t => M.succ (evalTerm M ρ t)
  | Term.add t₁ t₂ => M.add (evalTerm M ρ t₁) (evalTerm M ρ t₂)
  | Term.mul t₁ t₂ => M.mul (evalTerm M ρ t₁) (evalTerm M ρ t₂)
  | Term.half t => M.half (evalTerm M ρ t)
  | Term.len t => M.len (evalTerm M ρ t)
  | Term.smash t₁ t₂ => M.smash (evalTerm M ρ t₁) (evalTerm M ρ t₂)

/-- Tarski satisfaction `M, ρ |= φ`. -/
def Holds (M : Struct) (ρ : Nat → M.Dom) : Formula → Prop
  | Formula.bot => False
  | Formula.eq t₁ t₂ => evalTerm M ρ t₁ = evalTerm M ρ t₂
  | Formula.le t₁ t₂ => M.le (evalTerm M ρ t₁) (evalTerm M ρ t₂)
  | Formula.imp φ ψ => Holds M ρ φ → Holds M ρ ψ
  | Formula.all v φ => ∀ a : M.Dom, Holds M (updateEnv ρ v a) φ
  | Formula.ball v t φ => ∀ a : M.Dom, M.le a (evalTerm M ρ t) → Holds M (updateEnv ρ v a) φ

/-- Validity of `φ` in structure `M`: `M, ρ |= φ` for all assignments `ρ`. -/
def ValidIn (M : Struct) (φ : Formula) : Prop :=
  ∀ ρ : Nat → M.Dom, Holds M ρ φ

/-- Maximum bit-length of variables occurring in term `t` under `ρ : Nat → Nat`. -/
def maxVarLen (ρ : Nat → Nat) : Term → Nat
  | Term.var v => bitLen (ρ v)
  | Term.zero => 0
  | Term.succ t => maxVarLen ρ t
  | Term.add t₁ t₂ => max (maxVarLen ρ t₁) (maxVarLen ρ t₂)
  | Term.mul t₁ t₂ => max (maxVarLen ρ t₁) (maxVarLen ρ t₂)
  | Term.half t => maxVarLen ρ t
  | Term.len t => maxVarLen ρ t
  | Term.smash t₁ t₂ => max (maxVarLen ρ t₁) (maxVarLen ρ t₂)

/-- Standard first-order classical Hilbert proof system for `L_{S^1_2}` over
    an axiom set `Ax`. -/
inductive Provable (Ax : Formula → Prop) : Formula → Prop where
  | ax {φ} : Ax φ → Provable Ax φ
  | propK {φ ψ} : Provable Ax (Formula.imp φ (Formula.imp ψ φ))
  | propS {φ ψ χ} :
      Provable Ax (Formula.imp (Formula.imp φ (Formula.imp ψ χ))
        (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)))
  | propDN {φ} : Provable Ax (Formula.imp (Formula.neg (Formula.neg φ)) φ)
  | mp {φ ψ} : Provable Ax (Formula.imp φ ψ) → Provable Ax φ → Provable Ax ψ
  | gen {v φ} : Provable Ax φ → Provable Ax (Formula.all v φ)
  | allDist {v φ ψ} :
      Provable Ax (Formula.imp (Formula.all v (Formula.imp φ ψ))
        (Formula.imp (Formula.all v φ) (Formula.all v ψ)))
  | allVac {v φ} : freeIn v φ = false → Provable Ax (Formula.imp φ (Formula.all v φ))
  | allInst {v t φ} :
      freeFor v t φ = true → Provable Ax (Formula.imp (Formula.all v φ) (substFormula v t φ))
  | ballDefMP {v t φ} :
      termOccurs v t = false →
      Provable Ax (Formula.imp (Formula.ball v t φ)
        (Formula.all v (Formula.imp (Formula.le (Term.var v) t) φ)))
  | ballDefMPR {v t φ} :
      termOccurs v t = false →
      Provable Ax (Formula.imp (Formula.all v (Formula.imp (Formula.le (Term.var v) t) φ))
        (Formula.ball v t φ))
  | eqRefl {t} : Provable Ax (Formula.eq t t)
  | eqSubst {v t₁ t₂ φ} :
      freeFor v t₁ φ = true → freeFor v t₂ φ = true →
      Provable Ax (Formula.imp (Formula.eq t₁ t₂)
        (Formula.imp (substFormula v t₁ φ) (substFormula v t₂ φ)))

/-- The axiom set `S2Axiom`: all bounded formulas valid in `N` (which includes
    all of Buss's BASIC axioms and, via generalization, all true `Pi_1`
    sentences) together with polynomial induction (`PIND`) for every bounded
    formula (which strictly contains `Sigma^b_1-PIND` of `S^1_2` and all of
    Buss's `S_2`). -/
inductive S2Axiom : Formula → Prop where
  | trueBounded {φ} : IsBounded φ → ValidIn stdStruct φ → S2Axiom φ
  | boundedPIND {v φ} :
      IsBounded φ →
      freeFor v Term.zero φ = true →
      freeFor v (Term.half (Term.var v)) φ = true →
      S2Axiom
        (Formula.imp (substFormula v Term.zero φ)
          (Formula.imp
            (Formula.all v (Formula.imp (substFormula v (Term.half (Term.var v)) φ) φ))
            (Formula.all v φ)))

/-- Assignment mapping variable `0 ↦ x`, variable `1 ↦ y`, and all other
    variables to `0`. -/
def pairEnv (x y : Nat) : Nat → Nat
  | 0 => x
  | 1 => y
  | _ => 0

/-- The sentence asserting totality of exponentiation:
    `forall x, exists y, |y| = x + 1` (i.e. `2^x` exists for all `x`). -/
def expTotality : Formula :=
  Formula.all 0 (Formula.ex 1 (Formula.eq (Term.len (Term.var 1)) (Term.succ (Term.var 0))))

/--
Main Theorem (`mo-280281`, Provability in `S^1_2`):
1. **Soundness**: Every formula provable from `Ax` is valid in every model of `Ax`.
2. **Parikh's Term Growth Bound**: Every `L_{S^1_2}`-term has bit-length bounded
   by a polynomial in `1 + maxVarLen ρ t`.
3. **Parikh's Bounding Theorem for `S^1_2 / S_2`**: For any bounded formula `φ`
   with free variables in `{0, 1}`, if `S2Axiom |- forall x, exists y, φ(x, y)`,
   then there exist `d, N : Nat` such that for all `x >= N`, there exists `y`
   with `bitLen y <= (1 + bitLen x)^d` and `stdStruct, pairEnv x y |= φ`.
4. **Unconditional Unprovability of Totality of Exponentiation**:
   `expTotality` (`forall x, exists y, |y| = x + 1`) is true in `N` yet
   unprovable in `S^1_2` (and in full `S_2 + Th_{Pi_1}(N)`).
-/
theorem main :
    (∀ (Ax : Formula → Prop) (M : Struct) (φ : Formula),
      (∀ ψ, Ax ψ → ValidIn M ψ) → Provable Ax φ → ValidIn M φ) ∧
    (∀ t : Term, ∃ c d : Nat, ∀ ρ : Nat → Nat,
      bitLen (evalTerm stdStruct ρ t) ≤ c * (1 + maxVarLen ρ t) ^ d) ∧
    (∀ φ : Formula, IsBounded φ → (∀ v : Nat, v ≥ 2 → freeIn v φ = false) →
      Provable S2Axiom (Formula.all 0 (Formula.ex 1 φ)) →
      ∃ d N : Nat, ∀ x : Nat, N ≤ x →
        ∃ y : Nat, bitLen y ≤ (1 + bitLen x) ^ d ∧ Holds stdStruct (pairEnv x y) φ) ∧
    (ValidIn stdStruct expTotality ∧ ¬ Provable S2Axiom expTotality) := by
  sorry

end OMA.S_mo_280281
