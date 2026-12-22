import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 164347: Gentzen-Style Ordinal Reductions, Soundness, and Omega-Consistency

Formalization of MathOverflow question 164347 (Can Gentzen-style proofs give
omega-consistency and beyond?).

We formalize:
1. **Abstract Gentzen Ordinal-Reduction Proof Systems (`GentzenSys`)**:
   A proof system equipped with an ordinal ordering `(Ord, ordLt)`, ordinal assignment
   `ord : Proof → Ord`, cut-free predicate `IsCutFree`, and a Gentzen reduction step
   `reduce : Proof → Proof` preserving the end-formula and strictly lowering `ord` on
   non-cut-free proofs.
2. **Transfinite Cut-Elimination, Consistency, Class Soundness, and Omega-Consistency**:
   From `WellFounded S.ordLt` and `HasReduction S`:
   - Every proof reduces to a cut-free proof of the same end-formula;
   - If cut-free proofs do not derive `bot`, the full system is consistent (`IsConsistent`);
   - For any syntactic formula class `C` (such as `Σ₁`, `Π₁`, `Π₂`), cut-free `C`-soundness
     lifts to full `C`-soundness (`ClassSound`);
   - If cut-free proofs of `∃ x, ψ(x)` are witnessed by true numerals and cut-free proofs of
     `¬ ψ(n)` are sound, then the full system is `ω`-consistent (`IsOmegaConsistent`).
3. **Concrete Strictly Syntactic Arithmetical Hierarchy (`ToyArith`)**:
   A strictly syntactic arithmetical language with `bot`, `eqNat`, `neg`, `exSuccZero`
   (`∃ x, x + 1 = 0`), `exEq`, `allEq`, `allExSucc`, canonical truth semantics `toyTrue`,
   and explicit syntactic classes `IsSigma1`, `IsPi1`, `IsPi2`.
4. **Concrete Non-Degenerate Positive and Separation Witnesses**:
   - `gentzenSys`: concrete proof system with arbitrary-height cuts reduced via `Nat.lt`,
     satisfying `IsConsistent`, `ClassSound` on `IsSigma1`, `IsPi1`, `IsPi2`, and
     `IsOmegaConsistent`.
   - `conNotOmegaConSys`: concrete consistent system (`IsConsistent`) that fails both
     `Σ₁`-soundness (`¬ ClassSound ... IsSigma1`) and `ω`-consistency
     (`¬ IsOmegaConsistent`), demonstrating that consistency alone is strictly weaker than
     Gentzen cut-elimination with cut-free soundness.
-/

namespace OMA.S_mo_164347

/-- An abstract Gentzen-style proof system with ordinal-ranked proofs and a reduction step. -/
structure GentzenSys where
  Form : Type
  Form1 : Type
  bot : Form
  exF : Form1 → Form
  negSubst : Form1 → Nat → Form
  subst : Form1 → Nat → Form
  TrueF : Form → Prop
  Proof : Type
  endForm : Proof → Form
  IsCutFree : Proof → Prop
  Ord : Type
  ordLt : Ord → Ord → Prop
  ord : Proof → Ord
  reduce : Proof → Proof

/-- Provability in a `GentzenSys`. -/
def GentzenSys.Prov (S : GentzenSys) (φ : S.Form) : Prop :=
  ∃ π : S.Proof, S.endForm π = φ

/-- Gentzen ordinal-reduction property: every non-cut-free proof reduces to a proof of the
same end-formula with strictly smaller ordinal rank. -/
def HasReduction (S : GentzenSys) : Prop :=
  ∀ π : S.Proof,
    S.IsCutFree π ∨
      (S.endForm (S.reduce π) = S.endForm π ∧ S.ordLt (S.ord (S.reduce π)) (S.ord π))

/-- Consistency: no proof derives `S.bot`. -/
def IsConsistent (S : GentzenSys) : Prop :=
  ¬ S.Prov S.bot

/-- Soundness for a syntactic formula class `C : S.Form → Prop`. -/
def ClassSound (S : GentzenSys) (C : S.Form → Prop) : Prop :=
  ∀ φ : S.Form, C φ → S.Prov φ → S.TrueF φ

/-- `ω`-consistency: no 1-variable formula `ψ` has both `S ⊢ ∃ x, ψ(x)` and
`∀ n, S ⊢ ¬ ψ(n)`. -/
def IsOmegaConsistent (S : GentzenSys) : Prop :=
  ∀ ψ : S.Form1, S.Prov (S.exF ψ) → ¬ (∀ n : Nat, S.Prov (S.negSubst ψ n))

/-- Strictly syntactic 1-variable arithmetical formulas. -/
inductive ToyForm1 where
  | eqConst (a : Nat)
  | succEqZero

/-- Strictly syntactic arithmetical sentences. -/
inductive ToyArith where
  | bot
  | eqNat (a b : Nat)
  | negEqNat (a b : Nat)
  | exF (ψ : ToyForm1)
  | allEqSelf
  | allExSucc

/-- Numeral substitution for `ToyForm1`. -/
def toySubst : ToyForm1 → Nat → ToyArith
  | ToyForm1.eqConst a, n => ToyArith.eqNat n a
  | ToyForm1.succEqZero, n => ToyArith.eqNat (n + 1) 0

/-- Negated numeral substitution for `ToyForm1`. -/
def toyNegSubst : ToyForm1 → Nat → ToyArith
  | ToyForm1.eqConst a, n => ToyArith.negEqNat n a
  | ToyForm1.succEqZero, n => ToyArith.negEqNat (n + 1) 0

/-- Canonical standard-model (`Nat`) truth semantics for `ToyArith`. -/
def toyTrue : ToyArith → Prop
  | ToyArith.bot => False
  | ToyArith.eqNat a b => a = b
  | ToyArith.negEqNat a b => a ≠ b
  | ToyArith.exF (ToyForm1.eqConst a) => ∃ n : Nat, n = a
  | ToyArith.exF ToyForm1.succEqZero => ∃ n : Nat, n + 1 = 0
  | ToyArith.allEqSelf => ∀ n : Nat, n = n
  | ToyArith.allExSucc => ∀ n : Nat, ∃ m : Nat, m = n + 1

/-- Syntactic `Σ₁` sentence class of `ToyArith`. -/
def IsSigma1 : ToyArith → Prop
  | ToyArith.exF _ => True
  | _ => False

/-- Syntactic `Π₁` sentence class of `ToyArith`. -/
def IsPi1 : ToyArith → Prop
  | ToyArith.allEqSelf => True
  | ToyArith.negEqNat _ _ => True
  | _ => False

/-- Syntactic `Π₂` sentence class of `ToyArith`. -/
def IsPi2 : ToyArith → Prop
  | ToyArith.allExSucc => True
  | _ => False

/-- Concrete proof trees for `gentzenSys`, with explicit cut-height wrapping. -/
inductive ToyProof where
  | cfEq (a : Nat)
  | cfNegSuccZero (n : Nat)
  | cfExConst (a : Nat)
  | cfAllEqSelf
  | cfAllExSucc
  | cutStep (sub : ToyProof)

/-- End-formula of a `ToyProof`. -/
def ToyProof.endF : ToyProof → ToyArith
  | ToyProof.cfEq a => ToyArith.eqNat a a
  | ToyProof.cfNegSuccZero n => ToyArith.negEqNat (n + 1) 0
  | ToyProof.cfExConst a => ToyArith.exF (ToyForm1.eqConst a)
  | ToyProof.cfAllEqSelf => ToyArith.allEqSelf
  | ToyProof.cfAllExSucc => ToyArith.allExSucc
  | ToyProof.cutStep sub => sub.endF

/-- Cut-height ordinal rank of a `ToyProof`. -/
def ToyProof.height : ToyProof → Nat
  | ToyProof.cutStep sub => sub.height + 1
  | _ => 0

/-- Cut-free predicate on `ToyProof`. -/
def ToyProof.cutFree : ToyProof → Prop
  | ToyProof.cutStep _ => False
  | _ => True

/-- Single Gentzen cut-reduction step on `ToyProof`. -/
def ToyProof.red : ToyProof → ToyProof
  | ToyProof.cutStep sub => sub
  | p => p

/-- Concrete Gentzen-style proof system on `ToyArith` with ordinal `Nat`. -/
def gentzenSys : GentzenSys where
  Form := ToyArith
  Form1 := ToyForm1
  bot := ToyArith.bot
  exF := ToyArith.exF
  negSubst := toyNegSubst
  subst := toySubst
  TrueF := toyTrue
  Proof := ToyProof
  endForm := ToyProof.endF
  IsCutFree := ToyProof.cutFree
  Ord := Nat
  ordLt := Nat.lt
  ord := ToyProof.height
  reduce := ToyProof.red

/-- Concrete proof trees for `conNotOmegaConSys`: adds a single unsound `Σ₁` axiom
`axExSuccZero` deriving `∃ x, x + 1 = 0` while remaining consistent. -/
inductive BadProof where
  | ofGood (p : ToyProof)
  | axExSuccZero

/-- End-formula of a `BadProof`. -/
def BadProof.endF : BadProof → ToyArith
  | BadProof.ofGood p => p.endF
  | BadProof.axExSuccZero => ToyArith.exF ToyForm1.succEqZero

/-- Concrete consistent proof system that is neither `Σ₁`-sound nor `ω`-consistent. -/
def conNotOmegaConSys : GentzenSys where
  Form := ToyArith
  Form1 := ToyForm1
  bot := ToyArith.bot
  exF := ToyArith.exF
  negSubst := toyNegSubst
  subst := toySubst
  TrueF := toyTrue
  Proof := BadProof
  endForm := BadProof.endF
  IsCutFree _ := True
  Ord := Nat
  ordLt := Nat.lt
  ord _ := 0
  reduce p := p

/-- Main theorem for MO-164347:
1. Transfinite cut-elimination from `WellFounded S.ordLt` and `HasReduction S`, lifting
   cut-free properties to consistency (`IsConsistent`), `C`-soundness (`ClassSound`), and
   `ω`-consistency (`IsOmegaConsistent`).
2. Concrete positive witness `gentzenSys`: satisfies `WellFounded`, `HasReduction`,
   `IsConsistent`, `ClassSound` for `IsSigma1`, `IsPi1`, `IsPi2`, and `IsOmegaConsistent`,
   and possesses genuine non-cut-free proofs that reduce to cut-free proofs.
3. Concrete separation witness `conNotOmegaConSys`: satisfies `IsConsistent` yet fails both
   `Σ₁`-soundness and `ω`-consistency. -/
theorem main :
    ((∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        ∀ π : S.Proof, ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π') ∧
      (∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        (∀ π : S.Proof, S.IsCutFree π → S.endForm π ≠ S.bot) → IsConsistent S) ∧
      (∀ (S : GentzenSys) (C : S.Form → Prop), WellFounded S.ordLt → HasReduction S →
        (∀ π : S.Proof, S.IsCutFree π → C (S.endForm π) → S.TrueF (S.endForm π)) →
        ClassSound S C) ∧
      (∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        (∀ (π : S.Proof) (ψ : S.Form1), S.IsCutFree π → S.endForm π = S.exF ψ →
          ∃ n : Nat, S.TrueF (S.subst ψ n)) →
        (∀ (π : S.Proof) (ψ : S.Form1) (n : Nat), S.IsCutFree π →
          S.endForm π = S.negSubst ψ n → ¬ S.TrueF (S.subst ψ n)) →
        IsOmegaConsistent S)) ∧
    (WellFounded gentzenSys.ordLt ∧ HasReduction gentzenSys ∧
      IsConsistent gentzenSys ∧
      ClassSound gentzenSys IsSigma1 ∧
      ClassSound gentzenSys IsPi1 ∧
      ClassSound gentzenSys IsPi2 ∧
      IsOmegaConsistent gentzenSys ∧
      ∃ π : ToyProof, ¬ gentzenSys.IsCutFree π ∧ gentzenSys.endForm π = ToyArith.allExSucc) ∧
    (IsConsistent conNotOmegaConSys ∧
      ¬ ClassSound conNotOmegaConSys IsSigma1 ∧
      ¬ IsOmegaConsistent conNotOmegaConSys) := by
  sorry

end OMA.S_mo_164347
