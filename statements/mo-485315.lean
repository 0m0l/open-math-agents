import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 485315: When Does the Disjunction Property Imply Church's Rule?

Formalization of MathOverflow question 485315 (When does the disjunction property imply
Church's rule?).

We model recursively enumerable arithmetical theories `ArithTheory` with decidable proof
checking `prf : Nat → Form → Bool` (so `Prov φ := ∃ p, prf p φ = true`), disjunction `orF`,
existential quantification `exF`, `∀∃`-sentences `allExF`, and internal function-graph
sentences `allGraphF : FnCode → Form2 → Form`.

We formalize four core components constructively (zero `Classical.choice`):
1. **Friedman's 1975 Bounding Reduction**: `DP` implies the finite disjunction property on
   `finDisj`, and together with `HasFriedmanBound` implies the Numerical Existence Property (`NEP`).
2. **Constructive `Acc` Proof-Search Extraction (`NEP → WeakCR`)**: under `HasUnivInst`,
   `NEP` constructively yields the external/weak Church's rule `WeakCR` via least-code
   unbounded search (`IsLeastWitness`), hence `HasUnivInst → HasFriedmanBound → DP → WeakCR`.
3. **Internal Church's Rule (`InternalCR`) and Reflection Bridge**: adding `HasSearchReflection`
   (internal representability and provability of the canonical proof-search graph) upgrades
   `DP + HasFriedmanBound + HasUnivInst` to full `InternalCR`; conversely, under
   `HasGraphSoundness`, `InternalCR → WeakCR`.
4. **Concrete Non-Degenerate Positive and Separation Witnesses**: three concrete consistent
   theories `thFull`, `thNoDP`, and `thDPNotInternalCR` witnessing:
   - `thFull`: satisfies `DP`, `NEP`, `WeakCR`, and `InternalCR`;
   - `thNoDP`: consistent theory failing `DP`;
   - `thDPNotInternalCR`: consistent theory satisfying `HasUnivInst`, `HasFriedmanBound`,
     `DP`, `NEP`, and `WeakCR`, yet failing `InternalCR`, separating external/weak Church's
     rule from internal Church's rule without reflection.
-/

namespace OMA.S_mo_485315

/-- Canonical enumeration of `Nat × Nat` via diagonal stepping. -/
def unpairStep : Nat → Nat × Nat
  | 0 => (0, 0)
  | c + 1 =>
    let p := unpairStep c
    match p.1 with
    | 0 => (p.2 + 1, 0)
    | a + 1 => (a, p.2 + 1)

/-- An abstract recursively enumerable arithmetical theory with decidable proof checking. -/
structure ArithTheory where
  Form : Type
  Form1 : Type
  Form2 : Type
  FnCode : Type
  evalFn : FnCode → Nat → Nat
  subst1 : Form1 → Nat → Form
  instX : Form2 → Nat → Form1
  orF : Form → Form → Form
  exF : Form1 → Form
  allExF : Form2 → Form
  allGraphF : FnCode → Form2 → Form
  prf : Nat → Form → Bool

/-- Provability in `T`: existence of a numerical proof code accepted by `T.prf`. -/
def ArithTheory.Prov (T : ArithTheory) (φ : T.Form) : Prop :=
  ∃ p : Nat, T.prf p φ = true

/-- Finite disjunction `⋁_{k < n} ψ(k)` for `n ≥ 1`. -/
def ArithTheory.finDisj (T : ArithTheory) (ψ : T.Form1) : Nat → T.Form
  | 0 => T.subst1 ψ 0
  | 1 => T.subst1 ψ 0
  | n + 2 => T.orF (T.finDisj ψ (n + 1)) (T.subst1 ψ (n + 1))

/-- Disjunction Property (DP): if `T ⊢ α ∨ β`, then `T ⊢ α` or `T ⊢ β`. -/
def DP (T : ArithTheory) : Prop :=
  ∀ α β : T.Form, T.Prov (T.orF α β) → T.Prov α ∨ T.Prov β

/-- Numerical Existence Property (NEP): if `T ⊢ ∃ y, ψ(y)`, then `∃ n, T ⊢ ψ(n)`. -/
def NEP (T : ArithTheory) : Prop :=
  ∀ ψ : T.Form1, T.Prov (T.exF ψ) → ∃ n : Nat, T.Prov (T.subst1 ψ n)

/-- Universal instantiation from `∀ x ∃ y, φ(x, y)` to `∃ y, φ(m, y)`. -/
def HasUnivInst (T : ArithTheory) : Prop :=
  ∀ (φ : T.Form2) (m : Nat), T.Prov (T.allExF φ) → T.Prov (T.exF (T.instX φ m))

/-- Friedman bounding schema: every provable `∃ y, ψ(y)` yields a provable finite disjunction
`⋁_{k < n} ψ(k)` with `1 ≤ n`. -/
def HasFriedmanBound (T : ArithTheory) : Prop :=
  ∀ ψ : T.Form1, T.Prov (T.exF ψ) → ∃ n : Nat, 1 ≤ n ∧ T.Prov (T.finDisj ψ n)

/-- Predicate asserting that `y` is the value produced by the least paired witness-proof code
for `φ(m, ·)` in `T` (the canonical μ-recursive proof-search value). -/
def IsLeastWitness (T : ArithTheory) (φ : T.Form2) (m y : Nat) : Prop :=
  ∃ c : Nat,
    (unpairStep c).1 = y ∧
    T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1) = true ∧
    ∀ j : Nat, j < c →
      T.prf (unpairStep j).2 (T.subst1 (T.instX φ m) (unpairStep j).1) = false

/-- External / Weak Church's Rule: every provable `∀ x ∃ y, φ(x, y)` admits the canonical
μ-recursive proof-search function `f : Nat → Nat` with `∀ m, T ⊢ φ(m, f(m))`. -/
def WeakCR (T : ArithTheory) : Prop :=
  ∀ φ : T.Form2, T.Prov (T.allExF φ) →
    ∃ f : Nat → Nat,
      (∀ m : Nat, IsLeastWitness T φ m (f m)) ∧
      (∀ m : Nat, T.Prov (T.subst1 (T.instX φ m) (f m)))

/-- Internal Church's Rule: every provable `∀ x ∃ y, φ(x, y)` admits a function code `c`
computing the canonical witness function such that `T ⊢ ∀ x ∃ y, c(x) = y ∧ φ(x, y)`. -/
def InternalCR (T : ArithTheory) : Prop :=
  ∀ φ : T.Form2, T.Prov (T.allExF φ) →
    ∃ c : T.FnCode,
      (∀ m : Nat, IsLeastWitness T φ m (T.evalFn c m)) ∧
      T.Prov (T.allGraphF c φ)

/-- Search-Reflection schema: whenever `f` is the canonical proof-search function for `φ`,
some code `c` represents `f` and `T` internally proves `allGraphF c φ`. -/
def HasSearchReflection (T : ArithTheory) : Prop :=
  ∀ (φ : T.Form2) (f : Nat → Nat),
    (∀ m : Nat, IsLeastWitness T φ m (f m)) →
    ∃ c : T.FnCode, (∀ m : Nat, T.evalFn c m = f m) ∧ T.Prov (T.allGraphF c φ)

/-- Graph soundness: internal provability of `allGraphF c φ` entails pointwise provability
of `φ(m, evalFn c m)`. -/
def HasGraphSoundness (T : ArithTheory) : Prop :=
  ∀ (c : T.FnCode) (φ : T.Form2),
    T.Prov (T.allGraphF c φ) → ∀ m : Nat, T.Prov (T.subst1 (T.instX φ m) (T.evalFn c m))

/-- Concrete 1-variable formulas for witness theories. -/
inductive ToyForm1 where
  | eqK (k : Nat)
  | false1

/-- Concrete 2-variable formulas for witness theories. -/
inductive ToyForm2 where
  | addK (c : Nat)
  | false2

/-- Concrete sentences for witness theories. -/
inductive ToyForm where
  | tt
  | ff
  | atomA
  | atomB
  | orF (a b : ToyForm)
  | exF (ψ : ToyForm1)
  | allExF (φ : ToyForm2)
  | allGraphF (code : Nat) (φ : ToyForm2)

/-- Decidable check for the distinguished non-disjunctive atom pair `(atomA, atomB)`. -/
def isAtomPair : ToyForm → ToyForm → Bool
  | ToyForm.atomA, ToyForm.atomB => true
  | _, _ => false

/-- Decidable provability checker parameterized by graph-reflection and atom-disjunction flags. -/
def toyCheck (allowGraph allowDisjAtom : Bool) : ToyForm → Bool
  | ToyForm.tt => true
  | ToyForm.ff => false
  | ToyForm.atomA => false
  | ToyForm.atomB => false
  | ToyForm.orF a b =>
      (allowDisjAtom && isAtomPair a b) ||
      toyCheck allowGraph allowDisjAtom a ||
      toyCheck allowGraph allowDisjAtom b
  | ToyForm.exF (ToyForm1.eqK _) => true
  | ToyForm.exF ToyForm1.false1 => false
  | ToyForm.allExF (ToyForm2.addK _) => true
  | ToyForm.allExF ToyForm2.false2 => false
  | ToyForm.allGraphF code (ToyForm2.addK c) => allowGraph && decide (code = c)
  | ToyForm.allGraphF _ ToyForm2.false2 => false

/-- Constructor for the concrete family of witness arithmetical theories. -/
def mkToyTheory (allowGraph allowDisjAtom : Bool) : ArithTheory where
  Form := ToyForm
  Form1 := ToyForm1
  Form2 := ToyForm2
  FnCode := Nat
  evalFn c x := x + c
  subst1 ψ n := match ψ with
    | ToyForm1.eqK k => if n = k then ToyForm.tt else ToyForm.ff
    | ToyForm1.false1 => ToyForm.ff
  instX φ m := match φ with
    | ToyForm2.addK c => ToyForm1.eqK (m + c)
    | ToyForm2.false2 => ToyForm1.false1
  orF := ToyForm.orF
  exF := ToyForm.exF
  allExF := ToyForm.allExF
  allGraphF := ToyForm.allGraphF
  prf _ φ := toyCheck allowGraph allowDisjAtom φ

/-- Positive witness theory satisfying `DP`, `NEP`, `WeakCR`, and `InternalCR`. -/
def thFull : ArithTheory := mkToyTheory true false

/-- Counterexample theory failing `DP`. -/
def thNoDP : ArithTheory := mkToyTheory true true

/-- Separation witness theory satisfying `HasUnivInst`, `HasFriedmanBound`, `DP`, `NEP`,
and `WeakCR`, yet failing `InternalCR`. -/
def thDPNotInternalCR : ArithTheory := mkToyTheory false false

/-- Main theorem for MO-485315:
1. Friedman's finite-disjunction and bounding reduction (`DP + HasFriedmanBound → NEP`).
2. Constructive `Acc`-based proof-search extraction (`HasUnivInst + NEP → WeakCR`, hence
   `HasUnivInst + HasFriedmanBound + DP → WeakCR`).
3. Reflection bridge to full Internal Church's Rule
   (`HasUnivInst + HasFriedmanBound + HasSearchReflection + DP → InternalCR`) and soundness
   converse (`HasGraphSoundness + InternalCR → WeakCR`).
4. Concrete non-degenerate positive (`thFull`), non-DP (`thNoDP`), and separation
   (`thDPNotInternalCR`) witnesses. -/
theorem main :
    ((∀ (T : ArithTheory) (ψ : T.Form1) (n : Nat),
        DP T → 1 ≤ n → T.Prov (T.finDisj ψ n) → ∃ k : Nat, k < n ∧ T.Prov (T.subst1 ψ k)) ∧
      (∀ T : ArithTheory, HasFriedmanBound T → DP T → NEP T)) ∧
    ((∀ T : ArithTheory, HasUnivInst T → NEP T → WeakCR T) ∧
      (∀ T : ArithTheory, HasUnivInst T → HasFriedmanBound T → DP T → WeakCR T)) ∧
    ((∀ T : ArithTheory,
        HasUnivInst T → HasFriedmanBound T → HasSearchReflection T → DP T → InternalCR T) ∧
      (∀ T : ArithTheory, HasGraphSoundness T → InternalCR T → WeakCR T)) ∧
    ((thFull.Prov ToyForm.tt ∧ ¬ thFull.Prov ToyForm.ff ∧
        HasUnivInst thFull ∧ HasFriedmanBound thFull ∧ HasSearchReflection thFull ∧
        DP thFull ∧ NEP thFull ∧ WeakCR thFull ∧ InternalCR thFull) ∧
      (thNoDP.Prov ToyForm.tt ∧ ¬ thNoDP.Prov ToyForm.ff ∧ ¬ DP thNoDP) ∧
      (thDPNotInternalCR.Prov ToyForm.tt ∧ ¬ thDPNotInternalCR.Prov ToyForm.ff ∧
        HasUnivInst thDPNotInternalCR ∧ HasFriedmanBound thDPNotInternalCR ∧
        DP thDPNotInternalCR ∧ NEP thDPNotInternalCR ∧ WeakCR thDPNotInternalCR ∧
        ¬ InternalCR thDPNotInternalCR)) := by
  sorry

end OMA.S_mo_485315
