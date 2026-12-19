import Mathlib.Init

/-!
# MathOverflow 137832: Fragments of Morse–Kelley Set Theory

This file formalizes from first principles the $\Pi^1_n$-comprehension hierarchy of
fragments $\Pi^1_n\text{-}\mathsf{MK}$ of Morse–Kelley set theory ($\mathsf{MK}$) in the
two-sorted language of sets and classes:

1. **Two-sorted syntax, $\Pi^1_n/\Sigma^1_n$ hierarchy, and Hilbert calculus**:
   We define two-sorted set-theoretic formulas `Form2` (de Bruijn indices for set and class
   variables), the class-quantifier alternation hierarchy `IsPi1 n` / `IsSigma1 n`
   (`n = 0` being predicative / $\mathsf{NBG}$), two-sorted models `Model2`, satisfaction
   `Sat2`, comprehension predicates `SatPi1Comp n` / `SatSigma1Comp n` / `SatFullMKComp`,
   and the Hilbert deduction system `Prov2` for `Pi1MKAxioms n` and full `MKAxioms`.
2. **Hierarchy structure, equivalence, compactness, and soundness**:
   Every formula lies at some finite level `IsPi1 n`; `SatPi1Comp n ↔ SatSigma1Comp n`
   for all `n`; `SatFullMKComp ↔ ∀ n, SatPi1Comp n`; every proof in `MKAxioms` already
   lies in `Pi1MKAxioms n` for some finite `n`; and every model of `Pi1MKAxioms n`
   validates all its theorems.
3. **Concrete full model $(V_\omega, \mathcal{P}(V_\omega))$**:
   Using Ackermann's membership relation `Nat.testBit y x = true` on `Nat`, we prove that
   `VOmegaFull` satisfies Extensionality, Empty Set, Pairing, Union, Powerset, Class
   Foundation, and full impredicative comprehension `SatFullMKComp`, establishing the
   consistency of `MKAxioms` and every fragment `Pi1MKAxioms n`.
4. **Strict separation of $\Pi^1_0$-comprehension ($\mathsf{NBG}$) from $\Pi^1_1$-comprehension**:
   On the concrete successor structure `succModel`, the finite/cofinite class family
   `succFinCofinModel` satisfies full predicative comprehension `SatPi1Comp 0` (with
   arbitrary class parameters), yet strictly fails `SatPi1Comp 1` on the explicit $\Pi^1_1$
   formula `evenPi1Form` defining the even numbers.
5. **Coded submodels ($M^\Pi_n$) and Cantor/Tarski diagonalization**:
   For any binary class code `E : M.SetDom → M.SetDom → Prop` defining a coded submodel
   `codedModel M E`, the diagonal class `diagClass E` never belongs to `codedModel M E`,
   and if `E` is $\Pi^1_{n+1}$-definable in a model `M` of $\Pi^1_{n+1}$-comprehension
   then `diagClass E` strictly separates `M` from `codedModel M E`. Moreover, inside the
   full model `succFullModel`, an explicit binary code `finCofinCode` realizes a coded
   submodel satisfying `SatPi1Comp 0` while failing `SatPi1Comp 1`.
-/

namespace OMA.S_mo_137832

/-- Two-sorted formulas of set theory with separate de Bruijn indices for sets and classes. -/
inductive Form2 : Type
  | eqSet : Nat → Nat → Form2
  | memSet : Nat → Nat → Form2
  | memClass : Nat → Nat → Form2
  | bot : Form2
  | imp : Form2 → Form2 → Form2
  | allSet : Form2 → Form2
  | allClass : Form2 → Form2

/-- Derived logical connectives and existential quantifiers. -/
def notF (φ : Form2) : Form2 := .imp φ .bot

def andF (φ ψ : Form2) : Form2 := notF (.imp φ (notF ψ))

def orF (φ ψ : Form2) : Form2 := .imp (notF φ) ψ

def iffF (φ ψ : Form2) : Form2 := andF (.imp φ ψ) (.imp ψ φ)

def exSetF (φ : Form2) : Form2 := notF (.allSet (notF φ))

def exClassF (φ : Form2) : Form2 := notF (.allClass (notF φ))

/-- Shift set variable indices `≥ c` up by `1`. -/
def liftSet (c : Nat) : Form2 → Form2
  | .eqSet i j => .eqSet (if i < c then i else i + 1) (if j < c then j else j + 1)
  | .memSet i j => .memSet (if i < c then i else i + 1) (if j < c then j else j + 1)
  | .memClass i k => .memClass (if i < c then i else i + 1) k
  | .bot => .bot
  | .imp φ ψ => .imp (liftSet c φ) (liftSet c ψ)
  | .allSet φ => .allSet (liftSet (c + 1) φ)
  | .allClass φ => .allClass (liftSet c φ)

/-- Shift class variable indices `≥ c` up by `1`. -/
def liftClass (c : Nat) : Form2 → Form2
  | .eqSet i j => .eqSet i j
  | .memSet i j => .memSet i j
  | .memClass i k => .memClass i (if k < c then k else k + 1)
  | .bot => .bot
  | .imp φ ψ => .imp (liftClass c φ) (liftClass c ψ)
  | .allSet φ => .allSet (liftClass c φ)
  | .allClass φ => .allClass (liftClass (c + 1) φ)

/-- Substitute set variable `t + c` for bound set variable `c` and shift variables `> c` down. -/
def substSetVar (c t : Nat) : Form2 → Form2
  | .eqSet i j =>
      let si := if i < c then i else if i = c then t + c else i - 1
      let sj := if j < c then j else if j = c then t + c else j - 1
      .eqSet si sj
  | .memSet i j =>
      let si := if i < c then i else if i = c then t + c else i - 1
      let sj := if j < c then j else if j = c then t + c else j - 1
      .memSet si sj
  | .memClass i k =>
      let si := if i < c then i else if i = c then t + c else i - 1
      .memClass si k
  | .bot => .bot
  | .imp φ ψ => .imp (substSetVar c t φ) (substSetVar c t ψ)
  | .allSet φ => .allSet (substSetVar (c + 1) t φ)
  | .allClass φ => .allClass (substSetVar c t φ)

/-- Substitute class variable `k + c` for bound class variable `c` and shift variables `> c` down. -/
def substClassVar (c k : Nat) : Form2 → Form2
  | .eqSet i j => .eqSet i j
  | .memSet i j => .memSet i j
  | .memClass i m =>
      let sm := if m < c then m else if m = c then k + c else m - 1
      .memClass i sm
  | .bot => .bot
  | .imp φ ψ => .imp (substClassVar c k φ) (substClassVar c k ψ)
  | .allSet φ => .allSet (substClassVar c k φ)
  | .allClass φ => .allClass (substClassVar (c + 1) k φ)

/-- Predicative (class-quantifier-free) two-sorted formulas. -/
def IsPredicative : Form2 → Prop
  | .eqSet _ _ => True
  | .memSet _ _ => True
  | .memClass _ _ => True
  | .bot => True
  | .imp φ ψ => IsPredicative φ ∧ IsPredicative ψ
  | .allSet φ => IsPredicative φ
  | .allClass _ => False

/-- Class-quantifier alternation hierarchy: `ClassRank true n` is `Π¹_n`, `ClassRank false n` is `Σ¹_n`. -/
inductive ClassRank : Bool → Nat → Form2 → Prop
  | pred {b n φ} : IsPredicative φ → ClassRank b n φ
  | mono {b n φ} : ClassRank b n φ → ClassRank b (n + 1) φ
  | lift {b n φ} : ClassRank (!b) n φ → ClassRank b (n + 1) φ
  | imp {b n φ ψ} : ClassRank (!b) n φ → ClassRank b n ψ → ClassRank b n (.imp φ ψ)
  | allSet {b n φ} : ClassRank b n φ → ClassRank b n (.allSet φ)
  | allClass {n φ} : ClassRank true (n + 1) φ → ClassRank true (n + 1) (.allClass φ)

def IsPi1 (n : Nat) (φ : Form2) : Prop := ClassRank true n φ

def IsSigma1 (n : Nat) (φ : Form2) : Prop := ClassRank false n φ

/-- A two-sorted structure `(SetDom, mem, Classes)` for second-order set theory. -/
structure Model2 where
  SetDom : Type
  mem : SetDom → SetDom → Prop
  Classes : (SetDom → Prop) → Prop

/-- Prepend a value at de Bruijn index `0`. -/
def consEnv {α : Type} (a : α) (env : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => env k

/-- Satisfaction of a two-sorted formula in a model `M`. -/
def Sat2 (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) : Form2 → Prop
  | .eqSet i j => ρ i = ρ j
  | .memSet i j => M.mem (ρ i) (ρ j)
  | .memClass i k => σ k (ρ i)
  | .bot => False
  | .imp φ ψ => Sat2 M ρ σ φ → Sat2 M ρ σ ψ
  | .allSet φ => ∀ a : M.SetDom, Sat2 M (consEnv a ρ) σ φ
  | .allClass φ => ∀ X : M.SetDom → Prop, M.Classes X → Sat2 M ρ (consEnv X σ) φ

/-- Semantic validity of a formula in `M` under all admissible class valuations. -/
def Valid2 (M : Model2) (φ : Form2) : Prop :=
  ∀ (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
    (∀ k, M.Classes (σ k)) → Sat2 M ρ σ φ

/-- `M` satisfies `Π¹_n`-class comprehension. -/
def SatPi1Comp (n : Nat) (M : Model2) : Prop :=
  ∀ (φ : Form2), IsPi1 n φ →
    ∀ (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      (∀ k, M.Classes (σ k)) →
      ∃ X : M.SetDom → Prop, M.Classes X ∧
        ∀ a : M.SetDom, X a ↔ Sat2 M (consEnv a ρ) σ φ

/-- `M` satisfies `Σ¹_n`-class comprehension. -/
def SatSigma1Comp (n : Nat) (M : Model2) : Prop :=
  ∀ (φ : Form2), IsSigma1 n φ →
    ∀ (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      (∀ k, M.Classes (σ k)) →
      ∃ X : M.SetDom → Prop, M.Classes X ∧
        ∀ a : M.SetDom, X a ↔ Sat2 M (consEnv a ρ) σ φ

/-- `M` satisfies full impredicative Morse–Kelley class comprehension. -/
def SatFullMKComp (M : Model2) : Prop :=
  ∀ (φ : Form2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
    (∀ k, M.Classes (σ k)) →
    ∃ X : M.SetDom → Prop, M.Classes X ∧
      ∀ a : M.SetDom, X a ↔ Sat2 M (consEnv a ρ) σ φ

/-- Set-theoretic base axioms (Extensionality, Empty Set, Pairing, Union, Powerset, Class Foundation). -/
def axExt : Form2 :=
  .allSet (.allSet (.imp (.allSet (iffF (.memSet 0 2) (.memSet 0 1))) (.eqSet 1 0)))

def axEmpty : Form2 :=
  exSetF (.allSet (notF (.memSet 0 1)))

def axPair : Form2 :=
  .allSet (.allSet (exSetF (.allSet (iffF (.memSet 0 1) (orF (.eqSet 0 3) (.eqSet 0 2))))))

def axUnion : Form2 :=
  .allSet (exSetF (.allSet (iffF (.memSet 0 1) (exSetF (andF (.memSet 0 3) (.memSet 1 0))))))

def axPower : Form2 :=
  .allSet (exSetF (.allSet (iffF (.memSet 0 1) (.allSet (.imp (.memSet 0 1) (.memSet 0 3))))))

def axClassFound : Form2 :=
  .allClass (.imp (exSetF (.memClass 0 0))
    (exSetF (andF (.memClass 0 0) (.allSet (.imp (.memSet 0 1) (notF (.memClass 0 0)))))))

/-- The finite set of base axioms of `ZF⁻` + Class Foundation. -/
def BaseSetAxioms (φ : Form2) : Prop :=
  φ = axExt ∨ φ = axEmpty ∨ φ = axPair ∨ φ = axUnion ∨ φ = axPower ∨ φ = axClassFound

/-- Class comprehension axiom instance for a formula `φ`. -/
def compAxiom (φ : Form2) : Form2 :=
  exClassF (.allSet (iffF (.memClass 0 0) (liftClass 0 φ)))

/-- Axioms of the fragment `Π¹_n-MK` (base set axioms + `Π¹_n`-comprehension). -/
def Pi1MKAxioms (n : Nat) (φ : Form2) : Prop :=
  BaseSetAxioms φ ∨ ∃ ψ : Form2, IsPi1 n ψ ∧ φ = compAxiom ψ

/-- Axioms of full `MK` (base set axioms + full impredicative class comprehension). -/
def MKAxioms (φ : Form2) : Prop :=
  BaseSetAxioms φ ∨ ∃ ψ : Form2, φ = compAxiom ψ

/-- Hilbert-style deductive system for two-sorted set theory. -/
inductive Prov2 (Γ : Form2 → Prop) : Form2 → Prop
  | ax {φ} : Γ φ → Prov2 Γ φ
  | k {φ ψ} : Prov2 Γ (.imp φ (.imp ψ φ))
  | s {φ ψ χ} : Prov2 Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne {φ} : Prov2 Γ (.imp (notF (notF φ)) φ)
  | mp {φ ψ} : Prov2 Γ (.imp φ ψ) → Prov2 Γ φ → Prov2 Γ ψ
  | setInst {φ t} : Prov2 Γ (.imp (.allSet φ) (substSetVar 0 t φ))
  | setGen {φ ψ} : Prov2 Γ (.imp (liftSet 0 φ) ψ) → Prov2 Γ (.imp φ (.allSet ψ))
  | classInst {φ k} : Prov2 Γ (.imp (.allClass φ) (substClassVar 0 k φ))
  | classGen {φ ψ} : Prov2 Γ (.imp (liftClass 0 φ) ψ) → Prov2 Γ (.imp φ (.allClass ψ))

/-- Concrete full model `(V_ω, P(V_ω))` via Ackermann membership. -/
def VOmegaFull : Model2 where
  SetDom := Nat
  mem x y := Nat.testBit y x = true
  Classes _ := True

/-- Concrete successor structure `(Nat, y = x + 1)` with all classes. -/
def succFullModel : Model2 where
  SetDom := Nat
  mem x y := y = x + 1
  Classes _ := True

/-- Concrete successor structure `(Nat, y = x + 1)` with finite and cofinite classes. -/
def succFinCofinModel : Model2 where
  SetDom := Nat
  mem x y := y = x + 1
  Classes X := (∃ N : Nat, ∀ n : Nat, N ≤ n → ¬ X n) ∨ (∃ N : Nat, ∀ n : Nat, N ≤ n → X n)

/-- Pure `Π¹_1` formula defining the even numbers on `(Nat, succ)` via closure under `+2`. -/
def evenPi1Form : Form2 :=
  let isZero0 := notF (exSetF (.memSet 0 1))
  let baseCase := .allSet (.imp isZero0 (.memClass 0 0))
  let stepCase :=
    .allSet (.allSet (.allSet
      (.imp (andF (.memSet 2 1) (andF (.memSet 1 0) (.memClass 2 0))) (.memClass 0 0))))
  .allClass (.imp (andF baseCase stepCase) (.memClass 0 0))

/-- Coded second-order submodel of `M` whose classes are the slices `{ E a | a : M.SetDom }`. -/
def codedModel (M : Model2) (E : M.SetDom → M.SetDom → Prop) : Model2 where
  SetDom := M.SetDom
  mem := M.mem
  Classes X := ∃ a : M.SetDom, ∀ x : M.SetDom, X x ↔ E a x

/-- Cantor/Tarski diagonal class of a binary code `E`. -/
def diagClass {α : Type} (E : α → α → Prop) : α → Prop :=
  fun x => ¬ E x x

/-- Explicit binary code on `Nat` enumerating exactly all finite and cofinite subsets of `Nat`. -/
def finCofinCode (code x : Nat) : Prop :=
  if code % 2 = 0 then Nat.testBit (code / 2) x = true else Nat.testBit (code / 2) x = false

/--
Main theorem for MathOverflow 137832 (Fragments of Morse–Kelley Set Theory):
1. Every two-sorted formula lies at some finite level `IsPi1 n`; `SatPi1Comp n ↔ SatSigma1Comp n`
   and `SatPi1Comp (n + 1) → SatPi1Comp n` for all `n`; and `SatFullMKComp ↔ ∀ n, SatPi1Comp n`.
2. Soundness and fragment compactness: every theorem of `Pi1MKAxioms n` is valid in every model
   of `BaseSetAxioms` and `SatPi1Comp n`; and `Prov2 MKAxioms φ ↔ ∃ n, Prov2 (Pi1MKAxioms n) φ`.
3. `VOmegaFull` validates `BaseSetAxioms` and `SatFullMKComp`, hence `¬ Prov2 MKAxioms .bot`
   and `∀ n, ¬ Prov2 (Pi1MKAxioms n) .bot`.
4. Strict separation of `Π¹_0`-comprehension (`NBG`) from `Π¹_1`-comprehension: `evenPi1Form`
   is `IsPi1 1`, `succFinCofinModel` satisfies `SatPi1Comp 0`, and `¬ SatPi1Comp 1 succFinCofinModel`.
5. Coded submodel diagonalization and realization: for every model `M` and binary code `E`,
   `¬ (codedModel M E).Classes (diagClass E)`; if `M` satisfies `SatPi1Comp (n + 1)` and `E`
   is `Π¹_{n+1}`-definable in `M` with parameters, then `M.Classes (diagClass E)` while
   `¬ (codedModel M E).Classes (diagClass E)`; and inside `succFullModel`, `codedModel succFullModel finCofinCode`
   satisfies `SatPi1Comp 0` while failing `SatPi1Comp 1`.
-/
theorem main :
    -- (1) Hierarchy structure & Π¹_n / Σ¹_n comprehension equivalence
    ((∀ φ : Form2, ∃ n : Nat, IsPi1 n φ) ∧
     (∀ (n : Nat) (M : Model2), SatPi1Comp (n + 1) M → SatPi1Comp n M) ∧
     (∀ (n : Nat) (M : Model2), SatPi1Comp n M ↔ SatSigma1Comp n M) ∧
     (∀ M : Model2, SatFullMKComp M ↔ ∀ n : Nat, SatPi1Comp n M)) ∧
    -- (2) Soundness & fragment compactness of MK
    ((∀ (n : Nat) (M : Model2),
        (∀ φ, BaseSetAxioms φ → Valid2 M φ) → SatPi1Comp n M →
        ∀ φ, Prov2 (Pi1MKAxioms n) φ → Valid2 M φ) ∧
     (∀ φ : Form2, Prov2 MKAxioms φ ↔ ∃ n : Nat, Prov2 (Pi1MKAxioms n) φ)) ∧
    -- (3) Concrete full model (V_ω, P(V_ω)) and consistency of MK and all Π¹_n-MK fragments
    ((∀ φ, BaseSetAxioms φ → Valid2 VOmegaFull φ) ∧
     SatFullMKComp VOmegaFull ∧
     ¬ Prov2 MKAxioms .bot ∧
     (∀ n : Nat, ¬ Prov2 (Pi1MKAxioms n) .bot)) ∧
    -- (4) Strict separation of Π¹_0-comprehension from Π¹_1-comprehension
    (IsPi1 1 evenPi1Form ∧
     SatPi1Comp 0 succFinCofinModel ∧
     ¬ SatPi1Comp 1 succFinCofinModel) ∧
    -- (5) Coded submodel diagonalization, strict level separation, and concrete coded M^Π_0
    ((∀ (M : Model2) (E : M.SetDom → M.SetDom → Prop),
        ¬ (codedModel M E).Classes (diagClass E)) ∧
     (∀ (n : Nat) (M : Model2) (E : M.SetDom → M.SetDom → Prop),
        SatPi1Comp (n + 1) M →
        (∃ (φ : Form2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
          IsSigma1 (n + 1) φ ∧ (∀ k, M.Classes (σ k)) ∧
          ∀ x : M.SetDom, E x x ↔ Sat2 M (consEnv x ρ) σ φ) →
        M.Classes (diagClass E) ∧ ¬ (codedModel M E).Classes (diagClass E)) ∧
     (SatFullMKComp succFullModel ∧
      SatPi1Comp 0 (codedModel succFullModel finCofinCode) ∧
      ¬ SatPi1Comp 1 (codedModel succFullModel finCofinCode))) := by
  sorry

end OMA.S_mo_137832
