import Mathlib

/-!
# MathOverflow 417426: Interpreting NBG minus Power Set without Extensionality

Source: https://mathoverflow.net/questions/417426

Question (Frode Alfson Bjørdal): Does NBG set theory minus power set minus extensionality
interpret NBG set theory minus power set? May R. O. Gandy's (1959) relative interpretation
of NBG in NBG minus extensionality be extended to NBG minus the power set axiom?

## Formalization

We formalize one-sorted von Neumann-Bernays-Gödel set theory without the Power Set axiom
(`NBG⁻`) and without Extensionality (`NBG⁻ - Ext`) in the pure first-order language of
membership (`∈`, `=`), using de Bruijn indices for clean, capture-free substitution:

* `ClassStruct`: a model `(C, mem)` of one-sorted set/class theory, where a class `x` is a
  set (`IsSet x`) iff `∃ Y, mem x Y`.
* `Formula`: full first-order `{∈, =}`-formulas (`all` quantifies over all classes).
* `PredFormula`: predicative `{∈, =}`-formulas (`allSet` quantifies only over sets, while
  free variables may hold arbitrary class parameters).
* `ModelsNBGMinusNoExt`: Pairing, Union, Infinity, Foundation (for all classes), Predicative
  Class Comprehension (for all `PredFormula`s with arbitrary class parameters), Separation
  (intersection of a class with a set is a set), and Collection (predicative bounding, the
  standard `ZF⁻`/`NBG⁻` replacement/bounding schema).
* `ModelsNBGMinus`: `ModelsNBGMinusNoExt` together with full Extensionality (for all classes)
  and Predicative Replacement.
* `ModelsNBGMinusReplNoExt` and `HasGlobalWO`: Gödel's formulation with Predicative
  Replacement (without assuming Collection) plus a global class well-ordering of sets
  (Axiom E / Limitation of Size).
* `Interpretation`: a parameter-free syntactic relative interpretation given by two
  first-order formulas `eqF` and `memF` with free variables in `{0, 1}` (`ClosedAt 2`),
  inducing a syntactic translation `translate : Formula → Formula` and, whenever `eqF` and
  `memF` form a congruence on `M`, the interpreted quotient structure `quotStruct M h`.

`main` asserts the existence of a single parameter-free syntactic interpretation `I` that
interprets `NBG⁻` in `NBG⁻ - Ext` (without Choice or set abstracts) and simultaneously
interprets `NBG⁻ + GlobalWO` in `NBG⁻(Replacement) + GlobalWO - Ext`.
-/

namespace OMA.S_mo_417426

/-- Prepend a value at de Bruijn index `0`, shifting existing indices by `1`. -/
def consEnv {α : Type*} (a : α) (ρ : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => ρ n

/-- One-sorted structure `(C, mem)` for NBG class/set theory. -/
structure ClassStruct : Type 1 where
  /-- Domain of classes. -/
  C : Type
  /-- Membership relation. -/
  mem : C → C → Prop

/-- A class is a set iff it belongs to some class. -/
def ClassStruct.IsSet (M : ClassStruct) (x : M.C) : Prop :=
  ∃ Y : M.C, M.mem x Y

/-- `e` is a set with no elements. -/
def ClassStruct.IsZero (M : ClassStruct) (e : M.C) : Prop :=
  M.IsSet e ∧ ∀ z : M.C, ¬ M.mem z e

/-- `y` is a set whose elements are those of `x` together with `x`. -/
def ClassStruct.IsSucc (M : ClassStruct) (y x : M.C) : Prop :=
  M.IsSet y ∧ ∀ z : M.C, M.mem z y ↔ M.mem z x ∨ z = x

/-- `u` is a singleton set `{a}`. -/
def ClassStruct.IsSingleton (M : ClassStruct) (u a : M.C) : Prop :=
  M.IsSet u ∧ ∀ z : M.C, M.mem z u ↔ z = a

/-- `v` is an unordered pair set `{a, b}`. -/
def ClassStruct.IsUPair (M : ClassStruct) (v a b : M.C) : Prop :=
  M.IsSet v ∧ ∀ z : M.C, M.mem z v ↔ z = a ∨ z = b

/-- `p` is a Kuratowski ordered pair `{{a}, {a, b}}` for `(a, b)`. -/
def ClassStruct.IsKPair (M : ClassStruct) (p a b : M.C) : Prop :=
  M.IsSet p ∧ ∃ u v : M.C,
    M.IsUPair p u v ∧ M.IsSingleton u a ∧ M.IsUPair v a b

/-- Full first-order `{∈, =}`-formulas in de Bruijn representation. -/
inductive Formula : Type
  | mem (x y : ℕ) : Formula
  | eq (x y : ℕ) : Formula
  | falsum : Formula
  | imp (φ ψ : Formula) : Formula
  | all (φ : Formula) : Formula

/-- Semantics of full first-order `{∈, =}`-formulas in `M`. -/
def Formula.eval (M : ClassStruct) (ρ : ℕ → M.C) : Formula → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .eq x y => ρ x = ρ y
  | .falsum => False
  | .imp φ ψ => φ.eval M ρ → ψ.eval M ρ
  | .all φ => ∀ a : M.C, φ.eval M (consEnv a ρ)

/-- Every free variable of `φ` is strictly less than `k`. -/
def Formula.ClosedAt (k : ℕ) : Formula → Prop
  | .mem x y => x < k ∧ y < k
  | .eq x y => x < k ∧ y < k
  | .falsum => True
  | .imp φ ψ => φ.ClosedAt k ∧ ψ.ClosedAt k
  | .all φ => φ.ClosedAt (k + 1)

/-- Variable remapping for instantiating free variables `0, 1` with `x, y` at depth `d`. -/
def mapVar2 (d x y v : ℕ) : ℕ :=
  if v < d then v
  else if v = d then x + d
  else if v = d + 1 then y + d
  else v

/-- Instantiate free variables `0` and `1` of a `ClosedAt 2` formula with `x` and `y`. -/
def Formula.subst2 (d x y : ℕ) : Formula → Formula
  | .mem u v => .mem (mapVar2 d x y u) (mapVar2 d x y v)
  | .eq u v => .eq (mapVar2 d x y u) (mapVar2 d x y v)
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.subst2 d x y) (ψ.subst2 d x y)
  | .all φ => .all (φ.subst2 (d + 1) x y)

/-- Predicative `{∈, =}`-formulas whose quantifiers range strictly over sets. -/
inductive PredFormula : Type
  | mem (x y : ℕ) : PredFormula
  | eq (x y : ℕ) : PredFormula
  | falsum : PredFormula
  | imp (φ ψ : PredFormula) : PredFormula
  | allSet (φ : PredFormula) : PredFormula

/-- Semantics of predicative formulas in `M` (`allSet` ranges over sets only). -/
def PredFormula.eval (M : ClassStruct) (ρ : ℕ → M.C) : PredFormula → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .eq x y => ρ x = ρ y
  | .falsum => False
  | .imp φ ψ => φ.eval M ρ → ψ.eval M ρ
  | .allSet φ => ∀ a : M.C, M.IsSet a → φ.eval M (consEnv a ρ)

/-- Pairing axiom for sets. -/
def HasPairing (M : ClassStruct) : Prop :=
  ∀ a b : M.C, M.IsSet a → M.IsSet b → ∃ p : M.C, M.IsUPair p a b

/-- Union axiom for sets. -/
def HasUnion (M : ClassStruct) : Prop :=
  ∀ a : M.C, M.IsSet a →
    ∃ u : M.C, M.IsSet u ∧ ∀ z : M.C, M.mem z u ↔ ∃ y : M.C, M.mem y a ∧ M.mem z y

/-- Infinity axiom (existence of an inductive set). -/
def HasInfinity (M : ClassStruct) : Prop :=
  ∃ I : M.C, M.IsSet I ∧
    (∃ e : M.C, M.mem e I ∧ M.IsZero e) ∧
    (∀ x : M.C, M.mem x I → ∃ y : M.C, M.mem y I ∧ M.IsSucc y x)

/-- Foundation (Regularity) for all nonempty classes. -/
def HasFoundation (M : ClassStruct) : Prop :=
  ∀ X : M.C, (∃ x : M.C, M.mem x X) →
    ∃ x : M.C, M.mem x X ∧ ∀ y : M.C, M.mem y x → ¬ M.mem y X

/-- Predicative Class Comprehension for all set-quantified formulas with class parameters. -/
def HasPredComp (M : ClassStruct) : Prop :=
  ∀ (φ : PredFormula) (ρ : ℕ → M.C),
    ∃ Y : M.C, ∀ a : M.C, M.mem a Y ↔ M.IsSet a ∧ φ.eval M (consEnv a ρ)

/-- Separation: the intersection of any class with any set is a set. -/
def HasSeparation (M : ClassStruct) : Prop :=
  ∀ a X : M.C, M.IsSet a →
    ∃ b : M.C, M.IsSet b ∧ ∀ z : M.C, M.mem z b ↔ M.mem z a ∧ M.mem z X

/-- Predicative Collection (bounding schema, standard in `ZF⁻` / `NBG⁻`). -/
def HasCollection (M : ClassStruct) : Prop :=
  ∀ (φ : PredFormula) (ρ : ℕ → M.C) (a : M.C), M.IsSet a →
    (∀ u : M.C, M.mem u a → ∃ v : M.C, M.IsSet v ∧ φ.eval M (consEnv v (consEnv u ρ))) →
    ∃ b : M.C, M.IsSet b ∧
      ∀ u : M.C, M.mem u a → ∃ v : M.C, M.mem v b ∧ φ.eval M (consEnv v (consEnv u ρ))

/-- Predicative Replacement (for strictly functional predicative relations). -/
def HasReplacement (M : ClassStruct) : Prop :=
  ∀ (φ : PredFormula) (ρ : ℕ → M.C) (a : M.C), M.IsSet a →
    (∀ u : M.C, M.mem u a → ∀ v₁ v₂ : M.C, M.IsSet v₁ → M.IsSet v₂ →
      φ.eval M (consEnv v₁ (consEnv u ρ)) →
      φ.eval M (consEnv v₂ (consEnv u ρ)) → v₁ = v₂) →
    ∃ b : M.C, M.IsSet b ∧ ∀ v : M.C, M.mem v b ↔
      ∃ u : M.C, M.mem u a ∧ M.IsSet v ∧ φ.eval M (consEnv v (consEnv u ρ))

/-- Full Extensionality for all classes (and hence all sets). -/
def HasExtensionality (M : ClassStruct) : Prop :=
  ∀ X Y : M.C, (∀ z : M.C, M.mem z X ↔ M.mem z Y) → X = Y

/-- Global class well-ordering of all sets (Gödel's Axiom E / Limitation of Size). -/
def HasGlobalWO (M : ClassStruct) : Prop :=
  ∃ W : M.C,
    let lt := fun x y : M.C => ∃ p : M.C, M.mem p W ∧ M.IsKPair p x y
    (∀ x : M.C, M.IsSet x → ¬ lt x x) ∧
    (∀ x y z : M.C, M.IsSet x → M.IsSet y → M.IsSet z → lt x y → lt y z → lt x z) ∧
    (∀ x y : M.C, M.IsSet x → M.IsSet y → lt x y ∨ x = y ∨ lt y x) ∧
    (∀ C : M.C, (∃ x : M.C, M.mem x C) →
      ∃ x : M.C, M.mem x C ∧ ∀ y : M.C, M.mem y C → ¬ lt y x)

/-- NBG minus Power Set minus Extensionality (with Collection). -/
def ModelsNBGMinusNoExt (M : ClassStruct) : Prop :=
  HasPairing M ∧ HasUnion M ∧ HasInfinity M ∧ HasFoundation M ∧
    HasPredComp M ∧ HasSeparation M ∧ HasCollection M

/-- NBG minus Power Set minus Extensionality (with Replacement only, without Collection). -/
def ModelsNBGMinusReplNoExt (M : ClassStruct) : Prop :=
  HasPairing M ∧ HasUnion M ∧ HasInfinity M ∧ HasFoundation M ∧
    HasPredComp M ∧ HasSeparation M ∧ HasReplacement M

/-- NBG minus Power Set (with Extensionality, Collection, and Replacement). -/
def ModelsNBGMinus (M : ClassStruct) : Prop :=
  ModelsNBGMinusNoExt M ∧ HasReplacement M ∧ HasExtensionality M

/-- Parameter-free syntactic relative interpretation of `{∈, =}` into `{∈, =}`. -/
structure Interpretation : Type where
  /-- Binary formula interpreting equality (`0` and `1` free). -/
  eqF : Formula
  /-- Binary formula interpreting membership (`0` and `1` free). -/
  memF : Formula

/-- Syntactic formula translation induced by `I`. -/
def Interpretation.translate (I : Interpretation) : Formula → Formula
  | .mem x y => I.memF.subst2 0 x y
  | .eq x y => I.eqF.subst2 0 x y
  | .falsum => .falsum
  | .imp φ ψ => .imp (I.translate φ) (I.translate ψ)
  | .all φ => .all (I.translate φ)

/-- Interpreted equality relation on `M`. -/
def Interpretation.eqRel (I : Interpretation) (M : ClassStruct) (x y : M.C) : Prop :=
  I.eqF.eval M (consEnv x (consEnv y (fun _ => x)))

/-- Interpreted membership relation on `M`. -/
def Interpretation.memRel (I : Interpretation) (M : ClassStruct) (x y : M.C) : Prop :=
  I.memF.eval M (consEnv x (consEnv y (fun _ => x)))

/-- `I.eqRel M` is an equivalence relation and `I.memRel M` respects it. -/
def Interpretation.IsCongruence (I : Interpretation) (M : ClassStruct) : Prop :=
  Equivalence (I.eqRel M) ∧
    ∀ x₁ x₂ y₁ y₂ : M.C, I.eqRel M x₁ x₂ → I.eqRel M y₁ y₂ →
      (I.memRel M x₁ y₁ ↔ I.memRel M x₂ y₂)

/-- The interpreted quotient structure `M / eqRel` with lifted membership `memRel`. -/
def Interpretation.quotStruct (I : Interpretation) (M : ClassStruct)
    (h : I.IsCongruence M) : ClassStruct where
  C := Quot (I.eqRel M)
  mem := Quot.lift₂ (I.memRel M)
    (fun a _ _ hb => propext (h.2 a a _ _ (h.1.refl a) hb))
    (fun _ _ b ha => propext (h.2 _ _ b b ha (h.1.refl b)))

/-- MathOverflow 417426: NBG minus Power Set minus Extensionality interprets NBG minus
Power Set via a single parameter-free syntactic first-order interpretation (both in the
Collection-based formulation without Choice and in Gödel's Replacement + Global Well-Ordering
formulation). -/
theorem main :
    ∃ I : Interpretation,
      I.eqF.ClosedAt 2 ∧ I.memF.ClosedAt 2 ∧
      (∀ M : ClassStruct, ModelsNBGMinusNoExt M →
        ∃ h : I.IsCongruence M,
          ModelsNBGMinus (I.quotStruct M h) ∧
          ∀ (φ : Formula) (ρ : ℕ → M.C),
            φ.eval (I.quotStruct M h) (fun n => Quot.mk (I.eqRel M) (ρ n)) ↔
            (I.translate φ).eval M ρ) ∧
      (∀ M : ClassStruct, ModelsNBGMinusReplNoExt M → HasGlobalWO M →
        ∃ h : I.IsCongruence M,
          ModelsNBGMinus (I.quotStruct M h) ∧
          HasGlobalWO (I.quotStruct M h) ∧
          ∀ (φ : Formula) (ρ : ℕ → M.C),
            φ.eval (I.quotStruct M h) (fun n => Quot.mk (I.eqRel M) (ρ n)) ↔
            (I.translate φ).eval M ρ) := by
  sorry

end OMA.S_mo_417426
