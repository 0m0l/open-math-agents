import Mathlib

/-!
# Conservativity of the theory of small sets

Source: https://mathoverflow.net/questions/509414

Question 1 asks whether the displayed theory, with the transitive-set induction axiom,
is conservative over choice-free Zermelo set theory with atoms and Foundation when
sentences are interpreted in the objects satisfying the smallness predicate.
Question 2 asks whether adding a single axiom can make this interpretation
conservative over ZFA.

We state the negative answers using first-order semantic consequence, which agrees
with derivability by completeness. The small-domain interpretation restricts both
membership and the atom predicate. For Question 2 we allow any additional condition
on models, which includes the truth of any single sentence and also covers
extensions of the signature via reducts.

The source's left relative dual projection is unrestricted in its first coordinate.
The displayed axioms already yield a universal set and then a Russell set.
The contradiction uses only the basic operations, so it applies to the theory
with or without transitive-set induction. Atoms are allowed but are not required
to exist, as in the post's displayed axioms.
-/

namespace OMA.S_mo_509414

open FirstOrder

inductive BaseRelation : ℕ → Type
  | atom : BaseRelation 1
  | mem : BaseRelation 2

def baseLanguage : Language := ⟨fun _ => Empty, BaseRelation⟩

structure SetStructure where
  Carrier : Type 1
  atom : Carrier → Prop
  mem : Carrier → Carrier → Prop

def SetStructure.interpretation (M : SetStructure) : baseLanguage.Structure M.Carrier where
  funMap := by
    intro n f
    exact Empty.elim f
  RelMap := by
    intro n r v
    cases r with
    | atom => exact M.atom (v 0)
    | mem => exact M.mem (v 0) (v 1)

def SetStructure.realize (M : SetStructure) {α : Type}
    (φ : baseLanguage.Formula α) (v : α → M.Carrier) : Prop :=
  letI := M.interpretation
  φ.Realize v

def SetStructure.satisfies (M : SetStructure) (σ : baseLanguage.Sentence) : Prop :=
  M.realize σ Empty.elim

def SetStructure.subset (M : SetStructure) (x y : M.Carrier) : Prop :=
  ∀ z, M.mem z x → M.mem z y

def SetStructure.isEmptySet (M : SetStructure) (a : M.Carrier) : Prop :=
  ¬ M.atom a ∧ ∀ z, ¬ M.mem z a

def SetStructure.isSuccessor (M : SetStructure) (b a : M.Carrier) : Prop :=
  ¬ M.atom b ∧ ∀ z, M.mem z b ↔ M.mem z a ∨ z = a

/-- Semantic forms of the choice-free Zermelo axioms with atoms and Foundation.
The separation field ranges over first-order formulas with finitely many parameters. -/
structure IsZermelo (M : SetStructure) : Prop where
  atomsEmpty : ∀ a, M.atom a → ∀ z, ¬ M.mem z a
  extensionality : ∀ a b, ¬ M.atom a → ¬ M.atom b →
    (∀ z, M.mem z a ↔ M.mem z b) → a = b
  emptySet : ∃ a, M.isEmptySet a
  pairing : ∀ a b, ∃ p, ¬ M.atom p ∧ ∀ z, M.mem z p ↔ z = a ∨ z = b
  union : ∀ a, ¬ M.atom a → ∃ s, ¬ M.atom s ∧
    ∀ z, M.mem z s ↔ ∃ b, M.mem b a ∧ M.mem z b
  powerSet : ∀ a, ¬ M.atom a → ∃ p, ¬ M.atom p ∧
    ∀ z, M.mem z p ↔ ¬ M.atom z ∧ M.subset z a
  infinity : ∃ i, ¬ M.atom i ∧ (∃ e, M.isEmptySet e ∧ M.mem e i) ∧
    ∀ a, M.mem a i → ∃ b, M.isSuccessor b a ∧ M.mem b i
  separation : ∀ (n : ℕ) (φ : baseLanguage.Formula (Option (Fin n)))
    (v : Fin n → M.Carrier) a, ¬ M.atom a → ∃ b, ¬ M.atom b ∧
      ∀ z, M.mem z b ↔ M.mem z a ∧ M.realize φ (fun x => x.elim z v)
  foundation : ∀ a, (∃ z, M.mem z a) →
    ∃ b, M.mem b a ∧ ∀ z, M.mem z a → ¬ M.mem z b

def replacementAssignment {D : Type 1} {n : ℕ} (v : Fin n → D) (a b : D) :
    Option (Option (Fin n)) → D :=
  fun x => x.elim a (fun y => y.elim b v)

/-- ZFA without choice, expressed by adding Replacement to the Zermelo axioms. -/
structure IsZFA (M : SetStructure) : Prop extends IsZermelo M where
  replacement : ∀ (n : ℕ) (φ : baseLanguage.Formula (Option (Option (Fin n))))
    (v : Fin n → M.Carrier) a, ¬ M.atom a →
    (∀ x, M.mem x a → ∃! y, M.realize φ (replacementAssignment v x y)) →
    ∃ b, ¬ M.atom b ∧ ∀ y, M.mem y b ↔
      ∃ x, M.mem x a ∧ M.realize φ (replacementAssignment v x y)

structure SmallSetStructure extends SetStructure where
  small : Carrier → Prop
  emptySet : Carrier
  omega : Carrier
  singleton : Carrier → Carrier
  unorderedPair : Carrier → Carrier → Carrier
  orderedPair : Carrier → Carrier → Carrier
  union : Carrier → Carrier → Carrier
  inter : Carrier → Carrier → Carrier
  pseudocomplement : Carrier → Carrier → Carrier → Carrier
  product : Carrier → Carrier → Carrier
  associate : Carrier → Carrier
  transpose : Carrier → Carrier
  innerTranspose : Carrier → Carrier
  project : Carrier → Carrier
  dualProject : Carrier → Carrier → Carrier
  restrictAtoms : Carrier → Carrier
  restrictSets : Carrier → Carrier
  equalityTable : Carrier → Carrier
  membershipTable : Carrier → Carrier

/-- The sets are exactly the objects that are not atoms. This makes each object
exactly one of atom or set by definition. -/
def SmallSetStructure.isSet (M : SmallSetStructure) (x : M.Carrier) : Prop :=
  ¬ M.atom x

def SmallSetStructure.defines (M : SmallSetStructure) (a : M.Carrier)
    (p : M.Carrier → Prop) : Prop :=
  M.isSet a ∧ ∀ z, M.mem z a ↔ p z

def SmallSetStructure.inductiveSet (M : SmallSetStructure) (x : M.Carrier) : Prop :=
  M.mem M.emptySet x ∧ ∀ y, M.mem y x → M.mem (M.union y (M.singleton y)) x

structure BasicAxioms (M : SmallSetStructure) : Prop where
  atomsEmpty : ∀ x, M.atom x → ∀ y, ¬ M.mem y x
  extensionality : ∀ x y, M.isSet x → M.isSet y →
    (∀ z, M.mem z x ↔ M.mem z y) → x = y
  emptySet : M.defines M.emptySet (fun _ => False)
  singleton : ∀ x, M.defines (M.singleton x) (fun y => y = x)
  unorderedPair : ∀ x y, M.defines (M.unorderedPair x y) (fun z => z = x ∨ z = y)
  orderedPair : ∀ x y, M.isSet (M.orderedPair x y)
  orderedPairInjective : ∀ a b c d, M.orderedPair a b = M.orderedPair c d → a = c ∧ b = d
  union : ∀ x y, M.defines (M.union x y) (fun z => M.mem z x ∨ M.mem z y)
  inter : ∀ x y, M.defines (M.inter x y) (fun z => M.mem z x ∧ M.mem z y)
  pseudocomplement : ∀ x y t, M.defines (M.pseudocomplement x y t)
    (fun z => (M.mem z x → M.mem z y) ∧ M.mem z t)
  product : ∀ x y, M.defines (M.product x y)
    (fun z => ∃ a b, z = M.orderedPair a b ∧ M.mem a x ∧ M.mem b y)
  associate : ∀ x, M.defines (M.associate x)
    (fun z => ∃ a b c, z = M.orderedPair a (M.orderedPair b c) ∧
      M.mem (M.orderedPair (M.orderedPair a b) c) x)
  transpose : ∀ x, M.defines (M.transpose x)
    (fun z => ∃ a b, z = M.orderedPair b a ∧ M.mem (M.orderedPair a b) x)
  innerTranspose : ∀ x, M.defines (M.innerTranspose x)
    (fun z => ∃ a b c, z = M.orderedPair (M.orderedPair b a) c ∧
      M.mem (M.orderedPair (M.orderedPair a b) c) x)
  project : ∀ x, M.defines (M.project x) (fun a => ∃ b, M.mem (M.orderedPair a b) x)
  dualProject : ∀ x y, M.defines (M.dualProject x y)
    (fun a => ∀ b, M.mem (M.orderedPair a b) y → M.mem (M.orderedPair a b) x)
  restrictAtoms : ∀ x, M.defines (M.restrictAtoms x) (fun y => M.mem y x ∧ M.atom y)
  restrictSets : ∀ x, M.defines (M.restrictSets x) (fun y => M.mem y x ∧ M.isSet y)
  equalityTable : ∀ x, M.defines (M.equalityTable x)
    (fun z => ∃ a, z = M.orderedPair a a ∧ M.mem a x)
  membershipTable : ∀ x, M.defines (M.membershipTable x)
    (fun z => ∃ a b, z = M.orderedPair a b ∧ M.mem a b ∧ M.mem b x)

structure SmallAxioms (M : SmallSetStructure) : Prop extends BasicAxioms M where
  omegaInductive : M.inductiveSet M.omega
  omegaMinimal : ∀ x, M.inductiveSet x → M.toSetStructure.subset M.omega x
  atomsSmall : ∀ x, M.atom x → M.small x
  elementsSmall : ∀ x y, M.mem x y → M.small y → M.small x
  subsetsSmall : ∀ x y, M.toSetStructure.subset x y → M.small y → M.small x
  emptySmall : M.small M.emptySet
  omegaSmall : M.small M.omega
  unarySmall : ∀ x, M.small x →
    M.small (M.singleton x) ∧ M.small (M.associate x) ∧ M.small (M.transpose x) ∧
    M.small (M.innerTranspose x) ∧ M.small (M.project x) ∧ M.small (M.restrictAtoms x) ∧
    M.small (M.restrictSets x) ∧ M.small (M.equalityTable x) ∧ M.small (M.membershipTable x)
  binarySmall : ∀ x y, M.small x → M.small y →
    M.small (M.unorderedPair x y) ∧ M.small (M.orderedPair x y) ∧ M.small (M.union x y) ∧
    M.small (M.inter x y) ∧ M.small (M.product x y) ∧ M.small (M.dualProject x y)
  ternarySmall : ∀ x y t, M.small x → M.small y → M.small t →
    M.small (M.pseudocomplement x y t)
  powersetsSmall : ∀ x, M.small x →
    ∃ w, M.small w ∧ ∀ y, M.mem y w ↔ M.isSet y ∧ M.toSetStructure.subset y x
  smallUniverse : ∃ u, M.defines u M.small

def TransitiveInduction (M : SmallSetStructure) : Prop :=
  ∀ x y, (∀ z, M.mem z x → M.toSetStructure.subset z x) →
    (∀ z, M.toSetStructure.subset z y → M.mem z x → M.mem z y) →
      M.toSetStructure.subset x y

def SmallSetStructure.smallReduct (M : SmallSetStructure) : SetStructure where
  Carrier := {x : M.Carrier // M.small x}
  atom x := M.atom x.val
  mem x y := M.mem x.val y.val

/-- Every base-language sentence true in the small domains of all models of the
extension is already true in every model of the base theory. -/
def Conservative (Base : SetStructure → Prop) (Extension : SmallSetStructure → Prop) : Prop :=
  ∀ σ : baseLanguage.Sentence,
    (∀ M, Extension M → M.smallReduct.satisfies σ) →
      ∀ N, Base N → N.satisfies σ

theorem main :
    (¬ Conservative IsZermelo (fun M => SmallAxioms M ∧ TransitiveInduction M)) ∧
    (∀ Extra : SmallSetStructure → Prop,
      ¬ Conservative IsZFA (fun M => SmallAxioms M ∧ TransitiveInduction M ∧ Extra M)) := by
  sorry

end OMA.S_mo_509414
