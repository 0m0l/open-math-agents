import Mathlib

/-!
# Ackermann set theory without extensionality?

Source: https://mathoverflow.net/questions/430141
Credit: @bufoproover

Scott showed that ZF without regularity is interpretable in ZF without
regularity or extensionality. Is Ackermann set theory interpretable in
Ackermann set theory without extensionality?

Here Ackermann set theory means the original theory A, not A with regularity
added. The one-sorted language has logical equality, binary membership, and
unary sethood. Object quantifiers range over all classes unless explicitly
restricted to sets. Extensionality says that classes with the same members are
equal. Heredity says that a member or subclass of a set is a set, where subclass
means inclusion of members. The interpreting theory omits only extensionality
and retains logical equality.

Class comprehension allows any formula in the full language with arbitrary
class parameters. If all classes satisfying the formula are sets, there is a
class whose members are exactly those classes. The Ackermann set comprehension
scheme uses formulas without the sethood symbol and requires all parameters
to be sets. If all classes satisfying such a formula are sets, there is a set
whose members are exactly those classes. Both schemes allow any finite number
`n` of parameters, including zero. The candidate member is indexed by `none`,
and the parameters by `some i` for `i : Fin n`.

An interpretation consists of four fixed first-order formulas without model
parameters, defining the domain, translated equality, translated membership,
and translated sethood. Domain elements are tuples of a fixed positive length
`k`, indexed by `Fin k`. Binary formulas use two disjoint copies of `Fin k`,
with the first copy indexing the first argument. In every model of the
interpreting theory the quotient domain must be nonempty, membership and
sethood must descend to it, and the resulting structure must satisfy all of A.
The quotient is specified by a surjection whose fibers are exactly the
translated equality classes.
-/

namespace OMA.S_mo_430141

open FirstOrder

abbrev classLanguage (withSethood : Bool) : Language where
  Functions := fun _ => Empty
  Relations := fun
    | 1 => if withSethood then Unit else Empty
    | 2 => Unit
    | _ => Empty

def classStructure (withSethood : Bool) {M : Type*}
    (isSet : M → Prop) (mem : M → M → Prop) :
    (classLanguage withSethood).Structure M where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := by
    intro n _
    cases n with
    | zero => exact fun _ => False
    | succ n =>
      cases n with
      | zero => exact fun v => isSet (v 0)
      | succ n =>
        cases n with
        | zero => exact fun v => mem (v 0) (v 1)
        | succ _ => exact fun _ => False

def realizes (withSethood : Bool) {M : Type*} {α : Type}
    (isSet : M → Prop) (mem : M → M → Prop)
    (φ : (classLanguage withSethood).Formula α) (v : α → M) : Prop :=
  letI : (classLanguage withSethood).Structure M :=
    classStructure withSethood isSet mem
  φ.Realize v

def schemeAssignment {M : Type*} {n : ℕ} (a : Fin n → M) (x : M) :
    Option (Fin n) → M
  | none => x
  | some i => a i

def AckermannModel (withExtensionality : Bool) {M : Type*}
    (isSet : M → Prop) (mem : M → M → Prop) : Prop :=
  Nonempty M ∧
  (withExtensionality = true →
    ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) ∧
  (∀ x y, isSet y → (mem x y ∨ (∀ z, mem z x → mem z y)) → isSet x) ∧
  (∀ (n : ℕ) (φ : (classLanguage true).Formula (Option (Fin n))) (a : Fin n → M),
    (∀ x, realizes true isSet mem φ (schemeAssignment a x) → isSet x) →
    ∃ c, ∀ x, mem x c ↔ realizes true isSet mem φ (schemeAssignment a x)) ∧
  (∀ (n : ℕ) (φ : (classLanguage false).Formula (Option (Fin n))) (a : Fin n → M),
    (∀ i, isSet (a i)) →
    (∀ x, realizes false isSet mem φ (schemeAssignment a x) → isSet x) →
    ∃ c, isSet c ∧
      ∀ x, mem x c ↔ realizes false isSet mem φ (schemeAssignment a x))

def IsAckermannInterpretation.{u} (k : ℕ)
    (domain sethood : (classLanguage true).Formula (Fin k))
    (equality membership : (classLanguage true).Formula (Fin k ⊕ Fin k)) : Prop :=
  ∀ (M : Type u) (isSet : M → Prop) (mem : M → M → Prop),
    AckermannModel false isSet mem →
    let D := {a : Fin k → M // realizes true isSet mem domain a}
    ∃ (N : Type u) (isSetN : N → Prop) (memN : N → N → Prop) (q : D → N),
      Function.Surjective q ∧
      (∀ a b : D, q a = q b ↔
        realizes true isSet mem equality (Sum.elim a.val b.val)) ∧
      (∀ a b : D, memN (q a) (q b) ↔
        realizes true isSet mem membership (Sum.elim a.val b.val)) ∧
      (∀ a : D, isSetN (q a) ↔ realizes true isSet mem sethood a.val) ∧
      AckermannModel true isSetN memN

theorem main :
    ∃ (k : ℕ) (domain sethood : (classLanguage true).Formula (Fin k))
      (equality membership : (classLanguage true).Formula (Fin k ⊕ Fin k)),
      0 < k ∧ IsAckermannInterpretation k domain sethood equality membership := by
  sorry

end OMA.S_mo_430141
