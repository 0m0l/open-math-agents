import Mathlib.Logic.Equiv.Defs

/-!
MO-279033: If H is an atomic, unit-cancellative monoid such that the set of atoms
of H is finite up to associates, then H is BF.
https://mathoverflow.net/questions/279033/if-h-is-an-atomic-unit-cancellative-monoid-such-that-the-set-of-atoms-of-h-is
-/

namespace OMA.S_mo_279033

structure MonoidStruct where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

def IsUnit (H : MonoidStruct) (u : H.Carrier) : Prop :=
  ∃ v : H.Carrier, H.mul u v = H.one ∧ H.mul v u = H.one

def IsAtom (H : MonoidStruct) (a : H.Carrier) : Prop :=
  ¬ IsUnit H a ∧ ∀ x y : H.Carrier, a = H.mul x y → IsUnit H x ∨ IsUnit H y

def IsAssociate (H : MonoidStruct) (a b : H.Carrier) : Prop :=
  ∃ u v : H.Carrier, IsUnit H u ∧ IsUnit H v ∧ a = H.mul (H.mul u b) v

def listProd (H : MonoidStruct) : List H.Carrier → H.Carrier
  | [] => H.one
  | a :: as => H.mul a (listProd H as)

def HasFactorizationOfLength (H : MonoidStruct) (x : H.Carrier) (k : Nat) : Prop :=
  k ≥ 1 ∧ ∃ l : List H.Carrier, l.length = k ∧ (∀ a ∈ l, IsAtom H a) ∧ listProd H l = x

def IsAtomic (H : MonoidStruct) : Prop :=
  ∀ x : H.Carrier, ¬ IsUnit H x → ∃ k : Nat, HasFactorizationOfLength H x k

def IsBF (H : MonoidStruct) : Prop :=
  ∀ x : H.Carrier, ¬ IsUnit H x →
    (∃ k : Nat, HasFactorizationOfLength H x k) ∧
    (∃ B : Nat, ∀ k : Nat, HasFactorizationOfLength H x k → k ≤ B)

def IsUnitCancellative (H : MonoidStruct) : Prop :=
  ∀ x y : H.Carrier, (H.mul x y = x ∨ H.mul y x = x) → IsUnit H y

def AtomsFiniteUpToAssociates (H : MonoidStruct) : Prop :=
  ∃ S : List H.Carrier, ∀ a : H.Carrier, IsAtom H a → ∃ s ∈ S, IsAssociate H a s

theorem main :
    ∃ H : MonoidStruct,
      IsAtomic H ∧
      IsUnitCancellative H ∧
      AtomsFiniteUpToAssociates H ∧
      ¬ IsBF H := by
  sorry

end OMA.S_mo_279033
