import Mathlib.Init

/-!
# Global Generic Arthur Packets and Globally Generic Representations (mo-355552)

Formalizes the Arthur multiplicity formula mechanism governing whether a global
generic Arthur packet Pi_psi (for a quasi-split unitary group U(N), as in Mok
and Kaletha-Minguez-Shin-White) consists solely of globally generic automorphic
representations:

1. **Component Group Exponent-2 Law & Generic Admissibility**: For a discrete
   generic A-parameter psi with elementary abelian 2-group dual component group
   S_psi^ = (Z/2Z)^m (trivial Arthur sign character epsilon_psi = 1), pointwise
   XOR multiplication forms an exponent-2 abelian group, and every globally
   generic tuple (trivial local character at every place, per Shahidi's
   parametrization) automatically satisfies Arthur's global multiplicity
   condition.
2. **Negative Answer for Non-Simple Generic A-Parameters (m >= 1, n >= 2)**:
   Whenever the component group is non-trivial (m >= 1) and at least n >= 2
   places carry non-trivial local L-packets, there exists an automorphic
   representation in Pi_psi satisfying Arthur's global multiplicity formula
   (product of local characters equals 1) that is NOT globally generic.
3. **Sharp Boundary Rigidity (Simple Parameter m = 0 or Single Place n <= 1)**:
   If m = 0 (trivial component group), every tuple in the packet is globally
   generic; if at most one place can be non-trivial (length <= 1), Arthur's
   multiplicity condition forces global genericity.
4. **Exact Global Multiplicity Bijection (Last-Place Uniqueness)**: For any
   prefix of local characters at n - 1 places, there is a unique completing
   local character at the n-th place satisfying Arthur's multiplicity formula
   (giving 2^{m(n-1)} automorphic members vs. 1 globally generic member).
-/

namespace OMA.S_mo_355552

/-- Pointwise multiplication on the dual Arthur component group `(Z/2Z)^m`. -/
def charMul {m : Nat} (a b : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (a i) (b i)

/-- The trivial character `1` in `(Z/2Z)^m` (corresponding to the locally generic
representation in each local L-packet). -/
def charOne (m : Nat) : Fin m → Bool :=
  fun _ => false

/-- Global product of local characters across a finite list of places. -/
def globalProd {m : Nat} : List (Fin m → Bool) → (Fin m → Bool)
  | [] => charOne m
  | η :: rest => charMul η (globalProd rest)

/-- Arthur's global multiplicity condition for a generic discrete A-parameter
(where the Arthur sign character `epsilon_psi` is trivial): the product of all
local characters equals `1`. -/
def SatisfiesArthurMult {m : Nat} (etas : List (Fin m → Bool)) : Prop :=
  globalProd etas = charOne m

/-- Global genericity criterion: every local component corresponds to the trivial
character `charOne m`. -/
def IsGloballyGeneric {m : Nat} (etas : List (Fin m → Bool)) : Prop :=
  ∀ η, η ∈ etas → η = charOne m

/-- Main theorem establishing the exponent-2 component group law, automatic
admissibility of globally generic members, existence of non-generic automorphic
members for `m >= 1, n >= 2`, sharp rigidity for `m = 0` or `length <= 1`, and
unique last-place completion under Arthur's multiplicity formula. -/
theorem main :
    -- (1) Exponent-2 abelian group law & globally generic members satisfy Arthur multiplicity
    (∀ (m : Nat),
      (∀ a : Fin m → Bool, charMul a a = charOne m) ∧
      (∀ a b : Fin m → Bool, charMul a b = charMul b a) ∧
      (∀ a b c : Fin m → Bool, charMul (charMul a b) c = charMul a (charMul b c)) ∧
      (∀ etas : List (Fin m → Bool), IsGloballyGeneric etas → SatisfiesArthurMult etas)) ∧
    -- (2) Non-generic automorphic representations exist in generic Arthur packets (m >= 1, n >= 2)
    (∀ (m n : Nat), m ≥ 1 → n ≥ 2 →
      ∃ etas : List (Fin m → Bool),
        etas.length = n ∧ SatisfiesArthurMult etas ∧ ¬ IsGloballyGeneric etas) ∧
    -- (3) Sharpness: trivial component group (m = 0) or single place (length <= 1) forces genericity
    ((∀ etas : List (Fin 0 → Bool), IsGloballyGeneric etas) ∧
     (∀ (m : Nat) (etas : List (Fin m → Bool)),
       etas.length ≤ 1 → SatisfiesArthurMult etas → IsGloballyGeneric etas)) ∧
    -- (4) Exact global multiplicity completion: unique last-place character for any prefix
    (∀ (m : Nat) (prefixEtas : List (Fin m → Bool)),
      SatisfiesArthurMult (globalProd prefixEtas :: prefixEtas) ∧
      (∀ η : Fin m → Bool, SatisfiesArthurMult (η :: prefixEtas) → η = globalProd prefixEtas)) := by
  sorry

end OMA.S_mo_355552
