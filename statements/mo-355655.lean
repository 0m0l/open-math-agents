import Mathlib.Init
/-!
The quantifier in Noether–Lefschetz. For a fixed degree the theorem
asserts the existence of ONE sequence of proper closed exceptional
sets such that EVERY smooth equation outside it has the Picard
property. It is not an assumption about the Picard group of the
particular S. Nor does it mean avoiding every possible proper closed
set: a hyperplane through a chosen point already makes that impossible.

Take an affine chart in the projective space of homogeneous equations
(normalize one coefficient to one). Every proper closed subset is
contained in the zero locus of some polynomial not identically zero
on this chart. Include the discriminant among the exceptions.
We prove simultaneous avoidance in any finite number of coefficients.
The formulation is stronger than polynomial avoidance: it uses only
the univariate finite-root property in successive slices, and allows
countable root sets. The field hypothesis says that a doubly indexed
sequence cannot enumerate the field. No Picard conclusion is used.
-/
namespace OMA.S_mo_355655

def Coeff (K : Type) : Nat → Type
  | 0 => Unit
  | n+1 => K × Coeff K n

def thin {K : Type} : (n : Nat) → (Coeff K n → Prop) → Prop
  | 0,_ => True
  | n+1,V =>
      (∀ t : K, thin n (fun x => V (t,x))) ∧
      (∀ x : Coeff K n, (∃ t : K, ¬V (t,x)) →
        ∃ roots : Nat → K, ∀ t : K, V (t,x) → ∃ j, t = roots j)

theorem main : ∀ (K : Type),
    (∀ seq : Nat → Nat → K, ∃ a : K, ∀ i j, a ≠ seq i j) →
    (∀ (n : Nat) (V : Nat → Coeff K n → Prop),
      (∀ i, thin n (V i)) → (∀ i, ∃ x, ¬V i x) →
      ∃ x, ∀ i, ¬V i x) ∧
    (∀ n, ∀ S : K × Coeff K n, ∃ a : K, S.1 = a ∧ ∃ T : K × Coeff K n, T.1 ≠ a) := by
  sorry
end OMA.S_mo_355655
