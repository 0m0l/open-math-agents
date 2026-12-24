import Mathlib
/-! # Finite generation of kernel of derivations
https://mathoverflow.net/questions/327528

A sufficient condition by restriction to a finite multisection: its ideal contains
no nonzero ideal stable under the selected coordinate derivations.
-/
namespace OMA.S_mo_327528
open KaehlerDifferential
noncomputable def constants {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {n : ℕ} (d : Fin n → Derivation k A A) (m : ℕ) : Subalgebra k A where
  carrier := {a | ∀ i, i.val < m → d i a = 0}
  algebraMap_mem' r i _ := (d i).map_algebraMap r
  add_mem' := by intro a b ha hb i hi; simp [map_add, ha i hi, hb i hi]
  mul_mem' := by intro a b ha hb i hi; simp [Derivation.leibniz, ha i hi, hb i hi]
theorem main : ∀ (k A : Type*) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsRegularRing A]
    (n m : ℕ) (_ : 0 < m) (_ : m ≤ n) (x : Fin n → A)
    (b : Module.Basis (Fin n) A (Ω[A⁄k])) (_ : ∀ i, b i = D k A (x i))
    (d : Fin n → Derivation k A A) (_ : ∀ i j, d i (x j) = if i = j then 1 else 0),
    let B := Algebra.adjoin k (x '' {j | m ≤ j.val})
    ∀ (I : Ideal A), Module.Finite B (A ⧸ I) →
      (∀ J : Ideal A, J ≤ I → (∀ i, i.val < m → ∀ a ∈ J, d i a ∈ J) → J = ⊥) →
      (constants d m).FG := by sorry
end OMA.S_mo_327528
