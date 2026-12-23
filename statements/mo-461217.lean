import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Failure of the proposed self-duality of the restricted product of C_p

Source: https://mathoverflow.net/questions/461217/is-mathbfc-px-self-dual

A topological group isomorphism induced by the specified pairing would have to
represent every continuous additive homomorphism into the quotient by the
closed unit ball. The finite sum is taken in the quotient, where products
of two elements of the unit ball have zero class.
-/

open scoped RestrictedProduct

noncomputable section

namespace OMA.S_mo_461217

variable (p : ℕ) [Fact p.Prime]

def unitBall : AddSubgroup ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' := fun hx hy => (PadicComplex.isNonarchimedean p _ _).trans (max_le hx hy)
  neg_mem' := fun hx => by simpa only [Set.mem_ofPred_eq, norm_neg] using hx

abbrev RProduct (I : Type*) := Πʳ _i : I, [ℂ_[p], unitBall p]

abbrev Target := ℂ_[p] ⧸ unitBall p

def phase {I : Type*} (v w : RProduct p I) : Target p :=
  ∑ᶠ i : I, QuotientAddGroup.mk' (unitBall p) (v i * w i)

theorem main : ∀ (q : ℕ) [Fact q.Prime] (I : Type), Nonempty I →
    ¬ (∀ F : RProduct q I →+ Target q, Continuous F →
      ∃ v : RProduct q I, ∀ w, F w = phase q v w) := by
  sorry

end OMA.S_mo_461217
