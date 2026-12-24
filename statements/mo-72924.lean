import Mathlib
/-! # Simple sheaves, definition and characterization
https://mathoverflow.net/questions/72924

Counterexample in affine-chart (descent) coordinates: take the structure sheaf on
P¹ over a field. Both charts have polynomial coordinate rings; on the overlap the
second parameter is the inverse of the first. An endomorphism is multiplication
by a polynomial on each chart, agreeing on the overlap. Coherent subobjects are
pairs of finite type ideals agreeing after extension to the overlap (the chart
rings are Noetherian). -/
namespace OMA.S_mo_72924
open Polynomial
variable (K : Type) [Field K]
noncomputable def chart₀ : K[X] →+* LaurentPolynomial K := toLaurent
noncomputable def chart₁ : K[X] →+* LaurentPolynomial K := LaurentPolynomial.invert.toRingHom.comp toLaurent
/-- The endomorphism ring of the structure sheaf in the two-chart presentation. -/
def endRing : Subring (K[X] × K[X]) where
  carrier := {p | chart₀ K p.1 = chart₁ K p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by change chart₀ K (a.1+b.1) = chart₁ K (a.2+b.2); simp only [map_add]; rw [show chart₀ K a.1 = chart₁ K a.2 from ha, show chart₀ K b.1 = chart₁ K b.2 from hb]
  neg_mem' {a} ha := by change chart₀ K (-a.1) = chart₁ K (-a.2); simp only [map_neg]; rw [show chart₀ K a.1 = chart₁ K a.2 from ha]
  mul_mem' {a b} ha hb := by change chart₀ K (a.1*b.1) = chart₁ K (a.2*b.2); simp only [map_mul]; rw [show chart₀ K a.1 = chart₁ K a.2 from ha, show chart₀ K b.1 = chart₁ K b.2 from hb]

theorem main : (∀ e : endRing K, e ≠ 0 → IsUnit e) ∧
    ∃ I J : Ideal K[X], I.FG ∧ J.FG ∧ I.map (chart₀ K) = J.map (chart₁ K) ∧
      (I ≠ ⊥ ∨ J ≠ ⊥) ∧ (I ≠ ⊤ ∨ J ≠ ⊤) := by sorry
end OMA.S_mo_72924
