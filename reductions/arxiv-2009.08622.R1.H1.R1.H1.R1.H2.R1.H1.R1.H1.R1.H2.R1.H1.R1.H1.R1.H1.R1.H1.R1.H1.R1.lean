import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the geometric square-root leaf into
H1: finiteness of square classes of even-divisor functions over the geometric field
(geometric Picard two-torsion), and
H2: the Kummer step (one finite Galois extension takes square roots of finitely many units).
-/

open Polynomial
open scoped Classical nonZeroDivisors

noncomputable section

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Square classes over the geometric function field: finitely many functions represent,
up to squares in the geometric field, every function whose divisor is even at the finite
places and at infinity.  This is finiteness of the geometric Picard two-torsion
(Stacks Project, Tag 0C1Z), together with the fact that geometric constants are squares. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L]
    [CharZero L],
    let V := (RatFunc.inftyValuation ℚ).valuationSubring
    let M := IntermediateField.adjoin L
      (algebraicClosure ℚ (AlgebraicClosure L) : Set (AlgebraicClosure L))
    ∀ [Algebra V L] [IsScalarTower V (RatFunc ℚ) L],
      let R := integralClosure ℚ[X] L
      let S := integralClosure V L
      ∀ [IsFractionRing R L] [IsFractionRing S L],
        let f := (toPrincipalIdeal R L).prod (toPrincipalIdeal S L)
        Module.finrank (RatFunc ℚ) L = 3 →
          ∃ F : Finset Lˣ, ∀ x : Lˣ, IsSquare (f x) → ∃ y ∈ F,
            IsSquare (Units.map (algebraMap L M).toMonoidHom (x / y))

/-- Kummer step: finitely many units of a field of characteristic zero all become squares
in one finite Galois extension (the splitting field of the product of the `X^2 - y`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (F : Finset Kˣ),
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ y ∈ F, IsSquare (Units.map (algebraMap K E).toMonoidHom y)

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 L _ _ _ _ _ V M _ _ R S _ _ f hd
  obtain ⟨F, hF⟩ := h1 L hd
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  let g := Units.map (algebraMap L M).toMonoidHom
  obtain ⟨E, _, _, hfin, hgal, hE⟩ := h2 M (F.image g)
  refine ⟨E, inferInstance, inferInstance, hfin, hgal, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hF x hx
  let φ := Units.map (algebraMap M E).toMonoidHom
  have hy' : IsSquare (φ (g y)) := hE _ (Finset.mem_image_of_mem g hy)
  have hxy' : IsSquare (φ (g (x / y))) := hxy.map φ
  have he : φ (g x) = φ (g (x / y)) * φ (g y) := by
    rw [← map_mul, ← map_mul, div_mul_cancel]
  change IsSquare (φ (g x))
  rw [he]
  exact hxy'.mul hy'

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
