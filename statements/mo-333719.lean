import Mathlib

/-!
# Homology of linear groups over integral domains and their field of fractions

Source: https://mathoverflow.net/questions/333719
Asker: user127776
Credit: @evnsnclr

Let A be a Noetherian integral domain of finite Krull dimension and F its fraction field.
If a class y from rank n over F stabilizes to the image of a class x from rank n + 1 over A,
the question asks whether that same y comes from rank n over A.

The first sentence uses F as the fraction field of A, represented by the algebra map in
`IsFractionRing`. The natural rank inclusions in the second sentence append a final
diagonal entry 1 and zero off-diagonal entries. The maps to F apply the algebra map to
the entries. The notation H_k(BGL) in the third sentence denotes ordinary integral
homology of the classifying space of the discrete group, represented by group homology
with trivial integer coefficients. The integers are lifted to the universe of the group.
The rank n and homological degree k are natural numbers. The paragraph specifies no
lower bounds, and rank zero is harmless under the usual empty matrix convention.
The last sentence refers to the given witness y.

For the degree-one controls, we computed abelianizations and the block inclusion for
A = F = 𝔽₂ at ranks 1 and 2 and for A = F = 𝔽₃ at rank 1. The source and target
abelianization orders were (1, 2), (2, 1), and (2, 2), respectively. Every witness
whose stabilized image matched x was in the image of the identity coefficient extension.
For A = ℤ, F = ℚ, and n = k = 1, we compared the determinants of all 104 integral
two-by-two matrices with entries from −2 to 2 and determinant ±1 with 46 nonzero
rationals. All 104 matching pairs had y = ±1, in the image of ℤˣ.
In degree zero the induced maps are identities on ℤ. In rank one the determinant
retracts stabilization and commutes with entrywise extension, in every degree.
-/

namespace OMA.S_mo_333719

open CategoryTheory

universe u

/-- The map on general linear groups obtained by adjoining the final identity block. -/
def stabilize (R : Type u) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + 1)) R :=
  let block : Matrix (Fin n) (Fin n) R →* Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
    { toFun := fun M => Matrix.fromBlocks M 0 0 1
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun M N => by simp [Matrix.fromBlocks_multiply] }
  Units.map ((Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom.comp block)

/-- Integral homology of the classifying space of a discrete group. -/
noncomputable abbrev integralHomology (G : Type u) [Group G] (k : ℕ) :=
  groupHomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) k

/-- The induced map on integral homology, using the identity on coefficients. -/
noncomputable abbrev integralHomologyMap {G H : Type u} [Group G] [Group H]
    (f : G →* H) (k : ℕ) : integralHomology G k ⟶ integralHomology H k :=
  groupHomology.map (A := Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ))
    (B := Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) f (𝟙 _) k

theorem main :
    ∀ (A F : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
      [FiniteRingKrullDim A] [Field F] [Algebra A F] [IsFractionRing A F] (n k : ℕ)
      (x : integralHomology (Matrix.GeneralLinearGroup (Fin (n + 1)) A) k)
      (y : integralHomology (Matrix.GeneralLinearGroup (Fin n) F) k),
      integralHomologyMap (stabilize F n) k y =
        integralHomologyMap (Matrix.GeneralLinearGroup.map (algebraMap A F)) k x →
      ∃ z : integralHomology (Matrix.GeneralLinearGroup (Fin n) A) k,
        integralHomologyMap (Matrix.GeneralLinearGroup.map (algebraMap A F)) k z = y := by
  sorry

end OMA.S_mo_333719
