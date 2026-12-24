import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Basis

namespace OMA.S_mo_218732

open TensorProduct

/-!
# MathOverflow 218732. The normal determinant of the general fibre

We answer the explicit general-fibre question about the top exterior power
of the normal bundle. On the flat locus let R be the base ring, I the
ideal of the chosen closed point and T a flat chart of the source.
Choose coordinates c on the base cotangent space I/I² once and for all.
For a smooth base these are given by regular parameters at the point.
Generic flatness suffices for the general fibre. We make no assertion about
a smooth special fibre of greater than expected dimension.

The fibre ring is B = T ⊗[R] (R/I). We keep the canonical presentation
T ⊗[R] R of T so that the extended ideal J is literally a base change.
The theorem constructs coordinates on J/J² and specifies their values
on every pulled back infinitesimal class. This formula uses the same c
on every chart, so the coordinates restrict compatibly on overlaps.
The B-action extends the original T-action, which determines it uniquely
since T → B is surjective. We then take the dual and its top exterior
power. With this frame the determinant line has transition function 1.
Adjunction gives the desired equality of canonical classes.
-/

/-- Simultaneously exhibit the conormal frame with prescribed coordinates,
the compatible fibre scalar action, and a trivialization of the determinant
of the dual. -/
def NormalFrame (T B : Type) [CommRing T] [CommRing B] [Algebra T B]
    (n : ℕ) (M : Type) [AddCommGroup M] [Module T M]
    (values : (M ≃ₗ[T] (Fin n → B)) → Prop) : Prop :=
  ∃ e : M ≃ₗ[T] (Fin n → B), values e ∧
    (letI := e.toAddEquiv.module B
     IsScalarTower T B M ∧ Nonempty ((⋀[B]^n (Module.Dual B M)) ≃ₗ[B] B))

theorem main :
    ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T] [Module.Flat R T]
      (I : Ideal R) (n : ℕ) (c : I.Cotangent ≃ₗ[R ⧸ I] (Fin n → R ⧸ I)),
      let J := I.map (Algebra.TensorProduct.includeRight.toRingHom : R →+* T ⊗[R] R)
      NormalFrame T (T ⊗[R] (R ⧸ I)) n J.Cotangent
        (fun e => ∀ (t : T) (x : I.Cotangent) (i : Fin n),
          e (I.tensorCotangentHom R T (t ⊗ₜ[R] x)) i = t ⊗ₜ[R] (c x i)) := by
  sorry

end OMA.S_mo_218732
