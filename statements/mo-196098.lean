import Mathlib

namespace OMA.S_mo_196098

noncomputable section
open scoped ENat
variable {k : Type} [Field k] {n : ℕ}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Equations (k : Type) [Field k] (n : ℕ) := Ideal (MvPolynomial (Fin n × Fin n) k)

def points (I : Equations k n) {R : Type} [CommRing R] [Algebra k R] (g : Mat n R) : Prop :=
  ∀ p ∈ I, MvPolynomial.aeval (fun ij => g ij.1 ij.2) p = 0

-- Every connected linear algebraic group admits a closed embedding in SL.
def connectedGroup (I : Equations k n) : Prop :=
  I.IsPrime ∧ ∀ (R : Type) [CommRing R] [Algebra k R],
    points I (1 : Mat n R) ∧ ∀ g : Mat n R, points I g →
      g.det = 1 ∧ points I g⁻¹ ∧ ∀ h, points I h → points I (g * h)

def tangent (I : Equations k n) {B : Type} [Field B] [Algebra k B] (x : Mat n B) : Prop :=
  points I (1 + x.map (fun b => (TrivSqZeroExt.inr b : DualNumber B)))

def orbitDim (I : Equations k n) {B : Type} [Field B] [Algebra k B] (x : Mat n B) : ℕ∞ :=
  ⨆ (L : Type) (_ : Field L) (_ : Algebra B L),
    letI := (algebraMap B L).comp (algebraMap k B) |>.toAlgebra
    ⨆ (g : Mat n L) (_ : points I g),
      Cardinal.toENat (Algebra.trdeg B (Algebra.adjoin B
        (Set.range fun ij : Fin n × Fin n => (g * x.map (algebraMap B L) * g⁻¹) ij.1 ij.2)))

def regularSemisimple (I : Equations k n) (x : Mat n (LaurentSeries k)) : Prop :=
  let B := AlgebraicClosure (LaurentSeries k)
  let y := x.map (algebraMap (LaurentSeries k) B)
  tangent I x ∧ Module.End.IsSemisimple (Matrix.toLin' y) ∧
    ∀ z : Mat n B, tangent I z → orbitDim I z ≤ orbitDim I y

def integral {L : Type} [Field L] (g : Mat n (LaurentSeries L)) : Prop :=
  ∀ i j (m : ℤ), m < 0 → (g i j).coeff m = 0

-- Minimize the transcendence degree of the coefficients over all representatives.
def fiberDim (I : Equations k n) (x : Mat n (LaurentSeries k))
    (K : Type) [Field K] [Algebra k K] : WithBot ℕ∞ :=
  ⨆ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L),
    letI := (algebraMap K L).comp (algebraMap k K) |>.toAlgebra
    let y := x.map (fun a => HahnSeries.map a (algebraMap k L))
    ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
      ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
        (↑(Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K
          {a : L | ∃ i j m, ((g * h) i j).coeff m = a}))) : WithBot ℕ∞)

theorem main : ∀ (k : Type) [Field k] [Finite k] (n : ℕ) (I : Equations k n),
    connectedGroup I → ∀ x : Mat n (LaurentSeries k), regularSemisimple I x →
    ∀ (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K],
      fiberDim I x K = fiberDim I x k := by sorry

end
end OMA.S_mo_196098
