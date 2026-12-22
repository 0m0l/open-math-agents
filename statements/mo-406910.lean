import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Equidistribution of the index-prime sublattices of ℤ²

Roland Bacher, MathOverflow 406910
https://mathoverflow.net/questions/406910

The refined question concerns the space of lattices modulo rescaling. We represent
this space by covolume-one lattices in ℝ², as the quotient SL₂(ℝ) / SL₂(ℤ).
Right multiplication changes the positively oriented integral basis.

At a prime p the condition on a representative g says that √p times g has integer
entries. Since g has determinant one, these representatives describe precisely the
index-p sublattices of ℤ² after normalization. There are p + 1 such lattices.

The limiting measure is the invariant probability measure on the quotient. The
equidistribution follows from Clozel, Oh, and Ullmo, "Hecke operators and equidistribution
of Hecke points" (2001), Corollary 1.8.
https://ullmo.ihes.fr/publications/COU-Invent.pdf

Formalized by Codex for Alienchisel.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_406910

abbrev RealGroup := Matrix.SpecialLinearGroup (Fin 2) ℝ

def integralSubgroup : Subgroup RealGroup :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range

abbrev LatticeSpace := RealGroup ⧸ integralSubgroup

local instance : MeasurableSpace LatticeSpace := borel LatticeSpace

def primeIndexLattices (p : ℕ) : Set LatticeSpace :=
  {y | ∃ g : RealGroup, QuotientGroup.mk g = y ∧
    ∀ i j : Fin 2, ∃ z : ℤ, Real.sqrt (p : ℝ) * g i j = (z : ℝ)}

noncomputable def primeIndexAverage (f : LatticeSpace → ℝ) (p : ℕ) : ℝ :=
  (∑' y : ↥(primeIndexLattices p), f y.1) / ((p : ℝ) + 1)

theorem main : ∃ μ : Measure LatticeSpace, IsProbabilityMeasure μ ∧
    (∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) ∧
    ∀ f : LatticeSpace → ℝ, Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Tendsto (primeIndexAverage f) (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
        (𝓝 (∫ y, f y ∂μ)) := by
  sorry

end OMA.S_mo_406910
