import Mathlib

/-!
# A moving branch point and the three-torus period obstruction

Source: https://mathoverflow.net/questions/210152/can-every-hyperelliptic-genus-3-surface-be-minimally-immersed-in-flat-t3
Credit: @Cameron-Lyons

No. In the conformal interpretation used in the question, even
moving just one branch point gives a counterexample outside a
meagre set. We use the Weierstrass period formulation.

Take y² = (x−t) ∏_{r=1}^7 (x−r). On the universal covering disk
of the punctured t-plane, mark integral homology and take the
periods of the vector of forms (1−x², i(1+x²), 2x) dx/y. It is a
basis without common zeros on the compact genus-three curve and
its projective image is the nonsingular conic u·u = 0. Periods
are holomorphic in the lifted parameter. The Riemann bilinear
relations identify real homology with ℂ³ by integration.

An immersion is the real integral of a basis of forms Aω. Indeed
the three component forms must be independent, since a proper
linear subspace intersects the conic of null directions finitely,
and a constant direction forces zeros. Uniqueness of the quadric
of the canonical conic says that A is a complex similarity.
The real periods lie in a lattice exactly when the real kernel
of Re(A P) has an integral basis over ℝ. Such a triple c maps by
A P to a real basis of iℝ³, equivalently a complex basis all of
whose entries are purely imaginary. These are precisely closes
and periodic below, allowing every choice of lattice.

We prove the obstruction for any period family with the elementary
monodromy data of this pencil. The seven arcs from the moving
point to the fixed points lift to vanishing cycles. Modulo two
their intersection matrix has zeros on the diagonal and ones
elsewhere, of rank six. Thus for any nonzero integral cycle one
can choose an arc with nonzero intersection. Moving the point once
around the other endpoint gives the square of the Dehn twist, and
the reverse loop its inverse. This is twists below. These standard
geometric facts and the period interpretation are the inputs.
-/

namespace OMA.S_mo_210152

open Set Function Filter Topology Matrix
open scoped Classical BigOperators ComplexConjugate

noncomputable section

abbrev I3 := Fin 3
abbrev Cycle := Fin 6 → ℤ
abbrev Vec := I3 → ℂ
abbrev Periods := ℂ → Cycle → Vec

/-- Inverse loops about one collision, on the common universal cover.
For every nonzero cycle a one can pick a vanishing cycle meeting it.
The vector v is its period times the twist multiplicity. -/
def twists (Ω : Set ℂ) (P : Periods) :=
  ∀ a : Cycle, a ≠ 0 → ∃ w : Cycle → ℤ, w a ≠ 0 ∧ ∀ z ∈ Ω,
    ∃ u ∈ Ω, ∃ t ∈ Ω, ∃ v : Vec, v ≠ 0 ∧
      ∀ c, P u c = P z c + (w c : ℂ) • v ∧ P t c = P z c - (w c : ℂ) • v

def family (Ω : Set ℂ) (P : Periods) :=
  IsOpen Ω ∧ IsConnected Ω ∧
  (∀ c i, AnalyticOnNhd ℂ (fun z => P z c i) Ω) ∧
  (∀ z ∈ Ω, P z 0 = 0) ∧ twists Ω P

/-- The Weierstrass period condition for some flat three-torus.
The dot product is complex bilinear, without conjugation. -/
def closes (P : Periods) (c : I3 → Cycle) (z : ℂ) :=
  (∃ b : Module.Basis I3 ℂ Vec, ∀ i, b i = P z (c i)) ∧
  ∃ (A : Vec ≃ₗ[ℂ] Vec) (s : ℂ), s ≠ 0 ∧
    (∀ u v, A u ⬝ᵥ A v = s * (u ⬝ᵥ v)) ∧
    ∀ i, star (A (P z (c i))) = - A (P z (c i))

def periodic (P : Periods) (z : ℂ) := ∃ c, closes P c z

theorem main :
    ∀ (Ω : Set ℂ) (P : Periods), family Ω P →
      IsMeagre {z ∈ Ω | periodic P z} ∧ ∃ z ∈ Ω, ¬periodic P z := by
  sorry

end

end OMA.S_mo_210152
