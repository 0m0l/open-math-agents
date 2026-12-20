import Mathlib

/-!
Source: https://mathoverflow.net/questions/442763

The question asks whether, for a complex reductive group G and a subgroup
H = H_r ⋉ H_u with H_r reductive and H_u unipotent, the open immersion of
H\G into Spec ℂ[G]^H implies that [Spec ℂ[G]^{H_u}/H_r] is an affine
scheme (in particular, that it equals Spec ℂ[G]^H). Inversion identifies
the right and left homogeneous-space conventions in the question.

We state a counterexample to this implication. Take G = GL₂ over ℂ, H_r
the scalar torus, and H_u the upper unitriangular group. They commute,
so H is their direct product. Left multiplication by (t,u) adds u times
the bottom row to the top row and scales both rows by t.

The two open charts of H\G come from the two nonzero bottom entries.
Their coordinates are the ratio of the other bottom entry to the chosen
entry, and the determinant divided by the square of the chosen entry.
The displayed chart section normalizes the chosen bottom entry to one
and the corresponding top entry to zero. These formulas are regular
on the chart and give a trivialization of the H-torsor there. The
localization conditions identify the charts with principal opens of
Spec ℂ[G]^H. The cover condition ensures they cover H\G.

A complex point of Spec ℂ[G]^{H_u} is an algebra homomorphism to ℂ.
A nonidentity scalar fixing such a point gives a nonidentity automorphism
of the corresponding trivial torsor in the quotient stack. Every point
of a scheme, considered as a stack, has trivial automorphism group.
The follow-up requests for general sufficient conditions are separate
from the implication disproved here.
-/

namespace OMA.S_mo_442763

noncomputable section

/-- A complex invertible two by two matrix, expressed by its rows. -/
structure Mat where
  lo : Bool → ℂ
  hi : Bool → ℂ
  nz : hi false * lo true - hi true * lo false ≠ 0

def det (m : Mat) : ℂ := m.hi false * m.lo true - m.hi true * m.lo false

/-- The action of a scalar and an upper unitriangular matrix. -/
def act (t : ℂˣ) (u : ℂ) (m : Mat) : Mat where
  lo i := (t : ℂ) * m.lo i
  hi i := (t : ℂ) * (m.hi i + u * m.lo i)
  nz := by
    convert mul_ne_zero (pow_ne_zero 2 (Units.ne_zero t)) m.nz using 1
    ring

/-- The five standard coordinate functions on GL₂. -/
def coords (i : Fin 5) (m : Mat) : ℂ :=
  ![m.lo false, m.lo true, m.hi false, m.hi true, (det m)⁻¹] i

def coordRing : Subalgebra ℂ (Mat → ℂ) := Algebra.adjoin ℂ (Set.range coords)

/-- The invariant ring for H or H_u, according to the allowed scalars. -/
def invariants (T : Set ℂˣ) : Subalgebra ℂ (Mat → ℂ) where
  carrier := {f | f ∈ coordRing ∧ ∀ t ∈ T, ∀ u m, f (act t u m) = f m}
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨coordRing.mul_mem hf hg, fun t ht u m => by
      change f (act t u m) * g (act t u m) = f m * g m
      rw [hf' t ht u m, hg' t ht u m]⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨coordRing.add_mem hf hg, fun t ht u m => by
      change f (act t u m) + g (act t u m) = f m + g m
      rw [hf' t ht u m, hg' t ht u m]⟩
  algebraMap_mem' c := ⟨coordRing.algebraMap_mem c, fun _ _ _ _ => rfl⟩

abbrev HInv := invariants Set.univ
abbrev UInv := invariants ({1} : Set ℂˣ)

/-- A section over a bottom row with the chosen entry nonzero and prescribed determinant. -/
def slice (i : Bool) (x : Bool → ℂ) (hx : x i ≠ 0) (w : ℂˣ) : Mat where
  lo := x
  hi j := if j = i then 0 else if i then (w : ℂ) / x true else -(w : ℂ) / x false
  nz := by
    cases i <;> simp_all [div_eq_mul_inv, Units.ne_zero]

abbrev ChartPoint := ℂ × ℂˣ

def chartCoords (k : Fin 3) (z : ChartPoint) : ℂ :=
  ![z.1, (z.2 : ℂ), (z.2 : ℂ)⁻¹] k

def Chart : Subalgebra ℂ (ChartPoint → ℂ) := Algebra.adjoin ℂ (Set.range chartCoords)

def chartSection (i : Bool) (z : ChartPoint) : Mat :=
  slice i (fun j => if j = i then 1 else z.1) (by simp) z.2

def chartPoint (i : Bool) (m : Mat) (h : m.lo i ≠ 0) : ChartPoint :=
  (m.lo (!i) / m.lo i, Units.mk0 (det m / m.lo i ^ 2)
    (div_ne_zero m.nz (pow_ne_zero _ h)))

/-- The canonical chart maps to the affine invariant quotient are
principal opens and their inverse images are the indicated H-torsor charts. -/
def OpenHomogeneousQuotient : Prop :=
  (∀ m : Mat, ∃ i : Bool, m.lo i ≠ 0) ∧
  ∀ i : Bool, ∃ (p : HInv) (res : HInv →ₐ[ℂ] Chart),
    (∀ m : Mat, (p : Mat → ℂ) m = m.lo i ^ 2 / det m) ∧
    (∀ f : HInv, ∀ z : ChartPoint,
      (res f : ChartPoint → ℂ) z = (f : Mat → ℂ) (chartSection i z)) ∧
    (Submonoid.powers p).IsLocalizationMap res ∧
    (∀ (m : Mat) (h : m.lo i ≠ 0),
      ∃! g : ℂˣ × ℂ, act g.1 g.2 m = chartSection i (chartPoint i m h))

/-- A counterexample with an open homogeneous quotient and a stack point
with nontrivial automorphism. The final conjunct expresses that the
character is fixed under the indicated scalar's pullback on invariants. -/
theorem main : OpenHomogeneousQuotient ∧
    ∃ (t : ℂˣ) (P : UInv →ₐ[ℂ] ℂ), t ≠ 1 ∧
      ∀ (f : UInv), ∃ g : UInv,
        (∀ m : Mat, (g : Mat → ℂ) m = (f : Mat → ℂ) (act t 0 m)) ∧ P g = P f := by
  sorry

end

end OMA.S_mo_442763
