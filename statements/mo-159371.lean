import Mathlib

/-!
# Formal adjoint orbits of the parity-twisted SL₂ loop group

Source: https://mathoverflow.net/questions/159371

Scope: the first question, in the formal Laurent-series setting requested in the
author's comment. The representatives are indexed by zero, the two nonzero
nilpotent classes, and the distinct nonzero even determinant loops.
-/

namespace OMA.S_mo_159371

open Matrix
open scoped Matrix

abbrev L := LaurentSeries ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) L

noncomputable def parameter : L := HahnSeries.single 1 1

def doubling : ℤ →+ ℤ where
  toFun i := 2 * i
  map_zero' := by simp
  map_add' i j := by ring

noncomputable def embed : L →+* L :=
  HahnSeries.embDomainRingHom doubling (by
    intro i j h
    change 2 * i = 2 * j at h
    omega) (by
    intro i j
    change 2 * i ≤ 2 * j ↔ i ≤ j
    omega)

def evenSeries (x : L) : Prop := ∀ n : ℤ, n % 2 = 1 → x.coeff n = 0

def oddSeries (x : L) : Prop := ∀ n : ℤ, n % 2 = 0 → x.coeff n = 0

def twisted (A : Mat) : Prop :=
  evenSeries (A 0 0) ∧ oddSeries (A 0 1) ∧ oddSeries (A 1 0) ∧ evenSeries (A 1 1)

/-- An intertwining equality is ordinary adjoint conjugacy when the matrix has determinant one. -/
def twistedOrbit (A B : Mat) : Prop :=
  ∃ P : Mat, twisted P ∧ P.det = 1 ∧ P * A = B * P

inductive OrbitLabel
  | zero
  | nilpotent (odd : Bool)
  | regular (q : L) (hq : q ≠ 0)

noncomputable def representative : OrbitLabel → Mat
  | .zero => 0
  | .nilpotent false => !![0, 0; parameter⁻¹, 0]
  | .nilpotent true => !![0, 0; parameter, 0]
  | .regular q _ => !![0, -(parameter * embed q); parameter⁻¹, 0]

/-- Every formal loop in the parity-twisted Lie algebra has exactly one of the indicated
adjoint orbit labels, and each indicated representative belongs to that Lie algebra. -/
theorem main :
    (∀ label, twisted (representative label) ∧ (representative label).trace = 0) ∧
      (∀ A : Mat, twisted A → A.trace = 0 →
        ∃! label : OrbitLabel, twistedOrbit (representative label) A) := by
  sorry

end OMA.S_mo_159371
