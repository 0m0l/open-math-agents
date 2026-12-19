import Mathlib

/-!
# Is the sum of saturated subsheaves also saturated?

Source: https://mathoverflow.net/questions/489897

On projective two-space over the rationals, take the vector bundle
`O ⊕ O(1)`. The first subbundle is `O ⊕ 0`; the second is the graph of
the section `X₀ : O → O(1)`. In the trivialization of `O(1)` on the
standard chart `D₊(Xᵢ)` the section is `X₀/Xᵢ`. On every chart both
submodules are saturated and have zero intersection. Their sum fails
the saturation test on the chart `D₊(X₁)`.
-/

namespace OMA.S_mo_489897

abbrev Chart (i : Fin 3) := MvPolynomial {j : Fin 3 // j ≠ i} ℚ

noncomputable def sectionCoeff (i : Fin 3) : Chart i :=
  if h : (0 : Fin 3) = i then 1 else MvPolynomial.X ⟨0, h⟩

def graph {R : Type*} [CommRing R] (s : R) : Submodule R (R × R) where
  carrier := {v | v.2 = s * v.1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a.2 = s * a.1 at ha
    change b.2 = s * b.1 at hb
    change a.2 + b.2 = s * (a.1 + b.1)
    rw [mul_add, ha, hb]
  smul_mem' := by
    intro c v hv
    change v.2 = s * v.1 at hv
    change c * v.2 = s * (c * v.1)
    rw [hv, mul_left_comm]

def Saturated {R : Type*} [CommRing R] (U : Submodule R (R × R)) : Prop :=
  ∀ (c : R), c ≠ 0 → ∀ v : R × R, c • v ∈ U → v ∈ U

theorem main :
    (∀ i : Fin 3, let U := graph (0 : Chart i); let V := graph (sectionCoeff i)
      Saturated U ∧ Saturated V ∧ U ⊓ V = ⊥) ∧
    ¬Saturated (graph (0 : Chart 1) ⊔ graph (sectionCoeff 1)) := by
  sorry

end OMA.S_mo_489897
