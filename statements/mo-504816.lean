import Mathlib

/-!
# Preserving pure spinors does not characterize the split-real Spin image

Source: https://mathoverflow.net/questions/504816

Scope: the source asks independently whether preservation of pure spinors
suffices. The counterexample is in the full real spinor representation in
split dimension six. The coordinates 0,1,2 are exterior creation operators
and 3,4,5 are contraction operators in the ordered exterior monomial basis.
We allow either sign of the reverse norm. The counterexample has determinant
one and preserves every annihilator, a stronger property than preservation
of the pure-spinor locus.
-/

namespace OMA.S_mo_504816

open Matrix

abbrev V := Fin 6 → ℝ
abbrev Spinor := Fin 8 → ℝ
abbrev Mat := Matrix (Fin 8) (Fin 8) ℝ

def Q : QuadraticForm ℝ V :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 3) +
  QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 4) +
  QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 5)

def generatorZ (k : Fin 6) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  let b := k.val % 3
  let m := 2 ^ b
  let sign : ℤ := if b = 0 ∨ (b = 1 ∧ j.val % 2 = 0) ∨
    (b = 2 ∧ (j.val % 4 = 0 ∨ j.val % 4 = 3)) then 1 else -1
  if k.val < 3 then
    if (j.val / m) % 2 = 0 ∧ i.val = j.val + m then sign else 0
  else
    if (j.val / m) % 2 = 1 ∧ i.val = j.val - m then sign else 0

def generator (k : Fin 6) : Mat := (generatorZ k).map Int.cast

def gamma : V →ₗ[ℝ] Mat :=
  ∑ k : Fin 6, (LinearMap.proj k).smulRight (generator k)

def fullSpin (x : (CliffordAlgebra Q)ˣ) : Prop :=
  x ∈ lipschitzGroup Q ∧
  (x : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
  (CliffordAlgebra.reverse (x : CliffordAlgebra Q) * ↑x = 1 ∨
   CliffordAlgebra.reverse (x : CliffordAlgebra Q) * ↑x = -1)

theorem main :
    ∃ (ρ : CliffordAlgebra Q →ₐ[ℝ] Mat) (M : Matˣ),
      Function.Surjective ρ ∧
      (∀ v : V, ρ (CliffordAlgebra.ι Q v) = gamma v) ∧
      Matrix.det (M : Mat) = 1 ∧
      (∀ (s : Spinor) (v : V), gamma v *ᵥ ((M : Mat) *ᵥ s) = 0 ↔ gamma v *ᵥ s = 0) ∧
      (∀ x : (CliffordAlgebra Q)ˣ, fullSpin x → ρ (x : CliffordAlgebra Q) ≠ (M : Mat)) := by
  sorry

end OMA.S_mo_504816
