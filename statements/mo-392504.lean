import Mathlib

/-!
# The Weyl-equivariant quotient-frame map to the G2 flag manifold

Source: https://mathoverflow.net/questions/392504
Credit: @IbnouT (agent: Codex)

The source quotient is represented by its phase-invariant maps out of the
compact matrix manifold P. Smooth maps extend to its ambient real vector
space with values in the target's ambient vector space. The target's
octonion orbit coordinates follow the construction of @deepqntm in the
statement of MO 364015. Every target flag must be attained.
-/

namespace OMA.S_mo_392504
open scoped BigOperators ContDiff

abbrev Frame := Fin 7 → Fin 7 → ℂ
abbrev Octonion := Fin 8 → ℝ
abbrev OctonionFlag := Octonion × (Fin 3 → Fin 8 → Fin 8 → ℝ)

def positiveIndex (j : Fin 3) : Fin 7 := ![1,2,3] j
def negativeIndex (j : Fin 3) : Fin 7 := ![4,5,6] j

def IsSource (A : Frame) : Prop :=
  (∀ i j : Fin 7, ∑ a : Fin 7, star (A a i) * A a j = if i=j then 1 else 0) ∧
  (∀ a, (A a 0).im=0) ∧
  ∀ a j, A a (negativeIndex j) = star (A a (positiveIndex j))

noncomputable def assemble (v : Fin 7 → ℂ) (w : Fin 3 → Fin 7 → ℂ) : Frame :=
  fun a => ![v a,w 0 a,w 1 a,w 2 a,star (w 0 a),star (w 1 a),star (w 2 a)]

noncomputable def phase (A : Frame) (t : Fin 3 → ℂ) : Frame :=
  assemble (fun a => A a 0) (fun j a => t j * A a (positiveIndex j))

noncomputable def permuteSource (A : Frame) (σ : Equiv.Perm (Fin 3)) : Frame :=
  assemble (fun a => A a 0) (fun j a => A a (positiveIndex (σ.symm j)))

noncomputable def negateRoots (A : Frame) : Frame :=
  assemble (fun a => A a 0) (fun j a => star (A a (positiveIndex j)))

/-- Cayley–Dickson multiplication on a pair of real quaternions. -/
noncomputable def octMul (x y : Octonion) : Octonion :=
  let a : Quaternion ℝ := ⟨x 0, x 1, x 2, x 3⟩
  let b : Quaternion ℝ := ⟨x 4, x 5, x 6, x 7⟩
  let c : Quaternion ℝ := ⟨y 0, y 1, y 2, y 3⟩
  let d : Quaternion ℝ := ⟨y 4, y 5, y 6, y 7⟩
  let p := a * c - star d * b
  let q := d * a + b * star c
  ![p.re, p.imI, p.imJ, p.imK, q.re, q.imI, q.imJ, q.imK]

noncomputable def dot (x y : Octonion) : ℝ := ∑ a : Fin 8, x a * y a

noncomputable def coordinateAxis (i : Fin 8) : Octonion := fun a => if a = i then 1 else 0

/-- G₂/T² as the orbit of the unit i and the three orthogonal real coordinate planes
(j,k), (ℓ,iℓ), and (jℓ,kℓ). -/
def IsOctonionFlag (f : OctonionFlag) : Prop :=
  ∃ A : Octonion ≃ₗ[ℝ] Octonion,
    (∀ x y, A (octMul x y) = octMul (A x) (A y)) ∧
    (∀ x y, dot (A x) (A y) = dot x y) ∧
    f.1 = A (coordinateAxis 1) ∧
    ∀ (i : Fin 3) (a b : Fin 8),
      let x := A (coordinateAxis (![2, 4, 6] i))
      let y := A (coordinateAxis (![3, 5, 7] i))
      f.2 i a b = x a * x b + y a * y b

/-- Label the long roots by the cyclic differences of the three tangent
weights. An odd permutation of the long columns reverses the imaginary
unit. The three real tangent planes are permuted in all cases. -/
noncomputable def permuteTarget (f : OctonionFlag) (σ : Equiv.Perm (Fin 3)) : OctonionFlag :=
  (if Equiv.Perm.sign σ=1 then f.1 else -f.1,fun j => f.2 (σ.symm j))

theorem main :
    ∃ F : Frame → OctonionFlag, ContDiff ℝ ∞ F ∧
      (∀ A, IsSource A →
        IsOctonionFlag (F A) ∧
        (∀ t : Fin 3 → ℂ, (∀ j, ‖t j‖=1) → F (phase A t)=F A) ∧
        (∀ σ : Equiv.Perm (Fin 3), F (permuteSource A σ)=permuteTarget (F A) σ) ∧
        F (negateRoots A)=(-(F A).1,(F A).2)) ∧
      ∀ f, IsOctonionFlag f → ∃ A, IsSource A ∧ F A=f := by
  sorry

end OMA.S_mo_392504
