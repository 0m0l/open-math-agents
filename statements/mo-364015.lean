import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# A Weyl-equivariant map between the unitary and octonionic flag manifolds

Source: https://mathoverflow.net/questions/364015
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

A unitary flag is represented by its four complex orthogonal projections.
A G₂ flag is represented by an imaginary unit and the three real orthogonal
projections onto the complex lines in its orthogonal complement inside the
imaginary octonions. They are the images of one fixed such frame under the
orthogonal octonion automorphisms. The Weyl group permutes these three lines.
Its central involution reverses the unit and preserves the real planes. On
unitary flags the involution applies the standard antiunitary quaternionic
structure. Both flags are compact embedded manifolds, so smoothness can be
expressed by requiring a smooth extension into the ambient vector space.
-/

open scoped BigOperators ContDiff

namespace OMA.S_mo_364015

abbrev UnitaryFrame := Fin 4 → Fin 4 → ℂ
abbrev UnitaryFlag := Fin 4 → Fin 4 → Fin 4 → ℂ
abbrev Octonion := Fin 8 → ℝ
abbrev OctonionFlag := Octonion × (Fin 3 → Fin 8 → Fin 8 → ℝ)

/-- The projections onto the column lines of a unitary frame. -/
noncomputable def flag (C : UnitaryFrame) : UnitaryFlag :=
  fun i a b => C a i * star (C b i)

def IsUnitaryFrame (C : UnitaryFrame) : Prop :=
  ∀ i j : Fin 4, ∑ k : Fin 4, star (C k i) * C k j = if i = j then 1 else 0

/-- Permute the first three columns and fix the fourth. -/
def columnIndex (σ : Equiv.Perm (Fin 3)) (i : Fin 4) : Fin 4 :=
  if h : i.val < 3 then (σ.symm ⟨i.val, h⟩).castSucc else i

/-- The coordinate antiunitary operator with square minus the identity. -/
noncomputable def quaternionicFrame (C : UnitaryFrame) : UnitaryFrame :=
  fun a i => ![-star (C 1 i), star (C 0 i), -star (C 3 i), star (C 2 i)] a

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

/-- The smooth map in the post exists, expressed using ambient extensions. -/
theorem main :
    ∃ F : UnitaryFlag → OctonionFlag, ContDiff ℝ ∞ F ∧
      ∀ C : UnitaryFrame, IsUnitaryFrame C →
        IsOctonionFlag (F (flag C)) ∧
        (∀ σ : Equiv.Perm (Fin 3),
          F (flag (fun a i => C a (columnIndex σ i))) =
            ((F (flag C)).1, fun i => (F (flag C)).2 (σ.symm i))) ∧
        F (flag (quaternionicFrame C)) = (-(F (flag C)).1, (F (flag C)).2) := by
  sorry

end OMA.S_mo_364015
