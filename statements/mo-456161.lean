import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

/-!
# A quaternionic maximal subalgebra of split E₈ over a p-adic field

Source: https://mathoverflow.net/questions/456161
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The G₂ summand over the quadratic extension is restricted to the base
field. Both split Lie algebras are given by the Chevalley–Serre presentation.
-/

open scoped Quaternion

namespace OMA.S_mo_456161

/-- Iteration of the adjoint operator of x. -/
def adPower {L : Type} [LieRing L] (x : L) : ℕ → L → L
  | 0, y => y
  | n + 1, y => ⁅x, adPower x n y⁆

/-- The Cartan and Serre relations in the free Lie algebra on e, f, and h. -/
def relations (F : Type) [Field F] {m : ℕ} (C : Fin m → Fin m → ℤ) :
    Set (FreeLieAlgebra F (Fin 3 × Fin m)) :=
  let e (i : Fin m) := FreeLieAlgebra.of F ((0 : Fin 3), i)
  let f (i : Fin m) := FreeLieAlgebra.of F ((1 : Fin 3), i)
  let h (i : Fin m) := FreeLieAlgebra.of F ((2 : Fin 3), i)
  {r | ∃ i j : Fin m,
    r = ⁅h i, h j⁆ ∨
    r = ⁅h i, e j⁆ - C i j • e j ∨
    r = ⁅h i, f j⁆ + C i j • f j ∨
    r = ⁅e i, f j⁆ - (if i = j then h i else 0) ∨
    (i ≠ j ∧ (r = adPower (e i) (1 - C i j).toNat (e j) ∨
      r = adPower (f i) (1 - C i j).toNat (f j)))}

/-- The Lie algebra presented by a Cartan matrix. -/
abbrev SplitLie (F : Type) [Field F] {m : ℕ} (C : Fin m → Fin m → ℤ) :=
  FreeLieAlgebra F (Fin 3 × Fin m) ⧸
    LieSubmodule.lieSpan F (FreeLieAlgebra F (Fin 3 × Fin m)) (relations F C)

/-- E₈ has a chain from 0 to 6 and an extra edge from 2 to 7. -/
def e8Cartan (i j : Fin 8) : ℤ :=
  if i = j then 2
  else if (i.val + 1 = j.val ∧ j.val < 7) ∨ (j.val + 1 = i.val ∧ i.val < 7) ∨
      (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) then -1
  else 0

/-- A Cartan matrix for G₂. -/
def g2Cartan (i j : Fin 2) : ℤ :=
  if i = j then 2 else if i = 0 then -3 else -1

/-- The commutator Lie ring of a quaternion algebra. -/
instance quatLieRing (F : Type) [Field F] (a b : F) : LieRing ℍ[F,a,b] :=
  LieRing.ofAssociativeRing

/-- The trace-zero quaternions with their commutator bracket. -/
def traceZero (F : Type) [Field F] (a b : F) : LieSubalgebra F ℍ[F,a,b] where
  carrier := {x | x.re = 0}
  add_mem' := by
    intro x y hx hy
    change x.re = 0 at hx
    change y.re = 0 at hy
    change x.re + y.re = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    change x.re = 0 at hx
    change c * x.re = 0
    rw [hx, mul_zero]
  lie_mem' := by
    intro x y _ _
    change (x * y - y * x).re = 0
    simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_sub]
    ring

/-- Restrict the scalars of an L-Lie algebra along F → L. -/
abbrev restrictLie (F L V : Type) [Field F] [Field L] [Algebra F L]
    [LieRing V] [LieAlgebra L V] : LieAlgebra F V where
  toModule := Module.compHom V (algebraMap F L)
  lie_smul c x y := LieAlgebra.lie_smul (algebraMap F L c) x y

/-- A maximal proper subalgebra has the specified quaternionic and G₂ factors. -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F L : Type) (_ : Field F) (_ : Field L)
      (_ : Algebra ℚ_[p] F) (_ : FiniteDimensional ℚ_[p] F) (_ : Algebra F L)
      (_ : FiniteDimensional F L),
      Module.finrank F L = 2 ∧
      ∃ (a b : F), a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) ∧
        letI : LieAlgebra F (SplitLie L g2Cartan) := restrictLie F L _
        ∃ S : LieSubalgebra F (SplitLie F e8Cartan),
          IsCoatom S ∧ Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × SplitLie L g2Cartan) := by
  sorry

end OMA.S_mo_456161
